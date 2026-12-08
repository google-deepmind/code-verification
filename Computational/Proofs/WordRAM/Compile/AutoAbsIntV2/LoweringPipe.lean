/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AutoOKRel`, `AutoOKRelAcc` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`SimplePipeline` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
-- proof-setup: allow-public-import (`PureAuxBundle`, `compilePureAuxComp` in exported signatures)
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift
-- proof-setup: allow-public-import (`eDepth`, `cDepth`, `compReq_asm_le_cDepth` in exported signatures)
public import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
-- proof-setup: allow-public-import (`PureOpEmb` in exported signatures)
public import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
-- proof-setup: allow-public-import (`dropSamplePtC`, `inlOpsC` in exported signatures)
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
-- proof-setup: allow-public-import (`Fig8Compile.dropSamplePtC` in exported signatures)
public import Computational.Proofs.WordRAM.Session.Fig8Compile
-- proof-setup: allow-public-import (`mapQueryComp`, `canonAuthPrimC`, `canonAuthSigDdhC` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
-- proof-setup: allow-public-import (`advQuerySitesAux`, `advHaltSitesAux` in exported signatures)
public import Computational.Proofs.WordRAM.Link.TransducerLink2
-- proof-setup: allow-public-import (`AstCostSpec`, `astExprM`, `astCompM` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
-- proof-setup: allow-public-import (`CompXB`, `compLen`, `compReq`, `compileComp` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompCompile
-- proof-setup: allow-public-import (`PhaseCode`, `compilePhase` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileRed
-- proof-setup: allow-public-import (`ExtR` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# Generalized Composable Lowering Pipeline Transport (`Compile/AutoAbsIntV2/LoweringPipe`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature, operator
table, and interface.

Unifies static metric transport and dynamic 5-in-1 semantic transport across EVERY lowering
pipeline in the repository via a single composable `PipeBundle` abstraction:

1. **§1. Static Metric Specs & Site-Count Bridge (`compOpWSpec`, `compLitWSpec`, `compNodesSpec`,
   `compLenSpec`, `cDepth`, `(qSites, hSites)`)**:
   * Expresses `compOpW`, `compLitW`, `compNodes`, `compLen`, and `(advQuerySitesAux, advHaltSitesAux)`
     as `AstCostSpec` instances (`astCompM`), and bridges `cDepth` to `compReq`.
2. **§2. Generalized Composable `PipeBundle` & 1-Shot Transport**:
   * `PipeBundle.id`, `PipeBundle.comp`, and 1-shot transport theorems for `compFitsW`, `gsupp`,
     `compQFit`/`WireQDom`, `dynX`/`exactX`, `AutoOKRel`/`AutoOKRelAcc`, `astCompM`
     (`compLen`, `compReq`, `compOpW`, `compLitW`, `compNodes`, `cDepth`), and `(qSites, hSites)`.
3. **§3. E2E 5-Stage Pipeline & Core Atomic Passes**:
   * `e2e5StagePipe` (wrapping `PipelineTransport.SimplePipeline`:
     `mapComp → reSampC → liftC → Comp.inlR → compUnInl`),
   * `mapCompPipe` (general `OpsHom` + `IfaceHom`, all 13 `Comp` constructors),
   * `reSampPipe` (sampler re-implementation `reSampC`, all 13 `Comp` constructors),
   * `inlRPipe` (`Comp.inlR`, all 13 `Comp` constructors),
   * `inlOpsPipe` (`inlOpsC`, all 13 `Comp` constructors).
4. **§4. Session Lowering Pipelines**:
   * `liftCUntabledPipe` (`liftC` on untabled ops with arbitrary `stbl`, including `ptStbl`),
   * `dropSamplePtPipe` (`LiftCompileSessPt.dropSamplePtC`) and `dropSamplePtFig8Pipe`
     (`Fig8Compile.dropSamplePtC`),
   * `elimDynPipe` (`DynIdBase.elimDynComp`),
   * `compilePureAuxPipe` (`PureAuxMacroLift.compilePureAuxComp`),
   * Composed `sessionPureAuxPipe` and `sessionElimDynPipe`.
5. **§5. PQXDH Lowering Pipelines**:
   * Generic `mapQueryPipe` (`CanonComp.mapQueryComp`),
   * `canonAuthPrimPipe` (`CanonComp.canonAuthPrimC`) and `canonAuthSigDdhPipe`
     (`CanonComp.canonAuthSigDdhC`),
   * Composed `pqxdhAuthPrimPipe` (`mapComp → reSampC → canonAuthPrimC`) and
     `pqxdhAuthSigDdhPipe` (`mapComp → reSampC → canonAuthSigDdhC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMInstr RAMProgram RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicPureOps
  atomicSig bits liftRen pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface)
open CryptoGames.LibsignalSession (IdentityKey)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom castComp castDen
  castDen_symm_castDen castExpr castExpr_eval mapComp mapComp_queries mapEnv mapExpr mapExpr_eval
  mapTy toVal)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux callMacroAux_queries
  mapCtx mapEnvAux)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxComp_queries_le compilePureAuxExpr compilePureAuxExpr_eval)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC
  astCompM_renameM astExprM astExprM_reSamp astExprM_renameM)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (NoSamples SimpleComp)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoOKRel AutoOKRelAcc)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (SimplePipeline castDen_symm_cancel
  compFitsW_castComp_iff compQFit_castComp_iff dynX_castComp exprFitsW_castExpr_iff
  exprWork_castExpr gsupp_query_iff mem_gsupp_bind_iff mem_gsupp_castDen_map_iff mem_gsupp_pure_iff
  valFitsW_castDen wireEval_castComp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths PBT canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonAuthSigDdhC
  canonAuthSigDdhQuery mapQueryComp widenAeadDom widenDmkDom widenPBE widenPBE_eval
  widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift appendEnv botVar
  dynExtOps elimDynComp elimDynExpr wkBotVar)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM
  compFitsW_inlR_iff compQFit_inlR_iff compReq_asm_le_cDepth eDepth eDepth_renameM gsupp_inlR_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb lidsRhsExpr)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC dropSamplePtSamp
  inlOpsC inlOpsE inlOpsE_eval isSamplePt noSamp withAtomicSmp withBaseSmp)

/-! ## §1. Static Metric Specs (`compOpW`, `compLitW`, `compNodes`, `compLen`, `cDepth`, `(qSites, hSites)`) -/

section StaticMetrics

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `AstCostSpec` realizing `exprOpW` / `compOpW` exactly. -/
@[expose] def compOpWSpec (opW : O.Op → Nat) : AstCostSpec S O I where
  cOp := opW

theorem astExprM_compOpWSpec (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) (compOpWSpec opW) e = exprOpW opW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [astExprM, exprOpW]; rw [astExprM_compOpWSpec opW a]
      first | rfl | (dsimp only [compOpWSpec]; omega)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [astExprM, exprOpW]
      rw [astExprM_compOpWSpec opW a, astExprM_compOpWSpec opW b]
      first | rfl | (dsimp only [compOpWSpec]; omega)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM, exprOpW]
      rw [astExprM_compOpWSpec opW a, astExprM_compOpWSpec opW b, astExprM_compOpWSpec opW c]
      first | rfl | (dsimp only [compOpWSpec]; omega)

theorem astCompM_compOpWSpec (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compOpWSpec opW) c = compOpW opW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compOpW]; rw [astExprM_compOpWSpec opW e]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]
  | _, _, .bind c k => by
      dsimp only [astCompM, compOpW]
      rw [astCompM_compOpWSpec opW c, astCompM_compOpWSpec opW k]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec opW b, astCompM_compOpWSpec opW c, astCompM_compOpWSpec opW d]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec opW e, astCompM_compOpWSpec opW b]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]
  | _, _, .consumeFirstM _ l p m => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec opW l, astCompM_compOpWSpec opW p, astExprM_compOpWSpec opW m]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compOpW]
      rw [astExprM_compOpWSpec opW l, astExprM_compOpWSpec opW z, astCompM_compOpWSpec opW f]
      dsimp only [compOpWSpec]; rw [Nat.zero_add]

/-- `AstCostSpec` realizing `exprLitW` / `compLitW` exactly. -/
@[expose] def compLitWSpec : AstCostSpec S O I where
  cNat n := 2 * bits n + 2
  cMulK k := 2 * bits k + 2
  cDivK k := 2 * bits k + 2
  cModK k := 2 * bits k + 2
  cAppendL k := 2 * bits k + 2
  cFindB k := 2 * bits k + 2
  cAnyB k := 2 * bits k + 2
  cMapB k := 2 * bits k + 2
  cFoldrB k := 2 * bits k + 2
  cIter k := 2 * bits k + 2
  cFindM k := 2 * bits k + 2
  cAnyM k := 2 * bits k + 2
  cMapM k := 2 * bits k + 2
  cConsumeFirstM k := 2 * bits k + 2
  cFoldM k := 2 * bits k + 2

theorem astExprM_compLitWSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) compLitWSpec e = exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [astExprM, exprLitW]; rw [astExprM_compLitWSpec a]
      first | rfl | (dsimp only [compLitWSpec]; omega)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec a, astExprM_compLitWSpec b]
      first | rfl | (dsimp only [compLitWSpec]; omega)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM, exprLitW]
      rw [astExprM_compLitWSpec a, astExprM_compLitWSpec b, astExprM_compLitWSpec c]
      first | rfl | (dsimp only [compLitWSpec]; omega)

theorem astCompM_compLitWSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM compLitWSpec c = compLitW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compLitW]; rw [astExprM_compLitWSpec e]
      dsimp only [compLitWSpec]; rw [Nat.zero_add]
  | _, _, .bind c k => by
      dsimp only [astCompM, compLitW]
      rw [astCompM_compLitWSpec c, astCompM_compLitWSpec k]
      dsimp only [compLitWSpec]; rw [Nat.zero_add]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec b, astCompM_compLitWSpec c, astCompM_compLitWSpec d]
      dsimp only [compLitWSpec]; rw [Nat.zero_add]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec e, astCompM_compLitWSpec b]; rfl
  | _, _, .consumeFirstM _ l p m => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec l, astCompM_compLitWSpec p, astExprM_compLitWSpec m]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compLitW]
      rw [astExprM_compLitWSpec l, astExprM_compLitWSpec z, astCompM_compLitWSpec f]; rfl

/-- `AstCostSpec` realizing `exprNodes` / `compNodes` exactly. -/
@[expose] def compNodesSpec : AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat _ := 1; cNone := 1; cNil := 1
  cOp _ := 1; cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1
  cSome := 1; cLen := 1; cTconst := 1
  cMulK _ := 1; cDivK _ := 1; cModK _ := 1
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1
  cCons := 1; cTake := 1; cTget := 1; cLetE := 1
  cAppendL _ := 1; cFindB _ := 1; cAnyB _ := 1; cMapB _ := 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB _ := 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample _ := 1; cQuery _ := 1
  cIter _ := 1; cFindM _ := 1; cAnyM _ := 1; cMapM _ := 1
  cConsumeFirstM _ := 1; cFoldM _ := 1

theorem astExprM_compNodesSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) compNodesSpec e = exprNodes e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [astExprM, exprNodes]; rw [astExprM_compNodesSpec a]
      try rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [astExprM, exprNodes]
      rw [astExprM_compNodesSpec a, astExprM_compNodesSpec b]
      try rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM, exprNodes]
      rw [astExprM_compNodesSpec a, astExprM_compNodesSpec b, astExprM_compNodesSpec c]
      try rfl

theorem astCompM_compNodesSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM compNodesSpec c = compNodes c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [astCompM, compNodes]; rw [astExprM_compNodesSpec e]; rfl
  | _, _, .bind c k => by
      dsimp only [astCompM, compNodes]
      rw [astCompM_compNodesSpec c, astCompM_compNodesSpec k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec b, astCompM_compNodesSpec c, astCompM_compNodesSpec d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec e, astCompM_compNodesSpec b]; rfl
  | _, _, .consumeFirstM _ l p m => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec l, astCompM_compNodesSpec p, astExprM_compNodesSpec m]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [astCompM, compNodes]
      rw [astExprM_compNodesSpec l, astExprM_compNodesSpec z, astCompM_compNodesSpec f]; rfl

/-- Additive upper-bound contract on `ExtCode` + `ExtCodeC` lengths relative to an `AstCostSpec`. -/
structure ExtLenDom (E : ExtCode O) (EC : ExtCodeC O I) (sp : AstCostSpec S O I) : Prop where
  leVar : 6 ≤ sp.cVar
  leUnit : 4 ≤ sp.cUnit
  leBool : 4 ≤ sp.cBool
  leNat : ∀ n, 4 ≤ sp.cNat n
  leNone : 4 ≤ sp.cNone
  leNil : 11 ≤ sp.cNil
  leAdd : 10 ≤ sp.cAdd
  leSub : 10 ≤ sp.cSub
  leMulK : ∀ k, 8 ≤ sp.cMulK k
  leDivK : ∀ k, 8 ≤ sp.cDivK k
  leModK : ∀ k, 8 ≤ sp.cModK k
  leLt : 11 ≤ sp.cLt
  leEqN : 15 ≤ sp.cEqN
  leNot : 8 ≤ sp.cNot
  leAnd : 10 ≤ sp.cAnd
  leIte : 6 ≤ sp.cIte
  lePair : 18 ≤ sp.cPair
  leFst : 9 ≤ sp.cFst
  leSnd : 9 ≤ sp.cSnd
  leInl : 16 ≤ sp.cInl
  leInr : 16 ≤ sp.cInr
  leSome : 16 ≤ sp.cSome
  leCaseOpt : 21 ≤ sp.cCaseOpt
  leCaseSum : 39 ≤ sp.cCaseSum
  leLetE : 6 ≤ sp.cLetE
  leCons : 28 ≤ sp.cCons
  leLen : 5 ≤ sp.cLen
  leTake : 19 ≤ sp.cTake
  leAppendL : ∀ k, 37 ≤ sp.cAppendL k
  leTconst : 13 ≤ sp.cTconst
  leTget : 26 ≤ sp.cTget
  leTset : 52 ≤ sp.cTset
  leOp : ∀ o la, E.opLen o la ≤ sp.cOp o + la
  leFindB : ∀ k ll lp, E.findBLen k ll lp ≤ sp.cFindB k + ll + lp
  leAnyB : ∀ k ll lp, E.anyBLen k ll lp ≤ sp.cAnyB k + ll + lp
  leMapB : ∀ k ll lf, E.mapBLen k ll lf ≤ sp.cMapB k + ll + lf
  leFoldrB : ∀ k ll lz lf, E.foldrBLen k ll lz lf ≤ sp.cFoldrB k + ll + lz + lf
  leBind : 6 ≤ sp.cBind
  leCIte : ∀ lb lc ld, EC.iteLen lb lc ld ≤ sp.cCIte + lb + lc + ld
  leCCaseOpt : ∀ le ln ls, EC.caseOptLen le ln ls ≤ sp.cCCaseOpt + le + ln + ls
  leCCaseSum : ∀ le ll lr, EC.caseSumLen le ll lr ≤ sp.cCCaseSum + le + ll + lr
  leSample : ∀ s le, EC.sampleLen s le ≤ sp.cSample s + le
  leQuery : ∀ g le, EC.queryLen g le ≤ sp.cQuery g + le
  leIter : ∀ k le lb, EC.iterLen k le lb ≤ sp.cIter k + le + lb
  leFindM : ∀ k ll lp, EC.findMLen k ll lp ≤ sp.cFindM k + ll + lp
  leAnyM : ∀ k ll lp, EC.anyMLen k ll lp ≤ sp.cAnyM k + ll + lp
  leMapM : ∀ k ll lf, EC.mapMLen k ll lf ≤ sp.cMapM k + ll + lf
  leConsumeFirstM : ∀ k ll lp lm,
    EC.consumeFirstMLen k ll lp lm ≤ sp.cConsumeFirstM k + ll + lp + lm
  leFoldM : ∀ k ll lz lf, EC.foldMLen k ll lz lf ≤ sp.cFoldM k + ll + lz + lf

theorem exprLen_le_astExprM {E : ExtCode O} {EC : ExtCodeC O I} {sp : AstCostSpec S O I}
    (hD : ExtLenDom E EC sp) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprLen E e ≤ astExprM sp e
  | _, _, .var _ => by dsimp only [exprLen, astExprM]; have := hD.leVar; omega
  | _, _, .unit => by dsimp only [exprLen, astExprM]; have := hD.leUnit; omega
  | _, _, .bool _ => by dsimp only [exprLen, astExprM]; have := hD.leBool; omega
  | _, _, .nat n => by dsimp only [exprLen, astExprM]; have := hD.leNat n; omega
  | _, _, .none => by dsimp only [exprLen, astExprM]; have := hD.leNone; omega
  | _, _, .nil => by dsimp only [exprLen, astExprM]; have := hD.leNil; omega
  | _, _, .add a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leAdd; dsimp only [exprLen, astExprM]; omega
  | _, _, .sub a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leSub; dsimp only [exprLen, astExprM]; omega
  | _, _, .mulK k a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leMulK k
      dsimp only [exprLen, astExprM]; omega
  | _, _, .divK k a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leDivK k
      dsimp only [exprLen, astExprM]; omega
  | _, _, .modK k a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leModK k
      dsimp only [exprLen, astExprM]; omega
  | _, _, .lt a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leLt; dsimp only [exprLen, astExprM]; omega
  | _, _, .eqN a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leEqN; dsimp only [exprLen, astExprM]; omega
  | _, _, .not a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leNot
      dsimp only [exprLen, astExprM]; omega
  | _, _, .and a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leAnd; dsimp only [exprLen, astExprM]; omega
  | _, _, .ite c a b => by
      have hc := exprLen_le_astExprM hD c; have ha := exprLen_le_astExprM hD a
      have hb := exprLen_le_astExprM hD b; have := hD.leIte
      dsimp only [exprLen, astExprM]; omega
  | _, _, .pair a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.lePair; dsimp only [exprLen, astExprM]; omega
  | _, _, .fst a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leFst
      dsimp only [exprLen, astExprM]; omega
  | _, _, .snd a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leSnd
      dsimp only [exprLen, astExprM]; omega
  | _, _, .inl a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leInl
      dsimp only [exprLen, astExprM]; omega
  | _, _, .inr a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leInr
      dsimp only [exprLen, astExprM]; omega
  | _, _, .some a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leSome
      dsimp only [exprLen, astExprM]; omega
  | _, _, .caseOpt e n s => by
      have he := exprLen_le_astExprM hD e; have hn := exprLen_le_astExprM hD n
      have hs := exprLen_le_astExprM hD s; have := hD.leCaseOpt
      dsimp only [exprLen, astExprM]; omega
  | _, _, .caseSum e l r => by
      have he := exprLen_le_astExprM hD e; have hl := exprLen_le_astExprM hD l
      have hr := exprLen_le_astExprM hD r; have := hD.leCaseSum
      dsimp only [exprLen, astExprM]; omega
  | _, _, .letE e b => by
      have he := exprLen_le_astExprM hD e; have hb := exprLen_le_astExprM hD b
      have := hD.leLetE; dsimp only [exprLen, astExprM]; omega
  | _, _, .op o a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leOp o (exprLen E a)
      dsimp only [exprLen, astExprM]; omega
  | _, _, .cons x l => by
      have hx := exprLen_le_astExprM hD x; have hl := exprLen_le_astExprM hD l
      have := hD.leCons; dsimp only [exprLen, astExprM]; omega
  | _, _, .len l => by
      have hl := exprLen_le_astExprM hD l; have := hD.leLen
      dsimp only [exprLen, astExprM]; omega
  | _, _, .take n l => by
      have hn := exprLen_le_astExprM hD n; have hl := exprLen_le_astExprM hD l
      have := hD.leTake; dsimp only [exprLen, astExprM]; omega
  | _, _, .appendL k a b => by
      have ha := exprLen_le_astExprM hD a; have hb := exprLen_le_astExprM hD b
      have := hD.leAppendL k; dsimp only [exprLen, astExprM]; omega
  | _, _, .findB k l p => by
      have hl := exprLen_le_astExprM hD l; have hp := exprLen_le_astExprM hD p
      have := hD.leFindB k (exprLen E l) (exprLen E p)
      dsimp only [exprLen, astExprM]; omega
  | _, _, .anyB k l p => by
      have hl := exprLen_le_astExprM hD l; have hp := exprLen_le_astExprM hD p
      have := hD.leAnyB k (exprLen E l) (exprLen E p)
      dsimp only [exprLen, astExprM]; omega
  | _, _, .mapB k l f => by
      have hl := exprLen_le_astExprM hD l; have hf := exprLen_le_astExprM hD f
      have := hD.leMapB k (exprLen E l) (exprLen E f)
      dsimp only [exprLen, astExprM]; omega
  | _, _, .foldrB k l z f => by
      have hl := exprLen_le_astExprM hD l; have hz := exprLen_le_astExprM hD z
      have hf := exprLen_le_astExprM hD f
      have := hD.leFoldrB k (exprLen E l) (exprLen E z) (exprLen E f)
      dsimp only [exprLen, astExprM]; omega
  | _, _, .tconst a => by
      have ha := exprLen_le_astExprM hD a; have := hD.leTconst
      dsimp only [exprLen, astExprM]; omega
  | _, _, .tget m i => by
      have hm := exprLen_le_astExprM hD m; have hi := exprLen_le_astExprM hD i
      have := hD.leTget; dsimp only [exprLen, astExprM]; omega
  | _, _, .tset m i a => by
      have hm := exprLen_le_astExprM hD m; have hi := exprLen_le_astExprM hD i
      have ha := exprLen_le_astExprM hD a; have := hD.leTset
      dsimp only [exprLen, astExprM]; omega

theorem compLen_le_astCompM {E : ExtCode O} {EC : ExtCodeC O I} {sp : AstCostSpec S O I}
    (hD : ExtLenDom E EC sp) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLen E EC c ≤ astCompM sp c
  | _, _, .ret e => by
      have he := exprLen_le_astExprM hD e
      change exprLen E e ≤ sp.cRet + astExprM sp e; omega
  | _, _, .bind c k => by
      have hc := compLen_le_astCompM hD c; have hk := compLen_le_astCompM hD k
      have := hD.leBind
      change compLen E EC c + compLen E EC k + 6 ≤ sp.cBind + astCompM sp c + astCompM sp k
      omega
  | _, _, .ite b c d => by
      have hb := exprLen_le_astExprM hD b; have hc := compLen_le_astCompM hD c
      have hd := compLen_le_astCompM hD d
      have := hD.leCIte (exprLen E b) (compLen E EC c) (compLen E EC d)
      dsimp only [compLen] at *
      change EC.iteLen _ _ _ ≤ sp.cCIte + astExprM sp b + astCompM sp c + astCompM sp d; omega
  | _, _, .caseOpt e n s => by
      have he := exprLen_le_astExprM hD e; have hn := compLen_le_astCompM hD n
      have hs := compLen_le_astCompM hD s
      have := hD.leCCaseOpt (exprLen E e) (compLen E EC n) (compLen E EC s)
      dsimp only [compLen] at *
      change EC.caseOptLen _ _ _ ≤ sp.cCCaseOpt + astExprM sp e + astCompM sp n + astCompM sp s
      omega
  | _, _, .caseSum e l r => by
      have he := exprLen_le_astExprM hD e; have hl := compLen_le_astCompM hD l
      have hr := compLen_le_astCompM hD r
      have := hD.leCCaseSum (exprLen E e) (compLen E EC l) (compLen E EC r)
      dsimp only [compLen] at *
      change EC.caseSumLen _ _ _ ≤ sp.cCCaseSum + astExprM sp e + astCompM sp l + astCompM sp r
      omega
  | _, _, .sample s e => by
      have he := exprLen_le_astExprM hD e; have := hD.leSample s (exprLen E e)
      change EC.sampleLen s _ ≤ sp.cSample s + astExprM sp e; omega
  | _, _, .query g e => by
      have he := exprLen_le_astExprM hD e; have := hD.leQuery g (exprLen E e)
      change EC.queryLen g _ ≤ sp.cQuery g + astExprM sp e; omega
  | _, _, .iter k e b => by
      have he := exprLen_le_astExprM hD e; have hb := compLen_le_astCompM hD b
      have := hD.leIter k (exprLen E e) (compLen E EC b)
      dsimp only [compLen] at *
      change EC.iterLen k _ _ ≤ sp.cIter k + astExprM sp e + astCompM sp b; omega
  | _, _, .findM k l p => by
      have hl := exprLen_le_astExprM hD l; have hp := compLen_le_astCompM hD p
      have := hD.leFindM k (exprLen E l) (compLen E EC p)
      dsimp only [compLen] at *
      change EC.findMLen k _ _ ≤ sp.cFindM k + astExprM sp l + astCompM sp p; omega
  | _, _, .anyM k l p => by
      have hl := exprLen_le_astExprM hD l; have hp := compLen_le_astCompM hD p
      have := hD.leAnyM k (exprLen E l) (compLen E EC p)
      dsimp only [compLen] at *
      change EC.anyMLen k _ _ ≤ sp.cAnyM k + astExprM sp l + astCompM sp p; omega
  | _, _, .mapM k l f => by
      have hl := exprLen_le_astExprM hD l; have hf := compLen_le_astCompM hD f
      have := hD.leMapM k (exprLen E l) (compLen E EC f)
      dsimp only [compLen] at *
      change EC.mapMLen k _ _ ≤ sp.cMapM k + astExprM sp l + astCompM sp f; omega
  | _, _, .consumeFirstM k l p m => by
      have hl := exprLen_le_astExprM hD l; have hp := compLen_le_astCompM hD p
      have hm := exprLen_le_astExprM hD m
      have := hD.leConsumeFirstM k (exprLen E l) (compLen E EC p) (exprLen E m)
      dsimp only [compLen] at *
      change EC.consumeFirstMLen k _ _ _ ≤
        sp.cConsumeFirstM k + astExprM sp l + astCompM sp p + astExprM sp m; omega
  | _, _, .foldM k l z f => by
      have hl := exprLen_le_astExprM hD l; have hz := exprLen_le_astExprM hD z
      have hf := compLen_le_astCompM hD f
      have := hD.leFoldM k (exprLen E l) (exprLen E z) (compLen E EC f)
      dsimp only [compLen] at *
      change EC.foldMLen k _ _ _ ≤
        sp.cFoldM k + astExprM sp l + astExprM sp z + astCompM sp f; omega

/-! ### Lightweight `(qSites, hSites)` static site-count bridge -/

/-- Count `.query` instructions in a Word-RAM program. -/
@[expose] def countQuery {r : ℕ} : RAMProgram r → ℕ
  | [] => 0
  | .query _ _ _ _ :: rest => countQuery rest + 1
  | _ :: rest => countQuery rest

/-- Count `.halt` instructions in a Word-RAM program. -/
@[expose] def countHalt {r : ℕ} : RAMProgram r → ℕ
  | [] => 0
  | .halt _ _ :: rest => countHalt rest + 1
  | _ :: rest => countHalt rest

theorem countQuery_append {r : ℕ} (xs ys : RAMProgram r) :
    countQuery (xs ++ ys) = countQuery xs + countQuery ys := by
  induction xs with
  | nil => simp [countQuery]
  | cons x rest ih => cases x <;> simp [countQuery, ih, Nat.add_right_comm]

theorem countHalt_append {r : ℕ} (xs ys : RAMProgram r) :
    countHalt (xs ++ ys) = countHalt xs + countHalt ys := by
  induction xs with
  | nil => simp [countHalt]
  | cons x rest ih => cases x <;> simp [countHalt, ih, Nat.add_right_comm]

theorem advQuerySitesAux_length_eq_countQuery {r : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r), (advQuerySitesAux pc xs).length = countQuery xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advQuerySitesAux_length_eq_countQuery (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, countQuery, List.length_cons, ih]

theorem advHaltSitesAux_length_eq_countHalt {r : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r), (advHaltSitesAux pc xs).length = countHalt xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advHaltSitesAux_length_eq_countHalt (pc + 1) rest
      cases x <;> simp only [advHaltSitesAux, countHalt, List.length_cons, ih]

/-- `AstCostSpec` summing static per-query weights across all `.query` nodes in a `Comp`. -/
@[expose] def qSitesSpec (qPer : I.Tag → ℕ) : AstCostSpec S O I where
  cQuery := qPer

/-- `AstCostSpec` summing static per-query halt weights across all `.query` nodes in a `Comp`. -/
@[expose] def hSitesSpec (hPer : I.Tag → ℕ) : AstCostSpec S O I where
  cQuery := hPer

/-- Phase-level `(qSites, hSites)` static counts for `compilePhase`. -/
theorem compilePhase_qSites_eq (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    (advQuerySitesAux 0 (compilePhase w E EC pc cm)).length =
      countQuery pc.pre +
      countQuery (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
      countQuery pc.suf := by
  rw [advQuerySitesAux_length_eq_countQuery]
  simp only [compilePhase, phaseProg, countQuery_append, countQuery, Nat.add_zero]

theorem compilePhase_hSites_eq (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    (advHaltSitesAux 0 (compilePhase w E EC pc cm)).length =
      countHalt pc.pre +
      countHalt (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
      countHalt pc.suf + 1 := by
  rw [advHaltSitesAux_length_eq_countHalt]
  simp only [compilePhase, phaseProg, countHalt_append, countHalt, Nat.zero_add]; omega

/-- Contract guaranteeing a compiled generator emits at most `astCompM sp c` `.query`/`.halt`
instructions (discharging `(qSites, hSites)` from a single `astCompM` bound). -/
structure CompSiteBound (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (spQ spH : AstCostSpec S O I) : Prop where
  qBound : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (offs : List ℕ) (dst o : ℕ),
    countQuery (compileComp w E EC c offs dst o) ≤ astCompM spQ c
  hBound : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (offs : List ℕ) (dst o : ℕ),
    countHalt (compileComp w E EC c offs dst o) ≤ astCompM spH c

theorem compilePhase_qSites_le {w : ℕ} {E : ExtCode O} {EC : ExtCodeC O I}
    {spQ spH : AstCostSpec S O I} (hB : CompSiteBound w E EC spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {qCap : ℕ}
    (hq : countQuery pc.pre + astCompM spQ cm + countQuery pc.suf ≤ qCap) :
    (advQuerySitesAux 0 (compilePhase w E EC pc cm)).length ≤ qCap := by
  rw [compilePhase_qSites_eq]
  have := hB.qBound cm pc.offs pc.dst pc.pre.length
  omega

theorem compilePhase_hSites_le {w : ℕ} {E : ExtCode O} {EC : ExtCodeC O I}
    {spQ spH : AstCostSpec S O I} (hB : CompSiteBound w E EC spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {hCap : ℕ}
    (hh : countHalt pc.pre + astCompM spH cm + countHalt pc.suf + 1 ≤ hCap) :
    (advHaltSitesAux 0 (compilePhase w E EC pc cm)).length ≤ hCap := by
  rw [compilePhase_hSites_eq]
  have := hB.hBound cm pc.offs pc.dst pc.pre.length
  omega

end StaticMetrics

/-! ## §2. Generalized Composable `PipeBundle` & 1-Shot Transport -/

section PipeBundleDef

/-- Generalized composable lowering pipeline from `(S₁, O₁, I₁)` to `(S₂, O₂, I₂)`.
Packages dynamic 5-in-1 transport (`gsupp`, `compFitsW`, `compQFit`/`WireQDom`, `dynX`/`exactX`)
and static metric transport (`astCompM`, `cDepth`, `Comp.queries` / `(qSites, hSites)`). -/
structure PipeBundle (S₁ S₂ : Sig) (O₁ : Ops S₁) (O₂ : Ops S₂)
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I₁ : Iface S₁ T₁) (I₂ : Iface S₂ T₂) where
  /-- Domain precondition on source computations (e.g. `SimpleComp c ∧ CompOps P c`,
  `noSamp isSamplePt c = true`, `QueriesIn R c`, or `True`). -/
  Pre : ∀ {Γ : List (Ty S₁)} {t : Ty S₁}, Comp O₁ I₁ Γ t → Prop
  /-- Context transformer `Γ₁ ↦ Γ₂`. -/
  mapCtx : List (Ty S₁) → List (Ty S₂)
  /-- Output type transformer `t₁ ↦ t₂`. -/
  mapTy : Ty S₁ → Ty S₂
  /-- Environment transport `ρ₁ ↦ ρ₂`. -/
  mapEnv : ∀ {Γ : List (Ty S₁)}, Env Γ → Env (mapCtx Γ)
  /-- Value transport `v₁ ↦ v₂`. -/
  mapVal : ∀ (t : Ty S₁), t.denote → (mapTy t).denote
  /-- Lowering map `c₁ ↦ c₂` on computations satisfying `Pre`. -/
  liftComp : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), Pre c →
    Comp O₂ I₂ (mapCtx Γ) (mapTy t)
  /-- Target-to-source answer predicate pullback. -/
  pullAns : AnsPred I₂ → AnsPred I₁
  /-- Target-to-source query-domain predicate pullback. -/
  pullQDom : (∀ g : I₂.Tag, (I₂.dom g).denote → Prop) →
    (∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
  /-- Target-to-source `SiteD` pullback. -/
  pullSiteD : SiteD O₂ I₂ → SiteD O₁ I₁
  /-- Target-to-source `AstCostSpec` pullback. -/
  pullAst : AstCostSpec S₂ O₂ I₂ → AstCostSpec S₁ O₁ I₁
  /-- Width-encoding relation between `enc₁` and `enc₂` at word width `w`. -/
  EncRel : ℕ → ((b : S₁.Base) → S₁.den b → List Bool) →
    ((b : S₂.Base) → S₂.den b → List Bool) → Prop
  /-- Extra per-query headroom predicate needed by `compFitsW_transport` (default `True`). -/
  fitQ : ℕ → ((b : S₁.Base) → S₁.den b → List Bool) →
    ((b : S₂.Base) → S₂.den b → List Bool) →
    ∀ g : I₁.Tag, (I₁.dom g).denote → Prop := fun _ _ _ _ _ => True
  /-- Multiplicative `cDepth` factor (default `1`). -/
  depthMul : ℕ := 1
  /-- Additive `cDepth` offset (default `0`). -/
  depthAdd : ℕ := 0
  /-- Target-to-source query-weight pullback for `Comp.queries`. -/
  pullQWt : (I₂.Tag → ℕ) → (I₂.smp.Samp → ℕ) → (I₁.Tag → ℕ)
  /-- Target-to-source sampler-weight pullback for `Comp.queries`. -/
  pullSWt : (I₂.Tag → ℕ) → (I₂.smp.Samp → ℕ) → (I₁.smp.Samp → ℕ)
  /-- Dynamic `EnvFitsW` transport across `mapEnv`. -/
  envFitsW_transport : ∀ {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} {Γ : List (Ty S₁)}, EncRel w enc₁ enc₂ →
    ∀ (ρ : Env Γ), EnvFitsW w enc₁ ρ → EnvFitsW w enc₂ (mapEnv ρ)
  /-- Dynamic `gsupp` transport. -/
  gsupp_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ) (y₂ : (mapTy t).denote),
    y₂ ∈ gsupp I₂ A₂ (wireEval (liftComp c hp) (mapEnv ρ)) →
    ∃ y₁ ∈ gsupp I₁ (pullAns A₂) (wireEval c ρ), y₂ = mapVal t y₁
  /-- Dynamic `compFitsW` transport. -/
  compFitsW_transport : ∀ {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} {Γ : List (Ty S₁)} {t : Ty S₁},
    EncRel w enc₁ enc₂ →
    ∀ (A₂ : AnsPred I₂) (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    EnvFitsW w enc₁ ρ →
    compFitsW w enc₁ (pullAns A₂) c ρ →
    compQFit (pullAns A₂) (fitQ w enc₁ enc₂) c ρ →
    compFitsW w enc₂ A₂ (liftComp c hp) (mapEnv ρ)
  /-- Dynamic `compQFit` transport. -/
  compQFit_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂)
    (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    compQFit (pullAns A₂) (pullQDom Q₂) c ρ →
    compQFit A₂ Q₂ (liftComp c hp) (mapEnv ρ)
  /-- Dynamic `dynX` upper-bound transport. -/
  dynX_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    dynX A₂ W₂ (liftComp c hp) (mapEnv ρ) ≤ dynX (pullAns A₂) (pullSiteD W₂) c ρ
  /-- Static `astCompM` upper-bound transport. -/
  astCompM_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (sp₂ : AstCostSpec S₂ O₂ I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c),
    astCompM sp₂ (liftComp c hp) ≤ astCompM (pullAst sp₂) c
  /-- Static `cDepth` upper-bound transport. -/
  cDepth_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : Pre c),
    cDepth (liftComp c hp) ≤ depthMul * cDepth c + depthAdd
  /-- Static `Comp.queries` upper-bound transport. -/
  queries_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (wt₂ : I₂.Tag → ℕ)
    (ws₂ : I₂.smp.Samp → ℕ) (c : Comp O₁ I₁ Γ t) (hp : Pre c),
    (liftComp c hp).queries wt₂ ws₂ ≤ c.queries (pullQWt wt₂ ws₂) (pullSWt wt₂ ws₂)

/-- Pointwise monotonicity of `compQFit` in the query-domain predicate `Q`. -/
theorem compQFit_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono hQ c ρ h.1, fun x hx => compQFit_mono hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢
      · exact compQFit_mono hQ c ρ h
      · exact compQFit_mono hQ d ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ with
      | none => rw [he] at h; exact compQFit_mono hQ n ρ h
      | some x => rw [he] at h; exact compQFit_mono hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at h; exact compQFit_mono hQ l (.cons x ρ) h
      | inr y => rw [he] at h; exact compQFit_mono hQ r (.cons y ρ) h
  | _, _, .iter _ _ body, ρ, h =>
      fun k hk a ha => compQFit_mono hQ body (.cons a ρ) (h k hk a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_mono hQ p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h =>
      fun k hk x hx acc hacc => compQFit_mono hQ f (.cons x (.cons acc ρ)) (h k hk x hx acc hacc)

theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [compQFit]; split_ifs
      · exact compQFit_true A c ρ
      · exact compQFit_true A d ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | none => exact compQFit_true A n ρ
      | some x => exact compQFit_true A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | inl x => exact compQFit_true A l (.cons x ρ)
      | inr y => exact compQFit_true A r (.cons y ρ)
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ
  | _, _, .mapM _ _ p, ρ | _, _, .consumeFirstM _ _ p _, ρ =>
      fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ =>
      fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

theorem compQFit_and {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h1 : compQFit A Q₁ c ρ) (h2 : compQFit A Q₂ c ρ) :
    compQFit A (fun g x => Q₁ g x ∧ Q₂ g x) c ρ := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact ⟨h1, h2⟩
  | bind _ _ ihc ihk =>
      exact ⟨ihc ρ h1.1 h2.1, fun x hx => ihk (.cons x ρ) (h1.2 x hx) (h2.2 x hx)⟩
  | ite b _ _ ihc ihd =>
      dsimp only [compQFit] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢
      · exact ihc ρ h1 h2
      · exact ihd ρ h1 h2
  | caseOpt e _ _ ihn ihs =>
      dsimp only [compQFit] at h1 h2 ⊢
      cases he : e.eval ρ with
      | none => rw [he] at h1 h2; exact ihn ρ h1 h2
      | some x => rw [he] at h1 h2; exact ihs (.cons x ρ) h1 h2
  | caseSum e _ _ ihl ihr =>
      dsimp only [compQFit] at h1 h2 ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at h1 h2; exact ihl (.cons x ρ) h1 h2
      | inr y => rw [he] at h1 h2; exact ihr (.cons y ρ) h1 h2
  | iter _ _ _ ih =>
      exact fun k hk a ha => ih (.cons a ρ) (h1 k hk a ha) (h2 k hk a ha)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      exact fun x hx => ih (.cons x ρ) (h1 x hx) (h2 x hx)
  | foldM _ _ _ _ ih =>
      exact fun k hk x hx acc hacc =>
        ih (.cons x (.cons acc ρ)) (h1 k hk x hx acc hacc) (h2 k hk x hx acc hacc)

/-- Identity pipeline bundle. -/
@[expose] def PipeBundle.id (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) : PipeBundle S S O O I I where
  Pre _ := True
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := c
  pullAns := _root_.id
  pullQDom := _root_.id
  pullSiteD := _root_.id
  pullAst := _root_.id
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt _ := wt
  pullSWt _ ws := ws
  envFitsW_transport hEnc _ hE := hEnc ▸ hE
  gsupp_transport _ _ _ _ y hy := ⟨y, hy, rfl⟩
  compFitsW_transport hEnc _ _ _ _ _ hF _ := hEnc ▸ hF
  compQFit_transport _ _ _ _ _ hQ := hQ
  dynX_transport _ _ _ _ _ := le_rfl
  astCompM_transport _ _ _ := le_rfl
  cDepth_transport _ _ := by simp
  queries_transport _ _ _ _ := le_rfl

/-- Sequential composition of two `PipeBundle`s (`P₁` followed by `P₂`). -/
@[expose] def PipeBundle.comp {S₁ S₂ S₃ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {O₃ : Ops S₃}
    {ι₁ ι₂ ι₃ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T₃ : OracleSpec ι₃}
    {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂} {I₃ : Iface S₃ T₃}
    (P₁ : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (P₂ : PipeBundle S₂ S₃ O₂ O₃ I₂ I₃) :
    PipeBundle S₁ S₃ O₁ O₃ I₁ I₃ where
  Pre c := ∃ hp₁ : P₁.Pre c, P₂.Pre (P₁.liftComp c hp₁)
  mapCtx Γ := P₂.mapCtx (P₁.mapCtx Γ)
  mapTy t := P₂.mapTy (P₁.mapTy t)
  mapEnv ρ := P₂.mapEnv (P₁.mapEnv ρ)
  mapVal t x := P₂.mapVal (P₁.mapTy t) (P₁.mapVal t x)
  liftComp c hp := P₂.liftComp (P₁.liftComp c hp.1) hp.2
  pullAns A₃ := P₁.pullAns (P₂.pullAns A₃)
  pullQDom Q₃ := P₁.pullQDom (P₂.pullQDom Q₃)
  pullSiteD W₃ := P₁.pullSiteD (P₂.pullSiteD W₃)
  pullAst sp₃ := P₁.pullAst (P₂.pullAst sp₃)
  EncRel w enc₁ enc₃ := ∃ enc₂, P₁.EncRel w enc₁ enc₂ ∧ P₂.EncRel w enc₂ enc₃
  fitQ w enc₁ enc₃ g x :=
    ∀ enc₂, P₁.EncRel w enc₁ enc₂ → P₂.EncRel w enc₂ enc₃ →
      P₁.fitQ w enc₁ enc₂ g x ∧ P₁.pullQDom (P₂.fitQ w enc₂ enc₃) g x
  depthMul := P₂.depthMul * P₁.depthMul
  depthAdd := P₂.depthMul * P₁.depthAdd + P₂.depthAdd
  pullQWt wt₃ ws₃ := P₁.pullQWt (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃)
  pullSWt wt₃ ws₃ := P₁.pullSWt (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃)
  envFitsW_transport := fun ⟨_, hE₁, hE₂⟩ ρ hEnv =>
    P₂.envFitsW_transport hE₂ (P₁.mapEnv ρ) (P₁.envFitsW_transport hE₁ ρ hEnv)
  gsupp_transport A₃ c hp ρ y₃ hy₃ := by
    obtain ⟨y₂, hy₂, rfl⟩ := P₂.gsupp_transport A₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ) y₃ hy₃
    obtain ⟨y₁, hy₁, rfl⟩ := P₁.gsupp_transport (P₂.pullAns A₃) c hp.1 ρ y₂ hy₂
    exact ⟨y₁, hy₁, rfl⟩
  compFitsW_transport := fun ⟨enc₂, hE₁, hE₂⟩ A₃ c hp ρ hEnv hF hQF => by
    have hQF1 : compQFit (P₁.pullAns (P₂.pullAns A₃)) (P₁.fitQ _ _ enc₂) c ρ :=
      compQFit_mono (fun g x h => (h enc₂ hE₁ hE₂).1) c ρ hQF
    have hQF2src : compQFit (P₁.pullAns (P₂.pullAns A₃))
        (P₁.pullQDom (P₂.fitQ _ enc₂ _)) c ρ :=
      compQFit_mono (fun g x h => (h enc₂ hE₁ hE₂).2) c ρ hQF
    have hEnv₂ := P₁.envFitsW_transport hE₁ ρ hEnv
    have hF₂ := P₁.compFitsW_transport hE₁ (P₂.pullAns A₃) c hp.1 ρ hEnv hF hQF1
    have hQF₂ := P₁.compQFit_transport (P₂.pullAns A₃) (P₂.fitQ _ enc₂ _) c hp.1 ρ hQF2src
    exact P₂.compFitsW_transport hE₂ A₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ) hEnv₂ hF₂ hQF₂
  compQFit_transport A₃ Q₃ c hp ρ hQ :=
    P₂.compQFit_transport A₃ Q₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ)
      (P₁.compQFit_transport (P₂.pullAns A₃) (P₂.pullQDom Q₃) c hp.1 ρ hQ)
  dynX_transport A₃ W₃ c hp ρ :=
    (P₂.dynX_transport A₃ W₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ)).trans
      (P₁.dynX_transport (P₂.pullAns A₃) (P₂.pullSiteD W₃) c hp.1 ρ)
  astCompM_transport sp₃ c hp :=
    (P₂.astCompM_transport sp₃ (P₁.liftComp c hp.1) hp.2).trans
      (P₁.astCompM_transport (P₂.pullAst sp₃) c hp.1)
  cDepth_transport c hp := by
    have h2 := P₂.cDepth_transport (P₁.liftComp c hp.1) hp.2
    have h1 := P₁.cDepth_transport c hp.1
    have hmul := Nat.mul_le_mul_left P₂.depthMul h1
    rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
    omega
  queries_transport wt₃ ws₃ c hp :=
    (P₂.queries_transport wt₃ ws₃ (P₁.liftComp c hp.1) hp.2).trans
      (P₁.queries_transport (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃) c hp.1)

namespace PipeBundle

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
  {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂}

/-- 1-shot `WireQDom` transport across any `PipeBundle`. -/
theorem wireQDom_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    (A₂ : AnsPred I₂) (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) (ρ : Env Γ)
    (hq : compQFit (P.pullAns A₂) (P.pullQDom Q₂) c ρ) :
    WireQDom I₂ A₂ Q₂ (wireEval (P.liftComp c hp) (P.mapEnv ρ)) :=
  wireQDom_of_compQFit I₂ (P.liftComp c hp) (P.mapEnv ρ) (P.compQFit_transport A₂ Q₂ c hp ρ hq)

/-- 1-shot `exactX` transport across any `PipeBundle`. -/
theorem exactX_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    (A₂ : AnsPred I₂) (E₂ : ExtCode O₂) (EC₂ : ExtCodeC O₂ I₂) (W₂ : SiteD O₂ I₂)
    (hfin : GsuppFiniteAll I₂ A₂)
    (R : ∀ {Γ₂ : List (Ty S₂)} {t₂ : Ty S₂}, Expr O₂ Γ₂ t₂ → Env Γ₂ → Prop)
    (hec : ∀ {Γ₂ t₂} (e : Expr O₂ Γ₂ t₂) (ρ₂ : Env Γ₂), R e ρ₂ →
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls
        (fun o x => E₂.opX o x ≤ W₂.f o x) e ρ₂)
    (hsc : ∀ s {Γ₂} (e : Expr O₂ Γ₂ (I₂.smp.sDom s)) (ρ₂ : Env Γ₂), R e ρ₂ →
      EC₂.sampX s (e.eval ρ₂) ≤ W₂.s s (e.eval ρ₂))
    (hqc : ∀ g {Γ₂} (e : Expr O₂ Γ₂ (I₂.dom g)) (ρ₂ : Env Γ₂), R e ρ₂ →
      EC₂.queryX g (e.eval ρ₂) ≤ W₂.q g (e.eval ρ₂))
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) (ρ : Env Γ)
    (hSites : SitesOK A₂ R (P.liftComp c hp) (P.mapEnv ρ))
    {K : ℕ} (hDyn : dynX (P.pullAns A₂) (P.pullSiteD W₂) c ρ ≤ K) :
    exactX A₂ E₂ EC₂ (P.liftComp c hp) (P.mapEnv ρ) ≤ K :=
  (exactX_le_dynX A₂ E₂ EC₂ W₂ hfin R hec hsc hqc (P.liftComp c hp) (P.mapEnv ρ) hSites).trans
    ((P.dynX_transport A₂ W₂ c hp ρ).trans hDyn)

/-- 1-shot 5-property semantic extraction on `P.liftComp c hp` from a source `AutoOKRel` proof. -/
theorem autoOKRel_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : P.EncRel w enc₁ enc₂)
    {A₂ : AnsPred I₂} {Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {W₂ : SiteD O₂ I₂} {base₁ : BaseAbs S₁ enc₁}
    {Γ : List (Ty S₁)} {t : Ty S₁} {Δ : AbsEnv base₁ Γ} {RelInv : Env Γ → Prop}
    {c : Comp O₁ I₁ Γ t} (hp : P.Pre c) {res : AbsVal base₁ t}
    {Post : Env Γ → t.denote → Prop} {work : ℕ}
    (hAuto : AutoOKRel w enc₁ base₁ (P.pullAns A₂)
      (fun g x => P.pullQDom Q₂ g x ∧ P.fitQ w enc₁ enc₂ g x) (P.pullSiteD W₂)
      Δ RelInv c res Post work)
    {ρ : Env Γ} (hEnv : EnvFitsW w enc₁ ρ) (hSat : AbsEnv.Sat base₁ w Δ ρ) (hRel : RelInv ρ) :
    compFitsW w enc₂ A₂ (P.liftComp c hp) (P.mapEnv ρ) ∧
    (∀ y₂ ∈ gsupp I₂ A₂ (wireEval (P.liftComp c hp) (P.mapEnv ρ)),
      ∃ y₁, y₂ = P.mapVal t y₁ ∧ AbsVal.Sat base₁ w t res y₁ ∧ Post ρ y₁) ∧
    compQFit A₂ Q₂ (P.liftComp c hp) (P.mapEnv ρ) ∧
    WireQDom I₂ A₂ Q₂ (wireEval (P.liftComp c hp) (P.mapEnv ρ)) ∧
    dynX A₂ W₂ (P.liftComp c hp) (P.mapEnv ρ) ≤ work := by
  obtain ⟨hFits, hOut, hQBoth, hDyn⟩ := hAuto ρ hEnv hSat hRel
  have hQ : compQFit (P.pullAns A₂) (P.pullQDom Q₂) c ρ :=
    compQFit_mono (fun _ _ h => h.1) c ρ hQBoth
  have hQF : compQFit (P.pullAns A₂) (P.fitQ w enc₁ enc₂) c ρ :=
    compQFit_mono (fun _ _ h => h.2) c ρ hQBoth
  refine ⟨P.compFitsW_transport hEnc A₂ c hp ρ hEnv hFits hQF, ?_,
    P.compQFit_transport A₂ Q₂ c hp ρ hQ,
    P.wireQDom_transport A₂ Q₂ c hp ρ hQ,
    (P.dynX_transport A₂ W₂ c hp ρ).trans hDyn⟩
  intro y₂ hy₂
  obtain ⟨y₁, hy₁, rfl⟩ := P.gsupp_transport A₂ c hp ρ y₂ hy₂
  obtain ⟨hsat, hpost⟩ := hOut y₁ hy₁
  exact ⟨y₁, rfl, hsat, hpost⟩

/-- Lift a source `AutoOKRel` certificate directly to an `AutoOKRel` certificate on the lowered
computation `P.liftComp c hp` (transparently consumed by `UnifiedWalker.auto_comp_v2`). -/
theorem autoOKRel_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : P.EncRel w enc₁ enc₂)
    {A₂ : AnsPred I₂} {Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {W₂ : SiteD O₂ I₂} {base₁ : BaseAbs S₁ enc₁} {base₂ : BaseAbs S₂ enc₂}
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {Δ₁ : AbsEnv base₁ Γ} {Rel₁ : Env Γ → Prop}
    {Δ₂ : AbsEnv base₂ (P.mapCtx Γ)} {Rel₂ : Env (P.mapCtx Γ) → Prop}
    {c : Comp O₁ I₁ Γ t} (hp : P.Pre c)
    {res₁ : AbsVal base₁ t} {Post₁ : Env Γ → t.denote → Prop}
    {res₂ : AbsVal base₂ (P.mapTy t)} {Post₂ : Env (P.mapCtx Γ) → (P.mapTy t).denote → Prop}
    {work : ℕ}
    (hPullEnv : ∀ ρ₂ : Env (P.mapCtx Γ), EnvFitsW w enc₂ ρ₂ → AbsEnv.Sat base₂ w Δ₂ ρ₂ → Rel₂ ρ₂ →
      ∃ ρ₁ : Env Γ, ρ₂ = P.mapEnv ρ₁ ∧ EnvFitsW w enc₁ ρ₁ ∧ AbsEnv.Sat base₁ w Δ₁ ρ₁ ∧ Rel₁ ρ₁)
    (hVal : ∀ (ρ₁ : Env Γ) (y₁ : t.denote),
      AbsVal.Sat base₁ w t res₁ y₁ → Post₁ ρ₁ y₁ →
      AbsVal.Sat base₂ w (P.mapTy t) res₂ (P.mapVal t y₁) ∧ Post₂ (P.mapEnv ρ₁) (P.mapVal t y₁))
    (hAuto : AutoOKRel w enc₁ base₁ (P.pullAns A₂)
      (fun g x => P.pullQDom Q₂ g x ∧ P.fitQ w enc₁ enc₂ g x) (P.pullSiteD W₂)
      Δ₁ Rel₁ c res₁ Post₁ work) :
    AutoOKRel w enc₂ base₂ A₂ Q₂ W₂ Δ₂ Rel₂ (P.liftComp c hp) res₂ Post₂ work := by
  intro ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨ρ₁, rfl, hEnv₁, hSat₁, hRel₁⟩ := hPullEnv ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨hFits, hOut, hQ, _, hDyn⟩ := P.autoOKRel_transport hEnc hp hAuto hEnv₁ hSat₁ hRel₁
  refine ⟨hFits, ?_, hQ, hDyn⟩
  intro y₂ hy₂
  obtain ⟨y₁, rfl, hsat, hpost⟩ := hOut y₂ hy₂
  exact hVal ρ₁ y₁ hsat hpost

/-- Lift a source `AutoOKRelAcc` certificate directly to `AutoOKRelAcc` on `P.liftComp c hp`. -/
theorem autoOKRelAcc_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : P.EncRel w enc₁ enc₂)
    {A₂ : AnsPred I₂} {Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {W₂ : SiteD O₂ I₂} {base₁ : BaseAbs S₁ enc₁} {base₂ : BaseAbs S₂ enc₂}
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {Δ₁ : AbsEnv base₁ Γ} {Rel₁ : Env Γ → Prop}
    {Δ₂ : AbsEnv base₂ (P.mapCtx Γ)} {Rel₂ : Env (P.mapCtx Γ) → Prop}
    {c : Comp O₁ I₁ Γ t} (hp : P.Pre c)
    {res₁ : AbsVal base₁ t} {Post₁ : Env Γ → t.denote → Prop}
    {res₂ : AbsVal base₂ (P.mapTy t)} {Post₂ : Env (P.mapCtx Γ) → (P.mapTy t).denote → Prop}
    {acc work : ℕ}
    (hPullEnv : ∀ ρ₂ : Env (P.mapCtx Γ), EnvFitsW w enc₂ ρ₂ → AbsEnv.Sat base₂ w Δ₂ ρ₂ → Rel₂ ρ₂ →
      ∃ ρ₁ : Env Γ, ρ₂ = P.mapEnv ρ₁ ∧ EnvFitsW w enc₁ ρ₁ ∧ AbsEnv.Sat base₁ w Δ₁ ρ₁ ∧ Rel₁ ρ₁)
    (hVal : ∀ (ρ₁ : Env Γ) (y₁ : t.denote),
      AbsVal.Sat base₁ w t res₁ y₁ → Post₁ ρ₁ y₁ →
      AbsVal.Sat base₂ w (P.mapTy t) res₂ (P.mapVal t y₁) ∧ Post₂ (P.mapEnv ρ₁) (P.mapVal t y₁))
    (hAuto : AutoOKRelAcc w enc₁ base₁ (P.pullAns A₂)
      (fun g x => P.pullQDom Q₂ g x ∧ P.fitQ w enc₁ enc₂ g x) (P.pullSiteD W₂)
      Δ₁ Rel₁ c res₁ Post₁ acc work) :
    AutoOKRelAcc w enc₂ base₂ A₂ Q₂ W₂ Δ₂ Rel₂ (P.liftComp c hp) res₂ Post₂ acc work := by
  intro ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨ρ₁, rfl, hEnv₁, hSat₁, hRel₁⟩ := hPullEnv ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨hFits, hOut, hQBoth, hDyn⟩ := hAuto ρ₁ hEnv₁ hSat₁ hRel₁
  have hQ : compQFit (P.pullAns A₂) (P.pullQDom Q₂) c ρ₁ :=
    compQFit_mono (fun _ _ h => h.1) c ρ₁ hQBoth
  have hQF : compQFit (P.pullAns A₂) (P.fitQ w enc₁ enc₂) c ρ₁ :=
    compQFit_mono (fun _ _ h => h.2) c ρ₁ hQBoth
  refine ⟨P.compFitsW_transport hEnc A₂ c hp ρ₁ hEnv₁ hFits hQF, ?_,
    P.compQFit_transport A₂ Q₂ c hp ρ₁ hQ,
    (Nat.add_le_add_left (P.dynX_transport A₂ W₂ c hp ρ₁) acc).trans hDyn⟩
  intro y₂ hy₂
  obtain ⟨y₁, hy₁, rfl⟩ := P.gsupp_transport A₂ c hp ρ₁ y₂ hy₂
  obtain ⟨hsat, hpost⟩ := hOut y₁ hy₁
  exact hVal ρ₁ y₁ hsat hpost

/-- 1-shot static transport for `compOpW`. -/
theorem compOpW_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst (compOpWSpec opW₂)) c ≤ B) :
    compOpW opW₂ (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compOpWSpec opW₂]
  exact (P.astCompM_transport (compOpWSpec opW₂) c hp).trans h

/-- 1-shot static transport for `compLitW`. -/
theorem compLitW_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst compLitWSpec) c ≤ B) :
    compLitW (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compLitWSpec]
  exact (P.astCompM_transport compLitWSpec c hp).trans h

/-- 1-shot static transport for `compNodes`. -/
theorem compNodes_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst compNodesSpec) c ≤ B) :
    compNodes (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compNodesSpec]
  exact (P.astCompM_transport compNodesSpec c hp).trans h

/-- 1-shot static transport for `compLen`. -/
theorem compLen_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {sp₂ : AstCostSpec S₂ O₂ I₂}
    (hD : ExtLenDom E₂ EC₂ sp₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst sp₂) c ≤ B) :
    compLen E₂ EC₂ (P.liftComp c hp) ≤ B :=
  (compLen_le_astCompM hD (P.liftComp c hp)).trans ((P.astCompM_transport sp₂ c hp).trans h)

/-- 1-shot static transport for `compReq` (via `cDepth`). -/
theorem compReq_asm_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    (E₂ : ExtCode O₂) (hR : ExtR 7 E₂) (sc₂ : SampCode I₂) (qc₂ : QueryCode I₂)
    (hsc : ∀ s, sc₂.rS s ≤ 5) (hqc : ∀ g, qc₂.rQ g ≤ 5)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : 7 * (P.depthMul * cDepth c + P.depthAdd) ≤ B) :
    compReq E₂ (asmExtCodeC sc₂ qc₂ concreteCompMapCfmCode) (P.liftComp c hp) ≤ B :=
  (compReq_asm_le_cDepth E₂ hR sc₂ qc₂ hsc hqc (P.liftComp c hp)).trans
    ((Nat.mul_le_mul_left 7 (P.cDepth_transport c hp)).trans h)

/-- 1-shot static transport for `(qSites, hSites)` of a compiled phase. -/
theorem phase_qSites_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hB : CompSiteBound w E₂ EC₂ spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {qCap : ℕ}
    (hq : countQuery pc.pre + astCompM (P.pullAst spQ) c + countQuery pc.suf ≤ qCap) :
    (advQuerySitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ qCap :=
  compilePhase_qSites_le hB pc (P.liftComp c hp)
    ((Nat.add_le_add_right (Nat.add_le_add_left (P.astCompM_transport spQ c hp) _) _).trans hq)

theorem phase_hSites_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hB : CompSiteBound w E₂ EC₂ spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {hCap : ℕ}
    (hh : countHalt pc.pre + astCompM (P.pullAst spH) c + countHalt pc.suf + 1 ≤ hCap) :
    (advHaltSitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ hCap :=
  compilePhase_hSites_le hB pc (P.liftComp c hp)
    ((Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left (P.astCompM_transport spH c hp) _) _) _).trans hh)

end PipeBundle

end PipeBundleDef

/-! ## §3. E2E 5-Stage Pipeline & Core Atomic Passes -/

section CorePipelines

/-! ### 3.1 Helper lemmas for `eDepth` / `cDepth` across `castExpr`, `castComp`, `mapComp`, `reSampC`, `compUnInl` -/

theorem eDepth_castExpr {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (e : Expr O Γ t₁) : eDepth (castExpr ht e) = eDepth e := by
  cases ht; rfl

theorem cDepth_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂) (c : Comp O I Γ t₁) :
    cDepth (castComp ht c) = cDepth c := by
  cases ht; rfl

theorem eDepth_mapExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} (H : OpsHom S₁ S₂ O₁ O₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), eDepth (mapExpr H e) = eDepth e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [mapExpr]; rw [eDepth_castExpr]; dsimp only [eDepth]
      rw [eDepth_castExpr, eDepth_mapExpr H a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [mapExpr, eDepth]; rw [eDepth_mapExpr H a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [mapExpr, eDepth]; rw [eDepth_mapExpr H a, eDepth_mapExpr H b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [mapExpr, eDepth]; rw [eDepth_mapExpr H a, eDepth_mapExpr H b, eDepth_mapExpr H c]

theorem cDepth_mapComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), cDepth (mapComp H HI c) = cDepth c
  | _, _, .ret e => by simp only [mapComp, cDepth, eDepth_mapExpr H e]
  | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [mapComp]; rw [cDepth_castComp]; dsimp only [cDepth]
      rw [eDepth_castExpr, eDepth_mapExpr H e]
  | _, _, .bind c k => by
      simp only [mapComp, cDepth, cDepth_mapComp H HI c, cDepth_mapComp H HI k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [mapComp, cDepth, eDepth_mapExpr H b, cDepth_mapComp H HI c, cDepth_mapComp H HI d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      simp only [mapComp, cDepth, eDepth_mapExpr H e, cDepth_mapComp H HI b]
  | _, _, .consumeFirstM _ l p m => by
      simp only [mapComp, cDepth, eDepth_mapExpr H l, cDepth_mapComp H HI p, eDepth_mapExpr H m]
  | _, _, .foldM _ l z f => by
      simp only [mapComp, cDepth, eDepth_mapExpr H l, eDepth_mapExpr H z, cDepth_mapComp H HI f]

theorem cDepth_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (reSampC f c) = cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, cDepth, cDepth_reSampC f c, cDepth_reSampC f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [reSampC, cDepth, cDepth_reSampC f c, cDepth_reSampC f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [reSampC, cDepth, cDepth_reSampC f b]

theorem eDepth_exprUnInl {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e),
      eDepth (exprUnInl e h) = eDepth e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op (Sum.inl _) a, h => by
      have ih := eDepth_exprUnInl a h.2
      dsimp only [exprUnInl, eDepth]
      exact congrArg (· + 1) ih
  | _, _, .op (Sum.inr _) _, h => nomatch h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => by dsimp only [exprUnInl, eDepth]; rw [eDepth_exprUnInl a h]
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      dsimp only [exprUnInl, eDepth]; rw [eDepth_exprUnInl a h.1, eDepth_exprUnInl b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      dsimp only [exprUnInl, eDepth]
      rw [eDepth_exprUnInl a h.1, eDepth_exprUnInl b h.2.1, eDepth_exprUnInl c h.2.2]

theorem cDepth_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c),
      cDepth (compUnInl c h) = cDepth c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
      simp only [compUnInl, cDepth, eDepth_exprUnInl e h]
  | _, _, .bind c k, h => by
      simp only [compUnInl, cDepth, cDepth_compUnInl c h.1, cDepth_compUnInl k h.2]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      simp only [compUnInl, cDepth, eDepth_exprUnInl b h.1,
        cDepth_compUnInl c h.2.1, cDepth_compUnInl d h.2.2]
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => by
      simp only [compUnInl, cDepth, eDepth_exprUnInl e h.1, cDepth_compUnInl b h.2]
  | _, _, .consumeFirstM _ l p m, h => by
      simp only [compUnInl, cDepth, eDepth_exprUnInl l h.1,
        cDepth_compUnInl p h.2.1, eDepth_exprUnInl m h.2.2]
  | _, _, .foldM _ l z f, h => by
      simp only [compUnInl, cDepth, eDepth_exprUnInl l h.1,
        eDepth_exprUnInl z h.2.1, cDepth_compUnInl f h.2.2]

theorem cDepth_liftC_untabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => tbl o = none) c → cDepth (liftC I Emb tbl stbl c) = cDepth c
  | _, _, .ret e, ho => by
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e ho]; rfl
  | _, _, .query _ e, ho => by
      simp only [liftC,
        Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho,
        ↓reduceIte]; rfl
  | _, _, .sample s e, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      dsimp only [liftC]; split_ifs <;> simp only [hq, ↓reduceIte, cDepth] <;> rfl
  | _, _, .bind c k, ho => by
      simp only [liftC, cDepth, cDepth_liftC_untabled I Emb tbl stbl c ho.1,
        cDepth_liftC_untabled I Emb tbl stbl k ho.2]
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b ho.1
      simp only [liftC, hq, ↓reduceIte, cDepth,
        cDepth_liftC_untabled I Emb tbl stbl c ho.2.1,
        cDepth_liftC_untabled I Emb tbl stbl d ho.2.2]
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho
  | _, _, .mapM _ e b, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      simp only [liftC, hq, ↓reduceIte, cDepth, cDepth_liftC_untabled I Emb tbl stbl b ho.2]
  | _, _, .consumeFirstM _ l p m, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl m ho.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, cDepth,
        cDepth_liftC_untabled I Emb tbl stbl p ho.2.1]
  | _, _, .foldM _ l z f, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z ho.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, cDepth,
        cDepth_liftC_untabled I Emb tbl stbl f ho.2.2]

/-! ### 3.2 Family (i): E2E 5-Stage Pipeline (`e2e5StagePipe`) -/

/-- Pull an `AstCostSpec` backwards across `reSampI I f`. -/
@[expose] def unReSampAst {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {f : SampFn I} (sp : AstCostSpec S O (reSampI I f)) : AstCostSpec S O I where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat; cOp := sp.cOp
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst; cNone := sp.cNone; cNil := sp.cNil
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := sp.cSample; cQuery := sp.cQuery; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM; cConsumeFirstM := sp.cConsumeFirstM
  cFoldM := sp.cFoldM

theorem astCompM_reSampC_inv {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (sp : AstCostSpec S O (reSampI I f))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    astCompM sp (reSampC f c) = astCompM (unReSampAst sp) c :=
  astCompM_reSampC (unReSampAst sp) f c

theorem compOps_castComp_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} {Γ : List (Ty S)} {t₁ t₂ : Ty S} (ht : t₁ = t₂)
    (c : Comp O I Γ t₁) : CompOps P (castComp ht c) ↔ CompOps P c := by
  cases ht; exact Iff.rfl

/-- Pull a `SiteD` backwards across `reSampI I f`. -/
@[expose] def unReSampSiteD {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {f : SampFn I} (W : SiteD O (reSampI I f)) : SiteD O I :=
  ⟨W.f, W.s, W.q⟩

@[expose] def simplePipelinePullAst (P : SimplePipeline)
    (sp₂ : AstCostSpec P.S₂ P.O₂ P.IComp) : AstCostSpec P.S₁ P.O₁ P.I₁ :=
  Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecHom P.H P.HI
    (unReSampAst
      (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecWithOpQ
        (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
        (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecInlR _ P.Rt
          (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecInlOp
            (O₂ := P.O₃) sp₂))))

theorem simplePipeline_mapComp_isInlOp (P : SimplePipeline) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      CompOps P.PLeft c → CompOps IsInlOp (mapComp P.H P.HI c)
  | _, _, .ret e, hc => P.mapExpr_isInlOp e hc
  | _, _, .sample _ e, hc => by
      dsimp only [mapComp]; rw [compOps_castComp_iff]
      exact (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.exprOps_castExpr_iff _ _).2
        (P.mapExpr_isInlOp e hc)
  | _, _, .query _ e, hc => by
      dsimp only [mapComp]; rw [compOps_castComp_iff]
      exact (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.exprOps_castExpr_iff _ _).2
        (P.mapExpr_isInlOp e hc)
  | _, _, .bind c k, hc => ⟨simplePipeline_mapComp_isInlOp P c hc.1, simplePipeline_mapComp_isInlOp P k hc.2⟩
  | _, _, .ite b c d, hc | _, _, .caseOpt b c d, hc | _, _, .caseSum b c d, hc =>
      ⟨P.mapExpr_isInlOp b hc.1, simplePipeline_mapComp_isInlOp P c hc.2.1,
        simplePipeline_mapComp_isInlOp P d hc.2.2⟩
  | _, _, .iter _ e b, hc | _, _, .findM _ e b, hc | _, _, .anyM _ e b, hc
  | _, _, .mapM _ e b, hc => ⟨P.mapExpr_isInlOp e hc.1, simplePipeline_mapComp_isInlOp P b hc.2⟩
  | _, _, .consumeFirstM _ l p m, hc =>
      ⟨P.mapExpr_isInlOp l hc.1, simplePipeline_mapComp_isInlOp P p hc.2.1, P.mapExpr_isInlOp m hc.2.2⟩
  | _, _, .foldM _ l z f, hc =>
      ⟨P.mapExpr_isInlOp l hc.1, P.mapExpr_isInlOp z hc.2.1, simplePipeline_mapComp_isInlOp P f hc.2.2⟩

theorem simplePipeline_cDepth (P : SimplePipeline) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c → cDepth (P.liftComp c) = cDepth c
  | _, _, .ret e, _, hc => by
      rw [P.liftComp_ret e hc]; dsimp only [cDepth, SimplePipeline.liftExpr]
      rw [eDepth_exprUnInl, eDepth_mapExpr]
  | _, _, .query g e, _, hc => by
      rw [P.liftComp_query g e hc, cDepth_castComp]; dsimp only [cDepth]
      rw [eDepth_castExpr]; dsimp only [SimplePipeline.liftExpr]
      rw [eDepth_exprUnInl, eDepth_mapExpr]
  | _, _, .bind c k, hs, hc => by
      rw [P.liftComp_bind]; dsimp only [cDepth]
      rw [simplePipeline_cDepth P c hs.1 hc.1, simplePipeline_cDepth P k hs.2 hc.2]
  | _, _, .ite b c d, hs, hc => by
      rw [P.liftComp_ite b hc.1]; dsimp only [cDepth, SimplePipeline.liftExpr]
      rw [eDepth_exprUnInl, eDepth_mapExpr,
        simplePipeline_cDepth P c hs.1 hc.2.1, simplePipeline_cDepth P d hs.2 hc.2.2]
  | _, _, .caseOpt e n s, hs, hc => by
      rw [P.liftComp_caseOpt e hc.1]; dsimp only [cDepth, SimplePipeline.liftExpr]
      rw [eDepth_exprUnInl, eDepth_mapExpr,
        simplePipeline_cDepth P n hs.1 hc.2.1, simplePipeline_cDepth P s hs.2 hc.2.2]
  | _, _, .caseSum e l r, hs, hc => by
      rw [P.liftComp_caseSum e hc.1]; dsimp only [cDepth, SimplePipeline.liftExpr]
      rw [eDepth_exprUnInl, eDepth_mapExpr,
        simplePipeline_cDepth P l hs.1 hc.2.1, simplePipeline_cDepth P r hs.2 hc.2.2]
  | _, _, .sample _ _, hs, _ | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _
  | _, _, .anyM _ _ _, hs, _ | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _
  | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

theorem simplePipeline_queries (P : SimplePipeline) (wt₂ : P.IComp.Tag → ℕ)
    (ws₂ : P.IComp.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c →
      (P.liftComp c).queries wt₂ ws₂ = c.queries (fun g => wt₂ (P.toCompTag g)) (fun _ => 0)
  | _, _, .ret e, _, hc => by rw [P.liftComp_ret e hc]; rfl
  | _, _, .query g e, _, hc => by
      rw [P.liftComp_query g e hc, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castComp_queries]; rfl
  | _, _, .bind c k, hs, hc => by
      rw [P.liftComp_bind]; dsimp only [Comp.queries]
      rw [simplePipeline_queries P wt₂ ws₂ c hs.1 hc.1,
        simplePipeline_queries P wt₂ ws₂ k hs.2 hc.2]
  | _, _, .ite b c d, hs, hc => by
      rw [P.liftComp_ite b hc.1]; dsimp only [Comp.queries]
      rw [simplePipeline_queries P wt₂ ws₂ c hs.1 hc.2.1,
        simplePipeline_queries P wt₂ ws₂ d hs.2 hc.2.2]
  | _, _, .caseOpt e n s, hs, hc => by
      rw [P.liftComp_caseOpt e hc.1]; dsimp only [Comp.queries]
      rw [simplePipeline_queries P wt₂ ws₂ n hs.1 hc.2.1,
        simplePipeline_queries P wt₂ ws₂ s hs.2 hc.2.2]
  | _, _, .caseSum e l r, hs, hc => by
      rw [P.liftComp_caseSum e hc.1]; dsimp only [Comp.queries]
      rw [simplePipeline_queries P wt₂ ws₂ l hs.1 hc.2.1,
        simplePipeline_queries P wt₂ ws₂ r hs.2 hc.2.2]
  | _, _, .sample _ _, hs, _ | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _
  | _, _, .anyM _ _ _, hs, _ | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _
  | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

theorem simplePipeline_astCompM (P : SimplePipeline)
    (sp₂ : AstCostSpec P.S₂ P.O₂ P.IComp) :
    ∀ {Γ : List (Ty P.S₁)} {t : Ty P.S₁} (c : Comp P.O₁ P.I₁ Γ t),
      SimpleComp c → CompOps P.PLeft c →
      astCompM sp₂ (P.liftComp c) = astCompM (simplePipelinePullAst P sp₂) c := fun c hs hc => by
  have hMid := (P.liftMidComp_all_static (mapComp P.H P.HI c)
    (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.noSamples_mapComp P.H P.HI c
      hs.toNoSamples)
    (simplePipeline_mapComp_isInlOp P c hc)).2.2.2.2 sp₂
  change astCompM sp₂ (P.liftMidComp (mapComp P.H P.HI c)) = _
  rw [hMid, astCompM_reSampC_inv,
    Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.astCompM_mapComp]
  rfl

/-- **E2E 5-stage lowering pipeline** (`mapComp → reSampC → liftC → Comp.inlR → compUnInl`)
packaged as a `PipeBundle` directly from `PipelineTransport.SimplePipeline`. -/
@[expose] noncomputable def e2e5StagePipe (P : SimplePipeline)
    (hIoW : ∀ (o : P.O₁.Op) (ho : P.PLeft o) (x : (P.O₁.dom o).denote),
      P.O₂.ioW (P.fLeftOp o ho)
        (castDen (P.leftOp_dom_eq o ho) (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal P.H.fSort P.H.toDen _ x)) = P.O₁.ioW o x) :
    PipeBundle P.S₁ P.S₂ P.O₁ P.O₂ P.I₁ P.IComp where
  Pre c := SimpleComp c ∧ CompOps P.PLeft c
  mapCtx Γ := Γ.map (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy P.H.fSort)
  mapTy := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapTy P.H.fSort
  mapEnv := mapEnv P.H.fSort P.H.toDen
  mapVal := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal P.H.fSort P.H.toDen
  liftComp c _ := P.liftComp c
  pullAns := P.pullAns
  pullQDom := P.pullQDom
  pullSiteD W₂ :=
    open Classical in
    P.pullSiteD W₂ (fun o x =>
      if ho : P.PLeft o then
        W₂.f (P.fLeftOp o ho)
          (castDen (P.leftOp_dom_eq o ho)
            (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal P.H.fSort P.H.toDen _ x))
      else 0)
  pullAst := simplePipelinePullAst P
  EncRel _ enc₁ enc₂ := ∀ b x, enc₂ (P.H.fSort b) (P.H.toDen b x) = enc₁ b x
  depthMul := 1
  depthAdd := 0
  pullQWt wt₂ _ g := wt₂ (P.toCompTag g)
  pullSWt _ _ _ := 0
  envFitsW_transport hEnc ρ hEnv := by
    induction ρ with
    | nil => trivial
    | cons x ρ' ih => exact ⟨(P.valFitsW_toVal_iff hEnc _ x).2 hEnv.1, ih hEnv.2⟩
  gsupp_transport A₂ c hp ρ y₂ hy₂ :=
    (P.gsupp_liftComp_iff A₂ c hp.1 hp.2 ρ y₂).1 hy₂
  compFitsW_transport hEnc A₂ c hp ρ _ hF _ :=
    (P.compFitsW_liftComp_iff hEnc hIoW A₂ c hp.1 hp.2 ρ).2 hF
  compQFit_transport A₂ Q₂ c hp ρ hQ :=
    (P.compQFit_liftComp_iff A₂ Q₂ c hp.1 hp.2 ρ).2 hQ
  dynX_transport A₂ W₂ c hp ρ := by
    classical
    rw [P.dynX_liftComp_eq A₂ W₂
      (fun o x =>
        if ho : P.PLeft o then
          W₂.f (P.fLeftOp o ho)
            (castDen (P.leftOp_dom_eq o ho)
              (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.toVal P.H.fSort P.H.toDen _ x))
        else 0)
      (fun o ho x => by rw [dite_eq_left ho]) c hp.1 hp.2 ρ]
  astCompM_transport sp₂ c hp := le_of_eq (simplePipeline_astCompM P sp₂ c hp.1 hp.2)
  cDepth_transport c hp := by rw [simplePipeline_cDepth P c hp.1 hp.2]; omega
  queries_transport wt₂ ws₂ c hp := le_of_eq (simplePipeline_queries P wt₂ ws₂ c hp.1 hp.2)

/-! ### 3.3 Core Atomic Passes (`reSampPipe`, `inlRPipe`, `inlOpsPipe`, `mapCompPipe`) -/

/-- Support-preservation hypothesis for `reSampPipe`: every re-implemented sampler has `support ⊆`
the original sampler's support (always holds for distributional equivalence `DEqS`). -/
@[expose] def SampSuppSub {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) : Prop :=
  ∀ s x y, y ∈ support (f s x) → y ∈ support (I.smp.samp s x)

theorem gsupp_coins_eq_support_local {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  refine Set.Subset.antisymm (gsupp_coins_subset A p) ?_
  induction p using OracleComp.inductionOn with
  | pure x =>
      intro y hy; rw [mem_support_pure_iff] at hy; subst hy
      exact (mem_gsupp_pure_iff y y).2 rfl
  | query_bind u _ ih =>
      intro y hy; obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      rw [simulateQ_query_bind, mem_gsupp_bind_iff]
      refine ⟨v, ?_, ih v hy⟩
      show (some v : Option (unifSpec.Range u)) ∈
        support (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
          (query (spec := unifSpec + wireSpec I) (.inl u))).run
      rw [simulateQ_HasQuery_query]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_lift,
        mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨v, by simp, rfl⟩

theorem gsupp_reSampC_subset {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (y : t.denote),
      y ∈ gsupp (reSampI I f) A (wireEval (reSampC f c) ρ) →
      y ∈ gsupp I A (wireEval c ρ) := by
  have hPure : ∀ {α : Type} (a y : α),
      y ∈ gsupp (reSampI I f) A (pure a) → y ∈ gsupp I A (pure a) := fun a y h =>
    (mem_gsupp_pure_iff a y).2 ((mem_gsupp_pure_iff a y).1 h)
  have hBind : ∀ {α β : Type}
      {oa₁ : OracleComp (unifSpec + wireSpec (reSampI I f)) α}
      {oa₂ : OracleComp (unifSpec + wireSpec I) α}
      {k₁ : α → OracleComp (unifSpec + wireSpec (reSampI I f)) β}
      {k₂ : α → OracleComp (unifSpec + wireSpec I) β}
      (_ : ∀ x, x ∈ gsupp (reSampI I f) A oa₁ → x ∈ gsupp I A oa₂)
      (_ : ∀ x y, y ∈ gsupp (reSampI I f) A (k₁ x) → y ∈ gsupp I A (k₂ x))
      (y : β),
      y ∈ gsupp (reSampI I f) A (oa₁ >>= k₁) → y ∈ gsupp I A (oa₂ >>= k₂) :=
    fun hoa hk y hy => by
      obtain ⟨x, hx, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
      exact (mem_gsupp_bind_iff _ _ _).2 ⟨x, hoa x hx, hk x y hyx⟩
  intro Γ t c; induction c with
  | ret e => intro ρ y hy; exact hPure (e.eval ρ) y hy
  | sample s e =>
      intro ρ y hy
      change y ∈ gsupp (reSampI I f) A (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ))) at hy
      change y ∈ gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ)))
      rw [gsupp_coins_eq_support_local (reSampI I f) A] at hy
      rw [gsupp_coins_eq_support_local I A]
      exact hSub s (e.eval ρ) y hy
  | query g e =>
      intro ρ y hy
      dsimp only [reSampC, wireEval] at hy ⊢
      exact (gsupp_query_iff A g (e.eval ρ) y).2 ((gsupp_query_iff A g (e.eval ρ) y).1 hy)
  | bind _ _ ihc ihk => intro ρ y hy; exact hBind (ihc ρ) (fun x => ihk (.cons x ρ)) y hy
  | ite _ _ _ ihc ihd =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      split_ifs at hy ⊢ <;> [exact ihc ρ y hy; exact ihd ρ y hy]
  | caseOpt e _ _ ihn ihs =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hy; exact ihn ρ y hy
      | some x => rw [he] at hy; exact ihs (.cons x ρ) y hy
  | caseSum e _ _ ihl ihr =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hy; exact ihl (.cons x ρ) y hy
      | inr x => rw [he] at hy; exact ihr (.cons x ρ) y hy
  | iter n e _ ihb =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hPure x0 y hy
      | succ k ih => exact hBind (ihb (.cons x0 ρ)) (fun a y' => ih y' a) y hy
  | findM K l _ ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure none y hy
      | cons x xs ih =>
          exact hBind (ihp (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure (some x) y' hy']) y hy
  | anyM K l _ ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure false y hy
      | cons x xs ih =>
          exact hBind (ihp (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure true y' hy']) y hy
  | mapM K l _ ihf =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure [] y hy
      | cons x xs ih =>
          exact hBind (ihf (.cons x ρ))
            (fun y1 => hBind ih (fun ys => hPure (y1 :: ys))) y hy
  | consumeFirstM K l _ mk ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure (false, []) y hy
      | cons x xs ih =>
          exact hBind (ihp (.cons x ρ)) (fun b => by
            cases b
            · exact hBind ih (fun r => hPure (r.1, x :: r.2))
            · exact hPure (true, mk.eval (.cons x ρ) :: xs)) y hy
  | foldM K l z _ ihf =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hPure z0 y hy
      | cons x xs ih => exact hBind (ihf (.cons x (.cons z0 ρ))) (fun a y' => ih y' a) y hy

theorem gsupp_reSampC_iter_sub {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f))
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (ρ : Env Γ) (k : ℕ) (a : t.denote) :
    a ∈ gsupp (reSampI I f) A
      (_root_.ReductionDsl.iterM (fun x => wireEval (reSampC f body) (.cons x ρ)) k (e.eval ρ)) →
    a ∈ gsupp I A (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)) :=
  gsupp_reSampC_subset f hSub A (.iter k e body) ρ a

theorem gsupp_reSampC_fold_sub {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f))
    {Γ : List (Ty S)} {a u : Ty S} (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (body : Comp O I (a :: u :: Γ) u) (ρ : Env Γ) (k : ℕ) (acc : u.denote) :
    acc ∈ gsupp (reSampI I f) A
      (_root_.ReductionDsl.foldML (fun x b => wireEval (reSampC f body) (.cons x (.cons b ρ)))
        (z.eval ρ) ((l.eval ρ).take k)) →
    acc ∈ gsupp I A
      (_root_.ReductionDsl.foldML (fun x b => wireEval body (.cons x (.cons b ρ)))
        (z.eval ρ) ((l.eval ρ).take k)) := by
  simpa only [reSampC, wireEval, Expr.eval, List.take_take, min_self] using
    gsupp_reSampC_subset f hSub A (.foldM k (.take (.nat k) l) z body) ρ acc

theorem compFitsW_reSampC_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW w enc A c ρ → compFitsW w enc (I := reSampI I f) A (reSampC f c) ρ
  | _, _, .ret _, _, h | _, _, .query _ _, _, h => h
  | _, _, .sample s e, ρ, h => ⟨h.1, fun y hy => h.2 y (hSub s (e.eval ρ) y hy)⟩
  | _, _, .bind c k, ρ, h =>
      ⟨compFitsW_reSampC_of f hSub A c ρ h.1, fun x hx =>
        let ⟨hvf, hfk⟩ := h.2 x (gsupp_reSampC_subset f hSub A c ρ x hx)
        ⟨hvf, compFitsW_reSampC_of f hSub A k (.cons x ρ) hfk⟩⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢
      refine ⟨h.1, ?_⟩; split_ifs at h ⊢
      · exact compFitsW_reSampC_of f hSub A c ρ h.2
      · exact compFitsW_reSampC_of f hSub A d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢
      refine ⟨h.1, ?_⟩; cases he : e.eval ρ with
      | none => have h2 := h.2; rw [he] at h2; exact compFitsW_reSampC_of f hSub A n ρ h2
      | some x => have h2 := h.2; rw [he] at h2; exact compFitsW_reSampC_of f hSub A s (.cons x ρ) h2
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢
      refine ⟨h.1, ?_⟩; cases he : e.eval ρ with
      | inl x => have h2 := h.2; rw [he] at h2; exact compFitsW_reSampC_of f hSub A l (.cons x ρ) h2
      | inr y => have h2 := h.2; rw [he] at h2; exact compFitsW_reSampC_of f hSub A r (.cons y ρ) h2
  | _, _, .iter n e body, ρ, h =>
      ⟨h.1, h.2.1, fun k hk a ha =>
        let ⟨hvf, hfb⟩ := h.2.2 k hk a (gsupp_reSampC_iter_sub f hSub A e body ρ k a ha)
        ⟨hvf, compFitsW_reSampC_of f hSub A body (.cons a ρ) hfb⟩⟩
  | _, _, .findM K l p, ρ, h | _, _, .anyM K l p, ρ, h
  | _, _, .mapM K l p, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => compFitsW_reSampC_of f hSub A p (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, .consumeFirstM K l p mk, ρ, h =>
      ⟨h.1, h.2.1, fun x hx =>
        ⟨compFitsW_reSampC_of f hSub A p (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | _, _, .foldM K l z body, ρ, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun k hk x hx acc hacc =>
        let ⟨hvf, hfb⟩ := h.2.2.2 k hk x hx acc (gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc)
        ⟨hvf, compFitsW_reSampC_of f hSub A body (.cons x (.cons acc ρ)) hfb⟩⟩

theorem compQFit_reSampC_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit (I := reSampI I f) A Q (reSampC f c) ρ
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_reSampC_of f hSub A Q c ρ h.1, fun x hx =>
        compQFit_reSampC_of f hSub A Q k (.cons x ρ)
          (h.2 x (gsupp_reSampC_subset f hSub A c ρ x hx))⟩
  | _, _, .ite b c d, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢; split_ifs at h ⊢
      · exact compQFit_reSampC_of f hSub A Q c ρ h
      · exact compQFit_reSampC_of f hSub A Q d ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢; cases he : e.eval ρ with
      | none => rw [he] at h; exact compQFit_reSampC_of f hSub A Q n ρ h
      | some x => rw [he] at h; exact compQFit_reSampC_of f hSub A Q s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢; cases he : e.eval ρ with
      | inl x => rw [he] at h; exact compQFit_reSampC_of f hSub A Q l (.cons x ρ) h
      | inr y => rw [he] at h; exact compQFit_reSampC_of f hSub A Q r (.cons y ρ) h
  | _, _, .iter n e body, ρ, h =>
      fun k hk a ha => compQFit_reSampC_of f hSub A Q body (.cons a ρ)
        (h k hk a (gsupp_reSampC_iter_sub f hSub A e body ρ k a ha))
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_reSampC_of f hSub A Q p (.cons x ρ) (h x hx)
  | _, _, .foldM _ l z body, ρ, h =>
      fun k hk x hx acc hacc => compQFit_reSampC_of f hSub A Q body (.cons x (.cons acc ρ))
        (h k hk x hx acc (gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc))

theorem sSup_nat_mono {S₁ S₂ : Set ℕ} (hSub : ∀ a ∈ S₁, ∃ b ∈ S₂, a ≤ b)
    (hBdd : BddAbove S₂) : sSup S₁ ≤ sSup S₂ := by
  by_cases hne : S₁.Nonempty
  · exact csSup_le hne fun a ha => by
      obtain ⟨b, hb, hab⟩ := hSub a ha
      exact hab.trans (le_csSup hBdd hb)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]; exact Nat.zero_le _

theorem dynX_reSampC_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred I)
    (hfin : GsuppFiniteAll I A) (W : SiteD O (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX (I := reSampI I f) A W (reSampC f c) ρ ≤ dynX A (unReSampSiteD W) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => le_rfl
  | _, _, .bind c k, ρ => by
      dsimp only [reSampC, dynX]
      refine Nat.add_le_add (dynX_reSampC_le f hSub A hfin W c ρ) (sSup_nat_mono ?_ ?_)
      · rintro v ⟨x, hx, rfl⟩
        exact ⟨dynX A (unReSampSiteD W) k (.cons x ρ),
          ⟨x, gsupp_reSampC_subset f hSub A c ρ x hx, rfl⟩,
          dynX_reSampC_le f hSub A hfin W k (.cons x ρ)⟩
      · exact ((hfin (wireEval c ρ)).image _).bddAbove
  | _, _, .ite b c d, ρ => by
      dsimp only [reSampC, dynX]
      split_ifs
      · exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W c ρ) _
      · exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W d ρ) _
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [reSampC, dynX]
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W n ρ) _
      | some x => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W s (.cons x ρ)) _
  | _, _, .caseSum e l r, ρ => by
      dsimp only [reSampC, dynX]
      cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W l (.cons x ρ)) _
      | inr y => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W r (.cons y ρ)) _
  | _, _, .iter n e body, ρ => by
      dsimp only [reSampC, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, a, ha, rfl⟩
        exact ⟨dynX A (unReSampSiteD W) body (.cons a ρ),
          ⟨k, hk, a, gsupp_reSampC_iter_sub f hSub A e body ρ k a ha, rfl⟩,
          dynX_reSampC_le f hSub A hfin W body (.cons a ρ)⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A (unReSampSiteD W) body (.cons a ρ))) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [reSampC, dynX]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => dynX_reSampC_le f hSub A hfin W p (.cons x ρ)) _
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [reSampC, dynX]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => Nat.add_le_add_right (dynX_reSampC_le f hSub A hfin W p (.cons x ρ)) _) _
  | _, _, .foldM K l z body, ρ => by
      dsimp only [reSampC, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact ⟨dynX A (unReSampSiteD W) body (.cons x (.cons acc ρ)),
          ⟨k, hk, x, hx, acc, gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc, rfl⟩,
          dynX_reSampC_le f hSub A hfin W body (.cons x (.cons acc ρ))⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin (_root_.ReductionDsl.foldML
              (fun a b => wireEval body (.cons a (.cons b ρ))) (z.eval ρ)
              ((l.eval ρ).take k))).image
              (fun acc => dynX A (unReSampSiteD W) body (.cons x (.cons acc ρ)))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

/-- **`reSampC` pipeline bundle** (all 13 `Comp` constructors including loops and samples). -/
@[expose] def reSampPipe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hSub : SampSuppSub f) (hfin : ∀ A : AnsPred I, GsuppFiniteAll I A) :
    PipeBundle S S O O I (reSampI I f) where
  Pre _ := True
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := reSampC f c
  pullAns := _root_.id
  pullQDom := _root_.id
  pullSiteD := unReSampSiteD
  pullAst := unReSampAst
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt _ := wt
  pullSWt _ ws := ws
  envFitsW_transport hEnc _ hEnv := hEnc ▸ hEnv
  gsupp_transport A c _ ρ y hy := ⟨y, gsupp_reSampC_subset f hSub A c ρ y hy, rfl⟩
  compFitsW_transport hEnc A c _ ρ _ hF _ := hEnc ▸ compFitsW_reSampC_of f hSub A c ρ hF
  compQFit_transport A Q c _ ρ hQ := compQFit_reSampC_of f hSub A Q c ρ hQ
  dynX_transport A W c _ ρ := dynX_reSampC_le f hSub A (hfin A) W c ρ
  astCompM_transport sp c _ := le_of_eq (astCompM_reSampC_inv f sp c)
  cDepth_transport c _ := by rw [cDepth_reSampC f c]; omega
  queries_transport wt ws c _ := le_of_eq (queries_reSampC f wt ws c)

theorem dynX_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (W : SiteD O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX A W (Comp.inlR I Rt c) ρ =
        dynX (fun g x y => A (.inl g) x y) ⟨W.f, W.s, fun g x => W.q (.inl g) x⟩ c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      dsimp only [Comp.inlR, dynX]
      rw [dynX_inlR_eq I Rt A W c ρ, gsupp_inlR_eq I Rt A c ρ]
      congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; exact (dynX_inlR_eq I Rt A W k (.cons x ρ)).symm⟩,
        fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; exact dynX_inlR_eq I Rt A W k (.cons x ρ)⟩⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [Comp.inlR, dynX]; split_ifs
      · exact congrArg _ (dynX_inlR_eq I Rt A W c ρ)
      · exact congrArg _ (dynX_inlR_eq I Rt A W d ρ)
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [Comp.inlR, dynX]; cases e.eval ρ with
      | none => exact congrArg _ (dynX_inlR_eq I Rt A W n ρ)
      | some x => exact congrArg _ (dynX_inlR_eq I Rt A W s (.cons x ρ))
  | _, _, .caseSum e l r, ρ => by
      dsimp only [Comp.inlR, dynX]; cases e.eval ρ with
      | inl x => exact congrArg _ (dynX_inlR_eq I Rt A W l (.cons x ρ))
      | inr y => exact congrArg _ (dynX_inlR_eq I Rt A W r (.cons y ρ))
  | _, _, .iter n e body, ρ => by
      dsimp only [Comp.inlR, dynX]
      have hSet : ∀ k, gsupp (Iface.addRest I Rt) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (Comp.inlR I Rt body) (.cons a ρ)) k (e.eval ρ)) =
          gsupp I (fun g x y => A (.inl g) x y)
            (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := fun k => by
        simpa only [Comp.inlR, wireEval] using gsupp_inlR_eq I Rt A (.iter k e body) ρ
      congr 1; congr 1; congr 1; ext v
      simp only [Set.mem_ofPred_eq, hSet]
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun a =>
        and_congr_right fun _ => by rw [dynX_inlR_eq I Rt A W body (.cons a ρ)]
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [Comp.inlR, dynX]; congr 1
      refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)) ?_
      funext x; exact dynX_inlR_eq I Rt A W p (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [Comp.inlR, dynX]; congr 1
      refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)) ?_
      funext x; exact congrArg (· + exprWork W.f mk (.cons x ρ)) (dynX_inlR_eq I Rt A W p (.cons x ρ))
  | _, _, .foldM K l z f, ρ => by
      dsimp only [Comp.inlR, dynX]
      have hSet : ∀ k, gsupp (Iface.addRest I Rt) A
          (_root_.ReductionDsl.foldML (fun x acc => wireEval (Comp.inlR I Rt f) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) =
          gsupp I (fun g x y => A (.inl g) x y)
            (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := fun k => by
        simpa only [Comp.inlR, wireEval, Expr.eval, List.take_take, min_self] using
          gsupp_inlR_eq I Rt A (.foldM k (.take (.nat k) l) z f) ρ
      congr 1; congr 1; congr 1; ext v
      simp only [Set.mem_ofPred_eq, hSet]
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc => and_congr_right fun _ => by
          rw [dynX_inlR_eq I Rt A W f (.cons x (.cons acc ρ))]

theorem queries_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (wt : (Iface.addRest I Rt).Tag → ℕ)
    (ws : (Iface.addRest I Rt).smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (Comp.inlR I Rt c).queries wt ws = c.queries (fun g => wt (.inl g)) ws
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [Comp.inlR, Comp.queries, queries_inlR_eq I Rt wt ws c, queries_inlR_eq I Rt wt ws k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [Comp.inlR, Comp.queries, queries_inlR_eq I Rt wt ws c, queries_inlR_eq I Rt wt ws d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [Comp.inlR, Comp.queries, queries_inlR_eq I Rt wt ws b]

/-- **`Comp.inlR` pipeline bundle** (all 13 `Comp` constructors). -/
@[expose] def inlRPipe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) :
    PipeBundle S S O O I (Iface.addRest I Rt) where
  Pre _ := True
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := Comp.inlR I Rt c
  pullAns A g x y := A (.inl g) x y
  pullQDom Q g x := Q (.inl g) x
  pullSiteD W := ⟨W.f, W.s, fun g x => W.q (.inl g) x⟩
  pullAst sp := Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecInlR I Rt sp
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt _ g := wt (.inl g)
  pullSWt _ ws := ws
  envFitsW_transport hEnc _ hEnv := hEnc ▸ hEnv
  gsupp_transport A c _ ρ y hy := ⟨y, (gsupp_inlR_eq I Rt A c ρ) ▸ hy, rfl⟩
  compFitsW_transport hEnc A c _ ρ _ hF _ := hEnc ▸ (compFitsW_inlR_iff I Rt _ _ A c ρ).2 hF
  compQFit_transport A Q c _ ρ hQ := (compQFit_inlR_iff I Rt A Q c ρ).2 hQ
  dynX_transport A W c _ ρ := le_of_eq (dynX_inlR_eq I Rt A W c ρ)
  astCompM_transport sp c _ := le_of_eq
    (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.astCompM_inlR I Rt sp c)
  cDepth_transport c _ := by rw [cDepth_inlR I Rt c]; omega
  queries_transport wt ws c _ := le_of_eq (queries_inlR_eq I Rt wt ws c)

/-! ### 3.4 Standalone `mapCompPipe` (`OpsHom` + `IfaceHom`, all 13 `Comp` constructors) -/

@[expose] def ofValHom {S₁ S₂ : Sig} (f : S₁.Base → S₂.Base)
    (ofDen : (b : S₁.Base) → S₂.den (f b) → S₁.den b) :
    (t : Ty S₁) → (mapTy f t).denote → t.denote
  | .base b, x => ofDen b x
  | .unit, x => x
  | .bool, x => x
  | .nat, x => x
  | .opt t, x => x.map (ofValHom f ofDen t)
  | .prod t u, x => (ofValHom f ofDen t x.1, ofValHom f ofDen u x.2)
  | .sum t u, x => Sum.map (ofValHom f ofDen t) (ofValHom f ofDen u) x
  | .list t, x => x.map (ofValHom f ofDen t)
  | .tbl t, m => fun i => ofValHom f ofDen t (m i)

theorem toVal_ofValHom {S₁ S₂ : Sig} (f : S₁.Base → S₂.Base)
    (toDen : (b : S₁.Base) → S₁.den b → S₂.den (f b))
    (ofDen : (b : S₁.Base) → S₂.den (f b) → S₁.den b)
    (hToOf : ∀ b y, toDen b (ofDen b y) = y) :
    ∀ (t : Ty S₁) (y : (mapTy f t).denote),
      toVal f toDen t (ofValHom f ofDen t y) = y
  | .base b, y => hToOf b y
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, y => by cases y with | none => rfl | some a => exact congrArg some (toVal_ofValHom f toDen ofDen hToOf t a)
  | .prod t u, ⟨a, b⟩ => Prod.ext (toVal_ofValHom f toDen ofDen hToOf t a) (toVal_ofValHom f toDen ofDen hToOf u b)
  | .sum t u, y => by
      cases y with
      | inl a => exact congrArg Sum.inl (toVal_ofValHom f toDen ofDen hToOf t a)
      | inr b => exact congrArg Sum.inr (toVal_ofValHom f toDen ofDen hToOf u b)
  | .list t, ys => by
      dsimp only [toVal, ofValHom]; rw [List.map_map]
      exact (List.map_congr_left fun a _ => toVal_ofValHom f toDen ofDen hToOf t a).trans (List.map_id ys)
  | .tbl t, m => funext fun i => toVal_ofValHom f toDen ofDen hToOf t (m i)

theorem valFitsW_toVal_hom {S₁ S₂ : Sig} {f : S₁.Base → S₂.Base}
    {toDen : (b : S₁.Base) → S₁.den b → S₂.den (f b)} {w : ℕ}
    {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (f b) (toDen b x) = enc₁ b x) :
    ∀ (t : Ty S₁) (x : t.denote),
      ValFitsW w enc₂ (mapTy f t) (toVal f toDen t x) ↔ ValFitsW w enc₁ t x
  | .base b, x => by dsimp only [ValFitsW, toVal]; rw [hEnc b x]
  | .unit, _ | .bool, _ | .nat, _ => Iff.rfl
  | .opt t, x => by cases x with | none => exact Iff.rfl | some a => exact valFitsW_toVal_hom hEnc t a
  | .prod t u, ⟨a, b⟩ => and_congr (valFitsW_toVal_hom hEnc t a) (valFitsW_toVal_hom hEnc u b)
  | .sum t u, x => by
      cases x with
      | inl a => exact valFitsW_toVal_hom hEnc t a
      | inr b => exact valFitsW_toVal_hom hEnc u b
  | .list t, xs => by
      dsimp only [ValFitsW, toVal]; rw [List.length_map, List.forall_mem_map]
      exact and_congr_right fun _ => forall_congr' fun a =>
        imp_congr_right fun _ => valFitsW_toVal_hom hEnc t a
  | .tbl t, m => by
      dsimp only [ValFitsW, toVal]
      exact forall_congr' fun i => imp_congr_right fun _ => valFitsW_toVal_hom hEnc t (m i)

theorem list_foldr_hom {α₁ α₂ β₁ β₂ : Type} (g : α₁ → α₂) (h : β₁ → β₂)
    (f₁ : α₁ → β₁ → β₁) (f₂ : α₂ → β₂ → β₂)
    (hf : ∀ x acc, f₂ (g x) (h acc) = h (f₁ x acc)) (z : β₁) :
    ∀ xs : List α₁, (xs.map g).foldr f₂ (h z) = h (xs.foldr f₁ z)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.foldr_cons, list_foldr_hom g h f₁ f₂ hf z xs, hf]

theorem foldrX_hom {α₁ α₂ β₁ β₂ : Type} (p : α₁ → α₂) (q : β₁ → β₂)
    (f₁ : α₁ → β₁ → β₁) (f₂ : α₂ → β₂ → β₂)
    (hf : ∀ x acc, f₂ (p x) (q acc) = q (f₁ x acc))
    (g₁ : α₁ → β₁ → ℕ) (g₂ : α₂ → β₂ → ℕ)
    (hg : ∀ x acc, g₂ (p x) (q acc) = g₁ x acc) :
    ∀ (xs : List α₁) (z : β₁), foldrX f₂ g₂ (xs.map p) (q z) = foldrX f₁ g₁ xs z
  | [], _ => rfl
  | x :: xs, z => by
      simp only [List.map_cons, foldrX, list_foldr_hom p q f₁ f₂ hf z xs, hg,
        foldrX_hom p q f₁ f₂ hf g₁ g₂ hg xs z]

theorem exprFitsW_mapExpr_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    (H : OpsHom S₁ S₂ O₁ O₂) {w : ℕ}
    {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (H.fSort b) (H.toDen b x) = enc₁ b x)
    (hIoW : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      O₂.ioW (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x)) = O₁.ioW o x) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprFitsW w enc₂ (mapExpr H e) (mapEnv H.fSort H.toDen ρ) ↔ exprFitsW w enc₁ e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Iff.rfl
  | _, _, .add a b, ρ => by
      change (exprFitsW w enc₂ (mapExpr H a) _ ∧ exprFitsW w enc₂ (mapExpr H b) _ ∧
        Fits w ((mapExpr H a).eval _ + (mapExpr H b).eval _)) ↔ _
      rw [mapExpr_eval H a ρ, mapExpr_eval H b ρ]
      exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ)
        (and_congr (exprFitsW_mapExpr_iff H hEnc hIoW b ρ) Iff.rfl)
  | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .take a b, ρ | _, _, .tget a b, ρ =>
      and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ) (exprFitsW_mapExpr_iff H hEnc hIoW b ρ)
  | _, _, .mulK k a, ρ => by
      change (Fits w k ∧ exprFitsW w enc₂ (mapExpr H a) _ ∧ Fits w (k * (mapExpr H a).eval _)) ↔ _
      rw [mapExpr_eval H a ρ]
      exact and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ) Iff.rfl
  | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ =>
      and_congr_right fun _ => exprFitsW_mapExpr_iff H hEnc hIoW a ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ =>
      exprFitsW_mapExpr_iff H hEnc hIoW a ρ
  | _, _, .ite c a b, ρ => by
      change (exprFitsW w enc₂ (mapExpr H c) _ ∧
        (if (mapExpr H c).eval _ then exprFitsW w enc₂ (mapExpr H a) _
         else exprFitsW w enc₂ (mapExpr H b) _)) ↔ _
      rw [mapExpr_eval H c ρ]
      refine and_congr (exprFitsW_mapExpr_iff H hEnc hIoW c ρ) ?_
      cases c.eval ρ <;> [exact exprFitsW_mapExpr_iff H hEnc hIoW b ρ;
        exact exprFitsW_mapExpr_iff H hEnc hIoW a ρ]
  | _, _, .caseOpt e n s, ρ => by
      have hev := mapExpr_eval H e ρ
      dsimp only [mapExpr, exprFitsW]
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ)
            (exprFitsW_mapExpr_iff H hEnc hIoW n ρ)
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ)
            (exprFitsW_mapExpr_iff H hEnc hIoW s (.cons x ρ))
  | _, _, .caseSum e l r, ρ => by
      have hev := mapExpr_eval H e ρ
      dsimp only [mapExpr, exprFitsW]
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ)
            (exprFitsW_mapExpr_iff H hEnc hIoW l (.cons x ρ))
      | inr y =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ y) := by rw [hev, h2]; rfl
          rw [h1]; exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ)
            (exprFitsW_mapExpr_iff H hEnc hIoW r (.cons y ρ))
  | _, _, .letE a b, ρ => by
      change (exprFitsW w enc₂ (mapExpr H a) _ ∧
        exprFitsW w enc₂ (mapExpr H b) (.cons ((mapExpr H a).eval _) _)) ↔ _
      rw [mapExpr_eval H a ρ]
      exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ)
        (exprFitsW_mapExpr_iff H hEnc hIoW b (.cons (a.eval ρ) ρ))
  | _, _, .op o a, ρ => by
      dsimp only [mapExpr]; rw [exprFitsW_castExpr_iff]; dsimp only [exprFitsW]
      rw [exprFitsW_castExpr_iff, castExpr_eval, mapExpr_eval H a ρ, H.eval_eq]
      exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ)
        (and_congr ((valFitsW_castDen _ _).trans (valFitsW_toVal_hom hEnc _ _))
          (iff_of_eq (congrArg (fun k => Fits w (opFitsK * w * (k + 1))) (hIoW o (a.eval ρ)))))
  | _, _, .cons x l, ρ => by
      change (exprFitsW w enc₂ (mapExpr H x) _ ∧ exprFitsW w enc₂ (mapExpr H l) _ ∧
        Fits w (((mapExpr H l).eval _).length + 1)) ↔ _
      rw [mapExpr_eval H l ρ]; dsimp only [toVal]; rw [List.length_map]
      exact and_congr (exprFitsW_mapExpr_iff H hEnc hIoW x ρ)
        (and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ) Iff.rfl)
  | _, _, .appendL _ a b, ρ =>
      and_congr_right fun _ =>
        and_congr (exprFitsW_mapExpr_iff H hEnc hIoW a ρ) (exprFitsW_mapExpr_iff H hEnc hIoW b ρ)
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ => by
      change (Fits w K ∧ exprFitsW w enc₂ (mapExpr H l) _ ∧
        ∀ y ∈ ((mapExpr H l).eval _).take K, exprFitsW w enc₂ (mapExpr H p) (.cons y _)) ↔ _
      rw [mapExpr_eval H l ρ]; dsimp only [toVal]; rw [← List.map_take, List.forall_mem_map]
      exact and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ)
        (forall_congr' fun x => imp_congr_right fun _ =>
          exprFitsW_mapExpr_iff H hEnc hIoW p (.cons x ρ))
  | _, _, @Expr.foldrB _ _ _ u_el t_acc K l z f, ρ => by
      let ρ' := mapEnv H.fSort H.toDen ρ
      have hl : (mapExpr H l).eval ρ' = (l.eval ρ).map (toVal H.fSort H.toDen u_el) :=
        mapExpr_eval H l ρ
      have hz : (mapExpr H z).eval ρ' = toVal H.fSort H.toDen t_acc (z.eval ρ) :=
        mapExpr_eval H z ρ
      change (Fits w K ∧ exprFitsW w enc₂ (mapExpr H l) ρ' ∧
        exprFitsW w enc₂ (mapExpr H z) ρ' ∧ _) ↔ _
      erw [hl, hz, ← List.map_take]
      refine and_congr_right fun _ =>
        and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ)
          (and_congr (exprFitsW_mapExpr_iff H hEnc hIoW z ρ) ?_)
      have hFold : ∀ xs : List u_el.denote,
          (xs.map (toVal H.fSort H.toDen u_el)).foldr
            (fun y acc => (mapExpr H f).eval (.cons y (.cons acc ρ')))
            (toVal H.fSort H.toDen t_acc (z.eval ρ)) =
          toVal H.fSort H.toDen t_acc
            (xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) :=
        list_foldr_hom (toVal H.fSort H.toDen u_el) (toVal H.fSort H.toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (mapExpr H f).eval (.cons y (.cons acc ρ')))
          (fun x acc => mapExpr_eval H f (.cons x (.cons acc ρ))) (z.eval ρ)
      constructor
      · intro h j x hxj
        have hyj : (((l.eval ρ).take K).map (toVal H.fSort H.toDen u_el))[j]? =
            some (toVal H.fSort H.toDen u_el x) := by rw [List.getElem?_map, hxj]; rfl
        have hj := h j _ hyj; erw [← List.map_drop, hFold] at hj
        exact (exprFitsW_mapExpr_iff H hEnc hIoW f (.cons x (.cons _ ρ))).1 hj
      · intro h j y hyj
        rw [List.getElem?_map, Option.map_eq_some_iff] at hyj
        obtain ⟨x, hxj, rfl⟩ := hyj
        erw [← List.map_drop, hFold]
        exact (exprFitsW_mapExpr_iff H hEnc hIoW f (.cons x (.cons _ ρ))).2 (h j x hxj)
  | _, _, .tset m i a, ρ =>
      and_congr (exprFitsW_mapExpr_iff H hEnc hIoW m ρ)
        (and_congr (exprFitsW_mapExpr_iff H hEnc hIoW i ρ) (exprFitsW_mapExpr_iff H hEnc hIoW a ρ))

theorem exprWork_mapExpr_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    (H : OpsHom S₁ S₂ O₁ O₂) (opW₂ : (o : O₂.Op) → (O₂.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprWork opW₂ (mapExpr H e) (mapEnv H.fSort H.toDen ρ) =
      exprWork (fun o x => opW₂ (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x))) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, ρ => by
      dsimp only [mapExpr]; rw [exprWork_castExpr]; dsimp only [exprWork]
      rw [exprWork_castExpr, castExpr_eval, mapExpr_eval H a ρ, exprWork_mapExpr_eq H opW₂ a ρ]
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprWork_mapExpr_eq H opW₂ a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ a ρ) (exprWork_mapExpr_eq H opW₂ b ρ)
  | _, _, .letE a b, ρ => by
      change exprWork opW₂ (mapExpr H a) _ +
        exprWork opW₂ (mapExpr H b) (.cons ((mapExpr H a).eval _) _) = _
      rw [mapExpr_eval H a ρ]
      exact congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ a ρ)
        (exprWork_mapExpr_eq H opW₂ b (.cons (a.eval ρ) ρ))
  | _, _, .ite c a b, ρ =>
      congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ c ρ)
        (congrArg₂ max (exprWork_mapExpr_eq H opW₂ a ρ) (exprWork_mapExpr_eq H opW₂ b ρ))
  | _, _, .caseOpt e n s, ρ => by
      have hev := mapExpr_eval H e ρ
      dsimp only [mapExpr, exprWork]
      refine congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ e ρ) ?_
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_mapExpr_eq H opW₂ n ρ
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_mapExpr_eq H opW₂ s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      have hev := mapExpr_eval H e ρ
      dsimp only [mapExpr, exprWork]
      refine congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ e ρ) ?_
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_mapExpr_eq H opW₂ l (.cons x ρ)
      | inr y =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ y) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_mapExpr_eq H opW₂ r (.cons y ρ)
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ => by
      dsimp only [mapExpr, exprWork, loopX]
      rw [mapExpr_eval H l ρ]; dsimp only [toVal]; rw [← List.map_take, List.map_map]
      exact congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ l ρ)
        (congrArg List.sum (List.map_congr_left fun x _ => exprWork_mapExpr_eq H opW₂ p (.cons x ρ)))
  | _, _, @Expr.foldrB _ _ _ u_el t_acc K l z f, ρ => by
      let ρ' := mapEnv H.fSort H.toDen ρ
      dsimp only [mapExpr, exprWork]
      rw [mapExpr_eval H l ρ, mapExpr_eval H z ρ]; dsimp only [toVal]; rw [← List.map_take]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ l ρ) (exprWork_mapExpr_eq H opW₂ z ρ))
        (foldrX_hom (toVal H.fSort H.toDen u_el) (toVal H.fSort H.toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (mapExpr H f).eval (.cons y (.cons acc ρ')))
          (fun x acc => mapExpr_eval H f (.cons x (.cons acc ρ)))
          _ _ (fun x acc => exprWork_mapExpr_eq H opW₂ f (.cons x (.cons acc ρ)))
          ((l.eval ρ).take K) (z.eval ρ))
  | _, _, .tset m i a, ρ =>
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_mapExpr_eq H opW₂ m ρ) (exprWork_mapExpr_eq H opW₂ i ρ))
        (exprWork_mapExpr_eq H opW₂ a ρ)

@[expose] def mapCompPullAns {S₁ S₂ : Sig} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {fSort : S₁.Base → S₂.Base}
    {toDen : (b : S₁.Base) → S₁.den b → S₂.den (fSort b)}
    (HI : IfaceHom S₁ S₂ I₁ I₂ fSort toDen) (A₂ : AnsPred I₂) : AnsPred I₁ :=
  fun g x y =>
    A₂ (HI.fTag g)
      (castDen (HI.qDom_eq g) (toVal fSort toDen _ x))
      (castDen (HI.qCod_eq g) (toVal fSort toDen _ y))

theorem gsupp_mapComp_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y) (A₂ : AnsPred I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ)
      (y' : (mapTy H.fSort t).denote),
      y' ∈ gsupp I₂ A₂ (wireEval (mapComp H HI c) (mapEnv H.fSort H.toDen ρ)) ↔
      ∃ y ∈ gsupp I₁ (mapCompPullAns HI A₂) (wireEval c ρ),
        y' = toVal H.fSort H.toDen t y := by
  let A₁ := mapCompPullAns HI A₂
  have hPure : ∀ (t : Ty S₁) (a : t.denote) (y' : (mapTy H.fSort t).denote),
      y' ∈ gsupp I₂ A₂ (pure (toVal H.fSort H.toDen t a)) ↔
      ∃ y ∈ gsupp I₁ A₁ (pure a), y' = toVal H.fSort H.toDen t y := fun t a y' => by
    rw [mem_gsupp_pure_iff]
    exact ⟨fun h => ⟨a, (mem_gsupp_pure_iff a a).2 rfl, h⟩,
      fun ⟨y, hy, h⟩ => h.trans (congrArg _ ((mem_gsupp_pure_iff a y).1 hy))⟩
  intro Γ t c; induction c with
  | ret e =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H e ρ]
      exact hPure _ (e.eval ρ) y'
  | sample s e =>
      intro ρ y'; dsimp only [mapComp]
      rw [wireEval_castComp, mem_gsupp_castDen_map_iff]; dsimp only [wireEval]
      rw [gsupp_coins_eq_support_local, gsupp_coins_eq_support_local, castExpr_eval,
        mapExpr_eval H e ρ, HI.samp_eq, support_map, Set.mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact ⟨y, hy, by
          have := congrArg (castDen (HI.sTy_eq s).symm) heq
          rw [castDen_symm_castDen, castDen_symm_cancel] at this; exact this.symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
  | query g e =>
      intro ρ y'; dsimp only [mapComp]
      rw [wireEval_castComp, mem_gsupp_castDen_map_iff]; dsimp only [wireEval]
      have hq2 := gsupp_query_iff A₂ (HI.fTag g)
        ((castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ))
        (castDen (HI.qCod_eq g) y')
      have hq1 : ∀ y : (I₁.cod g).denote,
          y ∈ gsupp I₁ A₁ (query (spec := unifSpec + wireSpec I₁) (.inr ⟨g, e.eval ρ⟩)) ↔
            A₁ g (e.eval ρ) y := fun y => gsupp_query_iff A₁ g (e.eval ρ) y
      have hev : (castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ) =
          castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ (e.eval ρ)) := by
        rw [castExpr_eval, mapExpr_eval H e ρ]
      constructor
      · intro hy'
        have hA2 : A₂ (HI.fTag g) (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ (e.eval ρ)))
            (castDen (HI.qCod_eq g) y') := by
          rw [← hev]; exact hq2.1 hy'
        refine ⟨ofValHom H.fSort ofDen _ y', ?_, (toVal_ofValHom H.fSort H.toDen ofDen hToOf _ y').symm⟩
        exact (hq1 _).2 (by
          dsimp only [A₁, mapCompPullAns]
          rw [toVal_ofValHom H.fSort H.toDen ofDen hToOf]; exact hA2)
      · rintro ⟨y, hy, rfl⟩
        have hA1 : A₁ g (e.eval ρ) y := (hq1 y).1 hy
        exact hq2.2 (by rw [hev]; exact hA1)
  | bind _ _ ihc ihk =>
      intro ρ y'; dsimp only [mapComp, wireEval]
      constructor
      · intro hy'
        obtain ⟨x', hx', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
        obtain ⟨x, hx, rfl⟩ := (ihc ρ x').1 hx'
        obtain ⟨y, hy, rfl⟩ := (ihk (.cons x ρ) y').1 hyx
        exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨x, hx, hy⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
        exact (mem_gsupp_bind_iff _ _ _).2
          ⟨toVal H.fSort H.toDen _ x, (ihc ρ _).2 ⟨x, hx, rfl⟩, (ihk (.cons x ρ) _).2 ⟨y, hyx, rfl⟩⟩
  | ite b _ _ ihc ihd =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H b ρ]
      cases b.eval ρ <;> [exact ihd ρ y'; exact ihc ρ y']
  | caseOpt e _ _ ihn ihs =>
      intro ρ y'; have hev := mapExpr_eval H e ρ; dsimp only [mapComp, wireEval]
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact ihn ρ y'
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact ihs (.cons x ρ) y'
  | caseSum e _ _ ihl ihr =>
      intro ρ y'; have hev := mapExpr_eval H e ρ; dsimp only [mapComp, wireEval]
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact ihl (.cons x ρ) y'
      | inr x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact ihr (.cons x ρ) y'
  | iter n e _ ihb =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H e ρ]
      generalize e.eval ρ = x0
      induction n generalizing x0 y' with
      | zero => exact hPure _ x0 y'
      | succ k ih =>
          dsimp only [_root_.ReductionDsl.iterM]
          constructor
          · intro hy'
            obtain ⟨a', ha', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨a, ha, rfl⟩ := (ihb (.cons x0 ρ) a').1 ha'
            obtain ⟨y, hy, rfl⟩ := (ih y' a).1 hyx
            exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨a, ha, hy⟩, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨a, ha, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
            exact (mem_gsupp_bind_iff _ _ _).2
              ⟨toVal H.fSort H.toDen _ a, (ihb (.cons x0 ρ) _).2 ⟨a, ha, rfl⟩,
                (ih _ a).2 ⟨y, hyx, rfl⟩⟩
  | findM K l _ ihp =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H l ρ]
      dsimp only [toVal]; rw [← List.map_take]
      generalize (l.eval ρ).take K = xs
      induction xs generalizing y' with
      | nil => exact hPure (.opt _) none y'
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.findML]
          constructor
          · intro hy'
            obtain ⟨b', hb', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨b, hb, hbEq⟩ := (ihp (.cons x ρ) b').1 hb'
            have hb'' : b' = b := hbEq; subst hb''
            cases b' with
            | false =>
                obtain ⟨y, hy, rfl⟩ := (ih y').1 hyx
                exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨false, hb, hy⟩, rfl⟩
            | true =>
                obtain ⟨y, hy, rfl⟩ := (hPure (.opt _) (some x) y').1 hyx
                exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨true, hb, hy⟩, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨b, hb, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
            refine (mem_gsupp_bind_iff _ _ _).2 ⟨b, (ihp (.cons x ρ) b).2 ⟨b, hb, rfl⟩, ?_⟩
            cases b with
            | false => exact (ih _).2 ⟨y, hyx, rfl⟩
            | true => exact (hPure (.opt _) (some x) _).2 ⟨y, hyx, rfl⟩
  | anyM K l _ ihp =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H l ρ]
      dsimp only [toVal]; rw [← List.map_take]
      generalize (l.eval ρ).take K = xs
      induction xs generalizing y' with
      | nil => exact hPure .bool false y'
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.anyML]
          constructor
          · intro hy'
            obtain ⟨b', hb', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨b, hb, hbEq⟩ := (ihp (.cons x ρ) b').1 hb'
            have hb'' : b' = b := hbEq; subst hb''
            cases b' with
            | false =>
                obtain ⟨y, hy, hyEq⟩ := (ih y').1 hyx
                exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨false, hb, hy⟩, hyEq⟩
            | true =>
                obtain ⟨y, hy, hyEq⟩ := (hPure .bool true y').1 hyx
                exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨true, hb, hy⟩, hyEq⟩
          · rintro ⟨y, hy, hyEq⟩
            obtain ⟨b, hb, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
            refine (mem_gsupp_bind_iff _ _ _).2 ⟨b, (ihp (.cons x ρ) b).2 ⟨b, hb, rfl⟩, ?_⟩
            cases b with
            | false => exact (ih _).2 ⟨y, hyx, hyEq⟩
            | true => exact (hPure .bool true _).2 ⟨y, hyx, hyEq⟩
  | mapM K l _ ihf =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H l ρ]
      dsimp only [toVal]; rw [← List.map_take]
      generalize (l.eval ρ).take K = xs
      induction xs generalizing y' with
      | nil => exact hPure (.list _) [] y'
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.mapML]
          constructor
          · intro hy'
            obtain ⟨y1', hy1', hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨y1, hy1, rfl⟩ := (ihf (.cons x ρ) y1').1 hy1'
            obtain ⟨ys', hys', hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
            obtain ⟨ys, hys, rfl⟩ := (ih ys').1 hys'
            have heq := (mem_gsupp_pure_iff _ _).1 hlast
            exact ⟨y1 :: ys, (mem_gsupp_bind_iff _ _ _).2
              ⟨y1, hy1, (mem_gsupp_bind_iff _ _ _).2 ⟨ys, hys, (mem_gsupp_pure_iff _ _).2 rfl⟩⟩, heq⟩
          · rintro ⟨res, hres, rfl⟩
            obtain ⟨y1, hy1, hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hres
            obtain ⟨ys, hys, hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
            have heq := (mem_gsupp_pure_iff _ _).1 hlast; subst heq
            exact (mem_gsupp_bind_iff _ _ _).2
              ⟨toVal H.fSort H.toDen _ y1, (ihf (.cons x ρ) _).2 ⟨y1, hy1, rfl⟩,
                (mem_gsupp_bind_iff _ _ _).2
                  ⟨(toVal H.fSort H.toDen (.list _) ys), (ih _).2 ⟨ys, hys, rfl⟩,
                    (mem_gsupp_pure_iff _ _).2 rfl⟩⟩
  | consumeFirstM K l _ mk ihp =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H l ρ]
      dsimp only [toVal]; rw [← List.map_take]
      generalize (l.eval ρ).take K = xs
      induction xs generalizing y' with
      | nil => exact hPure (.prod .bool (.list _)) (false, []) y'
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.consumeFirstML]
          constructor
          · intro hy'
            obtain ⟨b', hb', hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨b, hb, hbEq⟩ := (ihp (.cons x ρ) b').1 hb'
            have hb' : b' = b := hbEq
            subst hb'
            cases b' with
            | false =>
                obtain ⟨r', hr', hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
                obtain ⟨r, hr, rfl⟩ := (ih r').1 hr'
                have heq := (mem_gsupp_pure_iff _ _).1 hlast
                exact ⟨(r.1, x :: r.2), (mem_gsupp_bind_iff _ _ _).2
                  ⟨false, hb, (mem_gsupp_bind_iff _ _ _).2 ⟨r, hr, (mem_gsupp_pure_iff _ _).2 rfl⟩⟩, heq⟩
            | true =>
                have heq := (mem_gsupp_pure_iff _ _).1 hrest
                dsimp only at heq
                have hmk : (mapExpr H mk).eval
                    (Env.cons (toVal H.fSort H.toDen _ x) (mapEnv H.fSort H.toDen ρ)) =
                    toVal H.fSort H.toDen _ (mk.eval (.cons x ρ)) := mapExpr_eval H mk (.cons x ρ)
                rw [hmk] at heq
                exact ⟨(true, mk.eval (.cons x ρ) :: xs), (mem_gsupp_bind_iff _ _ _).2
                  ⟨true, hb, (mem_gsupp_pure_iff _ _).2 rfl⟩, heq⟩
          · rintro ⟨res, hres, rfl⟩
            obtain ⟨b, hb, hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hres
            cases b with
            | false =>
                obtain ⟨r, hr, hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
                have heq := (mem_gsupp_pure_iff _ _).1 hlast; subst heq
                exact (mem_gsupp_bind_iff _ _ _).2
                  ⟨false, (ihp (.cons x ρ) false).2 ⟨false, hb, rfl⟩,
                    (mem_gsupp_bind_iff _ _ _).2
                      ⟨toVal H.fSort H.toDen (.prod .bool (.list _)) r, (ih _).2 ⟨r, hr, rfl⟩,
                        (mem_gsupp_pure_iff _ _).2 rfl⟩⟩
            | true =>
                have heq := (mem_gsupp_pure_iff _ _).1 hrest; subst heq
                have hmk : (mapExpr H mk).eval (Env.cons (toVal H.fSort H.toDen _ x) (mapEnv H.fSort H.toDen ρ)) =
                    toVal H.fSort H.toDen _ (mk.eval (.cons x ρ)) := mapExpr_eval H mk (.cons x ρ)
                exact (mem_gsupp_bind_iff _ _ _).2
                  ⟨true, (ihp (.cons x ρ) true).2 ⟨true, hb, rfl⟩,
                    (mem_gsupp_pure_iff _ _).2 (by dsimp only [toVal]; rw [hmk]; rfl)⟩
  | foldM K l z _ ihf =>
      intro ρ y'; dsimp only [mapComp, wireEval]; rw [mapExpr_eval H l ρ, mapExpr_eval H z ρ]
      dsimp only [toVal]; rw [← List.map_take]
      generalize (l.eval ρ).take K = xs; generalize z.eval ρ = z0
      induction xs generalizing z0 y' with
      | nil => exact hPure _ z0 y'
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.foldML]
          constructor
          · intro hy'
            obtain ⟨a', ha', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy'
            obtain ⟨a, ha, rfl⟩ := (ihf (.cons x (.cons z0 ρ)) a').1 ha'
            obtain ⟨y, hy, rfl⟩ := (ih y' a).1 hyx
            exact ⟨y, (mem_gsupp_bind_iff _ _ _).2 ⟨a, ha, hy⟩, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨a, ha, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
            exact (mem_gsupp_bind_iff _ _ _).2
              ⟨toVal H.fSort H.toDen _ a, (ihf (.cons x (.cons z0 ρ)) _).2 ⟨a, ha, rfl⟩,
                (ih _ a).2 ⟨y, hyx, rfl⟩⟩

theorem gsupp_mapComp_iter_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y) (A₂ : AnsPred I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (body : Comp O₁ I₁ (t :: Γ) t)
    (ρ : Env Γ) (k : ℕ) (y' : (mapTy H.fSort t).denote) :
    y' ∈ gsupp I₂ A₂ (_root_.ReductionDsl.iterM
      (fun a => wireEval (mapComp H HI body) (.cons a (mapEnv H.fSort H.toDen ρ)))
      k ((mapExpr H e).eval (mapEnv H.fSort H.toDen ρ))) ↔
    ∃ y ∈ gsupp I₁ (mapCompPullAns HI A₂)
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      y' = toVal H.fSort H.toDen t y :=
  gsupp_mapComp_iff H HI ofDen hToOf A₂ (.iter k e body) ρ y'

theorem gsupp_mapComp_fold_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y) (A₂ : AnsPred I₂)
    {Γ : List (Ty S₁)} {a u : Ty S₁} (l : Expr O₁ Γ (.list a)) (z : Expr O₁ Γ u)
    (f : Comp O₁ I₁ (a :: u :: Γ) u) (ρ : Env Γ) (k : ℕ)
    (y' : (mapTy H.fSort u).denote) :
    y' ∈ gsupp I₂ A₂ (_root_.ReductionDsl.foldML
      (fun x acc => wireEval (mapComp H HI f) (.cons x (.cons acc (mapEnv H.fSort H.toDen ρ))))
      ((mapExpr H z).eval (mapEnv H.fSort H.toDen ρ))
      (((mapExpr H l).eval (mapEnv H.fSort H.toDen ρ)).take k)) ↔
    ∃ y ∈ gsupp I₁ (mapCompPullAns HI A₂)
      (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)),
      y' = toVal H.fSort H.toDen u y := by
  have h := gsupp_mapComp_iff H HI ofDen hToOf A₂ (.foldM k (.take (.nat k) l) z f) ρ y'
  simpa only [mapComp, mapExpr, wireEval, Expr.eval, List.take_take, min_self] using h

theorem compFitsW_mapComp_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool}
    (hEnc : ∀ b x, enc₂ (H.fSort b) (H.toDen b x) = enc₁ b x)
    (hIoW : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      O₂.ioW (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x)) = O₁.ioW o x)
    (A₂ : AnsPred I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compFitsW w enc₂ A₂ (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) ↔
      compFitsW w enc₁ (mapCompPullAns HI A₂) c ρ
  | _, _, .ret e, ρ => exprFitsW_mapExpr_iff H hEnc hIoW e ρ
  | _, _, .sample s e, ρ => by
      dsimp only [mapComp]; rw [compFitsW_castComp_iff]; dsimp only [compFitsW]
      rw [exprFitsW_castExpr_iff, exprFitsW_mapExpr_iff H hEnc hIoW e ρ,
        castExpr_eval, mapExpr_eval H e ρ, HI.samp_eq]
      refine and_congr_right fun _ => ?_
      simp only [support_map, Set.mem_image]
      constructor
      · intro h y hy
        exact (valFitsW_toVal_hom hEnc _ y).1 ((valFitsW_castDen _ _).1 (h _ ⟨y, hy, rfl⟩))
      · rintro h _ ⟨y, hy, rfl⟩
        exact (valFitsW_castDen _ _).2 ((valFitsW_toVal_hom hEnc _ y).2 (h y hy))
  | _, _, .query g e, ρ => by
      dsimp only [mapComp]; rw [compFitsW_castComp_iff]; dsimp only [compFitsW]
      rw [exprFitsW_castExpr_iff, exprFitsW_mapExpr_iff H hEnc hIoW e ρ,
        castExpr_eval, mapExpr_eval H e ρ]
      refine and_congr_right fun _ => ?_
      let hCod := HI.qCod_eq g
      constructor
      · intro h y hy
        exact (valFitsW_toVal_hom hEnc _ y).1 ((valFitsW_castDen hCod _).1 (h _ hy))
      · intro h y' hy'
        have hy : mapCompPullAns HI A₂ g (e.eval ρ) (ofValHom H.fSort ofDen _ (castDen hCod.symm y')) := by
          dsimp only [mapCompPullAns]
          rw [toVal_ofValHom H.fSort H.toDen ofDen hToOf, castDen_symm_cancel hCod y']; exact hy'
        have hv := (valFitsW_castDen hCod _).2 ((valFitsW_toVal_hom hEnc _ _).2 (h _ hy))
        rw [toVal_ofValHom H.fSort H.toDen ofDen hToOf, castDen_symm_cancel hCod y'] at hv; exact hv
  | _, _, .bind c k, ρ => by
      dsimp only [mapComp, compFitsW]
      refine and_congr (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ c ρ) ?_
      have hgs := gsupp_mapComp_iff H HI ofDen hToOf A₂ c ρ
      constructor
      · intro h x hx
        obtain ⟨hxV, hkF⟩ := h _ ((hgs _).2 ⟨x, hx, rfl⟩)
        exact ⟨(valFitsW_toVal_hom hEnc _ x).1 hxV,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ k (.cons x ρ)).1 hkF⟩
      · intro h x' hx'
        obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        obtain ⟨hxV, hkF⟩ := h x hx
        exact ⟨(valFitsW_toVal_hom hEnc _ x).2 hxV,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ k (.cons x ρ)).2 hkF⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [mapComp, compFitsW]; rw [mapExpr_eval H b ρ]
      refine and_congr (exprFitsW_mapExpr_iff H hEnc hIoW b ρ) ?_
      cases b.eval ρ <;>
        [exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ d ρ;
         exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ c ρ]
  | _, _, .caseOpt e n s, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, compFitsW]
      refine and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ) ?_
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ n ρ
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, compFitsW]
      refine and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ) ?_
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ l (.cons x ρ)
      | inr x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ r (.cons x ρ)
  | _, _, .iter n e body, ρ => by
      dsimp only [mapComp, compFitsW]
      refine and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW e ρ) ?_
      constructor
      · intro h k hk a ha
        have ha' := (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k _).2 ⟨a, ha, rfl⟩
        obtain ⟨hvf, hfb⟩ := h k hk _ ha'
        exact ⟨(valFitsW_toVal_hom hEnc _ a).1 hvf,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ body (.cons a ρ)).1 hfb⟩
      · intro h k hk a' ha'
        obtain ⟨a, ha, rfl⟩ := (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k a').1 ha'
        obtain ⟨hvf, hfb⟩ := h k hk a ha
        exact ⟨(valFitsW_toVal_hom hEnc _ a).2 hvf,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ body (.cons a ρ)).2 hfb⟩
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [mapComp, compFitsW]; rw [mapExpr_eval H l ρ]; dsimp only [toVal]
      rw [← List.map_take, List.forall_mem_map]
      exact and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ)
        (forall_congr' fun x => imp_congr_right fun _ =>
          compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ p (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [mapComp, compFitsW]; rw [mapExpr_eval H l ρ]; dsimp only [toVal]
      rw [← List.map_take, List.forall_mem_map]
      exact and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ)
        (forall_congr' fun x => imp_congr_right fun _ =>
          and_congr (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ p (.cons x ρ))
            (exprFitsW_mapExpr_iff H hEnc hIoW mk (.cons x ρ)))
  | _, _, .foldM K l z f, ρ => by
      dsimp only [mapComp, compFitsW]
      refine and_congr_right fun _ => and_congr (exprFitsW_mapExpr_iff H hEnc hIoW l ρ)
        (and_congr (exprFitsW_mapExpr_iff H hEnc hIoW z ρ) ?_)
      have hl : (mapExpr H l).eval (mapEnv H.fSort H.toDen ρ) =
          (l.eval ρ).map (toVal H.fSort H.toDen _) := mapExpr_eval H l ρ
      constructor
      · intro h k hk x hx acc hacc
        have hx' : ((mapExpr H l).eval (mapEnv H.fSort H.toDen ρ))[k]? =
            some (toVal H.fSort H.toDen _ x) := by rw [hl, List.getElem?_map, hx]; rfl
        have hacc' := (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k _).2 ⟨acc, hacc, rfl⟩
        obtain ⟨hvf, hfb⟩ := h k hk _ hx' _ hacc'
        exact ⟨(valFitsW_toVal_hom hEnc _ acc).1 hvf,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ f (.cons x (.cons acc ρ))).1 hfb⟩
      · intro h k hk x' hx' acc' hacc'
        rw [hl, List.getElem?_map, Option.map_eq_some_iff] at hx'; obtain ⟨x, hx, rfl⟩ := hx'
        obtain ⟨acc, hacc, rfl⟩ :=
          (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k acc').1 hacc'
        obtain ⟨hvf, hfb⟩ := h k hk x hx acc hacc
        exact ⟨(valFitsW_toVal_hom hEnc _ acc).2 hvf,
          (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ f (.cons x (.cons acc ρ))).2 hfb⟩

theorem compQFit_mapComp_iff {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    (A₂ : AnsPred I₂) (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      compQFit A₂ Q₂ (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) ↔
      compQFit (mapCompPullAns HI A₂)
        (fun g x => Q₂ (HI.fTag g) (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ x))) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => by
      dsimp only [mapComp]; try rw [compQFit_castComp_iff]
      exact Iff.rfl
  | _, _, .query g e, ρ => by
      dsimp only [mapComp]; rw [compQFit_castComp_iff]; dsimp only [compQFit]
      rw [castExpr_eval, mapExpr_eval H e ρ]
  | _, _, .bind c k, ρ => by
      dsimp only [mapComp, compQFit]
      have hgs := gsupp_mapComp_iff H HI ofDen hToOf A₂ c ρ
      refine and_congr (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ c ρ) ?_
      constructor
      · intro h x hx
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ k (.cons x ρ)).1
          (h _ ((hgs _).2 ⟨x, hx, rfl⟩))
      · intro h x' hx'
        obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ k (.cons x ρ)).2 (h x hx)
  | _, _, .ite b c d, ρ => by
      dsimp only [mapComp, compQFit]; rw [mapExpr_eval H b ρ]
      cases b.eval ρ <;>
        [exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ d ρ;
         exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ c ρ]
  | _, _, .caseOpt e n s, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, compQFit]
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ n ρ
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, compQFit]
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ l (.cons x ρ)
      | inr x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ r (.cons x ρ)
  | _, _, .iter n e body, ρ => by
      dsimp only [mapComp, compQFit]
      constructor
      · intro h k hk a ha
        have ha' := (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k _).2 ⟨a, ha, rfl⟩
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ body (.cons a ρ)).1 (h k hk _ ha')
      · intro h k hk a' ha'
        obtain ⟨a, ha, rfl⟩ := (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k a').1 ha'
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ body (.cons a ρ)).2 (h k hk a ha)
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ
  | _, _, .consumeFirstM K l p _, ρ => by
      dsimp only [mapComp, compQFit]; rw [mapExpr_eval H l ρ]; dsimp only [toVal]
      rw [← List.map_take, List.forall_mem_map]
      exact forall_congr' fun x => imp_congr_right fun _ =>
        compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ p (.cons x ρ)
  | _, _, .foldM K l z f, ρ => by
      dsimp only [mapComp, compQFit]
      have hl : (mapExpr H l).eval (mapEnv H.fSort H.toDen ρ) =
          (l.eval ρ).map (toVal H.fSort H.toDen _) := mapExpr_eval H l ρ
      constructor
      · intro h k hk x hx acc hacc
        have hx' : ((mapExpr H l).eval (mapEnv H.fSort H.toDen ρ))[k]? =
            some (toVal H.fSort H.toDen _ x) := by rw [hl, List.getElem?_map, hx]; rfl
        have hacc' := (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k _).2 ⟨acc, hacc, rfl⟩
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ f (.cons x (.cons acc ρ))).1
          (h k hk _ hx' _ hacc')
      · intro h k hk x' hx' acc' hacc'
        rw [hl, List.getElem?_map, Option.map_eq_some_iff] at hx'; obtain ⟨x, hx, rfl⟩ := hx'
        obtain ⟨acc, hacc, rfl⟩ :=
          (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k acc').1 hacc'
        exact (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ f (.cons x (.cons acc ρ))).2
          (h k hk x hx acc hacc)

@[expose] def mapCompPullSiteD {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (W₂ : SiteD O₂ I₂) : SiteD O₁ I₁ where
  f o x := W₂.f (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x))
  s s x := W₂.s (HI.fSamp s) (castDen (HI.sDom_eq s) (toVal H.fSort H.toDen _ x))
  q g x := W₂.q (HI.fTag g) (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ x))

theorem dynX_mapComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ),
      dynX A₂ W₂ (mapComp H HI c) (mapEnv H.fSort H.toDen ρ) =
      dynX (mapCompPullAns HI A₂) (mapCompPullSiteD H HI W₂) c ρ
  | _, _, .ret e, ρ => exprWork_mapExpr_eq H W₂.f e ρ
  | _, _, .sample s e, ρ => by
      dsimp only [mapComp]; rw [dynX_castComp]; dsimp only [dynX, mapCompPullSiteD]
      rw [exprWork_castExpr, exprWork_mapExpr_eq H W₂.f e ρ, castExpr_eval, mapExpr_eval H e ρ]
  | _, _, .query g e, ρ => by
      dsimp only [mapComp]; rw [dynX_castComp]; dsimp only [dynX, mapCompPullSiteD]
      rw [exprWork_castExpr, exprWork_mapExpr_eq H W₂.f e ρ, castExpr_eval, mapExpr_eval H e ρ]
  | _, _, .bind c k, ρ => by
      dsimp only [mapComp, dynX]
      have hgs := gsupp_mapComp_iff H HI ofDen hToOf A₂ c ρ
      refine congrArg₂ (· + ·) (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ c ρ) (congrArg sSup ?_)
      ext v; simp only [Set.mem_image]
      exact ⟨fun ⟨x', hx', h⟩ => by
          obtain ⟨x, hx, rfl⟩ := (hgs x').1 hx'
          exact ⟨x, hx, (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ k (.cons x ρ)).symm.trans h⟩,
        fun ⟨x, hx, h⟩ =>
          ⟨_, (hgs _).2 ⟨x, hx, rfl⟩,
            (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ k (.cons x ρ)).trans h⟩⟩
  | _, _, .ite b c d, ρ => by
      dsimp only [mapComp, dynX]; rw [mapExpr_eval H b ρ, exprWork_mapExpr_eq H W₂.f b ρ]
      refine congrArg (_ + ·) ?_
      cases b.eval ρ <;>
        [exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ d ρ;
         exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ c ρ]
  | _, _, .caseOpt e n s, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, dynX]
      refine congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f e ρ) ?_
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ n ρ
      | some x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              some (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      have hev := mapExpr_eval H e ρ; dsimp only [mapComp, dynX]
      refine congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f e ρ) ?_
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inl (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ l (.cons x ρ)
      | inr x =>
          have h1 : (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) =
              .inr (toVal H.fSort H.toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ r (.cons x ρ)
  | _, _, .iter n e body, ρ => by
      dsimp only [mapComp, dynX]
      refine congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f e ρ) (congrArg (n * sSup ·) ?_)
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, a', ha', rfl⟩
        obtain ⟨a, ha, rfl⟩ := (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k a').1 ha'
        exact ⟨k, hk, a, ha, dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ body (.cons a ρ)⟩
      · rintro ⟨k, hk, a, ha, rfl⟩
        exact ⟨k, hk, _, (gsupp_mapComp_iter_iff H HI ofDen hToOf A₂ e body ρ k _).2 ⟨a, ha, rfl⟩,
          (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ body (.cons a ρ)).symm⟩
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [mapComp, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
      rw [mapExpr_eval H l ρ]; dsimp only [toVal]
      rw [← List.map_take, List.map_map]
      exact congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f l ρ)
        (congrArg List.sum (List.map_congr_left fun x _ =>
          dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ p (.cons x ρ)))
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [mapComp, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
      rw [mapExpr_eval H l ρ]; dsimp only [toVal]
      rw [← List.map_take, List.map_map]
      exact congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f l ρ)
        (congrArg List.sum (List.map_congr_left fun x _ =>
          congrArg₂ (· + ·) (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ p (.cons x ρ))
            (exprWork_mapExpr_eq H W₂.f mk (.cons x ρ))))
  | _, _, .foldM K l z f, ρ => by
      dsimp only [mapComp, dynX]
      have hl : ((mapExpr H l).eval (mapEnv H.fSort H.toDen ρ)).take K =
          ((l.eval ρ).take K).map (toVal H.fSort H.toDen _) := by
        rw [mapExpr_eval H l ρ]; dsimp only [toVal]; rw [List.map_take]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_mapExpr_eq H W₂.f l ρ) (exprWork_mapExpr_eq H W₂.f z ρ))
        (congrArg (K * sSup ·) ?_)
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, x', hx', acc', hacc', rfl⟩
        rw [hl, List.mem_map] at hx'; obtain ⟨x, hx, rfl⟩ := hx'
        obtain ⟨acc, hacc, rfl⟩ :=
          (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k acc').1 hacc'
        exact ⟨k, hk, x, hx, acc, hacc,
          dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ f (.cons x (.cons acc ρ))⟩
      · rintro ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have hx' : toVal H.fSort H.toDen _ x ∈
            ((mapExpr H l).eval (mapEnv H.fSort H.toDen ρ)).take K := by
          rw [hl]; exact List.mem_map_of_mem hx
        exact ⟨k, hk, _, hx', _,
          (gsupp_mapComp_fold_iff H HI ofDen hToOf A₂ l z f ρ k _).2 ⟨acc, hacc, rfl⟩,
          (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ f (.cons x (.cons acc ρ))).symm⟩

/-- **Standalone `mapComp` pipeline bundle** (`OpsHom` + `IfaceHom`, all 13 `Comp` constructors). -/
@[expose] def mapCompPipe {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type}
    {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → S₂.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    (hIoW : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      O₂.ioW (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x)) = O₁.ioW o x) :
    PipeBundle S₁ S₂ O₁ O₂ I₁ I₂ where
  Pre _ := True
  mapCtx Γ := Γ.map (mapTy H.fSort)
  mapTy := mapTy H.fSort
  mapEnv := mapEnv H.fSort H.toDen
  mapVal := toVal H.fSort H.toDen
  liftComp c _ := mapComp H HI c
  pullAns := mapCompPullAns HI
  pullQDom Q₂ g x := Q₂ (HI.fTag g) (castDen (HI.qDom_eq g) (toVal H.fSort H.toDen _ x))
  pullSiteD := mapCompPullSiteD H HI
  pullAst := Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.pullSpecHom H HI
  EncRel _ enc₁ enc₂ := ∀ b x, enc₂ (H.fSort b) (H.toDen b x) = enc₁ b x
  depthMul := 1
  depthAdd := 0
  pullQWt wt₂ _ g := wt₂ (HI.fTag g)
  pullSWt _ ws₂ s := ws₂ (HI.fSamp s)
  envFitsW_transport hEnc ρ hEnv := by
    induction ρ with
    | nil => trivial
    | cons x ρ' ih => exact ⟨(valFitsW_toVal_hom hEnc _ x).2 hEnv.1, ih hEnv.2⟩
  gsupp_transport A₂ c _ ρ y₂ hy₂ := (gsupp_mapComp_iff H HI ofDen hToOf A₂ c ρ y₂).1 hy₂
  compFitsW_transport hEnc A₂ c _ ρ _ hF _ :=
    (compFitsW_mapComp_iff H HI ofDen hToOf hEnc hIoW A₂ c ρ).2 hF
  compQFit_transport A₂ Q₂ c _ ρ hQ := (compQFit_mapComp_iff H HI ofDen hToOf A₂ Q₂ c ρ).2 hQ
  dynX_transport A₂ W₂ c _ ρ := le_of_eq (dynX_mapComp_eq H HI ofDen hToOf A₂ W₂ c ρ)
  astCompM_transport sp₂ c _ := le_of_eq
    (Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport.astCompM_mapComp H HI sp₂ c)
  cDepth_transport c _ := by rw [cDepth_mapComp H HI c]; omega
  queries_transport wt₂ ws₂ c _ := le_of_eq
    (mapComp_queries H HI (fun g => wt₂ (HI.fTag g)) (fun s => ws₂ (HI.fSamp s))
      wt₂ ws₂ (fun _ => rfl) (fun _ => rfl) c)

/-! ### 3.5 `inlOpsPipe` (`O₁ → Ops.sum O₁ O₂`, all 13 `Comp` constructors) -/

theorem eDepth_inlOpsE {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), eDepth (inlOpsE (O₂ := O₂) e) = eDepth e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      have ih := eDepth_inlOpsE (O₂ := O₂) a
      dsimp only [inlOpsE, eDepth]; exact congrArg (· + 1) ih
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [inlOpsE, eDepth]; rw [eDepth_inlOpsE a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by dsimp only [inlOpsE, eDepth]; rw [eDepth_inlOpsE a, eDepth_inlOpsE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [inlOpsE, eDepth]; rw [eDepth_inlOpsE a, eDepth_inlOpsE b, eDepth_inlOpsE c]

theorem cDepth_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t), cDepth (inlOpsC (O₂ := O₂) c) = cDepth c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      simp only [inlOpsC, cDepth, eDepth_inlOpsE e]
  | _, _, .bind c k => by simp only [inlOpsC, cDepth, cDepth_inlOpsC c, cDepth_inlOpsC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [inlOpsC, cDepth, eDepth_inlOpsE b, cDepth_inlOpsC c, cDepth_inlOpsC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      simp only [inlOpsC, cDepth, eDepth_inlOpsE e, cDepth_inlOpsC b]
  | _, _, .consumeFirstM _ l p m => by
      simp only [inlOpsC, cDepth, eDepth_inlOpsE l, cDepth_inlOpsC p, eDepth_inlOpsE m]
  | _, _, .foldM _ l z f => by
      simp only [inlOpsC, cDepth, eDepth_inlOpsE l, eDepth_inlOpsE z, cDepth_inlOpsC f]

theorem wireEval_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) (ρ : Env Γ),
      wireEval (inlOpsC (O₂ := O₂) c) ρ = wireEval c ρ
  | _, _, .ret e, ρ | _, _, .sample _ e, ρ | _, _, .query _ e, ρ => by
      dsimp only [inlOpsC, wireEval]; rw [inlOpsE_eval e ρ]
  | _, _, .bind c k, ρ => by
      simp only [inlOpsC, wireEval, wireEval_inlOpsC c ρ]
      exact bind_congr fun x => wireEval_inlOpsC k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      dsimp only [inlOpsC, wireEval]; rw [inlOpsE_eval b ρ]
      split_ifs <;> [exact wireEval_inlOpsC c ρ; exact wireEval_inlOpsC d ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [inlOpsC, wireEval]; rw [inlOpsE_eval e ρ]
      cases e.eval ρ with | none => exact wireEval_inlOpsC n ρ | some x => exact wireEval_inlOpsC s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [inlOpsC, wireEval]; rw [inlOpsE_eval e ρ]
      cases e.eval ρ with | inl x => exact wireEval_inlOpsC l (.cons x ρ) | inr y => exact wireEval_inlOpsC r (.cons y ρ)
  | _, _, .iter _ e b, ρ | _, _, .findM _ e b, ρ | _, _, .anyM _ e b, ρ | _, _, .mapM _ e b, ρ => by
      have hb : (fun x => wireEval (inlOpsC (O₂ := O₂) b) (.cons x ρ)) =
          fun x => wireEval b (.cons x ρ) := funext fun x => wireEval_inlOpsC b (.cons x ρ)
      simp only [inlOpsC, wireEval, inlOpsE_eval e ρ, hb]
  | _, _, .consumeFirstM _ l p m, ρ => by
      have hp : (fun x => wireEval (inlOpsC (O₂ := O₂) p) (.cons x ρ)) =
          fun x => wireEval p (.cons x ρ) := funext fun x => wireEval_inlOpsC p (.cons x ρ)
      have hm : (fun x => (inlOpsE (O₂ := O₂) m).eval (.cons x ρ)) =
          fun x => m.eval (.cons x ρ) := funext fun x => inlOpsE_eval m (.cons x ρ)
      simp only [inlOpsC, wireEval, inlOpsE_eval l ρ, hp, hm]
  | _, _, .foldM _ l z f, ρ => by
      have hf : (fun x acc => wireEval (inlOpsC (O₂ := O₂) f) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_inlOpsC f (.cons x (.cons acc ρ))
      simp only [inlOpsC, wireEval, inlOpsE_eval l ρ, inlOpsE_eval z ρ, hf]

theorem exprFitsW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprFitsW w enc (inlOpsE (O₂ := O₂) e) ρ ↔ exprFitsW w enc e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Iff.rfl
  | _, _, .op o a, ρ => by
      have ih := exprFitsW_inlOpsE (O₂ := O₂) (w := w) (enc := enc) a ρ
      have hev := inlOpsE_eval (O₂ := O₂) a ρ
      dsimp only [inlOpsE, exprFitsW]
      refine and_congr ih ?_
      change ValFitsW w enc (O₁.cod o) (O₁.eval o ((inlOpsE (O₂ := O₂) a).eval ρ)) ∧
        Fits w (opFitsK * w * (O₁.ioW o ((inlOpsE (O₂ := O₂) a).eval ρ) + 1)) ↔ _
      rw [hev]
  | _, _, .mulK _ a, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval a ρ]
      exact and_congr_right fun _ => and_congr_left fun _ => exprFitsW_inlOpsE a ρ
  | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ =>
      and_congr_right fun _ => exprFitsW_inlOpsE a ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprFitsW_inlOpsE a ρ
  | _, _, .add a b, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval a ρ, inlOpsE_eval b ρ]
      exact and_congr (exprFitsW_inlOpsE a ρ) (and_congr_left fun _ => exprFitsW_inlOpsE b ρ)
  | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .take a b, ρ | _, _, .tget a b, ρ =>
      and_congr (exprFitsW_inlOpsE a ρ) (exprFitsW_inlOpsE b ρ)
  | _, _, .cons x l, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval l ρ]
      exact and_congr (exprFitsW_inlOpsE x ρ) (and_congr_left fun _ => exprFitsW_inlOpsE l ρ)
  | _, _, .appendL _ a b, ρ =>
      and_congr_right fun _ => and_congr (exprFitsW_inlOpsE a ρ) (exprFitsW_inlOpsE b ρ)
  | _, _, .letE a b, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval a ρ]
      exact and_congr (exprFitsW_inlOpsE a ρ) (exprFitsW_inlOpsE b (.cons (a.eval ρ) ρ))
  | _, _, .ite c a b, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval c ρ]
      refine and_congr (exprFitsW_inlOpsE c ρ) ?_
      split_ifs <;> [exact exprFitsW_inlOpsE a ρ; exact exprFitsW_inlOpsE b ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval e ρ]
      refine and_congr (exprFitsW_inlOpsE e ρ) ?_
      cases e.eval ρ <;> [exact exprFitsW_inlOpsE n ρ; exact exprFitsW_inlOpsE s _]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval e ρ]
      refine and_congr (exprFitsW_inlOpsE e ρ) ?_
      cases e.eval ρ <;> [exact exprFitsW_inlOpsE l _; exact exprFitsW_inlOpsE r _]
  | _, _, .findB _ l p, ρ | _, _, .anyB _ l p, ρ | _, _, .mapB _ l p, ρ => by
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval l ρ]
      exact and_congr_right fun _ => and_congr (exprFitsW_inlOpsE l ρ)
        (forall_congr' fun x => imp_congr_right fun _ => exprFitsW_inlOpsE p (.cons x ρ))
  | _, _, .foldrB _ l z f, ρ => by
      have hf : (fun x acc => (inlOpsE (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
          fun x acc => f.eval (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => inlOpsE_eval f (.cons x (.cons acc ρ))
      dsimp only [inlOpsE, exprFitsW]; rw [inlOpsE_eval l ρ, inlOpsE_eval z ρ, hf]
      exact and_congr_right fun _ => and_congr (exprFitsW_inlOpsE l ρ)
        (and_congr (exprFitsW_inlOpsE z ρ)
          (forall_congr' fun k => forall_congr' fun x =>
            imp_congr_right fun _ => exprFitsW_inlOpsE f _))
  | _, _, .tset m i a, ρ =>
      and_congr (exprFitsW_inlOpsE m ρ) (and_congr (exprFitsW_inlOpsE i ρ) (exprFitsW_inlOpsE a ρ))

theorem exprWork_inlOpsE {S : Sig} {O₁ O₂ : Ops S}
    (opW : (o : (Ops.sum O₁ O₂).Op) → ((Ops.sum O₁ O₂).dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprWork opW (inlOpsE (O₂ := O₂) e) ρ = exprWork (fun o x => opW (.inl o) x) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, ρ => by
      have ih := exprWork_inlOpsE (O₂ := O₂) opW a ρ
      have hev := inlOpsE_eval (O₂ := O₂) a ρ
      dsimp only [inlOpsE, exprWork]
      exact congrArg₂ (· + ·) ih (congrArg (opW (.inl o)) hev)
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprWork_inlOpsE opW a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      congrArg₂ (· + ·) (exprWork_inlOpsE opW a ρ) (exprWork_inlOpsE opW b ρ)
  | _, _, .letE a b, ρ => by
      dsimp only [inlOpsE, exprWork]; rw [inlOpsE_eval a ρ]
      exact congrArg₂ (· + ·) (exprWork_inlOpsE opW a ρ) (exprWork_inlOpsE opW b (.cons (a.eval ρ) ρ))
  | _, _, .ite c a b, ρ =>
      congrArg₂ (· + ·) (exprWork_inlOpsE opW c ρ)
        (congrArg₂ max (exprWork_inlOpsE opW a ρ) (exprWork_inlOpsE opW b ρ))
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [inlOpsE, exprWork]; rw [inlOpsE_eval e ρ, exprWork_inlOpsE opW e ρ]
      cases e.eval ρ <;> [exact congrArg _ (exprWork_inlOpsE opW n ρ);
        exact congrArg _ (exprWork_inlOpsE opW s _)]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [inlOpsE, exprWork]; rw [inlOpsE_eval e ρ, exprWork_inlOpsE opW e ρ]
      cases e.eval ρ <;> [exact congrArg _ (exprWork_inlOpsE opW l _);
        exact congrArg _ (exprWork_inlOpsE opW r _)]
  | _, _, .findB _ l p, ρ | _, _, .anyB _ l p, ρ | _, _, .mapB _ l p, ρ => by
      dsimp only [inlOpsE, exprWork]; rw [inlOpsE_eval l ρ, exprWork_inlOpsE opW l ρ]
      congr 1; unfold loopX; congr 1
      exact List.map_congr_left fun x _ => exprWork_inlOpsE opW p (.cons x ρ)
  | _, _, .foldrB _ l z f, ρ => by
      have hf : (fun x acc => (inlOpsE (O₂ := O₂) f).eval (.cons x (.cons acc ρ))) =
          fun x acc => f.eval (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => inlOpsE_eval f (.cons x (.cons acc ρ))
      have hfw : (fun x acc => exprWork opW (inlOpsE (O₂ := O₂) f) (.cons x (.cons acc ρ))) =
          fun x acc => exprWork (fun o y => opW (.inl o) y) f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => exprWork_inlOpsE opW f (.cons x (.cons acc ρ))
      dsimp only [inlOpsE, exprWork]
      rw [inlOpsE_eval l ρ, inlOpsE_eval z ρ, hf, hfw,
        exprWork_inlOpsE opW l ρ, exprWork_inlOpsE opW z ρ]
  | _, _, .tset m i a, ρ =>
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_inlOpsE opW m ρ) (exprWork_inlOpsE opW i ρ))
        (exprWork_inlOpsE opW a ρ)

/-- Pull an `AstCostSpec` backwards from `Ops.sum O₁ O₂` to `O₁`. -/
@[expose] def pullSpecInlOps {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S (Ops.sum O₁ O₂) I) : AstCostSpec S O₁ I where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat
  cOp o := sp.cOp (.inl o)
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst; cNone := sp.cNone; cNil := sp.cNil
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := sp.cSample; cQuery := sp.cQuery; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM; cConsumeFirstM := sp.cConsumeFirstM
  cFoldM := sp.cFoldM

theorem astExprM_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S (Ops.sum O₁ O₂) I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t),
      astExprM sp (inlOpsE (O₂ := O₂) e) =
      astExprM (pullSpecInlOps sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      have ih := astExprM_inlOpsE sp a
      dsimp only [inlOpsE, astExprM, pullSpecInlOps]; exact congrArg (_ + ·) ih
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [inlOpsE, astExprM]; rw [astExprM_inlOpsE sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [inlOpsE, astExprM]; rw [astExprM_inlOpsE sp a, astExprM_inlOpsE sp b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [inlOpsE, astExprM]
      rw [astExprM_inlOpsE sp a, astExprM_inlOpsE sp b, astExprM_inlOpsE sp c]; rfl

theorem astCompM_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S (Ops.sum O₁ O₂) I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      astCompM sp (inlOpsC (O₂ := O₂) c) =
      astCompM (pullSpecInlOps sp) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
      dsimp only [inlOpsC, astCompM]; rw [astExprM_inlOpsE sp e]; rfl
  | _, _, .bind c k => by
      dsimp only [inlOpsC, astCompM]; rw [astCompM_inlOpsC sp c, astCompM_inlOpsC sp k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [inlOpsC, astCompM]
      rw [astExprM_inlOpsE sp b, astCompM_inlOpsC sp c, astCompM_inlOpsC sp d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [inlOpsC, astCompM]; rw [astExprM_inlOpsE sp e, astCompM_inlOpsC sp b]; rfl
  | _, _, .consumeFirstM _ l p m => by
      dsimp only [inlOpsC, astCompM]
      rw [astExprM_inlOpsE sp l, astCompM_inlOpsC sp p, astExprM_inlOpsE sp m]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [inlOpsC, astCompM]
      rw [astExprM_inlOpsE sp l, astExprM_inlOpsE sp z, astCompM_inlOpsC sp f]; rfl

theorem inlOpsPipe_compFitsW {S : Sig} (O₁ O₂ : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) (ρ : Env Γ)
    (hF : compFitsW w enc A c ρ) :
    compFitsW w enc A (inlOpsC (O₂ := O₂) c) ρ := by
  induction c with
  | ret e => exact (exprFitsW_inlOpsE e ρ).2 hF
  | sample _ e | query _ e =>
      dsimp only [inlOpsC, compFitsW] at hF ⊢; rw [inlOpsE_eval e ρ]
      exact ⟨(exprFitsW_inlOpsE e ρ).2 hF.1, hF.2⟩
  | bind c _ ihc ihk =>
      exact ⟨ihc ρ hF.1, fun x hx => by
        rw [wireEval_inlOpsC] at hx
        exact ⟨(hF.2 x hx).1, ihk (.cons x ρ) (hF.2 x hx).2⟩⟩
  | ite b _ _ ihc ihd =>
      refine ⟨(exprFitsW_inlOpsE b ρ).2 hF.1, ?_⟩
      rw [inlOpsE_eval b ρ]; have h2 := hF.2
      split_ifs at h2 ⊢ <;> [exact ihc ρ h2; exact ihd ρ h2]
  | caseOpt e _ _ ihn ihs =>
      refine ⟨(exprFitsW_inlOpsE e ρ).2 hF.1, ?_⟩
      rw [inlOpsE_eval e ρ]; cases he : e.eval ρ with
      | none => have h2 := hF.2; rw [he] at h2; exact ihn ρ h2
      | some x => have h2 := hF.2; rw [he] at h2; exact ihs (.cons x ρ) h2
  | caseSum e _ _ ihl ihr =>
      refine ⟨(exprFitsW_inlOpsE e ρ).2 hF.1, ?_⟩
      rw [inlOpsE_eval e ρ]; cases he : e.eval ρ with
      | inl x => have h2 := hF.2; rw [he] at h2; exact ihl (.cons x ρ) h2
      | inr y => have h2 := hF.2; rw [he] at h2; exact ihr (.cons y ρ) h2
  | iter _ e body ih =>
      have hbw : (fun a => wireEval (inlOpsC (O₂ := O₂) body) (.cons a ρ)) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_inlOpsC body (.cons a ρ)
      refine ⟨hF.1, (exprFitsW_inlOpsE e ρ).2 hF.2.1, fun k hk a ha => ?_⟩
      rw [inlOpsE_eval e ρ, hbw] at ha
      exact ⟨(hF.2.2 k hk a ha).1, ih (.cons a ρ) (hF.2.2 k hk a ha).2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      refine ⟨hF.1, (exprFitsW_inlOpsE l ρ).2 hF.2.1, fun x hx => ?_⟩
      rw [inlOpsE_eval l ρ] at hx; exact ih (.cons x ρ) (hF.2.2 x hx)
  | consumeFirstM _ l _ mk ih =>
      refine ⟨hF.1, (exprFitsW_inlOpsE l ρ).2 hF.2.1, fun x hx => ?_⟩
      rw [inlOpsE_eval l ρ] at hx
      exact ⟨ih (.cons x ρ) (hF.2.2 x hx).1, (exprFitsW_inlOpsE mk (.cons x ρ)).2 (hF.2.2 x hx).2⟩
  | foldM _ l z f ih =>
      have hfw : (fun x acc => wireEval (inlOpsC (O₂ := O₂) f) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_inlOpsC f (.cons x (.cons acc ρ))
      refine ⟨hF.1, (exprFitsW_inlOpsE l ρ).2 hF.2.1, (exprFitsW_inlOpsE z ρ).2 hF.2.2.1,
        fun k hk x hx acc hacc => ?_⟩
      rw [inlOpsE_eval l ρ] at hx hacc; rw [inlOpsE_eval z ρ, hfw] at hacc
      exact ⟨(hF.2.2.2 k hk x hx acc hacc).1,
        ih (.cons x (.cons acc ρ)) (hF.2.2.2 k hk x hx acc hacc).2⟩

theorem inlOpsPipe_compQFit {S : Sig} (O₁ O₂ : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) (ρ : Env Γ)
    (hQ : compQFit A Q c ρ) :
    compQFit A Q (inlOpsC (O₂ := O₂) c) ρ := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ e => dsimp only [inlOpsC, compQFit] at hQ ⊢; rwa [inlOpsE_eval e ρ]
  | bind c _ ihc ihk =>
      exact ⟨ihc ρ hQ.1, fun x hx => by rw [wireEval_inlOpsC] at hx; exact ihk (.cons x ρ) (hQ.2 x hx)⟩
  | ite b _ _ ihc ihd =>
      dsimp only [inlOpsC, compQFit] at hQ ⊢; rw [inlOpsE_eval b ρ]
      split_ifs at hQ ⊢ <;> [exact ihc ρ hQ; exact ihd ρ hQ]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [inlOpsC, compQFit] at hQ ⊢; rw [inlOpsE_eval e ρ]
      cases he : e.eval ρ with
      | none => rw [he] at hQ; exact ihn ρ hQ
      | some x => rw [he] at hQ; exact ihs (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      dsimp only [inlOpsC, compQFit] at hQ ⊢; rw [inlOpsE_eval e ρ]
      cases he : e.eval ρ with
      | inl x => rw [he] at hQ; exact ihl (.cons x ρ) hQ
      | inr y => rw [he] at hQ; exact ihr (.cons y ρ) hQ
  | iter _ e body ih =>
      have hbw : (fun a => wireEval (inlOpsC (O₂ := O₂) body) (.cons a ρ)) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_inlOpsC body (.cons a ρ)
      intro k hk a ha; rw [inlOpsE_eval e ρ, hbw] at ha; exact ih (.cons a ρ) (hQ k hk a ha)
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih | consumeFirstM _ l _ _ ih =>
      intro x hx; rw [inlOpsE_eval l ρ] at hx; exact ih (.cons x ρ) (hQ x hx)
  | foldM _ l z f ih =>
      have hfw : (fun x acc => wireEval (inlOpsC (O₂ := O₂) f) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_inlOpsC f (.cons x (.cons acc ρ))
      intro k hk x hx acc hacc
      rw [inlOpsE_eval l ρ] at hx hacc; rw [inlOpsE_eval z ρ, hfw] at hacc
      exact ih (.cons x (.cons acc ρ)) (hQ k hk x hx acc hacc)

theorem inlOpsPipe_dynX {S : Sig} (O₁ O₂ : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) (W : SiteD (Ops.sum O₁ O₂) I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) (ρ : Env Γ) :
    dynX A W (inlOpsC (O₂ := O₂) c) ρ ≤ dynX A ⟨fun o x => W.f (.inl o) x, W.s, W.q⟩ c ρ :=
  le_of_eq (by
    induction c with
    | ret e => exact exprWork_inlOpsE W.f e ρ
    | sample _ e | query _ e =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f e ρ, inlOpsE_eval e ρ]
    | bind c _ ihc ihk =>
        dsimp only [inlOpsC, dynX]; rw [ihc ρ, wireEval_inlOpsC]
        congr 1; congr 1; ext v; simp only [Set.mem_image]
        exact exists_congr fun x => and_congr_right fun _ => by rw [ihk (.cons x ρ)]
    | ite b _ _ ihc ihd =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f b ρ, inlOpsE_eval b ρ]
        split_ifs <;> [exact congrArg _ (ihc ρ); exact congrArg _ (ihd ρ)]
    | caseOpt e _ _ ihn ihs =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f e ρ, inlOpsE_eval e ρ]
        cases e.eval ρ with
        | none => exact congrArg _ (ihn ρ)
        | some x => exact congrArg _ (ihs (.cons x ρ))
    | caseSum e _ _ ihl ihr =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f e ρ, inlOpsE_eval e ρ]
        cases e.eval ρ with
        | inl x => exact congrArg _ (ihl (.cons x ρ))
        | inr y => exact congrArg _ (ihr (.cons y ρ))
    | iter _ e body ih =>
        have hbw : (fun a => wireEval (inlOpsC (O₂ := O₂) body) (.cons a ρ)) =
            fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_inlOpsC body (.cons a ρ)
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f e ρ, inlOpsE_eval e ρ, hbw]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun a =>
          and_congr_right fun _ => by rw [ih (.cons a ρ)]
    | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f l ρ, inlOpsE_eval l ρ]
        congr 1; refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact ih (.cons x ρ)
    | consumeFirstM _ l _ mk ih =>
        dsimp only [inlOpsC, dynX]; rw [exprWork_inlOpsE W.f l ρ, inlOpsE_eval l ρ]
        congr 1; refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact congrArg₂ (· + ·) (ih (.cons x ρ)) (exprWork_inlOpsE W.f mk (.cons x ρ))
    | foldM _ l z f ih =>
        have hfw : (fun x acc => wireEval (inlOpsC (O₂ := O₂) f) (.cons x (.cons acc ρ))) =
            fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
          funext fun x => funext fun acc => wireEval_inlOpsC f (.cons x (.cons acc ρ))
        dsimp only [inlOpsC, dynX]
        rw [exprWork_inlOpsE W.f l ρ, exprWork_inlOpsE W.f z ρ, inlOpsE_eval l ρ, inlOpsE_eval z ρ, hfw]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
          and_congr_right fun _ => exists_congr fun acc => and_congr_right fun _ => by
            rw [ih (.cons x (.cons acc ρ))])

/-- **`inlOpsC` pipeline bundle** (`O₁ → Ops.sum O₁ O₂`, all 13 `Comp` constructors). -/
@[expose] def inlOpsPipe {S : Sig} (O₁ O₂ : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) : PipeBundle S S O₁ (Ops.sum O₁ O₂) I I where
  Pre _ := True
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := inlOpsC (O₂ := O₂) c
  pullAns := _root_.id
  pullQDom := _root_.id
  pullSiteD W := ⟨fun o x => W.f (.inl o) x, W.s, W.q⟩
  pullAst := pullSpecInlOps
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt _ := wt
  pullSWt _ ws := ws
  envFitsW_transport hEnc _ hEnv := hEnc ▸ hEnv
  gsupp_transport A c _ ρ y hy := ⟨y, by dsimp only [_root_.id] at hy ⊢; rwa [wireEval_inlOpsC] at hy, rfl⟩
  compFitsW_transport hEnc A c _ ρ _ hF _ := hEnc ▸ inlOpsPipe_compFitsW O₁ O₂ I A c ρ hF
  compQFit_transport A Q c _ ρ hQ := inlOpsPipe_compQFit O₁ O₂ I A Q c ρ hQ
  dynX_transport A W c _ ρ := inlOpsPipe_dynX O₁ O₂ I A W c ρ
  astCompM_transport sp c _ := le_of_eq (astCompM_inlOpsC sp c)
  cDepth_transport c _ := by rw [cDepth_inlOpsC c]; omega
  queries_transport wt ws c _ := le_of_eq (by
    induction c with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [inlOpsC, Comp.queries, ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        simp only [inlOpsC, Comp.queries, ih])

end CorePipelines

/-! ## §4. Family (ii): Session Lowering Pipelines -/

section SessionPipelines

/-! ### 4.1 `liftCUntabledPipe` (untabled ops + arbitrary `stbl`, incl. Session `ptStbl`) -/

/-- Support agreement for tabled samplers in `liftCUntabledPipe`: every `A₂`-admissible answer
to a tabled sampler query `(.inr (.inl ⟨s, h⟩))` lies in the original sampler support. -/
@[expose] def SampTblSuppOK {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (A₂ : AnsPred (withOpQ I Emb tbl stbl)) : Prop :=
  ∀ (s : I.smp.Samp) (hs : (stbl s).isSome = true) (x : (I.smp.sDom s).denote)
    (y : (I.smp.sTy s).denote), A₂ (.inr (.inl ⟨s, hs⟩)) x y → y ∈ support (I.smp.samp s x)

/-- Pull back a `withOpQ` `AstCostSpec` across untabled `liftC` (handling both untabled and
tabled samplers `stbl`). -/
@[expose] def pullSpecLiftUntabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) : AstCostSpec S O I :=
  { sp with
    cSample := fun s => if h : (stbl s).isSome = true then sp.cQuery (.inr (.inl ⟨s, h⟩))
                        else sp.cSample s
    cQuery := fun g => sp.cQuery (.inr (.inr g)) }

theorem astExprM_pullLiftUntabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM sp e = astExprM (pullSpecLiftUntabled I Emb tbl stbl sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [astExprM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [astExprM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp a,
        astExprM_pullLiftUntabled I Emb tbl stbl sp b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp a,
        astExprM_pullLiftUntabled I Emb tbl stbl sp b,
        astExprM_pullLiftUntabled I Emb tbl stbl sp c]; rfl

theorem astCompM_liftC_untabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (sp : AstCostSpec S O (withOpQ I Emb tbl stbl)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => tbl o = none) c →
      astCompM sp (liftC I Emb tbl stbl c) = astCompM (pullSpecLiftUntabled I Emb tbl stbl sp) c
  | _, _, .ret e, ho => by
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e ho]
      dsimp only [astCompM]
      rw [astExprM_pullLiftUntabled]; rfl
  | _, _, .sample s e, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      dsimp only [liftC]; split_ifs with hs
      · simp only [hq, ↓reduceIte, astCompM]
        refine congrArg₂ (· + ·) ?_ (astExprM_pullLiftUntabled I Emb tbl stbl sp e)
        dsimp only [pullSpecLiftUntabled]; rw [dite_eq_left hs]
      · simp only [hq, ↓reduceIte, astCompM]
        refine congrArg₂ (· + ·) ?_ (astExprM_pullLiftUntabled I Emb tbl stbl sp e)
        dsimp only [pullSpecLiftUntabled]; rw [dite_eq_right hs]
  | _, _, .query g e, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      simp only [liftC, hq, ↓reduceIte, astCompM]
      exact congrArg (_ + ·) (astExprM_pullLiftUntabled I Emb tbl stbl sp e)
  | _, _, .bind c k, ho => by
      dsimp only [liftC, astCompM]
      rw [astCompM_liftC_untabled I Emb tbl stbl sp c ho.1,
        astCompM_liftC_untabled I Emb tbl stbl sp k ho.2]; rfl
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b ho.1
      simp only [liftC, hq, ↓reduceIte, astCompM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp b,
        astCompM_liftC_untabled I Emb tbl stbl sp c ho.2.1,
        astCompM_liftC_untabled I Emb tbl stbl sp d ho.2.2]; rfl
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho
  | _, _, .mapM _ e b, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      simp only [liftC, hq, ↓reduceIte, astCompM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp e,
        astCompM_liftC_untabled I Emb tbl stbl sp b ho.2]; rfl
  | _, _, .consumeFirstM _ l p m, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl m ho.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp l,
        astExprM_pullLiftUntabled I Emb tbl stbl sp m,
        astCompM_liftC_untabled I Emb tbl stbl sp p ho.2.1]; rfl
  | _, _, .foldM _ l z f, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z ho.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, astCompM]
      rw [astExprM_pullLiftUntabled I Emb tbl stbl sp l,
        astExprM_pullLiftUntabled I Emb tbl stbl sp z,
        astCompM_liftC_untabled I Emb tbl stbl sp f ho.2.2]; rfl

theorem queries_liftC_untabled {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt₂ : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws₂ : (withOpQ I Emb tbl stbl).smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => tbl o = none) c →
      (liftC I Emb tbl stbl c).queries wt₂ ws₂ =
      c.queries (fun g => wt₂ (.inr (.inr g)))
        (fun s => if h : (stbl s).isSome = true then wt₂ (.inr (.inl ⟨s, h⟩)) else ws₂ s)
  | _, _, .ret e, ho => by
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e ho]; rfl
  | _, _, .sample s e, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      dsimp only [liftC]; split_ifs with hs
      · simp only [hq, ↓reduceIte, Comp.queries, dite_eq_left hs]
      · simp only [hq, ↓reduceIte, Comp.queries, dite_eq_right hs]
  | _, _, .query g e, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      simp only [liftC, hq, ↓reduceIte, Comp.queries]
  | _, _, .bind c k, ho => by
      simp only [liftC, Comp.queries,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ c ho.1,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ k ho.2]
  | _, _, .ite b c d, ho | _, _, .caseOpt b c d, ho | _, _, .caseSum b c d, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b ho.1
      simp only [liftC, hq, ↓reduceIte, Comp.queries,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ c ho.2.1,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ d ho.2.2]
  | _, _, .iter _ e b, ho | _, _, .findM _ e b, ho | _, _, .anyM _ e b, ho
  | _, _, .mapM _ e b, ho => by
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      simp only [liftC, hq, ↓reduceIte, Comp.queries,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ b ho.2]
  | _, _, .consumeFirstM _ l p m, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl m ho.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, Comp.queries,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ p ho.2.1]
  | _, _, .foldM _ l z f, ho => by
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z ho.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, Comp.queries,
        queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ f ho.2.2]

theorem gsupp_liftC_untabled_sub {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₂ : AnsPred (withOpQ I Emb tbl stbl))
    (hSamp : SampTblSuppOK I Emb tbl stbl A₂) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => tbl o = none) c →
      ∀ (ρ : Env Γ) (y : t.denote),
        y ∈ gsupp (withOpQ I Emb tbl stbl) A₂ (wireEval (liftC I Emb tbl stbl c) ρ) →
        y ∈ gsupp I (fun g x y => A₂ (.inr (.inr g)) x y) (wireEval c ρ) := by
  let I₂ := withOpQ I Emb tbl stbl
  let A₁ : AnsPred I := fun g x y => A₂ (.inr (.inr g)) x y
  have hPure : ∀ {α : Type} (a y : α), y ∈ gsupp I₂ A₂ (pure a) → y ∈ gsupp I A₁ (pure a) :=
    fun a y h => (mem_gsupp_pure_iff a y).2 ((mem_gsupp_pure_iff a y).1 h)
  have hBind : ∀ {α β : Type}
      {oa₂ : OracleComp (unifSpec + wireSpec I₂) α} {oa₁ : OracleComp (unifSpec + wireSpec I) α}
      {k₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
      {k₁ : α → OracleComp (unifSpec + wireSpec I) β}
      (_ : ∀ x, x ∈ gsupp I₂ A₂ oa₂ → x ∈ gsupp I A₁ oa₁)
      (_ : ∀ x y, y ∈ gsupp I₂ A₂ (k₂ x) → y ∈ gsupp I A₁ (k₁ x))
      (y : β), y ∈ gsupp I₂ A₂ (oa₂ >>= k₂) → y ∈ gsupp I A₁ (oa₁ >>= k₁) := fun hoa hk y hy => by
    obtain ⟨x, hx, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
    exact (mem_gsupp_bind_iff _ _ _).2 ⟨x, hoa x hx, hk x y hyx⟩
  intro Γ t c; induction c with
  | ret e =>
      intro ho ρ y hy
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e ho] at hy
      exact hPure (e.eval ρ) y hy
  | sample s e =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      dsimp only [liftC] at hy; split_ifs at hy with hs
      · simp only [hq, ↓reduceIte, wireEval] at hy
        dsimp only [wireEval]; rw [gsupp_coins_eq_support_local]
        exact hSamp s hs (e.eval ρ) y ((gsupp_query_iff A₂ (.inr (.inl ⟨s, hs⟩)) (e.eval ρ) y).1 hy)
      · simp only [hq, ↓reduceIte, wireEval] at hy
        change y ∈ gsupp (withOpQ I Emb tbl stbl) A₂
          (simulateQ (wireCoins (withOpQ I Emb tbl stbl)) (I.smp.samp s (e.eval ρ))) at hy
        dsimp only [wireEval]
        rw [gsupp_coins_eq_support_local (withOpQ I Emb tbl stbl) A₂] at hy
        rw [gsupp_coins_eq_support_local I A₁]; exact hy
  | query g e =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]
      exact (gsupp_query_iff A₁ g (e.eval ρ) y).2 ((gsupp_query_iff A₂ (.inr (.inr g)) (e.eval ρ) y).1 hy)
  | bind _ _ ihc ihk =>
      intro ho ρ y hy; exact hBind (ihc ho.1 ρ) (fun x => ihk ho.2 (.cons x ρ)) y hy
  | ite b _ _ ihc ihd =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; split_ifs at hy ⊢
      · exact ihc ho.2.1 ρ y hy
      · exact ihd ho.2.2 ρ y hy
  | caseOpt e _ _ ihn ihs =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; cases he : e.eval ρ with
      | none => rw [he] at hy; exact ihn ho.2.1 ρ y hy
      | some x => rw [he] at hy; exact ihs ho.2.2 (.cons x ρ) y hy
  | caseSum e _ _ ihl ihr =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; cases he : e.eval ρ with
      | inl x => rw [he] at hy; exact ihl ho.2.1 (.cons x ρ) y hy
      | inr x => rw [he] at hy; exact ihr ho.2.2 (.cons x ρ) y hy
  | iter n e _ ihb =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e ho.1
      have ho2 := ho.2; clear ho
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hPure x0 y hy
      | succ k ih => exact hBind (ihb ho2 (.cons x0 ρ)) (fun a y' => ih y' a) y hy
  | findM K l _ ihp =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure none y hy
      | cons x xs ih =>
          exact hBind (ihp ho.2 (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure (some x) y' hy']) y hy
  | anyM K l _ ihp =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure false y hy
      | cons x xs ih =>
          exact hBind (ihp ho.2 (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure true y' hy']) y hy
  | mapM K l _ ihf =>
      intro ho ρ y hy
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      simp only [liftC, hq, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure [] y hy
      | cons x xs ih =>
          exact hBind (ihf ho.2 (.cons x ρ))
            (fun y1 => hBind ih (fun ys => hPure (y1 :: ys))) y hy
  | consumeFirstM K l _ mk ihp =>
      intro ho ρ y hy
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl mk ho.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure (false, []) y hy
      | cons x xs ih =>
          exact hBind (ihp ho.2.1 (.cons x ρ)) (fun b => by
            cases b
            · exact hBind ih (fun r => hPure (r.1, x :: r.2))
            · exact hPure (true, mk.eval (.cons x ρ) :: xs)) y hy
  | foldM K l z _ ihf =>
      intro ho ρ y hy
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l ho.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z ho.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, wireEval] at hy
      dsimp only [wireEval]; generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hPure z0 y hy
      | cons x xs ih => exact hBind (ihf ho.2.2 (.cons x (.cons z0 ρ))) (fun a y' => ih y' a) y hy

theorem liftCUntabledPipe_compFitsW {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (A₂ : AnsPred (withOpQ I Emb tbl stbl)) (hSamp : SampTblSuppOK I Emb tbl stbl A₂)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hp : CompOps (fun o => tbl o = none) c)
    (ρ : Env Γ) (hF : compFitsW w enc (fun g x y => A₂ (.inr (.inr g)) x y) c ρ) :
    compFitsW w enc A₂ (liftC I Emb tbl stbl c) ρ := by
  induction c with
  | ret e =>
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e hp]; exact hF
  | sample s e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      dsimp only [liftC]; split_ifs with hs
      · simp only [hq, ↓reduceIte, compFitsW]
        exact ⟨hF.1, fun y hy => hF.2 y (hSamp s hs (e.eval ρ) y hy)⟩
      · simp only [hq, ↓reduceIte, compFitsW]; exact hF
  | query g e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      simp only [liftC, hq, ↓reduceIte, compFitsW]; exact hF
  | bind c _ ihc ihk =>
      exact ⟨ihc hp.1 ρ hF.1, fun x hx =>
        let hx' := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp c hp.1 ρ x hx
        ⟨(hF.2 x hx').1, ihk hp.2 (.cons x ρ) (hF.2 x hx').2⟩⟩
  | ite b _ _ ihc ihd =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b hp.1
      simp only [liftC, hq, ↓reduceIte, compFitsW]
      refine ⟨hF.1, ?_⟩; have h2 := hF.2; split_ifs at h2 ⊢
      · exact ihc hp.2.1 ρ h2
      · exact ihd hp.2.2 ρ h2
  | caseOpt e _ _ ihn ihs =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compFitsW]
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | none => have h2 := hF.2; rw [he] at h2; exact ihn hp.2.1 ρ h2
      | some x => have h2 := hF.2; rw [he] at h2; exact ihs hp.2.2 (.cons x ρ) h2
  | caseSum e _ _ ihl ihr =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compFitsW]
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | inl x => have h2 := hF.2; rw [he] at h2; exact ihl hp.2.1 (.cons x ρ) h2
      | inr y => have h2 := hF.2; rw [he] at h2; exact ihr hp.2.2 (.cons y ρ) h2
  | iter _ e body ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compFitsW]
      refine ⟨hF.1, hF.2.1, fun k hk a ha => ?_⟩
      have ha' : a ∈ gsupp I (fun g x y => A₂ (.inr (.inr g)) x y)
          (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)) := by
        have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp (.iter k e body) hp ρ a
        simp only [liftC, hq, ↓reduceIte, wireEval] at h; exact h ha
      exact ⟨(hF.2.2 k hk a ha').1, ih hp.2 (.cons a ρ) (hF.2.2 k hk a ha').2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      simp only [liftC, hq, ↓reduceIte, compFitsW]
      exact ⟨hF.1, hF.2.1, fun x hx => ih hp.2 (.cons x ρ) (hF.2.2 x hx)⟩
  | consumeFirstM _ l _ mk ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl mk hp.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, compFitsW]
      exact ⟨hF.1, hF.2.1, fun x hx => ⟨ih hp.2.1 (.cons x ρ) (hF.2.2 x hx).1, (hF.2.2 x hx).2⟩⟩
  | foldM _ l z f ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z hp.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, compFitsW]
      refine ⟨hF.1, hF.2.1, hF.2.2.1, fun k hk x hx acc hacc => ?_⟩
      have hacc' : acc ∈ gsupp I (fun g x y => A₂ (.inr (.inr g)) x y)
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp
          (.foldM k (.take (.nat k) l) z f) ⟨⟨trivial, hp.1⟩, hp.2.1, hp.2.2⟩ ρ acc
        have hqt : qFree tbl (.take (.nat k) l) = true := by simp [qFree, hql]
        simp only [liftC, hqt, hqz, Bool.and_self, ↓reduceIte, wireEval, Expr.eval,
          List.take_take, min_self] at h
        exact h hacc
      exact ⟨(hF.2.2.2 k hk x hx acc hacc').1,
        ih hp.2.2 (.cons x (.cons acc ρ)) (hF.2.2.2 k hk x hx acc hacc').2⟩

theorem liftCUntabledPipe_compQFit {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₂ : AnsPred (withOpQ I Emb tbl stbl)) (hSamp : SampTblSuppOK I Emb tbl stbl A₂)
    (Q₂ : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop)
    (hQDomSamp : ∀ (s : I.smp.Samp) (hs : (stbl s).isSome = true) (x : (I.smp.sDom s).denote),
      Q₂ (.inr (.inl ⟨s, hs⟩)) x)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hp : CompOps (fun o => tbl o = none) c)
    (ρ : Env Γ) (hQ : compQFit (fun g x y => A₂ (.inr (.inr g)) x y) (fun g x => Q₂ (.inr (.inr g)) x) c ρ) :
    compQFit A₂ Q₂ (liftC I Emb tbl stbl c) ρ := by
  induction c with
  | ret e =>
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e hp]; trivial
  | sample s e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      dsimp only [liftC]; split_ifs with hs
      · simp only [hq, ↓reduceIte, compQFit]; exact hQDomSamp s hs (e.eval ρ)
      · simp only [hq, ↓reduceIte, compQFit]
  | query g e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      simp only [liftC, hq, ↓reduceIte, compQFit]; exact hQ
  | bind c _ ihc ihk =>
      exact ⟨ihc hp.1 ρ hQ.1, fun x hx =>
        ihk hp.2 (.cons x ρ) (hQ.2 x (gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp c hp.1 ρ x hx))⟩
  | ite b _ _ ihc ihd =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b hp.1
      simp only [liftC, hq, ↓reduceIte, compQFit]
      dsimp only [compQFit] at hQ
      split_ifs at hQ ⊢ <;> [exact ihc hp.2.1 ρ hQ; exact ihd hp.2.2 ρ hQ]
  | caseOpt e _ _ ihn ihs =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compQFit]
      dsimp only [compQFit] at hQ
      cases he : e.eval ρ with
      | none => rw [he] at hQ; exact ihn hp.2.1 ρ hQ
      | some x => rw [he] at hQ; exact ihs hp.2.2 (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compQFit]
      dsimp only [compQFit] at hQ
      cases he : e.eval ρ with
      | inl x => rw [he] at hQ; exact ihl hp.2.1 (.cons x ρ) hQ
      | inr y => rw [he] at hQ; exact ihr hp.2.2 (.cons y ρ) hQ
  | iter _ e body ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, compQFit]
      intro k hk a ha
      have ha' : a ∈ gsupp I (fun g x y => A₂ (.inr (.inr g)) x y)
          (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)) := by
        have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp (.iter k e body) hp ρ a
        simp only [liftC, hq, ↓reduceIte, wireEval] at h; exact h ha
      exact ih hp.2 (.cons a ρ) (hQ k hk a ha')
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      simp only [liftC, hq, ↓reduceIte, compQFit]
      exact fun x hx => ih hp.2 (.cons x ρ) (hQ x hx)
  | consumeFirstM _ l _ mk ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl mk hp.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, compQFit]
      exact fun x hx => ih hp.2.1 (.cons x ρ) (hQ x hx)
  | foldM _ l z f ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z hp.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, compQFit]
      intro k hk x hx acc hacc
      have hacc' : acc ∈ gsupp I (fun g x y => A₂ (.inr (.inr g)) x y)
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp
          (.foldM k (.take (.nat k) l) z f) ⟨⟨trivial, hp.1⟩, hp.2.1, hp.2.2⟩ ρ acc
        have hqt : qFree tbl (.take (.nat k) l) = true := by simp [qFree, hql]
        simp only [liftC, hqt, hqz, Bool.and_self, ↓reduceIte, wireEval, Expr.eval,
          List.take_take, min_self] at h
        exact h hacc
      exact ih hp.2.2 (.cons x (.cons acc ρ)) (hQ k hk x hx acc hacc')

theorem liftCUntabledPipe_dynX {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₂ : AnsPred (withOpQ I Emb tbl stbl)) (hSamp : SampTblSuppOK I Emb tbl stbl A₂)
    (hfin₁ : GsuppFiniteAll I (fun g x y => A₂ (.inr (.inr g)) x y))
    (W₂ : SiteD O (withOpQ I Emb tbl stbl))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hp : CompOps (fun o => tbl o = none) c)
    (ρ : Env Γ) :
    dynX A₂ W₂ (liftC I Emb tbl stbl c) ρ ≤
      dynX (fun g x y => A₂ (.inr (.inr g)) x y)
        ⟨W₂.f,
         fun s x => if h : (stbl s).isSome = true then W₂.q (.inr (.inl ⟨s, h⟩)) x else W₂.s s x,
         fun g x => W₂.q (.inr (.inr g)) x⟩ c ρ := by
  let A₁ : AnsPred I := fun g x y => A₂ (.inr (.inr g)) x y
  let W₁ : SiteD O I :=
    ⟨W₂.f,
     fun s x => if h : (stbl s).isSome = true then W₂.q (.inr (.inl ⟨s, h⟩)) x else W₂.s s x,
     fun g x => W₂.q (.inr (.inr g)) x⟩
  induction c with
  | ret e =>
      rw [liftC, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.liftE_eq_ret_of_exprOps
        Emb tbl stbl e hp]; exact le_rfl
  | sample s e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      dsimp only [liftC]; split_ifs with hs
      · simp only [hq, ↓reduceIte, dynX, hs, ↓reduceDIte]; exact le_rfl
      · simp only [hq, ↓reduceIte, dynX, hs]; exact le_rfl
  | query g e =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp
      simp only [liftC, hq, ↓reduceIte, dynX]; exact le_rfl
  | bind c k ihc ihk =>
      dsimp only [liftC, dynX]
      refine Nat.add_le_add (ihc hp.1 ρ) (sSup_nat_mono ?_ ((hfin₁ (wireEval c ρ)).image _).bddAbove)
      rintro v ⟨x, hx, rfl⟩
      exact ⟨dynX A₁ W₁ k (.cons x ρ),
        ⟨x, gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp c hp.1 ρ x hx, rfl⟩,
        ihk hp.2 (.cons x ρ)⟩
  | ite b _ _ ihc ihd =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl b hp.1
      simp only [liftC, hq, ↓reduceIte, dynX]
      split_ifs
      · exact Nat.add_le_add_left (ihc hp.2.1 ρ) _
      · exact Nat.add_le_add_left (ihd hp.2.2 ρ) _
  | caseOpt e _ _ ihn ihs =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, dynX]
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (ihn hp.2.1 ρ) _
      | some x => exact Nat.add_le_add_left (ihs hp.2.2 (.cons x ρ)) _
  | caseSum e _ _ ihl ihr =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, dynX]
      cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (ihl hp.2.1 (.cons x ρ)) _
      | inr y => exact Nat.add_le_add_left (ihr hp.2.2 (.cons y ρ)) _
  | iter n e body ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl e hp.1
      simp only [liftC, hq, ↓reduceIte, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, a, ha, rfl⟩
        have ha' : a ∈ gsupp I A₁
            (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)) := by
          have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp (.iter k e body) hp ρ a
          simp only [liftC, hq, ↓reduceIte, wireEval] at h; exact h ha
        exact ⟨dynX A₁ W₁ body (.cons a ρ), ⟨k, hk, a, ha', rfl⟩, ih hp.2 (.cons a ρ)⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin₁ (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A₁ W₁ body (.cons a ρ))) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      have hq := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      simp only [liftC, hq, ↓reduceIte, dynX]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => ih hp.2 (.cons x ρ)) _
  | consumeFirstM K l _ mk ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqm := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl mk hp.2.2
      simp only [liftC, hql, hqm, Bool.and_self, ↓reduceIte, dynX]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => Nat.add_le_add_right (ih hp.2.1 (.cons x ρ)) _) _
  | foldM K l z f ih =>
      have hql := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl l hp.1
      have hqz := Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.qFree_of_exprOps tbl z hp.2.1
      simp only [liftC, hql, hqz, Bool.and_self, ↓reduceIte, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have hacc' : acc ∈ gsupp I A₁
            (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := by
          have h := gsupp_liftC_untabled_sub I Emb tbl stbl A₂ hSamp
            (.foldM k (.take (.nat k) l) z f) ⟨⟨trivial, hp.1⟩, hp.2.1, hp.2.2⟩ ρ acc
          have hqt : qFree tbl (.take (.nat k) l) = true := by simp [qFree, hql]
          simp only [liftC, hqt, hqz, Bool.and_self, ↓reduceIte, wireEval, Expr.eval,
            List.take_take, min_self] at h
          exact h hacc
        exact ⟨dynX A₁ W₁ f (.cons x (.cons acc ρ)),
          ⟨k, hk, x, hx, acc, hacc', rfl⟩, ih hp.2.2 (.cons x (.cons acc ρ))⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin₁ (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX A₁ W₁ f (.cons x (.cons acc ρ)))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

/-- **`liftC` pipeline bundle on untabled ops** (supports arbitrary `stbl`, including Session
`ptStbl` turning `.sample (.base .pt)` into a query, and all 13 `Comp` constructors). -/
@[expose] def liftCUntabledPipe {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hSamp : ∀ A₂ : AnsPred (withOpQ I Emb tbl stbl), SampTblSuppOK I Emb tbl stbl A₂)
    (hQDomSamp : ∀ (Q₂ : ∀ g : (withOpQ I Emb tbl stbl).Tag, ((withOpQ I Emb tbl stbl).dom g).denote → Prop)
      (s : I.smp.Samp) (hs : (stbl s).isSome = true) (x : (I.smp.sDom s).denote),
      Q₂ (.inr (.inl ⟨s, hs⟩)) x)
    (hfin : ∀ A₁ : AnsPred I, GsuppFiniteAll I A₁) :
    PipeBundle S S O O I (withOpQ I Emb tbl stbl) where
  Pre c := CompOps (fun o => tbl o = none) c
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := liftC I Emb tbl stbl c
  pullAns A₂ g x y := A₂ (.inr (.inr g)) x y
  pullQDom Q₂ g x := Q₂ (.inr (.inr g)) x
  pullSiteD W₂ :=
    ⟨W₂.f,
     fun s x => if h : (stbl s).isSome = true then W₂.q (.inr (.inl ⟨s, h⟩)) x else W₂.s s x,
     fun g x => W₂.q (.inr (.inr g)) x⟩
  pullAst := pullSpecLiftUntabled I Emb tbl stbl
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt₂ _ g := wt₂ (.inr (.inr g))
  pullSWt wt₂ ws₂ s := if h : (stbl s).isSome = true then wt₂ (.inr (.inl ⟨s, h⟩)) else ws₂ s
  envFitsW_transport hEnc _ hEnv := hEnc ▸ hEnv
  gsupp_transport A₂ c hp ρ y hy := ⟨y, gsupp_liftC_untabled_sub I Emb tbl stbl A₂ (hSamp A₂) c hp ρ y hy, rfl⟩
  compFitsW_transport hEnc A₂ c hp ρ _ hF _ :=
    hEnc ▸ liftCUntabledPipe_compFitsW I Emb tbl stbl A₂ (hSamp A₂) c hp ρ hF
  compQFit_transport A₂ Q₂ c hp ρ hQ :=
    liftCUntabledPipe_compQFit I Emb tbl stbl A₂ (hSamp A₂) Q₂ (hQDomSamp Q₂) c hp ρ hQ
  dynX_transport A₂ W₂ c hp ρ :=
    liftCUntabledPipe_dynX I Emb tbl stbl A₂ (hSamp A₂) (hfin _) W₂ c hp ρ
  astCompM_transport sp c hp := le_of_eq (astCompM_liftC_untabled I Emb tbl stbl sp c hp)
  cDepth_transport c hp := by rw [cDepth_liftC_untabled I Emb tbl stbl c hp]; omega
  queries_transport wt₂ ws₂ c hp := le_of_eq (queries_liftC_untabled I Emb tbl stbl wt₂ ws₂ c hp)

/-! ### 4.2 `dropSamplePtPipe` (`withAtomicSmp J → withBaseSmp J`, all 13 `Comp` constructors) -/

@[expose] def pullSampBase {Pt : Type} [SampleableType Pt]
    {α : Type} (f : _root_.ReductionDsl.UniformSamplerTag _root_.ReductionDsl.AtomicBaseUnif → α)
    (dflt : α) :
    _root_.ReductionDsl.UniformSamplerTag _root_.ReductionDsl.AtomicUnifBase → α
  | .bool => f .bool
  | .index n => f (.index n)
  | .base .bv128 => f (.base .bv128)
  | .base .bv256 => f (.base .bv256)
  | .base .bv512 => f (.base .bv512)
  | .base .pt => dflt

@[expose] def pullSampWBase {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (sW : (s : (withBaseSmp J).smp.Samp) → ((withBaseSmp J).smp.sDom s).denote → ℕ) :
    (s : (withAtomicSmp J).smp.Samp) → ((withAtomicSmp J).smp.sDom s).denote → ℕ
  | .bool, x => sW .bool x
  | .index n, x => sW (.index n) x
  | .base .bv128, x => sW (.base .bv128) x
  | .base .bv256, x => sW (.base .bv256) x
  | .base .bv512, x => sW (.base .bv512) x
  | .base .pt, _ => 0

theorem wireEval_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ),
      wireEval (dropSamplePtC c h) ρ = wireEval c ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch h]
  | _, _, .bind c k, h, ρ => by
      simp only [dropSamplePtC, wireEval, wireEval_dropSamplePtC c _ ρ]
      exact bind_congr fun x => wireEval_dropSamplePtC k _ (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [dropSamplePtC, wireEval]
      split_ifs <;> [exact wireEval_dropSamplePtC c _ ρ; exact wireEval_dropSamplePtC d _ ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [dropSamplePtC, wireEval]; cases e.eval ρ with
      | none => exact wireEval_dropSamplePtC n _ ρ
      | some x => exact wireEval_dropSamplePtC s _ (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [dropSamplePtC, wireEval]; cases e.eval ρ with
      | inl x => exact wireEval_dropSamplePtC l _ (.cons x ρ)
      | inr y => exact wireEval_dropSamplePtC r _ (.cons y ρ)
  | _, _, .iter _ _ body, h, ρ | _, _, .findM _ _ body, h, ρ
  | _, _, .anyM _ _ body, h, ρ | _, _, .mapM _ _ body, h, ρ
  | _, _, .consumeFirstM _ _ body _, h, ρ => by
      have hb : (fun x => wireEval (dropSamplePtC body h) (.cons x ρ)) =
          fun x => wireEval body (.cons x ρ) := funext fun x => wireEval_dropSamplePtC body h (.cons x ρ)
      simp only [dropSamplePtC, wireEval, hb]; rfl
  | _, _, .foldM _ _ _ f, h, ρ => by
      have hf : (fun x acc => wireEval (dropSamplePtC f h) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_dropSamplePtC f h (.cons x (.cons acc ρ))
      simp only [dropSamplePtC, wireEval, hf]; rfl

theorem astExprM_pullDropPt {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (sp : AstCostSpec (atomicSig ℓ Pt) O (withBaseSmp J)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      astExprM sp e =
      astExprM (I := withAtomicSmp J) { sp with cSample := pullSampBase (Pt := Pt) sp.cSample 0 } e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [astExprM]; rw [astExprM_pullDropPt sp a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by dsimp only [astExprM]; rw [astExprM_pullDropPt sp a, astExprM_pullDropPt sp b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM]
      rw [astExprM_pullDropPt sp a, astExprM_pullDropPt sp b, astExprM_pullDropPt sp c]

theorem gsupp_withBaseSmp_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred (withBaseSmp J)) {α : Type}
    (oa₁ : OracleComp (unifSpec + wireSpec (withBaseSmp J)) α)
    (oa₂ : OracleComp (unifSpec + wireSpec (withAtomicSmp J)) α)
    (h : oa₁ = oa₂) :
    gsupp (withBaseSmp J) A oa₁ = gsupp (withAtomicSmp J) A oa₂ := by
  have hAg : Computational.Proofs.WordRAM.Compile.Interface.ansGuard (withBaseSmp J) A =
      Computational.Proofs.WordRAM.Compile.Interface.ansGuard (withAtomicSmp J) A := by
    funext t; rcases t with u | ⟨g, x⟩ <;> rfl
  have hSim : simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard (withBaseSmp J) A) oa₁ =
      simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard (withAtomicSmp J) A) oa₂ := by
    rw [hAg, h]; rfl
  unfold gsupp
  exact congrArg (fun z => {x | some x ∈ support z.run}) hSim

theorem gsupp_withBaseSmp_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred (withBaseSmp J)) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (withAtomicSmp J)) α) :
    gsupp (withBaseSmp J) A oa = gsupp (withAtomicSmp J) A oa :=
  gsupp_withBaseSmp_congr J A oa oa rfl

theorem dropSamplePtPipe_compFitsW {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T)
    {w : ℕ} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (A : AnsPred (withBaseSmp J))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (hp : noSamp isSamplePt c = true) (ρ : Env Γ)
    (hF : compFitsW (I := withAtomicSmp J) w enc A c ρ) :
    compFitsW (I := withBaseSmp J) w enc A (dropSamplePtC c hp) ρ := by
  induction c with
  | ret _ | query _ _ => exact hF
  | sample s _ =>
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hF
      · exact hF
      · exact hF
      · exact hF
      · exact hF
      · exact nomatch hp
  | bind c _ ihc ihk =>
      exact ⟨ihc _ ρ hF.1, fun x hx => by
        rw [wireEval_dropSamplePtC c _ ρ, gsupp_withBaseSmp_eq J A] at hx
        exact ⟨(hF.2 x hx).1, ihk _ (.cons x ρ) (hF.2 x hx).2⟩⟩
  | ite _ _ _ ihc ihd =>
      refine ⟨hF.1, ?_⟩; have h2 := hF.2; split_ifs at h2 ⊢ <;> [exact ihc _ ρ h2; exact ihd _ ρ h2]
  | caseOpt e _ _ ihn ihs =>
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | none => have h2 := hF.2; rw [he] at h2; exact ihn _ ρ h2
      | some x => have h2 := hF.2; rw [he] at h2; exact ihs _ (.cons x ρ) h2
  | caseSum e _ _ ihl ihr =>
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | inl x => have h2 := hF.2; rw [he] at h2; exact ihl _ (.cons x ρ) h2
      | inr y => have h2 := hF.2; rw [he] at h2; exact ihr _ (.cons y ρ) h2
  | iter _ _ body ih =>
      have hbw : (fun a => wireEval (dropSamplePtC body hp) (.cons a ρ)) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_dropSamplePtC body hp (.cons a ρ)
      refine ⟨hF.1, hF.2.1, fun k hk a ha => ?_⟩
      rw [gsupp_withBaseSmp_congr J A _ _ (congrArg (fun f => _root_.ReductionDsl.iterM f k _) hbw)] at ha
      exact ⟨(hF.2.2 k hk a ha).1, ih hp (.cons a ρ) (hF.2.2 k hk a ha).2⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      exact ⟨hF.1, hF.2.1, fun x hx => ih hp (.cons x ρ) (hF.2.2 x hx)⟩
  | consumeFirstM _ _ _ _ ih =>
      exact ⟨hF.1, hF.2.1, fun x hx => ⟨ih hp (.cons x ρ) (hF.2.2 x hx).1, (hF.2.2 x hx).2⟩⟩
  | foldM _ _ _ f ih =>
      have hfw : (fun x acc => wireEval (dropSamplePtC f hp) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_dropSamplePtC f hp (.cons x (.cons acc ρ))
      refine ⟨hF.1, hF.2.1, hF.2.2.1, fun k hk x hx acc hacc => ?_⟩
      rw [gsupp_withBaseSmp_congr J A _ _ (congrArg (fun g => _root_.ReductionDsl.foldML g _ _) hfw)] at hacc
      exact ⟨(hF.2.2.2 k hk x hx acc hacc).1, ih hp (.cons x (.cons acc ρ)) (hF.2.2.2 k hk x hx acc hacc).2⟩

theorem dropSamplePtPipe_compQFit {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred (withBaseSmp J))
    (Q : ∀ g : (withBaseSmp J).Tag, ((withBaseSmp J).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (hp : noSamp isSamplePt c = true) (ρ : Env Γ)
    (hQ : compQFit (I := withAtomicSmp J) A Q c ρ) :
    compQFit (I := withBaseSmp J) A Q (dropSamplePtC c hp) ρ := by
  induction c with
  | ret _ | query _ _ => exact hQ
  | sample s _ =>
      rcases s with _ | _ | (_ | _ | _ | _) <;> [trivial; trivial; trivial; trivial; trivial; exact nomatch hp]
  | bind c _ ihc ihk =>
      exact ⟨ihc _ ρ hQ.1, fun x hx => by
        rw [wireEval_dropSamplePtC c _ ρ, gsupp_withBaseSmp_eq J A] at hx
        exact ihk _ (.cons x ρ) (hQ.2 x hx)⟩
  | ite _ _ _ ihc ihd =>
      dsimp only [dropSamplePtC, compQFit] at hQ ⊢; split_ifs at hQ ⊢ <;> [exact ihc _ ρ hQ; exact ihd _ ρ hQ]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [dropSamplePtC, compQFit] at hQ ⊢; cases he : e.eval ρ with
      | none => rw [he] at hQ; exact ihn _ ρ hQ
      | some x => rw [he] at hQ; exact ihs _ (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      dsimp only [dropSamplePtC, compQFit] at hQ ⊢; cases he : e.eval ρ with
      | inl x => rw [he] at hQ; exact ihl _ (.cons x ρ) hQ
      | inr y => rw [he] at hQ; exact ihr _ (.cons y ρ) hQ
  | iter _ _ body ih =>
      have hbw : (fun a => wireEval (dropSamplePtC body hp) (.cons a ρ)) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_dropSamplePtC body hp (.cons a ρ)
      intro k hk a ha
      rw [gsupp_withBaseSmp_congr J A _ _ (congrArg (fun f => _root_.ReductionDsl.iterM f k _) hbw)] at ha
      exact ih hp (.cons a ρ) (hQ k hk a ha)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      exact fun x hx => ih hp (.cons x ρ) (hQ x hx)
  | foldM _ _ _ f ih =>
      have hfw : (fun x acc => wireEval (dropSamplePtC f hp) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_dropSamplePtC f hp (.cons x (.cons acc ρ))
      intro k hk x hx acc hacc
      rw [gsupp_withBaseSmp_congr J A _ _ (congrArg (fun g => _root_.ReductionDsl.foldML g _ _) hfw)] at hacc
      exact ih hp (.cons x (.cons acc ρ)) (hQ k hk x hx acc hacc)

theorem dropSamplePtPipe_dynX {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T)
    (A : AnsPred (withBaseSmp J))
    (W : SiteD O (withBaseSmp J))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (hp : noSamp isSamplePt c = true) (ρ : Env Γ) :
    dynX (I := withBaseSmp J) A W (dropSamplePtC c hp) ρ ≤
      dynX (I := withAtomicSmp J) A ⟨W.f, pullSampWBase (J := J) W.s, W.q⟩ c ρ :=
  le_of_eq (by
    induction c with
    | ret _ | query _ _ => rfl
    | sample s _ =>
        rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch hp]
    | bind c _ ihc ihk =>
        dsimp only [dropSamplePtC, dynX]
        rw [ihc _ ρ, wireEval_dropSamplePtC c _ ρ, gsupp_withBaseSmp_eq J A]
        congr 1; congr 1; ext v; simp only [Set.mem_image]
        exact exists_congr fun x => and_congr_right fun _ => by rw [ihk _ (.cons x ρ)]
    | ite _ _ _ ihc ihd =>
        dsimp only [dropSamplePtC, dynX]; split_ifs <;> [exact congrArg _ (ihc _ ρ); exact congrArg _ (ihd _ ρ)]
    | caseOpt e _ _ ihn ihs =>
        dsimp only [dropSamplePtC, dynX]; cases e.eval ρ with
        | none => exact congrArg _ (ihn _ ρ)
        | some x => exact congrArg _ (ihs _ (.cons x ρ))
    | caseSum e _ _ ihl ihr =>
        dsimp only [dropSamplePtC, dynX]; cases e.eval ρ with
        | inl x => exact congrArg _ (ihl _ (.cons x ρ))
        | inr y => exact congrArg _ (ihr _ (.cons y ρ))
    | iter _ _ body ih =>
        have hbw : (fun a => wireEval (dropSamplePtC body hp) (.cons a ρ)) =
            fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_dropSamplePtC body hp (.cons a ρ)
        dsimp only [dropSamplePtC, dynX]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun a =>
          and_congr
            (Iff.of_eq (congrArg (a ∈ ·) (gsupp_withBaseSmp_congr J A _ _
              (congrArg (fun f => _root_.ReductionDsl.iterM f k _) hbw))))
            (by rw [ih hp (.cons a ρ)])
    | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
        dsimp only [dropSamplePtC, dynX]; congr 1
        refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact ih hp (.cons x ρ)
    | consumeFirstM _ _ _ _ ih =>
        dsimp only [dropSamplePtC, dynX]; congr 1
        refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact congrArg (· + _) (ih hp (.cons x ρ))
    | foldM _ _ _ f ih =>
        have hfw : (fun x acc => wireEval (dropSamplePtC f hp) (.cons x (.cons acc ρ))) =
            fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
          funext fun x => funext fun acc => wireEval_dropSamplePtC f hp (.cons x (.cons acc ρ))
        dsimp only [dropSamplePtC, dynX]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
          and_congr_right fun _ => exists_congr fun acc =>
            and_congr
              (Iff.of_eq (congrArg (acc ∈ ·) (gsupp_withBaseSmp_congr J A _ _
                (congrArg (fun g => _root_.ReductionDsl.foldML g _ _) hfw))))
              (by rw [ih hp (.cons x (.cons acc ρ))]))

/-- **`dropSamplePtC` pipeline bundle** (`LiftCompileSessPt.dropSamplePtC`, all 13 `Comp` constructors). -/
@[expose] def dropSamplePtPipe {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} (J : Iface (atomicSig ℓ Pt) T) :
    PipeBundle (atomicSig ℓ Pt) (atomicSig ℓ Pt) O O (withAtomicSmp J) (withBaseSmp J) where
  Pre c := noSamp isSamplePt c = true
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c hp := dropSamplePtC c hp
  pullAns := _root_.id
  pullQDom := _root_.id
  pullSiteD W := ⟨W.f, pullSampWBase (J := J) W.s, W.q⟩
  pullAst sp := { sp with cSample := pullSampBase (Pt := Pt) sp.cSample 0 }
  EncRel _ enc₁ enc₂ := enc₁ = enc₂
  depthMul := 1
  depthAdd := 0
  pullQWt wt _ := wt
  pullSWt _ ws := pullSampBase (Pt := Pt) ws 0
  envFitsW_transport hEnc _ hEnv := hEnc ▸ hEnv
  gsupp_transport A c hp ρ y hy := ⟨y, by
    dsimp only [_root_.id] at hy ⊢
    rw [wireEval_dropSamplePtC c hp ρ, gsupp_withBaseSmp_eq J A] at hy; exact hy, rfl⟩
  compFitsW_transport hEnc A c hp ρ _ hF _ := hEnc ▸ dropSamplePtPipe_compFitsW J A c hp ρ hF
  compQFit_transport A Q c hp ρ hQ := dropSamplePtPipe_compQFit J A Q c hp ρ hQ
  dynX_transport A W c hp ρ := dropSamplePtPipe_dynX J A W c hp ρ
  astCompM_transport sp c hp := le_of_eq (by
    induction c with
    | ret e | query _ e => simp only [dropSamplePtC, astCompM, astExprM_pullDropPt sp e]
    | sample s e =>
        rcases s with _ | _ | (_ | _ | _ | _)
        · simp only [dropSamplePtC, dropSamplePtSamp, astCompM, pullSampBase, astExprM_pullDropPt sp e]
        · simp only [dropSamplePtC, dropSamplePtSamp, astCompM, pullSampBase, astExprM_pullDropPt sp e]
        · simp only [dropSamplePtC, dropSamplePtSamp, astCompM, pullSampBase, astExprM_pullDropPt sp e]
        · simp only [dropSamplePtC, dropSamplePtSamp, astCompM, pullSampBase, astExprM_pullDropPt sp e]
        · simp only [dropSamplePtC, dropSamplePtSamp, astCompM, pullSampBase, astExprM_pullDropPt sp e]
        · exact nomatch hp
    | bind _ _ ih1 ih2 => simp only [dropSamplePtC, astCompM, ih1, ih2]
    | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
        simp only [dropSamplePtC, astCompM, astExprM_pullDropPt sp b, ih1, ih2]
    | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
        dsimp only [dropSamplePtC, astCompM]; rw [astExprM_pullDropPt sp e, ih hp]
    | consumeFirstM _ l _ m ih =>
        dsimp only [dropSamplePtC, astCompM]
        rw [astExprM_pullDropPt sp l, astExprM_pullDropPt sp m, ih hp]
    | foldM _ l z _ ih =>
        dsimp only [dropSamplePtC, astCompM]
        rw [astExprM_pullDropPt sp l, astExprM_pullDropPt sp z, ih hp])
  cDepth_transport c hp := by
    have h : cDepth (dropSamplePtC c hp) = cDepth c := by
      induction c with
      | ret _ | query _ _ => rfl
      | sample s _ =>
          rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch hp]
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          simp only [dropSamplePtC, cDepth, ih1, ih2]
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
          dsimp only [dropSamplePtC, cDepth]; rw [ih hp]
    omega
  queries_transport wt ws c hp := le_of_eq (by
    induction c with
    | ret _ | query _ _ => rfl
    | sample s _ =>
        rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch hp]
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [dropSamplePtC, Comp.queries, ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        dsimp only [dropSamplePtC, Comp.queries]; rw [ih hp])

/-! ### 4.3 `elimDynPipe` (`DynIdBase.elimDynComp`, all 13 `Comp` constructors) -/

/-- Pull back a `SiteD O I` across `elimDynComp L` by evaluating the `DynIdOp` expansion work. -/
@[expose] def elimDynPullSiteD {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) (W : SiteD O I) : SiteD (dynExtOps O) I where
  f o x := match o with
    | .inl o' => W.f o' x
    | .inr (.idKey _) => 0
    | .inr (.lIds66 odd) =>
        exprWork W.f (lidsRhsExpr L odd []) (.cons () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
  s := W.s
  q := W.q

/-- Pull back an `AstCostSpec` across `elimDynComp L`. -/
@[expose] def elimDynPullAst {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sp : AstCostSpec (atomicSig ℓ Pt) O I) : AstCostSpec (atomicSig ℓ Pt) (dynExtOps O) I :=
  { sp with
    cOp := fun o => match o with
      | .inl o' => sp.cOp o'
      | .inr (.idKey isB) => sp.cLetE + (if isB then sp.cSnd else sp.cFst) + sp.cVar
      | .inr (.lIds66 odd) => sp.cLetE + astExprM sp (lidsRhsExpr L odd []) }

/-- Per-`PureOpLift` invariants needed for `elimDynPipe` (satisfied by `pureOpLiftSession`,
`pureOpLiftFig8`, `pureOpLiftFs`). -/
structure ElimDynPipeSpec {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey) : Prop where
  lids_ast : ∀ (sp : AstCostSpec (atomicSig ℓ Pt) O I) (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))),
    astExprM sp (lidsRhsExpr L odd Γ) = astExprM sp (lidsRhsExpr L odd [])
  lids_depth : ∀ (odd : Bool) (Γ : List (Ty (atomicSig ℓ Pt))),
    eDepth (lidsRhsExpr L odd Γ) = eDepth (lidsRhsExpr L odd [])
  lids_work : ∀ (opW : (o : O.Op) → (O.dom o).denote → ℕ) (odd : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
    exprWork opW (lidsRhsExpr L odd Γ) (.cons () (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) =
    exprWork opW (lidsRhsExpr L odd []) (.cons () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
  lids_eval : ∀ (odd : Bool) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
    (lidsRhsExpr L odd Γ).eval (.cons () (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) =
      (dynExtOps O).eval (.inr (.lIds66 odd)) ()
  idKey_eval : ∀ (isB : Bool),
    (if isB then idB else idA) = (dynExtOps O).eval (.inr (.idKey isB)) ()
  lids_fits : ∀ (w : ℕ) (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (odd : Bool) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
    RAMWordWindow w →
    exprFitsW w enc (lidsRhsExpr L odd Γ)
      (.cons () (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))
  ids_fits : ∀ (w : ℕ) (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool),
    RAMWordWindow w → ValFitsW w enc (IdsT ℓ Pt) (idA, idB)

theorem elimDynExpr_eval_spec {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {L : PureOpLift ℓ Pt O} {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) = e.eval ρ
  | _, _, .var v, ρ =>
      Computational.Proofs.WordRAM.Session.DynIdBase.appendEnv_get_wkBotVar ρ _ v
  | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op (Sum.inl o) a, ρ => congrArg (O.eval o) (elimDynExpr_eval_spec hs a ρ)
  | Γ, _, .op (Sum.inr (.idKey isB)) a, ρ => by
      dsimp only [elimDynExpr, Expr.eval]
      have hbot := Computational.Proofs.WordRAM.Session.DynIdBase.appendEnv_get_botVar
        (u := IdsT ℓ Pt) ρ (idA, idB)
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, hbot]
        exact hs.idKey_eval false
      · simp only [↓reduceIte, Expr.eval, Env.get, hbot]
        exact hs.idKey_eval true
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a, ρ => by
      dsimp only [elimDynExpr, Expr.eval]
      exact hs.lids_eval odd ρ
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs a ρ]
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs a ρ, elimDynExpr_eval_spec hs b ρ]
  | _, _, .letE a b, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs a ρ]
      exact elimDynExpr_eval_spec hs b (.cons (a.eval ρ) ρ)
  | _, _, .ite c a b, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs c ρ,
        elimDynExpr_eval_spec hs a ρ, elimDynExpr_eval_spec hs b ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs e ρ]
      cases e.eval ρ with
      | none => exact elimDynExpr_eval_spec hs n ρ
      | some x => exact elimDynExpr_eval_spec hs s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs e ρ]
      cases e.eval ρ with
      | inl x => exact elimDynExpr_eval_spec hs l (.cons x ρ)
      | inr y => exact elimDynExpr_eval_spec hs r (.cons y ρ)
  | _, _, .findB _ l p, ρ | _, _, .anyB _ l p, ρ | _, _, .mapB _ l p, ρ => by
      have hp : (fun x => (elimDynExpr L p).eval (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun x => p.eval (.cons x ρ) := funext fun x => elimDynExpr_eval_spec hs p (.cons x ρ)
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs l ρ, hp]
  | _, _, .foldrB _ l z f, ρ => by
      have hf : (fun x acc => (elimDynExpr L f).eval (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => f.eval (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => elimDynExpr_eval_spec hs f (.cons x (.cons acc ρ))
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs l ρ, elimDynExpr_eval_spec hs z ρ, hf]
  | _, _, .tset m i a, ρ => by
      simp only [elimDynExpr, Expr.eval, elimDynExpr_eval_spec hs m ρ,
        elimDynExpr_eval_spec hs i ρ, elimDynExpr_eval_spec hs a ρ]

theorem wireEval_elimDynComp_spec {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ),
      wireEval (elimDynComp L c) (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) =
        wireEval c ρ
  | _, _, .ret e, ρ | _, _, .sample _ e, ρ | _, _, .query _ e, ρ => by
      dsimp only [elimDynComp, wireEval]; rw [elimDynExpr_eval_spec hs e ρ]
  | _, _, .bind c k, ρ => by
      simp only [elimDynComp, wireEval, wireEval_elimDynComp_spec hs c ρ]
      exact bind_congr fun x => wireEval_elimDynComp_spec hs k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs b ρ]
      split_ifs <;> [exact wireEval_elimDynComp_spec hs c ρ; exact wireEval_elimDynComp_spec hs d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs e ρ]
      cases e.eval ρ with
      | none => exact wireEval_elimDynComp_spec hs n ρ
      | some x => exact wireEval_elimDynComp_spec hs s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs e ρ]
      cases e.eval ρ with
      | inl x => exact wireEval_elimDynComp_spec hs l (.cons x ρ)
      | inr y => exact wireEval_elimDynComp_spec hs r (.cons y ρ)
  | _, _, .iter _ e b, ρ | _, _, .findM _ e b, ρ | _, _, .anyM _ e b, ρ | _, _, .mapM _ e b, ρ => by
      have hb : (fun x => wireEval (elimDynComp L b) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun x => wireEval b (.cons x ρ) := funext fun x => wireEval_elimDynComp_spec hs b (.cons x ρ)
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs e ρ, hb]
  | _, _, .consumeFirstM _ l p m, ρ => by
      have hp : (fun x => wireEval (elimDynComp L p) (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun x => wireEval p (.cons x ρ) := funext fun x => wireEval_elimDynComp_spec hs p (.cons x ρ)
      have hm : (fun x => (elimDynExpr L m).eval (.cons x (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun x => m.eval (.cons x ρ) := funext fun x => elimDynExpr_eval_spec hs m (.cons x ρ)
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs l ρ, hp, hm]
  | _, _, .foldM _ l z f, ρ => by
      have hf : (fun x acc => wireEval (elimDynComp L f) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_elimDynComp_spec hs f (.cons x (.cons acc ρ))
      simp only [elimDynComp, wireEval, elimDynExpr_eval_spec hs l ρ, elimDynExpr_eval_spec hs z ρ, hf]

theorem exprFitsW_elimDynExpr_of {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {L : PureOpLift ℓ Pt O} {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB)
    {w : ℕ} (hWin : RAMWordWindow w)
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      exprFitsW w enc e ρ →
      exprFitsW w enc (elimDynExpr L e) (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))
  | _, _, .var _, _, h | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h
  | _, _, .none, _, h | _, _, .nil, _, h => h
  | _, _, .op (Sum.inl o) a, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs a ρ]
      exact ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1, h.2.1, h.2.2⟩
  | Γ, _, .op (Sum.inr (.idKey isB)) a, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢
      refine ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1, ?_⟩
      cases isB <;> trivial
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢
      exact ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1, hs.lids_fits w enc odd ρ hWin⟩
  | _, _, .mulK _ a, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs a ρ]
      exact ⟨h.1, exprFitsW_elimDynExpr_of hs hWin a ρ h.2.1, h.2.2⟩
  | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h =>
      ⟨h.1, exprFitsW_elimDynExpr_of hs hWin a ρ h.2⟩
  | _, _, .not a, ρ, ha | _, _, .fst a, ρ, ha | _, _, .snd a, ρ, ha | _, _, .inl a, ρ, ha
  | _, _, .inr a, ρ, ha | _, _, .some a, ρ, ha | _, _, .len a, ρ, ha | _, _, .tconst a, ρ, ha =>
      exprFitsW_elimDynExpr_of hs hWin a ρ ha
  | _, _, .add a b, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢
      rw [elimDynExpr_eval_spec hs a ρ, elimDynExpr_eval_spec hs b ρ]
      exact ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1, exprFitsW_elimDynExpr_of hs hWin b ρ h.2.1, h.2.2⟩
  | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .tget a b, ρ, h =>
      ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1, exprFitsW_elimDynExpr_of hs hWin b ρ h.2⟩
  | _, _, .cons x l, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs l ρ]
      exact ⟨exprFitsW_elimDynExpr_of hs hWin x ρ h.1, exprFitsW_elimDynExpr_of hs hWin l ρ h.2.1, h.2.2⟩
  | _, _, .appendL _ a b, ρ, h =>
      ⟨h.1, exprFitsW_elimDynExpr_of hs hWin a ρ h.2.1, exprFitsW_elimDynExpr_of hs hWin b ρ h.2.2⟩
  | _, _, .letE a b, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs a ρ]
      exact ⟨exprFitsW_elimDynExpr_of hs hWin a ρ h.1,
        exprFitsW_elimDynExpr_of hs hWin b (.cons (a.eval ρ) ρ) h.2⟩
  | _, _, .ite c a b, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs c ρ]
      refine ⟨exprFitsW_elimDynExpr_of hs hWin c ρ h.1, ?_⟩
      have hab := h.2; split_ifs at hab ⊢
      · exact exprFitsW_elimDynExpr_of hs hWin a ρ hab
      · exact exprFitsW_elimDynExpr_of hs hWin b ρ hab
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs e ρ]
      refine ⟨exprFitsW_elimDynExpr_of hs hWin e ρ h.1, ?_⟩
      have hns := h.2; cases he : e.eval ρ with
      | none => rw [he] at hns; exact exprFitsW_elimDynExpr_of hs hWin n ρ hns
      | some x => rw [he] at hns; exact exprFitsW_elimDynExpr_of hs hWin s (.cons x ρ) hns
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs e ρ]
      refine ⟨exprFitsW_elimDynExpr_of hs hWin e ρ h.1, ?_⟩
      have hlr := h.2; cases he : e.eval ρ with
      | inl x => rw [he] at hlr; exact exprFitsW_elimDynExpr_of hs hWin l (.cons x ρ) hlr
      | inr y => rw [he] at hlr; exact exprFitsW_elimDynExpr_of hs hWin r (.cons y ρ) hlr
  | _, _, .findB _ l p, ρ, h | _, _, .anyB _ l p, ρ, h
  | _, _, .mapB _ l p, ρ, h => by
      dsimp only [elimDynExpr, exprFitsW] at h ⊢; rw [elimDynExpr_eval_spec hs l ρ]
      exact ⟨h.1, exprFitsW_elimDynExpr_of hs hWin l ρ h.2.1,
        fun x hx => exprFitsW_elimDynExpr_of hs hWin p (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, .foldrB _ l z f, ρ, h => by
      have hfev : (fun x acc => (elimDynExpr L f).eval (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => f.eval (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => elimDynExpr_eval_spec hs f (.cons x (.cons acc ρ))
      dsimp only [elimDynExpr, exprFitsW] at h ⊢
      rw [elimDynExpr_eval_spec hs l ρ, elimDynExpr_eval_spec hs z ρ, hfev]
      exact ⟨h.1, exprFitsW_elimDynExpr_of hs hWin l ρ h.2.1, exprFitsW_elimDynExpr_of hs hWin z ρ h.2.2.1,
        fun j x hxj => exprFitsW_elimDynExpr_of hs hWin f (.cons x (.cons _ ρ)) (h.2.2.2 j x hxj)⟩
  | _, _, .tset m i a, ρ, h =>
      ⟨exprFitsW_elimDynExpr_of hs hWin m ρ h.1,
       exprFitsW_elimDynExpr_of hs hWin i ρ h.2.1,
       exprFitsW_elimDynExpr_of hs hWin a ρ h.2.2⟩

theorem exprWork_elimDynExpr_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {L : PureOpLift ℓ Pt O} {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB)
    (opW : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ),
      exprWork opW (elimDynExpr L e) (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) =
      exprWork (fun (o : (dynExtOps O).Op) x => match o, x with
        | Sum.inl o', x => opW o' x
        | Sum.inr (.idKey _), _ => 0
        | Sum.inr (.lIds66 odd), _ =>
            exprWork opW (lidsRhsExpr L odd []) (.cons () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op (Sum.inl o) a, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [elimDynExpr_eval_spec hs a ρ, exprWork_elimDynExpr_eq hs opW a ρ]
  | Γ, _, .op (Sum.inr (.idKey isB)) a, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [exprWork_elimDynExpr_eq hs opW a ρ]
      cases isB <;> rfl
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a, ρ => by
      dsimp only [elimDynExpr, exprWork]
      have hLids : exprWork opW (lidsRhsExpr L odd Γ)
          (.cons ((elimDynExpr L a).eval (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))
            (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) =
          exprWork opW (lidsRhsExpr L odd []) (.cons () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) :=
        hs.lids_work opW odd ρ
      exact congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW a ρ) hLids
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprWork_elimDynExpr_eq hs opW a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW a ρ) (exprWork_elimDynExpr_eq hs opW b ρ)
  | _, _, .letE a b, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [elimDynExpr_eval_spec hs a ρ]
      exact congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW a ρ)
        (exprWork_elimDynExpr_eq hs opW b (.cons (a.eval ρ) ρ))
  | _, _, .ite c a b, ρ =>
      congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW c ρ)
        (congrArg₂ max (exprWork_elimDynExpr_eq hs opW a ρ) (exprWork_elimDynExpr_eq hs opW b ρ))
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [elimDynExpr_eval_spec hs e ρ]
      refine congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW e ρ) ?_
      cases e.eval ρ with
      | none => exact exprWork_elimDynExpr_eq hs opW n ρ
      | some x => exact exprWork_elimDynExpr_eq hs opW s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [elimDynExpr_eval_spec hs e ρ]
      refine congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW e ρ) ?_
      cases e.eval ρ with
      | inl x => exact exprWork_elimDynExpr_eq hs opW l (.cons x ρ)
      | inr y => exact exprWork_elimDynExpr_eq hs opW r (.cons y ρ)
  | _, _, .findB _ l p, ρ | _, _, .anyB _ l p, ρ | _, _, .mapB _ l p, ρ => by
      dsimp only [elimDynExpr, exprWork]; rw [elimDynExpr_eval_spec hs l ρ]
      refine congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW l ρ) ?_
      unfold loopX; congr 1; exact List.map_congr_left fun x _ => exprWork_elimDynExpr_eq hs opW p (.cons x ρ)
  | _, _, .foldrB _ l z f, ρ => by
      have hfev : (fun x acc => (elimDynExpr L f).eval (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => f.eval (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => elimDynExpr_eval_spec hs f (.cons x (.cons acc ρ))
      have hfw : (fun x acc => exprWork opW (elimDynExpr L f) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => exprWork _ f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => exprWork_elimDynExpr_eq hs opW f (.cons x (.cons acc ρ))
      dsimp only [elimDynExpr, exprWork]
      rw [elimDynExpr_eval_spec hs l ρ, elimDynExpr_eval_spec hs z ρ, hfev, hfw]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW l ρ)
        (exprWork_elimDynExpr_eq hs opW z ρ)) rfl
  | _, _, .tset m i a, ρ =>
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_elimDynExpr_eq hs opW m ρ) (exprWork_elimDynExpr_eq hs opW i ρ))
        (exprWork_elimDynExpr_eq hs opW a ρ)

theorem eDepth_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eDepth e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op _ _ | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _
  | _, _, .fst _ | _, _, .snd _ | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _
  | _, _, .tconst _ | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _
  | _, _, .and _ _ | _, _, .pair _ _ | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .letE _ _
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _
  | _, _, .tset _ _ _ => by dsimp only [eDepth]; omega

theorem eDepth_elimDynExpr_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {L : PureOpLift ℓ Pt O} {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB) :
    let M := max 3 (max (eDepth (lidsRhsExpr L false [])) (eDepth (lidsRhsExpr L true [])) + 1)
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      eDepth (elimDynExpr L e) ≤ M * eDepth e := by
  intro M Γ t e
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := le_max_left _ _
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => dsimp only [elimDynExpr, eDepth]; omega
  | op o a iha =>
      have hpa := eDepth_pos a
      rcases o with o' | (isB | odd)
      · dsimp only [elimDynExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
      · dsimp only [elimDynExpr, eDepth]
        cases isB <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [eDepth]; rw [Nat.mul_add, Nat.mul_one]; omega)
      · dsimp only [elimDynExpr, eDepth]
        have hM_f : eDepth (lidsRhsExpr L false []) + 1 ≤ M :=
          (Nat.add_le_add_right (le_max_left _ _) 1).trans (le_max_right _ _)
        have hM_t : eDepth (lidsRhsExpr L true []) + 1 ≤ M :=
          (Nat.add_le_add_right (le_max_right _ _) 1).trans (le_max_right _ _)
        cases odd
        · change max (eDepth (elimDynExpr L a)) (eDepth (lidsRhsExpr L false _)) + 1 ≤ M * (eDepth a + 1)
          rw [hs.lids_depth, Nat.mul_add, Nat.mul_one]; omega
        · change max (eDepth (elimDynExpr L a)) (eDepth (lidsRhsExpr L true _)) + 1 ≤ M * (eDepth a + 1)
          rw [hs.lids_depth, Nat.mul_add, Nat.mul_one]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [elimDynExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      dsimp only [elimDynExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]
      have : max (eDepth (elimDynExpr L _)) (eDepth (elimDynExpr L _)) ≤ M * max _ _ :=
        max_le (ih1.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
               (ih2.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [elimDynExpr, eDepth]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [elimDynExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]
      have h23 : max (eDepth (elimDynExpr L _)) (eDepth (elimDynExpr L _)) ≤ M * max _ _ :=
        max_le (ih2.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
               (ih3.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      have h123 : max (eDepth (elimDynExpr L _)) (max _ _) ≤ M * max _ (max _ _) :=
        max_le (ih1.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
               (h23.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [elimDynExpr, eDepth]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega

theorem astExprM_elimDynExpr_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {idA idB : IdentityKey} (hs : ElimDynPipeSpec I L idA idB)
    (sp : AstCostSpec (atomicSig ℓ Pt) O I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      astExprM sp (elimDynExpr L e) = astExprM (elimDynPullAst L sp) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl _) a => by
      dsimp only [elimDynExpr, astExprM]; rw [astExprM_elimDynExpr_eq hs sp a]; rfl
  | Γ, _, .op (Sum.inr (.idKey isB)) a => by
      dsimp only [elimDynExpr, astExprM]
      rw [astExprM_elimDynExpr_eq hs sp a]
      dsimp only [elimDynPullAst]
      cases isB <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [astExprM]; omega)
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a => by
      have ih := astExprM_elimDynExpr_eq hs sp a
      have hla := hs.lids_ast sp odd Γ
      change sp.cLetE + astExprM sp (elimDynExpr L a) + astExprM sp (lidsRhsExpr L odd Γ) =
        (elimDynPullAst L sp).cOp (Sum.inr (.lIds66 odd)) + astExprM (elimDynPullAst L sp) a
      rw [ih, hla]; dsimp only [elimDynPullAst]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [elimDynExpr, astExprM]; rw [astExprM_elimDynExpr_eq hs sp a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [elimDynExpr, astExprM]
      rw [astExprM_elimDynExpr_eq hs sp a, astExprM_elimDynExpr_eq hs sp b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [elimDynExpr, astExprM]
      rw [astExprM_elimDynExpr_eq hs sp a, astExprM_elimDynExpr_eq hs sp b,
        astExprM_elimDynExpr_eq hs sp c]; rfl

theorem elimDynPipe_compFitsW {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec I L idA idB)
    {w : ℕ} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    (hWin : RAMWordWindow w) (A : AnsPred I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) (hF : compFitsW w enc A c ρ) :
    compFitsW w enc A (elimDynComp L c)
      (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) := by
  induction c with
  | ret e => exact exprFitsW_elimDynExpr_of hs hWin e ρ hF
  | sample _ e | query _ e =>
      dsimp only [elimDynComp, compFitsW]; rw [elimDynExpr_eval_spec hs e ρ]
      exact ⟨exprFitsW_elimDynExpr_of hs hWin e ρ hF.1, hF.2⟩
  | bind c _ ihc ihk =>
      exact ⟨ihc ρ hF.1, fun x hx => by
        rw [wireEval_elimDynComp_spec hs c ρ] at hx
        exact ⟨(hF.2 x hx).1, ihk (.cons x ρ) (hF.2 x hx).2⟩⟩
  | ite b _ _ ihc ihd =>
      refine ⟨exprFitsW_elimDynExpr_of hs hWin b ρ hF.1, ?_⟩
      rw [elimDynExpr_eval_spec hs b ρ]; have h2 := hF.2
      split_ifs at h2 ⊢ <;> [exact ihc ρ h2; exact ihd ρ h2]
  | caseOpt e _ _ ihn ihs =>
      refine ⟨exprFitsW_elimDynExpr_of hs hWin e ρ hF.1, ?_⟩
      rw [elimDynExpr_eval_spec hs e ρ]; cases he : e.eval ρ with
      | none => have h2 := hF.2; rw [he] at h2; exact ihn ρ h2
      | some x => have h2 := hF.2; rw [he] at h2; exact ihs (.cons x ρ) h2
  | caseSum e _ _ ihl ihr =>
      refine ⟨exprFitsW_elimDynExpr_of hs hWin e ρ hF.1, ?_⟩
      rw [elimDynExpr_eval_spec hs e ρ]; cases he : e.eval ρ with
      | inl x => have h2 := hF.2; rw [he] at h2; exact ihl (.cons x ρ) h2
      | inr y => have h2 := hF.2; rw [he] at h2; exact ihr (.cons y ρ) h2
  | iter _ e body ih =>
      have hbw : (fun a => wireEval (elimDynComp L body) (.cons a (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_elimDynComp_spec hs body (.cons a ρ)
      refine ⟨hF.1, exprFitsW_elimDynExpr_of hs hWin e ρ hF.2.1, fun k hk a ha => ?_⟩
      rw [elimDynExpr_eval_spec hs e ρ, hbw] at ha
      exact ⟨(hF.2.2 k hk a ha).1, ih (.cons a ρ) (hF.2.2 k hk a ha).2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      refine ⟨hF.1, exprFitsW_elimDynExpr_of hs hWin l ρ hF.2.1, fun x hx => ?_⟩
      rw [elimDynExpr_eval_spec hs l ρ] at hx; exact ih (.cons x ρ) (hF.2.2 x hx)
  | consumeFirstM _ l _ mk ih =>
      refine ⟨hF.1, exprFitsW_elimDynExpr_of hs hWin l ρ hF.2.1, fun x hx => ?_⟩
      rw [elimDynExpr_eval_spec hs l ρ] at hx
      exact ⟨ih (.cons x ρ) (hF.2.2 x hx).1, exprFitsW_elimDynExpr_of hs hWin mk (.cons x ρ) (hF.2.2 x hx).2⟩
  | foldM _ l z f ih =>
      have hfw : (fun x acc => wireEval (elimDynComp L f) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_elimDynComp_spec hs f (.cons x (.cons acc ρ))
      refine ⟨hF.1, exprFitsW_elimDynExpr_of hs hWin l ρ hF.2.1,
        exprFitsW_elimDynExpr_of hs hWin z ρ hF.2.2.1, fun k hk x hx acc hacc => ?_⟩
      rw [elimDynExpr_eval_spec hs l ρ] at hx hacc; rw [elimDynExpr_eval_spec hs z ρ, hfw] at hacc
      exact ⟨(hF.2.2.2 k hk x hx acc hacc).1, ih (.cons x (.cons acc ρ)) (hF.2.2.2 k hk x hx acc hacc).2⟩

theorem elimDynPipe_compQFit {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec I L idA idB)
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) (hQ : compQFit A Q c ρ) :
    compQFit A Q (elimDynComp L c)
      (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ e => dsimp only [elimDynComp, compQFit] at hQ ⊢; rwa [elimDynExpr_eval_spec hs e ρ]
  | bind c _ ihc ihk =>
      exact ⟨ihc ρ hQ.1, fun x hx => by
        rw [wireEval_elimDynComp_spec hs c ρ] at hx; exact ihk (.cons x ρ) (hQ.2 x hx)⟩
  | ite b _ _ ihc ihd =>
      dsimp only [elimDynComp, compQFit] at hQ ⊢; rw [elimDynExpr_eval_spec hs b ρ]
      split_ifs at hQ ⊢ <;> [exact ihc ρ hQ; exact ihd ρ hQ]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [elimDynComp, compQFit] at hQ ⊢; rw [elimDynExpr_eval_spec hs e ρ]
      cases he : e.eval ρ with
      | none => rw [he] at hQ; exact ihn ρ hQ
      | some x => rw [he] at hQ; exact ihs (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      dsimp only [elimDynComp, compQFit] at hQ ⊢; rw [elimDynExpr_eval_spec hs e ρ]
      cases he : e.eval ρ with
      | inl x => rw [he] at hQ; exact ihl (.cons x ρ) hQ
      | inr y => rw [he] at hQ; exact ihr (.cons y ρ) hQ
  | iter _ e body ih =>
      have hbw : (fun a => wireEval (elimDynComp L body) (.cons a (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
          fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_elimDynComp_spec hs body (.cons a ρ)
      intro k hk a ha; rw [elimDynExpr_eval_spec hs e ρ, hbw] at ha; exact ih (.cons a ρ) (hQ k hk a ha)
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih | consumeFirstM _ l _ _ ih =>
      intro x hx; rw [elimDynExpr_eval_spec hs l ρ] at hx; exact ih (.cons x ρ) (hQ x hx)
  | foldM _ l z f ih =>
      have hfw : (fun x acc => wireEval (elimDynComp L f) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_elimDynComp_spec hs f (.cons x (.cons acc ρ))
      intro k hk x hx acc hacc
      rw [elimDynExpr_eval_spec hs l ρ] at hx hacc; rw [elimDynExpr_eval_spec hs z ρ, hfw] at hacc
      exact ih (.cons x (.cons acc ρ)) (hQ k hk x hx acc hacc)

theorem elimDynPipe_dynX {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec I L idA idB)
    (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    dynX A W (elimDynComp L c) (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) ≤
      dynX A (elimDynPullSiteD L idA idB W) c ρ :=
  le_of_eq (by
    induction c with
    | ret e => exact exprWork_elimDynExpr_eq hs W.f e ρ
    | sample _ e | query _ e =>
        dsimp only [elimDynComp, dynX, elimDynPullSiteD]
        rw [exprWork_elimDynExpr_eq hs W.f e ρ, elimDynExpr_eval_spec hs e ρ]
    | bind c _ ihc ihk =>
        dsimp only [elimDynComp, dynX]; rw [ihc ρ, wireEval_elimDynComp_spec hs c ρ]
        congr 1; congr 1; ext v; simp only [Set.mem_image]
        exact exists_congr fun x => and_congr_right fun _ => by
          change dynX A W (elimDynComp L _) (appendEnv (.cons x ρ) _) = v ↔ _; rw [ihk (.cons x ρ)]
    | ite b _ _ ihc ihd =>
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f b ρ, elimDynExpr_eval_spec hs b ρ]
        split_ifs <;> [exact congrArg _ (ihc ρ); exact congrArg _ (ihd ρ)]
    | caseOpt e _ _ ihn ihs =>
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f e ρ, elimDynExpr_eval_spec hs e ρ]
        cases e.eval ρ with
        | none => exact congrArg _ (ihn ρ)
        | some x => exact congrArg _ (ihs (.cons x ρ))
    | caseSum e _ _ ihl ihr =>
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f e ρ, elimDynExpr_eval_spec hs e ρ]
        cases e.eval ρ with
        | inl x => exact congrArg _ (ihl (.cons x ρ))
        | inr y => exact congrArg _ (ihr (.cons y ρ))
    | iter _ e body ih =>
        have hbw : (fun a => wireEval (elimDynComp L body) (.cons a (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)))) =
            fun a => wireEval body (.cons a ρ) := funext fun a => wireEval_elimDynComp_spec hs body (.cons a ρ)
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f e ρ, elimDynExpr_eval_spec hs e ρ, hbw]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun a =>
          and_congr_right fun _ => by
            change v = dynX A W (elimDynComp L body) (appendEnv (.cons a ρ) _) ↔ _; rw [ih (.cons a ρ)]
    | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f l ρ, elimDynExpr_eval_spec hs l ρ]
        congr 1; refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact ih (.cons x ρ)
    | consumeFirstM _ l _ mk ih =>
        dsimp only [elimDynComp, dynX]; rw [exprWork_elimDynExpr_eq hs W.f l ρ, elimDynExpr_eval_spec hs l ρ]
        congr 1; refine congrArg (Computational.Proofs.WordRAM.Compile.ExprCompile.loopX _ _) ?_
        funext x; exact congrArg₂ (· + ·) (ih (.cons x ρ)) (exprWork_elimDynExpr_eq hs W.f mk (.cons x ρ))
    | foldM _ l z f ih =>
        have hfw : (fun x acc => wireEval (elimDynComp L f) (.cons x (.cons acc (appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))))) =
            fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
          funext fun x => funext fun acc => wireEval_elimDynComp_spec hs f (.cons x (.cons acc ρ))
        dsimp only [elimDynComp, dynX]
        rw [exprWork_elimDynExpr_eq hs W.f l ρ, exprWork_elimDynExpr_eq hs W.f z ρ,
          elimDynExpr_eval_spec hs l ρ, elimDynExpr_eval_spec hs z ρ, hfw]
        congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
          and_congr_right fun _ => exists_congr fun acc => and_congr_right fun _ => by
            change v = dynX A W (elimDynComp L f) (appendEnv (.cons x (.cons acc ρ)) _) ↔ _
            rw [ih (.cons x (.cons acc ρ))])

theorem elimDynPipe_cDepth {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec I L idA idB)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    cDepth (elimDynComp L c) ≤
      max 3 (max (eDepth (lidsRhsExpr L false [])) (eDepth (lidsRhsExpr L true [])) + 1) * cDepth c + 0 := by
  let M := max 3 (max (eDepth (lidsRhsExpr L false [])) (eDepth (lidsRhsExpr L true [])) + 1)
  have hM1 : 1 ≤ M := by omega
  have hE : ∀ {Γ' t'} (e : Expr (dynExtOps O) Γ' t'), eDepth (elimDynExpr L e) ≤ M * eDepth e :=
    eDepth_elimDynExpr_le hs
  change cDepth (elimDynComp L c) ≤ M * cDepth c + 0
  suffices h : cDepth (elimDynComp L c) ≤ M * cDepth c by omega
  induction c with
  | ret e | sample _ e | query _ e =>
      have := hE e; dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
  | bind _ _ ih1 ih2 =>
      dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have : max (cDepth (elimDynComp L _)) (cDepth (elimDynComp L _)) ≤ M * max _ _ :=
        max_le (ih1.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
               (ih2.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have hb := hE b; dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have h23 : max (cDepth (elimDynComp L _)) (cDepth (elimDynComp L _)) ≤ M * max _ _ :=
        max_le (ih1.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
               (ih2.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      have h123 := max_le (hb.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := hE e; dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have := max_le (he.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (ih.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | consumeFirstM _ l _ m ih =>
      have hl := hE l; have hm := hE m; dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have h23 := max_le (ih.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (hm.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega
  | foldM _ l z _ ih =>
      have hl := hE l; have hz := hE z; dsimp only [elimDynComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have h23 := max_le (hz.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (ih.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left M (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left M (le_max_right _ _)))
      omega

/-- **`elimDynComp` pipeline bundle** (`DynIdBase.elimDynComp`, all 13 `Comp` constructors). -/
@[expose] def elimDynPipe {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec I L idA idB) :
    PipeBundle (atomicSig ℓ Pt) (atomicSig ℓ Pt) (dynExtOps O) O I I where
  Pre _ := True
  mapCtx Γ := Γ ++ [IdsT ℓ Pt]
  mapTy := _root_.id
  mapEnv ρ := appendEnv ρ (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)
  mapVal _ := _root_.id
  liftComp c _ := elimDynComp L c
  pullAns := _root_.id
  pullQDom := _root_.id
  pullSiteD W := elimDynPullSiteD L idA idB W
  pullAst sp := elimDynPullAst L sp
  EncRel w enc₁ enc₂ := enc₁ = enc₂ ∧ RAMWordWindow w
  depthMul := max 3 (max (eDepth (lidsRhsExpr L false [])) (eDepth (lidsRhsExpr L true [])) + 1)
  depthAdd := 0
  pullQWt wt _ := wt
  pullSWt _ ws := ws
  envFitsW_transport := fun ⟨hEnc, hWin⟩ ρ hEnv => by
    subst hEnc
    induction ρ with
    | nil => exact ⟨hs.ids_fits _ _ hWin, trivial⟩
    | cons x ρ' ih => exact ⟨hEnv.1, ih hEnv.2⟩
  gsupp_transport A c _ ρ y hy := ⟨y, by dsimp only [_root_.id] at hy ⊢; rwa [wireEval_elimDynComp_spec hs c ρ] at hy, rfl⟩
  compFitsW_transport := fun ⟨hEnc, hWin⟩ A c _ ρ _ hF _ =>
    hEnc ▸ elimDynPipe_compFitsW L I idA idB hs hWin A c ρ hF
  compQFit_transport A Q c _ ρ hQ := elimDynPipe_compQFit L I idA idB hs A Q c ρ hQ
  dynX_transport A W c _ ρ := elimDynPipe_dynX L I idA idB hs A W c ρ
  astCompM_transport sp c _ := le_of_eq (by
    induction c with
    | ret e | sample _ e | query _ e =>
        dsimp only [elimDynComp, astCompM]; rw [astExprM_elimDynExpr_eq hs sp e]; rfl
    | bind _ _ ih1 ih2 => dsimp only [elimDynComp, astCompM]; rw [ih1, ih2]; rfl
    | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
        dsimp only [elimDynComp, astCompM]; rw [astExprM_elimDynExpr_eq hs sp b, ih1, ih2]; rfl
    | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
        dsimp only [elimDynComp, astCompM]; rw [astExprM_elimDynExpr_eq hs sp e, ih]; rfl
    | consumeFirstM _ l _ m ih =>
        dsimp only [elimDynComp, astCompM]
        rw [astExprM_elimDynExpr_eq hs sp l, astExprM_elimDynExpr_eq hs sp m, ih]; rfl
    | foldM _ l z _ ih =>
        dsimp only [elimDynComp, astCompM]
        rw [astExprM_elimDynExpr_eq hs sp l, astExprM_elimDynExpr_eq hs sp z, ih]; rfl)
  cDepth_transport c _ := elimDynPipe_cDepth L I idA idB hs c
  queries_transport wt ws c _ := le_of_eq (by
    induction c with
    | ret _ | sample _ _ | query _ _ => rfl
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [elimDynComp, Comp.queries, ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        simp only [elimDynComp, Comp.queries, ih])

/-! ### 4.4 `compilePureAuxPipe` (`PureAuxMacroLift.compilePureAuxComp`, all 13 `Comp` constructors) -/

/-- Per-macro specification for lifting `PureAuxMacroLift.compilePureAuxComp` into a `PipeBundle`. -/
structure PureAuxPipeSpec {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote) where
  pullAns : AnsPred I₂ → AnsPred I₁
  pullQDom : (∀ g : I₂.Tag, (I₂.dom g).denote → Prop) → (∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
  EncRel : ℕ → ((b : S₁.Base) → S₁.den b → List Bool) →
    ((b : S₂.Base) → S₂.den b → List Bool) → Prop
  depthMul : ℕ
  hDepthMul : 2 ≤ depthMul ∧
    (∀ o, eDepth (M.opMacro o) + 1 ≤ depthMul) ∧
    (∀ s, cDepth (M.sampMacro s) + 1 ≤ depthMul) ∧
    (∀ g, cDepth (M.queryMacro g) + 1 ≤ depthMul)
  hOpE : ∀ o x,
    (M.opMacro o).eval (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
      Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.cod o) (O₁.eval o x)
  hValFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ (t : Ty S₁) (x : t.denote),
    ValFitsW w enc₁ t x →
    ValFitsW w enc₂ (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort t) (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t x)
  hAuxFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ValFitsW w enc₂ auxT aux
  hOpFit : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ o (x : (O₁.dom o).denote),
    ValFitsW w enc₁ (O₁.cod o) (O₁.eval o x) →
    Fits w (opFitsK * w * (O₁.ioW o x + 1)) →
    exprFitsW w enc₂ (M.opMacro o) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil))
  hSampGsupp : ∀ (A₂ : AnsPred I₂) s (x : (I₁.smp.sDom s).denote) (y₂ : (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort (I₁.smp.sTy s)).denote),
    y₂ ∈ gsupp I₂ A₂ (wireEval (M.sampMacro s) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))) →
    ∃ y₁ ∈ support (I₁.smp.samp s x), y₂ = Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ y₁
  hSampFit : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ (A₂ : AnsPred I₂) s (x : (I₁.smp.sDom s).denote),
    (∀ y ∈ support (I₁.smp.samp s x), ValFitsW w enc₁ (I₁.smp.sTy s) y) →
    ValFitsW w enc₂ (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort (I₁.smp.sDom s)) (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) →
    compFitsW w enc₂ A₂ (M.sampMacro s) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))
  hSampQFit : ∀ (A₂ : AnsPred I₂) (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop) s (x : (I₁.smp.sDom s).denote),
    compQFit A₂ Q₂ (M.sampMacro s) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))
  hQueryGsupp : ∀ (A₂ : AnsPred I₂) g (x : (I₁.dom g).denote) (y₂ : (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort (I₁.cod g)).denote),
    y₂ ∈ gsupp I₂ A₂ (wireEval (M.queryMacro g) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))) →
    ∃ y₁, pullAns A₂ g x y₁ ∧ y₂ = Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ y₁
  hQueryFit : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ (A₂ : AnsPred I₂) g (x : (I₁.dom g).denote),
    (∀ y, pullAns A₂ g x y → ValFitsW w enc₁ (I₁.cod g) y) →
    ValFitsW w enc₂ (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort (I₁.dom g)) (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) →
    compFitsW w enc₂ A₂ (M.queryMacro g) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))
  hQueryQFit : ∀ (A₂ : AnsPred I₂) (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop) g (x : (I₁.dom g).denote),
    pullQDom Q₂ g x →
    compQFit A₂ Q₂ (M.queryMacro g) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil))
  sampW : SiteD O₂ I₂ → (s : I₁.smp.Samp) → (I₁.smp.sDom s).denote → ℕ
  queryW : SiteD O₂ I₂ → (g : I₁.Tag) → (I₁.dom g).denote → ℕ
  hSampDyn : ∀ (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂) s (x : (I₁.smp.sDom s).denote),
    dynX A₂ W₂ (M.sampMacro s) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil)) ≤ sampW W₂ s x
  hQueryDyn : ∀ (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂) g (x : (I₁.dom g).denote),
    dynX A₂ W₂ (M.queryMacro g) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil)) ≤ queryW W₂ g x
  hfin : ∀ A₁ : AnsPred I₁, GsuppFiniteAll I₁ A₁

@[expose] def pureAuxPullAst {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (sp₂ : AstCostSpec S₂ O₂ I₂) :
    AstCostSpec S₁ O₁ I₁ :=
  { sp₂ with
    cOp := fun o => sp₂.cLetE + astExprM sp₂ (M.opMacro o)
    cSample := fun s => sp₂.cBind + sp₂.cRet + astCompM sp₂ (M.sampMacro s)
    cQuery := fun g => sp₂.cBind + sp₂.cRet + astCompM sp₂ (M.queryMacro g) }

theorem astExprM_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (sp₂ : AstCostSpec S₂ O₂ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      astExprM sp₂ (compilePureAuxExpr M e) = astExprM (pureAuxPullAst M sp₂) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | Γ, _, .op o a => by
      dsimp only [compilePureAuxExpr, astExprM, callPureMacroAux]
      rw [astExprM_compilePureAuxExpr M sp₂ a, astExprM_renameM]
      dsimp only [pureAuxPullAst]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [compilePureAuxExpr, astExprM]; rw [astExprM_compilePureAuxExpr M sp₂ a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureAuxExpr, astExprM]
      rw [astExprM_compilePureAuxExpr M sp₂ a, astExprM_compilePureAuxExpr M sp₂ b]; rfl
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [compilePureAuxExpr, astExprM]
      rw [astExprM_compilePureAuxExpr M sp₂ a, astExprM_compilePureAuxExpr M sp₂ b,
        astExprM_compilePureAuxExpr M sp₂ c]; rfl

theorem astCompM_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (sp₂ : AstCostSpec S₂ O₂ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      astCompM sp₂ (compilePureAuxComp M c) = astCompM (pureAuxPullAst M sp₂) c
  | _, _, .ret e => by
      dsimp only [compilePureAuxComp, astCompM]; rw [astExprM_compilePureAuxExpr M sp₂ e]; rfl
  | Γ, _, .sample s e => by
      dsimp only [compilePureAuxComp, astCompM, callMacroAux]
      rw [astExprM_compilePureAuxExpr M sp₂ e, astCompM_renameM]
      dsimp only [pureAuxPullAst]; omega
  | Γ, _, .query g e => by
      dsimp only [compilePureAuxComp, astCompM, callMacroAux]
      rw [astExprM_compilePureAuxExpr M sp₂ e, astCompM_renameM]
      dsimp only [pureAuxPullAst]; omega
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, astCompM]
      rw [astCompM_compilePureAuxComp M sp₂ c, astCompM_compilePureAuxComp M sp₂ k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureAuxComp, astCompM]
      rw [astExprM_compilePureAuxExpr M sp₂ b,
        astCompM_compilePureAuxComp M sp₂ c, astCompM_compilePureAuxComp M sp₂ d]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureAuxComp, astCompM]
      rw [astExprM_compilePureAuxExpr M sp₂ e, astCompM_compilePureAuxComp M sp₂ b]; rfl
  | _, _, .consumeFirstM _ l p m => by
      dsimp only [compilePureAuxComp, astCompM]
      rw [astExprM_compilePureAuxExpr M sp₂ l, astCompM_compilePureAuxComp M sp₂ p,
        astExprM_compilePureAuxExpr M sp₂ m]; rfl
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureAuxComp, astCompM]
      rw [astExprM_compilePureAuxExpr M sp₂ l, astExprM_compilePureAuxExpr M sp₂ z,
        astCompM_compilePureAuxComp M sp₂ f]; rfl

theorem callMacroAux_wireEval {S₁ S₂ : Sig} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₂ : Iface S₂ T} (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (fSort b).denote) (aux : auxT.denote)
    {Γ : List (Ty S₁)} {a b : Ty S₂} (m : Comp O₂ I₂ [a, auxT] b)
    (x : a.denote) (ρ : Env Γ) :
    wireEval (callMacroAux fSort auxT Γ m) (.cons x (mapEnvAux fSort toDen aux ρ)) =
      wireEval m (.cons x (.cons aux .nil)) := by
  dsimp only [callMacroAux]
  exact Computational.Proofs.WordRAM.Session.ElimDynTransferBase.wireEval_renameM_eq _ m
    (fun u v => by
      cases v with
      | zero => rfl
      | succ v =>
        cases v with
        | zero => exact Computational.Proofs.ReductionDsl.MacroLift.get_auxVar fSort toDen aux ρ
        | succ v => cases v)

theorem callMacroAux_dynX {S₁ S₂ : Sig} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₂ : Iface S₂ T} (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂)
    (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (fSort b).denote) (aux : auxT.denote)
    {Γ : List (Ty S₁)} {a b : Ty S₂} (m : Comp O₂ I₂ [a, auxT] b)
    (x : a.denote) (ρ : Env Γ) :
    dynX A₂ W₂ (callMacroAux fSort auxT Γ m) (.cons x (mapEnvAux fSort toDen aux ρ)) =
      dynX A₂ W₂ m (.cons x (.cons aux .nil)) := by
  dsimp only [callMacroAux]
  exact Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.dynX_renameM A₂ W₂ m _ _ _
    (fun u v => by
      cases v with
      | zero => rfl
      | succ v =>
        cases v with
        | zero => exact Computational.Proofs.ReductionDsl.MacroLift.get_auxVar fSort toDen aux ρ
        | succ v => cases v)

theorem callPureMacroAux_get {S₁ S₂ : Sig} (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (fSort b).denote) (aux : auxT.denote)
    {Γ : List (Ty S₁)} {a : Ty S₂} (x : a.denote) (ρ : Env Γ) :
    ∀ ⦃u : Ty S₂⦄ (v : Var [a, auxT] u),
      (Env.cons x (mapEnvAux fSort toDen aux ρ)).get
        ((fun ⦃u⦄ (v : Var [a, auxT] u) =>
          (match v with
            | .zero => .zero
            | .succ .zero => .succ (Computational.Proofs.ReductionDsl.MacroLift.auxVar fSort auxT Γ)
            : Var (a :: mapCtx fSort auxT Γ) u)) v) =
      (Env.cons x (.cons aux .nil)).get v
  | _, .zero => rfl
  | _, .succ .zero => Computational.Proofs.ReductionDsl.MacroLift.get_auxVar fSort toDen aux ρ

theorem exprFitsW_compilePureAuxExpr_of {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) {w : ℕ}
    {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : sp.EncRel w enc₁ enc₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprFitsW w enc₁ e ρ →
      exprFitsW w enc₂ (compilePureAuxExpr M e) (mapEnvAux M.fSort toDen aux ρ)
  | _, _, .var _, _, h | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h
  | _, _, .none, _, h | _, _, .nil, _, h => h
  | _, _, .add a b, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE a ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE b ρ]
      exact ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.1,
        exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc b ρ h.2.1, h.2.2⟩
  | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .tget a b, ρ, h =>
      ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.1,
       exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc b ρ h.2⟩
  | _, _, .mulK _ a, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE a ρ]
      exact ⟨h.1, exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.2.1, h.2.2⟩
  | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h =>
      ⟨h.1, exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.2⟩
  | _, _, .not a, ρ, ha | _, _, .fst a, ρ, ha | _, _, .snd a, ρ, ha | _, _, .inl a, ρ, ha
  | _, _, .inr a, ρ, ha | _, _, .some a, ρ, ha | _, _, .len a, ρ, ha | _, _, .tconst a, ρ, ha =>
      exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ ha
  | _, _, .ite c a b, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE c ρ]
      refine ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc c ρ h.1, ?_⟩
      have hab := h.2
      cases hc : c.eval ρ with
      | false => rw [hc] at hab; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc b ρ hab
      | true => rw [hc] at hab; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ hab
  | _, _, .caseOpt e n s, ρ, h => by
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      refine ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc e ρ h.1, ?_⟩
      have hns := h.2
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by
            rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hns; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc n ρ hns
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hns; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc s (.cons x ρ) hns
  | _, _, .caseSum e l r, ρ, h => by
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      refine ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc e ρ h.1, ?_⟩
      have hlr := h.2
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hlr; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc l (.cons x ρ) hlr
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hlr; exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc r (.cons x ρ) hlr
  | _, _, .letE a b, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE a ρ]
      exact ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.1,
        exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc b (.cons (a.eval ρ) ρ) h.2⟩
  | _, _, .op o a, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE a ρ]
      refine ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.1, ?_⟩
      dsimp only [callPureMacroAux]
      exact (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.exprFitsW_renameM_iff w enc₂ _
        (M.opMacro o) (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)).2
          (sp.hOpFit hEnc o (a.eval ρ) h.2.1 h.2.2)
  | _, _, .cons x l, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ]; dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]
      rw [List.length_map]
      exact ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc x ρ h.1,
        exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc l ρ h.2.1, h.2.2⟩
  | _, _, .appendL _ a b, ρ, h =>
      ⟨h.1, exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.2.1,
        exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc b ρ h.2.2⟩
  | _, _, .findB K l p, ρ, h | _, _, .anyB K l p, ρ, h
  | _, _, .mapB K l p, ρ, h => by
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ]; dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]
      rw [← List.map_take, List.forall_mem_map]
      exact ⟨h.1, exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc l ρ h.2.1,
        fun x hx => exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc p (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, @Expr.foldrB _ _ _ u_el t_acc K l z f, ρ, h => by
      let ρ' := mapEnvAux M.fSort toDen aux ρ
      have hlv : (compilePureAuxExpr M l).eval ρ' =
          (l.eval ρ).map (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen u_el) :=
        compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ
      have hzv : (compilePureAuxExpr M z).eval ρ' =
          Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t_acc (z.eval ρ) :=
        compilePureAuxExpr_eval M toDen aux sp.hOpE z ρ
      dsimp only [compilePureAuxExpr, exprFitsW] at h ⊢; erw [hlv, hzv, ← List.map_take]
      refine ⟨h.1, exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc l ρ h.2.1,
        exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc z ρ h.2.2.1, fun j y hyj => ?_⟩
      rw [List.getElem?_map, Option.map_eq_some_iff] at hyj
      obtain ⟨x, hxj, rfl⟩ := hyj
      have hFold : ∀ xs : List u_el.denote,
          (xs.map (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen u_el)).foldr
            (fun y acc => (compilePureAuxExpr M f).eval (.cons y (.cons acc ρ')))
            (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t_acc (z.eval ρ)) =
          Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t_acc
            (xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) :=
        list_foldr_hom (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen u_el) (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (compilePureAuxExpr M f).eval (.cons y (.cons acc ρ')))
          (fun x acc => compilePureAuxExpr_eval M toDen aux sp.hOpE f (.cons x (.cons acc ρ))) (z.eval ρ)
      erw [← List.map_drop, hFold]
      exact exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc f (.cons x (.cons _ ρ)) (h.2.2.2 j x hxj)
  | _, _, .tset m i a, ρ, h =>
      ⟨exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc m ρ h.1,
       exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc i ρ h.2.1,
       exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc a ρ h.2.2⟩

theorem exprWork_compilePureAuxExpr_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (hOpE : ∀ o x,
      (M.opMacro o).eval (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
        Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (opW₂ : (o : O₂.Op) → (O₂.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ),
      exprWork opW₂ (compilePureAuxExpr M e) (mapEnvAux M.fSort toDen aux ρ) =
      exprWork (fun o x => exprWork opW₂ (M.opMacro o)
        (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil))) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, ρ => by
      dsimp only [compilePureAuxExpr, exprWork]
      rw [compilePureAuxExpr_eval M toDen aux hOpE a ρ,
        exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ]
      congr 1; dsimp only [callPureMacroAux]
      exact Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain.exprWork_renameM opW₂
        (M.opMacro o) _ _ _ (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ)
        (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ b ρ)
  | _, _, .letE a b, ρ => by
      dsimp only [compilePureAuxExpr, exprWork]; rw [compilePureAuxExpr_eval M toDen aux hOpE a ρ]
      exact congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ)
        (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ b (.cons (a.eval ρ) ρ))
  | _, _, .ite c a b, ρ =>
      congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ c ρ)
        (congrArg₂ max (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ)
          (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ b ρ))
  | _, _, .caseOpt e n s, ρ => by
      have hev := compilePureAuxExpr_eval M toDen aux hOpE e ρ
      dsimp only [compilePureAuxExpr, exprWork]
      refine congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ e ρ) ?_
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ n ρ
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      have hev := compilePureAuxExpr_eval M toDen aux hOpE e ρ
      dsimp only [compilePureAuxExpr, exprWork]
      refine congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ e ρ) ?_
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ l (.cons x ρ)
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ r (.cons x ρ)
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ => by
      dsimp only [compilePureAuxExpr, exprWork, loopX]
      rw [compilePureAuxExpr_eval M toDen aux hOpE l ρ]; dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]
      rw [← List.map_take, List.map_map]
      exact congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ l ρ)
        (congrArg List.sum (List.map_congr_left fun x _ =>
          exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ p (.cons x ρ)))
  | _, _, @Expr.foldrB _ _ _ u_el t_acc K l z f, ρ => by
      let ρ' := mapEnvAux M.fSort toDen aux ρ
      dsimp only [compilePureAuxExpr, exprWork]
      rw [compilePureAuxExpr_eval M toDen aux hOpE l ρ, compilePureAuxExpr_eval M toDen aux hOpE z ρ]
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]; rw [← List.map_take]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ l ρ)
          (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ z ρ))
        (foldrX_hom (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen u_el) (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t_acc)
          (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun y acc => (compilePureAuxExpr M f).eval (.cons y (.cons acc ρ')))
          (fun x acc => compilePureAuxExpr_eval M toDen aux hOpE f (.cons x (.cons acc ρ)))
          _ _ (fun x acc => exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ f (.cons x (.cons acc ρ)))
          ((l.eval ρ).take K) (z.eval ρ))
  | _, _, .tset m i a, ρ =>
      congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ m ρ)
          (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ i ρ))
        (exprWork_compilePureAuxExpr_eq M toDen aux hOpE opW₂ a ρ)

theorem gsupp_compilePureAuxComp_sub {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) (A₂ : AnsPred I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ)
      (y₂ : (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort t).denote),
      y₂ ∈ gsupp I₂ A₂ (wireEval (compilePureAuxComp M c) (mapEnvAux M.fSort toDen aux ρ)) →
      ∃ y₁ ∈ gsupp I₁ (sp.pullAns A₂) (wireEval c ρ),
        y₂ = Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t y₁ := by
  let A₁ := sp.pullAns A₂
  have hPure : ∀ (t : Ty S₁) (a : t.denote) (y₂ : (Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort t).denote),
      y₂ ∈ gsupp I₂ A₂ (pure (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t a)) →
      ∃ y₁ ∈ gsupp I₁ A₁ (pure a), y₂ = Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen t y₁ := fun t a y₂ h =>
    ⟨a, (mem_gsupp_pure_iff a a).2 rfl, (mem_gsupp_pure_iff _ _).1 h⟩
  intro Γ t c; induction c with
  | ret e =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ] at hy₂
      exact hPure _ (e.eval ρ) y₂ hy₂
  | sample s e =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      obtain ⟨x₂, hx₂, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ,
        callMacroAux_wireEval M.fSort auxT toDen aux (M.sampMacro s) _ ρ] at hyx
      obtain ⟨y₁, hy₁, rfl⟩ := sp.hSampGsupp A₂ s (e.eval ρ) y₂ hyx
      exact ⟨y₁, (gsupp_coins_eq_support_local I₁ A₁ _).symm ▸ hy₁, rfl⟩
  | query g e =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      obtain ⟨x₂, hx₂, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ,
        callMacroAux_wireEval M.fSort auxT toDen aux (M.queryMacro g) _ ρ] at hyx
      obtain ⟨y₁, hy₁, rfl⟩ := sp.hQueryGsupp A₂ g (e.eval ρ) y₂ hyx
      exact ⟨y₁, (gsupp_query_iff A₁ g (e.eval ρ) y₁).2 hy₁, rfl⟩
  | bind _ _ ihc ihk =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      obtain ⟨x₂, hx₂, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := ihc ρ x₂ hx₂
      obtain ⟨y₁, hy₁, rfl⟩ := ihk (.cons x₁ ρ) y₂ hyx
      exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨x₁, hx₁, hy₁⟩, rfl⟩
  | ite b _ _ ihc ihd =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE b ρ] at hy₂
      cases hb : b.eval ρ with
      | false => rw [hb] at hy₂; exact ihd ρ y₂ hy₂
      | true => rw [hb] at hy₂; exact ihc ρ y₂ hy₂
  | caseOpt e _ _ ihn ihs =>
      intro ρ y₂ hy₂; have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by rw [hev, h2]; rfl
          rw [h1] at hy₂; exact ihn ρ y₂ hy₂
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1] at hy₂; exact ihs (.cons x ρ) y₂ hy₂
  | caseSum e _ _ ihl ihr =>
      intro ρ y₂ hy₂; have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1] at hy₂; exact ihl (.cons x ρ) y₂ hy₂
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1] at hy₂; exact ihr (.cons x ρ) y₂ hy₂
  | iter n e _ ihb =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ] at hy₂
      generalize e.eval ρ = x0 at hy₂ ⊢
      induction n generalizing x0 y₂ with
      | zero => exact hPure _ x0 y₂ hy₂
      | succ k ih =>
          dsimp only [_root_.ReductionDsl.iterM] at hy₂ ⊢
          obtain ⟨a₂, ha₂, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨a₁, ha₁, rfl⟩ := ihb (.cons x0 ρ) a₂ ha₂
          obtain ⟨y₁, hy₁, rfl⟩ := ih y₂ a₁ hyx
          exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨a₁, ha₁, hy₁⟩, rfl⟩
  | findM K l _ ihp =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hy₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hy₂; rw [← List.map_take] at hy₂
      generalize (l.eval ρ).take K = xs at hy₂ ⊢
      induction xs generalizing y₂ with
      | nil => exact hPure (.opt _) none y₂ hy₂
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.findML] at hy₂ ⊢
          obtain ⟨b', hb', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨b, hb, hbEq⟩ := ihp (.cons x ρ) b' hb'
          have hb'' : b' = b := hbEq; subst hb''
          cases b' with
          | false =>
              obtain ⟨y₁, hy₁, rfl⟩ := ih y₂ hyx
              exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨false, hb, hy₁⟩, rfl⟩
          | true =>
              obtain ⟨y₁, hy₁, rfl⟩ := hPure (.opt _) (some x) y₂ hyx
              exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨true, hb, hy₁⟩, rfl⟩
  | anyM K l _ ihp =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hy₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hy₂; rw [← List.map_take] at hy₂
      generalize (l.eval ρ).take K = xs at hy₂ ⊢
      induction xs generalizing y₂ with
      | nil => exact hPure .bool false y₂ hy₂
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.anyML] at hy₂ ⊢
          obtain ⟨b', hb', hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨b, hb, hbEq⟩ := ihp (.cons x ρ) b' hb'
          have hb'' : b' = b := hbEq; subst hb''
          cases b' with
          | false =>
              obtain ⟨y₁, hy₁, hyEq⟩ := ih y₂ hyx
              exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨false, hb, hy₁⟩, hyEq⟩
          | true =>
              obtain ⟨y₁, hy₁, hyEq⟩ := hPure .bool true y₂ hyx
              exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨true, hb, hy₁⟩, hyEq⟩
  | mapM K l _ ihf =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hy₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hy₂; rw [← List.map_take] at hy₂
      generalize (l.eval ρ).take K = xs at hy₂ ⊢
      induction xs generalizing y₂ with
      | nil => exact hPure (.list _) [] y₂ hy₂
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.mapML] at hy₂ ⊢
          obtain ⟨y1', hy1', hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨y1, hy1, rfl⟩ := ihf (.cons x ρ) y1' hy1'
          obtain ⟨ys', hys', hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
          obtain ⟨ys, hys, rfl⟩ := ih ys' hys'
          have heq := (mem_gsupp_pure_iff _ _).1 hlast
          exact ⟨y1 :: ys, (mem_gsupp_bind_iff _ _ _).2
            ⟨y1, hy1, (mem_gsupp_bind_iff _ _ _).2 ⟨ys, hys, (mem_gsupp_pure_iff _ _).2 rfl⟩⟩, heq⟩
  | consumeFirstM K l _ mk ihp =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hy₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hy₂; rw [← List.map_take] at hy₂
      generalize (l.eval ρ).take K = xs at hy₂ ⊢
      induction xs generalizing y₂ with
      | nil => exact hPure (.prod .bool (.list _)) (false, []) y₂ hy₂
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.consumeFirstML] at hy₂ ⊢
          obtain ⟨b', hb', hrest⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨b, hb, hbEq⟩ := ihp (.cons x ρ) b' hb'
          have hb'' : b' = b := hbEq
          subst hb''
          cases b' with
          | false =>
              obtain ⟨r', hr', hlast⟩ := (mem_gsupp_bind_iff _ _ _).1 hrest
              obtain ⟨r, hr, rfl⟩ := ih r' hr'
              have heq := (mem_gsupp_pure_iff _ _).1 hlast
              exact ⟨(r.1, x :: r.2), (mem_gsupp_bind_iff _ _ _).2
                ⟨false, hb, (mem_gsupp_bind_iff _ _ _).2 ⟨r, hr, (mem_gsupp_pure_iff _ _).2 rfl⟩⟩, heq⟩
          | true =>
              have heq := (mem_gsupp_pure_iff _ _).1 hrest
              dsimp only at heq
              have hmk : (compilePureAuxExpr M mk).eval
                  (Env.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x)
                    (mapEnvAux M.fSort toDen aux ρ)) =
                  Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ (mk.eval (.cons x ρ)) :=
                compilePureAuxExpr_eval M toDen aux sp.hOpE mk (.cons x ρ)
              rw [hmk] at heq
              exact ⟨(true, mk.eval (.cons x ρ) :: xs), (mem_gsupp_bind_iff _ _ _).2
                ⟨true, hb, (mem_gsupp_pure_iff _ _).2 rfl⟩, heq⟩
  | foldM K l z _ ihf =>
      intro ρ y₂ hy₂; dsimp only [compilePureAuxComp, wireEval] at hy₂ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE z ρ] at hy₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hy₂; rw [← List.map_take] at hy₂
      generalize (l.eval ρ).take K = xs at hy₂ ⊢; generalize z.eval ρ = z0 at hy₂ ⊢
      induction xs generalizing z0 y₂ with
      | nil => exact hPure _ z0 y₂ hy₂
      | cons x xs ih =>
          dsimp only [List.map_cons, _root_.ReductionDsl.foldML] at hy₂ ⊢
          obtain ⟨a₂, ha₂, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy₂
          obtain ⟨a₁, ha₁, rfl⟩ := ihf (.cons x (.cons z0 ρ)) a₂ ha₂
          obtain ⟨y₁, hy₁, rfl⟩ := ih y₂ a₁ hyx
          exact ⟨y₁, (mem_gsupp_bind_iff _ _ _).2 ⟨a₁, ha₁, hy₁⟩, rfl⟩

theorem sSup_image_gsupp_pure {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (a : α) (f : α → ℕ) :
    sSup (f '' gsupp I A (pure a)) = f a := by
  have hEq : gsupp I A (pure a) = {a} := by ext y; exact mem_gsupp_pure_iff a y
  rw [hEq, Set.image_singleton, csSup_singleton]

theorem envFitsW_cons_local {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {t : Ty S} {x : t.denote} {ρ : Env Γ}
    (hx : ValFitsW w enc t x) (hρ : EnvFitsW w enc ρ) : EnvFitsW w enc (.cons x ρ) :=
  ⟨hx, hρ⟩

theorem compilePureAuxPipe_compFitsW {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) {w : ℕ}
    {enc₁ : (b : S₁.Base) → S₁.den b → List Bool} {enc₂ : (b : S₂.Base) → S₂.den b → List Bool}
    (hEnc : sp.EncRel w enc₁ enc₂) (A₂ : AnsPred I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hEnv : EnvFitsW w enc₁ ρ) (hF : compFitsW w enc₁ (sp.pullAns A₂) c ρ) :
    compFitsW w enc₂ A₂ (compilePureAuxComp M c) (mapEnvAux M.fSort toDen aux ρ) := by
  have hE := fun {Γ' : List (Ty S₁)} {t' : Ty S₁} (e : Expr O₁ Γ' t') (ρ' : Env Γ') =>
    exprFitsW_compilePureAuxExpr_of M toDen aux sp hEnc e ρ'
  induction c with
  | ret e => exact hE e ρ hF
  | sample s e =>
      refine ⟨hE e ρ hF.1, fun x₂ hx₂ => ?_⟩
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ]
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      have hv2 := sp.hValFits hEnc _ (e.eval ρ) hv1
      refine ⟨hv2, ?_⟩
      dsimp only [callMacroAux]
      exact (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compFitsW_renameM_iff
        w enc₂ A₂ _ (M.sampMacro s) (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)).2
          (sp.hSampFit hEnc A₂ s (e.eval ρ) hF.2 hv2)
  | query g e =>
      refine ⟨hE e ρ hF.1, fun x₂ hx₂ => ?_⟩
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ]
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      have hv2 := sp.hValFits hEnc _ (e.eval ρ) hv1
      refine ⟨hv2, ?_⟩
      dsimp only [callMacroAux]
      exact (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compFitsW_renameM_iff
        w enc₂ A₂ _ (M.queryMacro g) (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)).2
          (sp.hQueryFit hEnc A₂ g (e.eval ρ) hF.2 hv2)
  | bind c _ ihc ihk =>
      refine ⟨ihc ρ hEnv hF.1, fun x₂ hx₂ => ?_⟩
      obtain ⟨x₁, hx₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ c ρ x₂ hx₂
      exact ⟨sp.hValFits hEnc _ x₁ (hF.2 x₁ hx₁).1,
        ihk (.cons x₁ ρ) (envFitsW_cons_local (hF.2 x₁ hx₁).1 hEnv) (hF.2 x₁ hx₁).2⟩
  | ite b _ _ ihc ihd =>
      refine ⟨hE b ρ hF.1, ?_⟩
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE b ρ]
      have h2 := hF.2
      cases hb : b.eval ρ with
      | false => rw [hb] at h2; exact ihd ρ hEnv h2
      | true => rw [hb] at h2; exact ihc ρ hEnv h2
  | caseOpt e _ _ ihn ihs =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      refine ⟨hE e ρ hF.1, ?_⟩
      have h2f := hF.2
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at h2f; exact ihn ρ hEnv h2f
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at h2f hv1
          exact ihs (.cons x ρ) (envFitsW_cons_local hv1 hEnv) h2f
  | caseSum e _ _ ihl ihr =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      refine ⟨hE e ρ hF.1, ?_⟩
      have h2f := hF.2
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at h2f hv1
          exact ihl (.cons x ρ) (envFitsW_cons_local hv1 hEnv) h2f
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at h2f hv1
          exact ihr (.cons x ρ) (envFitsW_cons_local hv1 hEnv) h2f
  | iter _ e body ih =>
      refine ⟨hF.1, hE e ρ hF.2.1, fun k hk a₂ ha₂ => ?_⟩
      obtain ⟨a₁, ha₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ (.iter k e body) ρ a₂ ha₂
      exact ⟨sp.hValFits hEnc _ a₁ (hF.2.2 k hk a₁ ha₁).1,
        ih (.cons a₁ ρ) (envFitsW_cons_local (hF.2.2 k hk a₁ ha₁).1 hEnv) (hF.2.2 k hk a₁ ha₁).2⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      refine ⟨hF.1, hE l ρ hF.2.1, fun x₂ hx₂ => ?_⟩
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂; rw [← List.map_take, List.mem_map] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      exact ih (.cons x₁ ρ) (envFitsW_cons_local (hlv.2 x₁ (List.mem_of_mem_take hx₁)) hEnv) (hF.2.2 x₁ hx₁)
  | consumeFirstM K l _ mk ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      refine ⟨hF.1, hE l ρ hF.2.1, fun x₂ hx₂ => ?_⟩
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂; rw [← List.map_take, List.mem_map] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      exact ⟨ih (.cons x₁ ρ) (envFitsW_cons_local (hlv.2 x₁ (List.mem_of_mem_take hx₁)) hEnv) (hF.2.2 x₁ hx₁).1,
        hE mk (.cons x₁ ρ) (hF.2.2 x₁ hx₁).2⟩
  | foldM K l z f ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      refine ⟨hF.1, hE l ρ hF.2.1, hE z ρ hF.2.2.1, fun k hk x₂ hx₂ acc₂ hacc₂ => ?_⟩
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      have hacc' : acc₂ ∈ gsupp I₂ A₂ (wireEval (compilePureAuxComp M (.foldM k (.take (.nat k) l) z f))
          (mapEnvAux M.fSort toDen aux ρ)) := by
        simpa only [compilePureAuxComp, compilePureAuxExpr, wireEval, Expr.eval,
          List.take_take, min_self] using hacc₂
      obtain ⟨acc₁, hacc₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂
        (.foldM k (.take (.nat k) l) z f) ρ acc₂ hacc'
      have hacc₁' : acc₁ ∈ gsupp I₁ (sp.pullAns A₂)
          (_root_.ReductionDsl.foldML (fun x b => wireEval f (.cons x (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        simpa only [wireEval, Expr.eval, List.take_take, min_self] using hacc₁
      have hEntry := hF.2.2.2 k hk x₁ hx₁ acc₁ hacc₁'
      exact ⟨sp.hValFits hEnc _ acc₁ hEntry.1,
        ih (.cons x₁ (.cons acc₁ ρ))
          (envFitsW_cons_local (hlv.2 x₁ (List.mem_of_getElem? hx₁)) (envFitsW_cons_local hEntry.1 hEnv))
          hEntry.2⟩

theorem compilePureAuxPipe_compQFit {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) (A₂ : AnsPred I₂)
    (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hQ : compQFit (sp.pullAns A₂) (sp.pullQDom Q₂) c ρ) :
    compQFit A₂ Q₂ (compilePureAuxComp M c) (mapEnvAux M.fSort toDen aux ρ) := by
  induction c with
  | ret _ => trivial
  | sample s e =>
      refine ⟨trivial, fun x hx => ?_⟩
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ]
      dsimp only [callMacroAux]
      exact (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compQFit_renameM_iff A₂ Q₂ _
        (M.sampMacro s) (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)).2
          (sp.hSampQFit A₂ Q₂ s (e.eval ρ))
  | query g e =>
      refine ⟨trivial, fun x hx => ?_⟩
      obtain rfl := (mem_gsupp_pure_iff _ _).1 hx
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ]
      dsimp only [callMacroAux]
      exact (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.compQFit_renameM_iff A₂ Q₂ _
        (M.queryMacro g) (callPureMacroAux_get M.fSort auxT toDen aux _ ρ)).2
          (sp.hQueryQFit A₂ Q₂ g (e.eval ρ) hQ)
  | bind c _ ihc ihk =>
      refine ⟨ihc ρ hQ.1, fun x₂ hx₂ => ?_⟩
      obtain ⟨x₁, hx₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ c ρ x₂ hx₂
      exact ihk (.cons x₁ ρ) (hQ.2 x₁ hx₁)
  | ite b _ _ ihc ihd =>
      dsimp only [compilePureAuxComp, compQFit] at hQ ⊢
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE b ρ]
      cases hb : b.eval ρ with
      | false => rw [hb] at hQ; exact ihd ρ hQ
      | true => rw [hb] at hQ; exact ihc ρ hQ
  | caseOpt e _ _ ihn ihs =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, compQFit] at hQ ⊢
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hQ; exact ihn ρ hQ
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hQ; exact ihs (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, compQFit] at hQ ⊢
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hQ; exact ihl (.cons x ρ) hQ
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; rw [h2] at hQ; exact ihr (.cons x ρ) hQ
  | iter _ e body ih =>
      intro k hk a₂ ha₂
      obtain ⟨a₁, ha₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ (.iter k e body) ρ a₂ ha₂
      exact ih (.cons a₁ ρ) (hQ k hk a₁ ha₁)
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih | consumeFirstM K l _ _ ih =>
      intro x₂ hx₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂; rw [← List.map_take, List.mem_map] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      exact ih (.cons x₁ ρ) (hQ x₁ hx₁)
  | foldM K l z f ih =>
      intro k hk x₂ hx₂ acc₂ hacc₂
      rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂
      rw [List.getElem?_map, Option.map_eq_some_iff] at hx₂
      obtain ⟨x₁, hx₁, rfl⟩ := hx₂
      have hacc' : acc₂ ∈ gsupp I₂ A₂ (wireEval (compilePureAuxComp M (.foldM k (.take (.nat k) l) z f))
          (mapEnvAux M.fSort toDen aux ρ)) := by
        simpa only [compilePureAuxComp, compilePureAuxExpr, wireEval, Expr.eval,
          List.take_take, min_self] using hacc₂
      obtain ⟨acc₁, hacc₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂
        (.foldM k (.take (.nat k) l) z f) ρ acc₂ hacc'
      have hacc₁' : acc₁ ∈ gsupp I₁ (sp.pullAns A₂)
          (_root_.ReductionDsl.foldML (fun x b => wireEval f (.cons x (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        simpa only [wireEval, Expr.eval, List.take_take, min_self] using hacc₁
      exact ih (.cons x₁ (.cons acc₁ ρ)) (hQ k hk x₁ hx₁ acc₁ hacc₁')

theorem compilePureAuxPipe_dynX {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    dynX A₂ W₂ (compilePureAuxComp M c) (mapEnvAux M.fSort toDen aux ρ) ≤
      dynX (sp.pullAns A₂)
        ⟨fun o x => exprWork W₂.f (M.opMacro o) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil)),
         sp.sampW W₂, sp.queryW W₂⟩ c ρ := by
  let A₁ := sp.pullAns A₂
  let W₁ : SiteD O₁ I₁ :=
    ⟨fun o x => exprWork W₂.f (M.opMacro o) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil)),
     sp.sampW W₂, sp.queryW W₂⟩
  have hfin₁ : GsuppFiniteAll I₁ A₁ := sp.hfin A₁
  induction c with
  | ret e => exact le_of_eq (exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ)
  | sample s e =>
      dsimp only [compilePureAuxComp, dynX, wireEval]
      rw [sSup_image_gsupp_pure, exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ,
        callMacroAux_dynX A₂ W₂ M.fSort auxT toDen aux (M.sampMacro s) _ ρ]
      exact Nat.add_le_add_left (sp.hSampDyn A₂ W₂ s (e.eval ρ)) _
  | query g e =>
      dsimp only [compilePureAuxComp, dynX, wireEval]
      rw [sSup_image_gsupp_pure, exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ,
        callMacroAux_dynX A₂ W₂ M.fSort auxT toDen aux (M.queryMacro g) _ ρ]
      exact Nat.add_le_add_left (sp.hQueryDyn A₂ W₂ g (e.eval ρ)) _
  | bind c k ihc ihk =>
      dsimp only [compilePureAuxComp, dynX]
      refine Nat.add_le_add (ihc ρ) (sSup_nat_mono ?_ ((hfin₁ (wireEval c ρ)).image _).bddAbove)
      rintro v ⟨x₂, hx₂, rfl⟩
      obtain ⟨x₁, hx₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ c ρ x₂ hx₂
      exact ⟨dynX A₁ W₁ k (.cons x₁ ρ), ⟨x₁, hx₁, rfl⟩, ihk (.cons x₁ ρ)⟩
  | ite b _ _ ihc ihd =>
      dsimp only [compilePureAuxComp, dynX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f b ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE b ρ]
      cases b.eval ρ
      · exact Nat.add_le_add_left (ihd ρ) _
      · exact Nat.add_le_add_left (ihc ρ) _
  | caseOpt e _ _ ihn ihs =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, dynX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ]
      cases h2 : e.eval ρ with
      | none =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) = none := by rw [hev, h2]; rfl
          rw [h1]; exact Nat.add_le_add_left (ihn ρ) _
      | some x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              some (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact Nat.add_le_add_left (ihs (.cons x ρ)) _
  | caseSum e _ _ ihl ihr =>
      have hev := compilePureAuxExpr_eval M toDen aux sp.hOpE e ρ
      dsimp only [compilePureAuxComp, dynX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ]
      cases h2 : e.eval ρ with
      | inl x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inl (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact Nat.add_le_add_left (ihl (.cons x ρ)) _
      | inr x =>
          have h1 : (compilePureAuxExpr M e).eval (mapEnvAux M.fSort toDen aux ρ) =
              .inr (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) := by rw [hev, h2]; rfl
          rw [h1]; exact Nat.add_le_add_left (ihr (.cons x ρ)) _
  | iter n e body ih =>
      dsimp only [compilePureAuxComp, dynX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f e ρ]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, a₂, ha₂, rfl⟩
        obtain ⟨a₁, ha₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ (.iter k e body) ρ a₂ ha₂
        exact ⟨dynX A₁ W₁ body (.cons a₁ ρ), ⟨k, hk, a₁, ha₁, rfl⟩, ih (.cons a₁ ρ)⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin₁ (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A₁ W₁ body (.cons a ρ))) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      dsimp only [compilePureAuxComp, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f l ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ]
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]; rw [← List.map_take, List.map_map]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => ih (.cons x ρ)) _
  | consumeFirstM K l _ mk ih =>
      dsimp only [compilePureAuxComp, dynX, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f l ρ,
        compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ]
      dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal]; rw [← List.map_take, List.map_map]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => Nat.add_le_add (ih (.cons x ρ))
            (le_of_eq (exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f mk (.cons x ρ)))) _
  | foldM K l z f ih =>
      dsimp only [compilePureAuxComp, dynX]
      rw [exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f l ρ,
        exprWork_compilePureAuxExpr_eq M toDen aux sp.hOpE W₂.f z ρ]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, x₂, hx₂, acc₂, hacc₂, rfl⟩
        rw [compilePureAuxExpr_eval M toDen aux sp.hOpE l ρ] at hx₂
        dsimp only [Computational.Proofs.ReductionDsl.MacroLift.toVal] at hx₂; rw [← List.map_take, List.mem_map] at hx₂
        obtain ⟨x₁, hx₁, rfl⟩ := hx₂
        have hacc' : acc₂ ∈ gsupp I₂ A₂ (wireEval (compilePureAuxComp M (.foldM k (.take (.nat k) l) z f))
            (mapEnvAux M.fSort toDen aux ρ)) := by
          simpa only [compilePureAuxComp, compilePureAuxExpr, wireEval, Expr.eval,
            List.take_take, min_self] using hacc₂
        obtain ⟨acc₁, hacc₁, rfl⟩ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂
          (.foldM k (.take (.nat k) l) z f) ρ acc₂ hacc'
        have hacc₁' : acc₁ ∈ gsupp I₁ A₁
            (_root_.ReductionDsl.foldML (fun x b => wireEval f (.cons x (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := by
          simpa only [wireEval, Expr.eval, List.take_take, min_self] using hacc₁
        exact ⟨dynX A₁ W₁ f (.cons x₁ (.cons acc₁ ρ)),
          ⟨k, hk, x₁, hx₁, acc₁, hacc₁', rfl⟩, ih (.cons x₁ (.cons acc₁ ρ))⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin₁ (_root_.ReductionDsl.foldML (fun x b => wireEval f (.cons x (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX A₁ W₁ f (.cons x (.cons acc ρ)))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

theorem compilePureAuxPipe_cDepth {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    cDepth (compilePureAuxComp M c) ≤ sp.depthMul * cDepth c + 0 := by
  have hM2 := sp.hDepthMul.1
  have hOp := sp.hDepthMul.2.1
  have hSmp := sp.hDepthMul.2.2.1
  have hQry := sp.hDepthMul.2.2.2
  have hE : ∀ {Γ' : List (Ty S₁)} {t' : Ty S₁} (e : Expr O₁ Γ' t'),
      eDepth (compilePureAuxExpr M e) ≤ sp.depthMul * eDepth e := by
    intro Γ' t' e; induction e with
    | var _ | unit | bool _ | nat _ | none | nil => dsimp only [compilePureAuxExpr, eDepth]; omega
    | op o a iha =>
        have hpa := eDepth_pos a; have ho := hOp o
        dsimp only [compilePureAuxExpr, eDepth, callPureMacroAux]
        rw [eDepth_renameM, Nat.mul_add, Nat.mul_one]; omega
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
    | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
        dsimp only [compilePureAuxExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
        dsimp only [compilePureAuxExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]
        have := max_le (ih1.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
          (ih2.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
        omega
    | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
        dsimp only [compilePureAuxExpr, eDepth]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | tset _ _ _ ih1 ih2 ih3 =>
        dsimp only [compilePureAuxExpr, eDepth]; rw [Nat.mul_add, Nat.mul_one]
        have h23 := max_le (ih2.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
          (ih3.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
        have h123 := max_le (ih1.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
          (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
        omega
    | foldrB _ _ _ _ ih1 ih2 ih3 =>
        dsimp only [compilePureAuxExpr, eDepth]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  suffices h : cDepth (compilePureAuxComp M c) ≤ sp.depthMul * cDepth c by omega
  induction c with
  | ret e => have := hE e; dsimp only [compilePureAuxComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
      have he := hE e; have hpa := eDepth_pos e; have hs := hSmp s
      dsimp only [compilePureAuxComp, cDepth, callMacroAux]
      rw [cDepth_renameM, Nat.mul_add, Nat.mul_one]; omega
  | query g e =>
      have he := hE e; have hpa := eDepth_pos e; have hg := hQry g
      dsimp only [compilePureAuxComp, cDepth, callMacroAux]
      rw [cDepth_renameM, Nat.mul_add, Nat.mul_one]; omega
  | bind _ _ ih1 ih2 =>
      dsimp only [compilePureAuxComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have := max_le (ih1.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (ih2.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have hb := hE b; dsimp only [compilePureAuxComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have h23 := max_le (ih1.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (ih2.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hb.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := hE e; dsimp only [compilePureAuxComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have := max_le (he.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (ih.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | consumeFirstM _ l _ m ih =>
      have hl := hE l; have hm := hE m; dsimp only [compilePureAuxComp, cDepth]
      rw [Nat.mul_add, Nat.mul_one]
      have h23 := max_le (ih.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (hm.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | foldM _ l z _ ih =>
      have hl := hE l; have hz := hE z; dsimp only [compilePureAuxComp, cDepth]
      rw [Nat.mul_add, Nat.mul_one]
      have h23 := max_le (hz.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (ih.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega

/-- **`compilePureAuxComp` pipeline bundle** (`PureAuxMacroLift.compilePureAuxComp`, all 13
`Comp` constructors). -/
@[expose] def compilePureAuxPipe {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux) :
    PipeBundle S₁ S₂ O₁ O₂ I₁ I₂ where
  Pre _ := True
  mapCtx := mapCtx M.fSort auxT
  mapTy := Computational.Proofs.ReductionDsl.MacroLift.mapTy M.fSort
  mapEnv := mapEnvAux M.fSort toDen aux
  mapVal := Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen
  liftComp c _ := compilePureAuxComp M c
  pullAns := sp.pullAns
  pullQDom := sp.pullQDom
  pullSiteD W₂ :=
    ⟨fun o x => exprWork W₂.f (M.opMacro o) (.cons (Computational.Proofs.ReductionDsl.MacroLift.toVal M.fSort toDen _ x) (.cons aux .nil)),
     sp.sampW W₂, sp.queryW W₂⟩
  pullAst := pureAuxPullAst M
  EncRel := sp.EncRel
  depthMul := sp.depthMul
  depthAdd := 0
  pullQWt wt₂ ws₂ g := (M.queryMacro g).queries wt₂ ws₂
  pullSWt wt₂ ws₂ s := (M.sampMacro s).queries wt₂ ws₂
  envFitsW_transport hEnc ρ hEnv := by
    induction ρ with
    | nil => exact ⟨sp.hAuxFits hEnc, trivial⟩
    | cons x ρ' ih => exact ⟨sp.hValFits hEnc _ x hEnv.1, ih hEnv.2⟩
  gsupp_transport A₂ c _ ρ y₂ hy₂ := gsupp_compilePureAuxComp_sub M toDen aux sp A₂ c ρ y₂ hy₂
  compFitsW_transport hEnc A₂ c _ ρ hEnv hF _ := compilePureAuxPipe_compFitsW M toDen aux sp hEnc A₂ c ρ hEnv hF
  compQFit_transport A₂ Q₂ c _ ρ hQ := compilePureAuxPipe_compQFit M toDen aux sp A₂ Q₂ c ρ hQ
  dynX_transport A₂ W₂ c _ ρ := compilePureAuxPipe_dynX M toDen aux sp A₂ W₂ c ρ
  astCompM_transport sp₂ c _ := le_of_eq (astCompM_compilePureAuxComp M sp₂ c)
  cDepth_transport c _ := compilePureAuxPipe_cDepth M toDen aux sp c
  queries_transport wt₂ ws₂ c _ :=
    compilePureAuxComp_queries_le M _ _ wt₂ ws₂ (fun _ => le_rfl) (fun _ => le_rfl) c

/-! ### 4.5 Composed Session Lowering Pipelines (`sessionPureAuxPipe`, `sessionElimDynPipe`) -/

/-- **Session `compilePureAuxComp` full 4-stage pipeline**:
`compilePureAuxComp → liftC → dropSamplePtC → reSampC`, assembled via `PipeBundle.comp`. -/
@[expose] def sessionPureAuxPipe {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {S₁ : Sig} {O₁ : Ops S₁} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁ (withAtomicSmp I₂) auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (sp : PureAuxPipeSpec M toDen aux)
    (Emb : TEmbed T T') (tbl : OpQTbl O₂ T') (stbl : SampQTbl (withAtomicSmp I₂) T')
    (hSamp : ∀ A, SampTblSuppOK (withAtomicSmp I₂) Emb tbl stbl A)
    (hQDomSamp : ∀ (Q : ∀ g : (withOpQ (withAtomicSmp I₂) Emb tbl stbl).Tag,
      ((withOpQ (withAtomicSmp I₂) Emb tbl stbl).dom g).denote → Prop)
      (s : (withAtomicSmp I₂).smp.Samp) (hs : (stbl s).isSome = true)
      (x : ((withAtomicSmp I₂).smp.sDom s).denote),
      Q (.inr (.inl ⟨s, hs⟩)) x)
    (hfin₂ : ∀ A : AnsPred (withAtomicSmp I₂), GsuppFiniteAll (withAtomicSmp I₂) A)
    (fS : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₂) Emb tbl stbl)))
    (hSub : SampSuppSub fS)
    (hfinB : ∀ A, GsuppFiniteAll (withBaseSmp (withOpQ (withAtomicSmp I₂) Emb tbl stbl)) A) :
    PipeBundle S₁ (atomicSig ℓ Pt) O₁ O₂ I₁
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₂) Emb tbl stbl)) fS) :=
  (compilePureAuxPipe M toDen aux sp).comp
    ((liftCUntabledPipe (withAtomicSmp I₂) Emb tbl stbl hSamp hQDomSamp hfin₂).comp
      ((dropSamplePtPipe (withOpQ (withAtomicSmp I₂) Emb tbl stbl)).comp
        (reSampPipe fS hSub hfinB)))

/-- **Session `elimDynComp` full 4-stage pipeline**:
`elimDynComp → liftC → dropSamplePtC → reSampC`, assembled via `PipeBundle.comp`. -/
@[expose] def sessionElimDynPipe {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (L : PureOpLift ℓ Pt O) (I : Iface (atomicSig ℓ Pt) T)
    (idA idB : IdentityKey) (hs : ElimDynPipeSpec (withAtomicSmp I) L idA idB)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I) T')
    (hSamp : ∀ A, SampTblSuppOK (withAtomicSmp I) Emb tbl stbl A)
    (hQDomSamp : ∀ (Q : ∀ g : (withOpQ (withAtomicSmp I) Emb tbl stbl).Tag,
      ((withOpQ (withAtomicSmp I) Emb tbl stbl).dom g).denote → Prop)
      (s : (withAtomicSmp I).smp.Samp) (hs' : (stbl s).isSome = true)
      (x : ((withAtomicSmp I).smp.sDom s).denote),
      Q (.inr (.inl ⟨s, hs'⟩)) x)
    (hfinI : ∀ A : AnsPred (withAtomicSmp I), GsuppFiniteAll (withAtomicSmp I) A)
    (fS : SampFn (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)))
    (hSub : SampSuppSub fS)
    (hfinB : ∀ A, GsuppFiniteAll (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)) A) :
    PipeBundle (atomicSig ℓ Pt) (atomicSig ℓ Pt) (dynExtOps O) O (withAtomicSmp I)
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)) fS) :=
  (elimDynPipe L (withAtomicSmp I) idA idB hs).comp
    ((liftCUntabledPipe (withAtomicSmp I) Emb tbl stbl hSamp hQDomSamp hfinI).comp
      ((dropSamplePtPipe (withOpQ (withAtomicSmp I) Emb tbl stbl)).comp
        (reSampPipe fS hSub hfinB)))

end SessionPipelines

/-! ## §5. Family (iii): PQXDH Lowering Pipelines (`mapQueryPipe`, `canonAuthPrimPipe`, `canonAuthSigDdhPipe`) -/

section PqxdhPipelines

/-- Per-tag specification for lifting `CanonComp.mapQueryComp fQ` into a `PipeBundle` across
all 13 `Comp` constructors. -/
structure MapQueryPipeSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) where
  TagOK : I.Tag → Prop
  pullAns : AnsPred I → AnsPred I
  pullQDom : (∀ g : I.Tag, (I.dom g).denote → Prop) → (∀ g : I.Tag, (I.dom g).denote → Prop)
  pullSiteD : SiteD pqAtomicOps I → SiteD pqAtomicOps I
  hSiteDf : ∀ W, (pullSiteD W).f = W.f
  hSiteDs : ∀ W, (pullSiteD W).s = W.s
  EncRel : ℕ → ((b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) →
    ((b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) → Prop
  fitQ : ℕ → ((b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) →
    ((b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool) →
    ∀ g : I.Tag, (I.dom g).denote → Prop := fun _ _ _ _ _ => True
  astOv : AstCostSpec pqAtomicSig pqAtomicOps I → I.Tag → ℕ
  depthMul : ℕ
  hDepthMul : 1 ≤ depthMul
  qWt : (I.Tag → ℕ) → (I.smp.Samp → ℕ) → I.Tag → ℕ
  hGsupp : ∀ (A₂ : AnsPred I) {Γ : List (Ty pqAtomicSig)} (g : I.Tag), TagOK g →
    ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ) (y : (I.cod g).denote),
      y ∈ gsupp I A₂ (wireEval (fQ g e) ρ) → pullAns A₂ g (e.eval ρ) y
  hFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ (A₂ : AnsPred I) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag), TagOK g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      EnvFitsW w enc₁ ρ →
      exprFitsW w enc₁ e ρ →
      (∀ y, pullAns A₂ g (e.eval ρ) y → ValFitsW w enc₁ (I.cod g) y) →
      fitQ w enc₁ enc₂ g (e.eval ρ) →
      compFitsW w enc₂ A₂ (fQ g e) ρ
  hEnvFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ),
    EnvFitsW w enc₁ ρ → EnvFitsW w enc₂ ρ
  hExprFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ), exprFitsW w enc₁ e ρ → exprFitsW w enc₂ e ρ
  hValFits : ∀ {w enc₁ enc₂}, EncRel w enc₁ enc₂ → ∀ (t : Ty pqAtomicSig) (x : t.denote),
    ValFitsW w enc₁ t x → ValFitsW w enc₂ t x
  hQFit : ∀ (A₂ : AnsPred I) (Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} (g : I.Tag), TagOK g →
    ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      pullQDom Q₂ g (e.eval ρ) → compQFit A₂ Q₂ (fQ g e) ρ
  hDynX : ∀ (A₂ : AnsPred I) (W₂ : SiteD pqAtomicOps I) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag), TagOK g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      dynX A₂ W₂ (fQ g e) ρ ≤ exprWork W₂.f e ρ + (pullSiteD W₂).q g (e.eval ρ)
  hAst : ∀ (sp₂ : AstCostSpec pqAtomicSig pqAtomicOps I) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag), TagOK g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      astCompM sp₂ (fQ g e) ≤ astOv sp₂ g + astExprM sp₂ e
  hDepth : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), TagOK g →
    ∀ (e : Expr pqAtomicOps Γ (I.dom g)), cDepth (fQ g e) ≤ depthMul * (eDepth e + 1)
  hQueries : ∀ (wt₂ : I.Tag → ℕ) (ws₂ : I.smp.Samp → ℕ) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag), TagOK g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).queries wt₂ ws₂ ≤ qWt wt₂ ws₂ g
  hfin : ∀ A₁ : AnsPred I, GsuppFiniteAll I A₁

theorem gsupp_mapQueryComp_sub {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)}
    (sp : MapQueryPipeSpec I @fQ) (A₂ : AnsPred I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn sp.TagOK c →
      ∀ (ρ : Env Γ) (y : t.denote),
        y ∈ gsupp I A₂ (wireEval (mapQueryComp @fQ c) ρ) →
        y ∈ gsupp I (sp.pullAns A₂) (wireEval c ρ) := by
  let A₁ := sp.pullAns A₂
  have hPure : ∀ {α : Type} (a y : α), y ∈ gsupp I A₂ (pure a) → y ∈ gsupp I A₁ (pure a) :=
    fun a y h => (mem_gsupp_pure_iff a y).2 ((mem_gsupp_pure_iff a y).1 h)
  have hBind : ∀ {α β : Type}
      {oa₂ oa₁ : OracleComp (unifSpec + wireSpec I) α}
      {k₂ k₁ : α → OracleComp (unifSpec + wireSpec I) β}
      (_ : ∀ x, x ∈ gsupp I A₂ oa₂ → x ∈ gsupp I A₁ oa₁)
      (_ : ∀ x y, y ∈ gsupp I A₂ (k₂ x) → y ∈ gsupp I A₁ (k₁ x))
      (y : β), y ∈ gsupp I A₂ (oa₂ >>= k₂) → y ∈ gsupp I A₁ (oa₁ >>= k₁) := fun hoa hk y hy => by
    obtain ⟨x, hx, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
    exact (mem_gsupp_bind_iff _ _ _).2 ⟨x, hoa x hx, hk x y hyx⟩
  intro Γ t c; induction c with
  | ret e => intro _ ρ y hy; exact hPure (e.eval ρ) y hy
  | sample s e =>
      intro _ ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      rw [gsupp_coins_eq_support_local] at hy ⊢; exact hy
  | query g e =>
      intro hg ρ y hy; dsimp only [mapQueryComp] at hy
      exact (gsupp_query_iff A₁ g (e.eval ρ) y).2 (sp.hGsupp A₂ g hg e ρ y hy)
  | bind _ _ ihc ihk => intro h ρ y hy; exact hBind (ihc h.1 ρ) (fun x => ihk h.2 (.cons x ρ)) y hy
  | ite _ _ _ ihc ihd =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      split_ifs at hy ⊢ <;> [exact ihc h.1 ρ y hy; exact ihd h.2 ρ y hy]
  | caseOpt e _ _ ihn ihs =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hy; exact ihn h.1 ρ y hy
      | some x => rw [he] at hy; exact ihs h.2 (.cons x ρ) y hy
  | caseSum e _ _ ihl ihr =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hy; exact ihl h.1 (.cons x ρ) y hy
      | inr x => rw [he] at hy; exact ihr h.2 (.cons x ρ) y hy
  | iter n e body ihb =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval, QueriesIn] at h hy ⊢
      generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hPure x0 y hy
      | succ k ih => exact hBind (ihb h (.cons x0 ρ)) (fun a y' => ih y' a) y hy
  | findM K l _ ihp =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure none y hy
      | cons x xs ih =>
          exact hBind (ihp h (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure (some x) y' hy']) y hy
  | anyM K l _ ihp =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure false y hy
      | cons x xs ih =>
          exact hBind (ihp h (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure true y' hy']) y hy
  | mapM K l _ ihf =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure [] y hy
      | cons x xs ih =>
          exact hBind (ihf h (.cons x ρ))
            (fun y1 => hBind ih (fun ys => hPure (y1 :: ys))) y hy
  | consumeFirstM K l _ mk ihp =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure (false, []) y hy
      | cons x xs ih =>
          exact hBind (ihp h (.cons x ρ)) (fun b => by
            cases b
            · exact hBind ih (fun r => hPure (r.1, x :: r.2))
            · exact hPure (true, mk.eval (.cons x ρ) :: xs)) y hy
  | foldM K l z _ ihf =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      have h' : QueriesIn sp.TagOK _ := h; clear h
      generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hPure z0 y hy
      | cons x xs ih => exact hBind (ihf h' (.cons x (.cons z0 ρ))) (fun a y' => ih y' a) y hy

private theorem astExprM_withCQuery {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sp : AstCostSpec S O I) (cq : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM sp e = astExprM ({ sp with cQuery := cq }) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [astExprM]; rw [astExprM_withCQuery sp cq a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [astExprM]; rw [astExprM_withCQuery sp cq a, astExprM_withCQuery sp cq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [astExprM]
      rw [astExprM_withCQuery sp cq a, astExprM_withCQuery sp cq b, astExprM_withCQuery sp cq c]

theorem mapQueryPipe_compFitsW {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (sp : MapQueryPipeSpec I @fQ)
    {w : ℕ} {enc₁ enc₂ : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    (hEnc : sp.EncRel w enc₁ enc₂) (A₂ : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (hp : QueriesIn sp.TagOK c) (ρ : Env Γ)
    (hEnv : EnvFitsW w enc₁ ρ)
    (hF : compFitsW w enc₁ (sp.pullAns A₂) c ρ)
    (hQF : compQFit (sp.pullAns A₂) (sp.fitQ w enc₁ enc₂) c ρ) :
    compFitsW w enc₂ A₂ (mapQueryComp fQ c) ρ := by
  induction c with
  | ret e => exact sp.hExprFits hEnc e ρ hF
  | sample s e =>
      exact ⟨sp.hExprFits hEnc e ρ hF.1, fun y hy => sp.hValFits hEnc _ y (hF.2 y hy)⟩
  | query g e => exact sp.hFits hEnc A₂ g hp e ρ hEnv hF.1 hF.2 hQF
  | bind c _ ihc ihk =>
      exact ⟨ihc hp.1 ρ hEnv hF.1 hQF.1, fun x hx =>
        let hx₁ := gsupp_mapQueryComp_sub sp A₂ c hp.1 ρ x hx
        ⟨sp.hValFits hEnc _ x (hF.2 x hx₁).1,
         ihk hp.2 (.cons x ρ) (envFitsW_cons_local (hF.2 x hx₁).1 hEnv) (hF.2 x hx₁).2 (hQF.2 x hx₁)⟩⟩
  | ite b _ _ ihc ihd =>
      refine ⟨sp.hExprFits hEnc b ρ hF.1, ?_⟩
      dsimp only [compQFit] at hQF
      have h2 := hF.2
      split_ifs at h2 hQF ⊢
      · exact ihc hp.1 ρ hEnv h2 hQF
      · exact ihd hp.2 ρ hEnv h2 hQF
  | caseOpt e _ _ ihn ihs =>
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      refine ⟨sp.hExprFits hEnc e ρ hF.1, ?_⟩
      dsimp only [compQFit] at hQF
      have h2f := hF.2
      cases h2 : e.eval ρ with
      | none => rw [h2] at h2f hQF; exact ihn hp.1 ρ hEnv h2f hQF
      | some x =>
          rw [h2] at h2f hQF hv1
          exact ihs hp.2 (.cons x ρ) (envFitsW_cons_local hv1 hEnv) h2f hQF
  | caseSum e _ _ ihl ihr =>
      have hv1 := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ e ρ hEnv hF.1
      refine ⟨sp.hExprFits hEnc e ρ hF.1, ?_⟩
      dsimp only [compQFit] at hQF
      have h2f := hF.2
      cases h2 : e.eval ρ with
      | inl x =>
          rw [h2] at h2f hQF hv1
          exact ihl hp.1 (.cons x ρ) (envFitsW_cons_local hv1 hEnv) h2f hQF
      | inr y =>
          rw [h2] at h2f hQF hv1
          exact ihr hp.2 (.cons y ρ) (envFitsW_cons_local hv1 hEnv) h2f hQF
  | iter _ e body ih =>
      refine ⟨hF.1, sp.hExprFits hEnc e ρ hF.2.1, fun k hk a ha => ?_⟩
      have ha₁ := gsupp_mapQueryComp_sub sp A₂ (.iter k e body) hp ρ a ha
      exact ⟨sp.hValFits hEnc _ a (hF.2.2 k hk a ha₁).1,
        ih hp (.cons a ρ) (envFitsW_cons_local (hF.2.2 k hk a ha₁).1 hEnv)
          (hF.2.2 k hk a ha₁).2 (hQF k hk a ha₁)⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      exact ⟨hF.1, sp.hExprFits hEnc l ρ hF.2.1, fun x hx =>
        ih hp (.cons x ρ) (envFitsW_cons_local (hlv.2 x (List.mem_of_mem_take hx)) hEnv)
          (hF.2.2 x hx) (hQF x hx)⟩
  | consumeFirstM _ l _ mk ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      exact ⟨hF.1, sp.hExprFits hEnc l ρ hF.2.1, fun x hx =>
        ⟨ih hp (.cons x ρ) (envFitsW_cons_local (hlv.2 x (List.mem_of_mem_take hx)) hEnv)
          (hF.2.2 x hx).1 (hQF x hx),
         sp.hExprFits hEnc mk (.cons x ρ) (hF.2.2 x hx).2⟩⟩
  | foldM _ l z f ih =>
      have hlv := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w enc₁ l ρ hEnv hF.2.1
      refine ⟨hF.1, sp.hExprFits hEnc l ρ hF.2.1, sp.hExprFits hEnc z ρ hF.2.2.1,
        fun k hk x hx acc hacc => ?_⟩
      have hacc₁ : acc ∈ gsupp I (sp.pullAns A₂)
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have h := gsupp_mapQueryComp_sub sp A₂ (.foldM k (.take (.nat k) l) z f) hp ρ acc
        simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using h
          (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      have hE := hF.2.2.2 k hk x hx acc hacc₁
      exact ⟨sp.hValFits hEnc _ acc hE.1,
        ih hp (.cons x (.cons acc ρ))
          (envFitsW_cons_local (hlv.2 x (List.mem_of_getElem? hx)) (envFitsW_cons_local hE.1 hEnv))
          hE.2 (hQF k hk x hx acc hacc₁)⟩

theorem mapQueryPipe_compQFit {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (sp : MapQueryPipeSpec I @fQ)
    (A₂ : AnsPred I) (Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (hp : QueriesIn sp.TagOK c) (ρ : Env Γ)
    (hQ : compQFit (sp.pullAns A₂) (sp.pullQDom Q₂) c ρ) :
    compQFit A₂ Q₂ (mapQueryComp fQ c) ρ := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g e => exact sp.hQFit A₂ Q₂ g hp e ρ hQ
  | bind c _ ihc ihk =>
      exact ⟨ihc hp.1 ρ hQ.1, fun x hx =>
        ihk hp.2 (.cons x ρ) (hQ.2 x (gsupp_mapQueryComp_sub sp A₂ c hp.1 ρ x hx))⟩
  | ite _ _ _ ihc ihd =>
      dsimp only [mapQueryComp, compQFit] at hQ ⊢
      split_ifs at hQ ⊢ <;> [exact ihc hp.1 ρ hQ; exact ihd hp.2 ρ hQ]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [mapQueryComp, compQFit] at hQ ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hQ; exact ihn hp.1 ρ hQ
      | some x => rw [he] at hQ; exact ihs hp.2 (.cons x ρ) hQ
  | caseSum e _ _ ihl ihr =>
      dsimp only [mapQueryComp, compQFit] at hQ ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hQ; exact ihl hp.1 (.cons x ρ) hQ
      | inr y => rw [he] at hQ; exact ihr hp.2 (.cons y ρ) hQ
  | iter _ e body ih =>
      intro k hk a ha
      exact ih hp (.cons a ρ) (hQ k hk a (gsupp_mapQueryComp_sub sp A₂ (.iter k e body) hp ρ a ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      exact fun x hx => ih hp (.cons x ρ) (hQ x hx)
  | foldM _ l z f ih =>
      intro k hk x hx acc hacc
      have hacc₁ : acc ∈ gsupp I (sp.pullAns A₂)
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have h := gsupp_mapQueryComp_sub sp A₂ (.foldM k (.take (.nat k) l) z f) hp ρ acc
        simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using h
          (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      exact ih hp (.cons x (.cons acc ρ)) (hQ k hk x hx acc hacc₁)

theorem mapQueryPipe_dynX {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (sp : MapQueryPipeSpec I @fQ)
    (A₂ : AnsPred I) (W₂ : SiteD pqAtomicOps I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (hp : QueriesIn sp.TagOK c) (ρ : Env Γ) :
    dynX A₂ W₂ (mapQueryComp fQ c) ρ ≤ dynX (sp.pullAns A₂) (sp.pullSiteD W₂) c ρ := by
  let A₁ := sp.pullAns A₂
  let W₁ := sp.pullSiteD W₂
  have hfEq : W₁.f = W₂.f := sp.hSiteDf W₂
  have hsEq : W₁.s = W₂.s := sp.hSiteDs W₂
  have hfin₁ : GsuppFiniteAll I A₁ := sp.hfin A₁
  induction c with
  | ret _ => dsimp only [mapQueryComp, dynX]; rw [hfEq]
  | sample _ _ => dsimp only [mapQueryComp, dynX]; rw [hfEq, hsEq]
  | query g e => dsimp only [mapQueryComp, dynX]; rw [hfEq]; exact sp.hDynX A₂ W₂ g hp e ρ
  | bind c k ihc ihk =>
      dsimp only [mapQueryComp, dynX]
      refine Nat.add_le_add (ihc hp.1 ρ) (sSup_nat_mono ?_ ((hfin₁ (wireEval c ρ)).image _).bddAbove)
      rintro v ⟨x, hx, rfl⟩
      exact ⟨dynX A₁ W₁ k (.cons x ρ),
        ⟨x, gsupp_mapQueryComp_sub sp A₂ c hp.1 ρ x hx, rfl⟩, ihk hp.2 (.cons x ρ)⟩
  | ite _ _ _ ihc ihd =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      split_ifs
      · exact Nat.add_le_add_left (ihc hp.1 ρ) _
      · exact Nat.add_le_add_left (ihd hp.2 ρ) _
  | caseOpt e _ _ ihn ihs =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (ihn hp.1 ρ) _
      | some x => exact Nat.add_le_add_left (ihs hp.2 (.cons x ρ)) _
  | caseSum e _ _ ihl ihr =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (ihl hp.1 (.cons x ρ)) _
      | inr y => exact Nat.add_le_add_left (ihr hp.2 (.cons y ρ)) _
  | iter n e body ih =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, a, ha, rfl⟩
        exact ⟨dynX A₁ W₁ body (.cons a ρ),
          ⟨k, hk, a, gsupp_mapQueryComp_sub sp A₂ (.iter k e body) hp ρ a ha, rfl⟩, ih hp (.cons a ρ)⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin₁ (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A₁ W₁ body (.cons a ρ))) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => ih hp (.cons x ρ)) _
  | consumeFirstM K l _ mk ih =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      exact Nat.add_le_add_left
        (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K (l.eval ρ) _ _
          fun x _ => Nat.add_le_add_right (ih hp (.cons x ρ)) _) _
  | foldM K l z f ih =>
      dsimp only [mapQueryComp, dynX]; rw [hfEq]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have hacc₁ : acc ∈ gsupp I A₁
            (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := by
          have h := gsupp_mapQueryComp_sub sp A₂ (.foldM k (.take (.nat k) l) z f) hp ρ acc
          simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using h
            (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
        exact ⟨dynX A₁ W₁ f (.cons x (.cons acc ρ)),
          ⟨k, hk, x, hx, acc, hacc₁, rfl⟩, ih hp (.cons x (.cons acc ρ))⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin₁ (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX A₁ W₁ f (.cons x (.cons acc ρ)))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

theorem mapQueryPipe_cDepth {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (sp : MapQueryPipeSpec I @fQ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (hp : QueriesIn sp.TagOK c) :
    cDepth (mapQueryComp fQ c) ≤ sp.depthMul * cDepth c + 0 := by
  have hM1 := sp.hDepthMul
  suffices h : cDepth (mapQueryComp fQ c) ≤ sp.depthMul * cDepth c by omega
  induction c with
  | ret e | sample _ e =>
      dsimp only [mapQueryComp, cDepth]
      exact Nat.le_mul_of_pos_left _ (by omega)
  | query g e => exact sp.hDepth g hp e
  | bind _ _ ih1 ih2 =>
      dsimp only [mapQueryComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have := max_le ((ih1 hp.1).trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        ((ih2 hp.2).trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      dsimp only [mapQueryComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have hb : eDepth b ≤ sp.depthMul * eDepth b := Nat.le_mul_of_pos_left _ (by omega)
      have h23 := max_le ((ih1 hp.1).trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        ((ih2 hp.2).trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hb.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [mapQueryComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have he : eDepth e ≤ sp.depthMul * eDepth e := Nat.le_mul_of_pos_left _ (by omega)
      have := max_le (he.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        ((ih hp).trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | consumeFirstM _ l _ m ih =>
      dsimp only [mapQueryComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have hl : eDepth l ≤ sp.depthMul * eDepth l := Nat.le_mul_of_pos_left _ (by omega)
      have hm : eDepth m ≤ sp.depthMul * eDepth m := Nat.le_mul_of_pos_left _ (by omega)
      have h23 := max_le ((ih hp).trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (hm.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega
  | foldM _ l z _ ih =>
      dsimp only [mapQueryComp, cDepth]; rw [Nat.mul_add, Nat.mul_one]
      have hl : eDepth l ≤ sp.depthMul * eDepth l := Nat.le_mul_of_pos_left _ (by omega)
      have hz : eDepth z ≤ sp.depthMul * eDepth z := Nat.le_mul_of_pos_left _ (by omega)
      have h23 := max_le (hz.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        ((ih hp).trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      have h123 := max_le (hl.trans (Nat.mul_le_mul_left sp.depthMul (le_max_left _ _)))
        (h23.trans (Nat.mul_le_mul_left sp.depthMul (le_max_right _ _)))
      omega

/-- **Generic PQXDH `mapQueryComp` pipeline bundle** (all 13 `Comp` constructors). -/
@[expose] def mapQueryPipe {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (sp : MapQueryPipeSpec I @fQ) :
    PipeBundle pqAtomicSig pqAtomicSig pqAtomicOps pqAtomicOps I I where
  Pre c := QueriesIn sp.TagOK c
  mapCtx := _root_.id
  mapTy := _root_.id
  mapEnv := _root_.id
  mapVal _ := _root_.id
  liftComp c _ := mapQueryComp fQ c
  pullAns := sp.pullAns
  pullQDom := sp.pullQDom
  pullSiteD := sp.pullSiteD
  pullAst sp₂ := { sp₂ with cQuery := fun g => sp.astOv sp₂ g }
  EncRel := sp.EncRel
  fitQ := sp.fitQ
  depthMul := sp.depthMul
  depthAdd := 0
  pullQWt := sp.qWt
  pullSWt _ ws₂ := ws₂
  envFitsW_transport hEnc ρ hEnv := sp.hEnvFits hEnc ρ hEnv
  gsupp_transport A₂ c hp ρ y hy := ⟨y, gsupp_mapQueryComp_sub sp A₂ c hp ρ y hy, rfl⟩
  compFitsW_transport hEnc A₂ c hp ρ hEnv hF hQF :=
    mapQueryPipe_compFitsW I @fQ sp hEnc A₂ c hp ρ hEnv hF hQF
  compQFit_transport A₂ Q₂ c hp ρ hQ := mapQueryPipe_compQFit I @fQ sp A₂ Q₂ c hp ρ hQ
  dynX_transport A₂ W₂ c hp ρ := mapQueryPipe_dynX I @fQ sp A₂ W₂ c hp ρ
  astCompM_transport sp₂ c hp := by
    have hE := fun {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ' t') =>
      astExprM_withCQuery sp₂ (fun g => sp.astOv sp₂ g) e
    induction c with
    | ret e | sample _ e => dsimp only [mapQueryComp, astCompM]; rw [hE e]
    | query g e => dsimp only [mapQueryComp, astCompM]; rw [← hE e]; exact sp.hAst sp₂ g hp e
    | bind _ _ ih1 ih2 =>
        dsimp only [mapQueryComp, astCompM]; have := ih1 hp.1; have := ih2 hp.2; omega
    | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
        dsimp only [mapQueryComp, astCompM]; rw [← hE b]
        have := ih1 hp.1; have := ih2 hp.2; omega
    | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
        dsimp only [mapQueryComp, astCompM]; rw [← hE e]; have := ih hp; omega
    | consumeFirstM _ l _ m ih =>
        dsimp only [mapQueryComp, astCompM]; rw [← hE l, ← hE m]; have := ih hp; omega
    | foldM _ l z _ ih =>
        dsimp only [mapQueryComp, astCompM]; rw [← hE l, ← hE z]; have := ih hp; omega
  cDepth_transport c hp := mapQueryPipe_cDepth I @fQ sp c hp
  queries_transport wt₂ ws₂ c hp := by
    induction c with
    | ret _ | sample _ _ => exact le_rfl
    | query g e => exact sp.hQueries wt₂ ws₂ g hp e
    | bind _ _ ih1 ih2 => exact Nat.add_le_add (ih1 hp.1) (ih2 hp.2)
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact max_le_max (ih1 hp.1) (ih2 hp.2)
    | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
    | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
        exact Nat.mul_le_mul_left n (ih hp)

/-- **PQXDH `canonAuthPrimC` pipeline bundle** (`CanonComp.canonAuthPrimC W`, instantiated via
`mapQueryPipe` on `pqAuthPrimIface`). -/
@[expose] def canonAuthPrimPipe (W : CanonWidths)
    (sp : MapQueryPipeSpec pqAuthPrimIface
      (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)) :
    PipeBundle pqAtomicSig pqAtomicSig pqAtomicOps pqAtomicOps pqAuthPrimIface pqAuthPrimIface :=
  mapQueryPipe pqAuthPrimIface _ sp

/-- **PQXDH `canonAuthSigDdhC` pipeline bundle** (`CanonComp.canonAuthSigDdhC W`, instantiated via
`mapQueryPipe` on `pqAuthSigAndDdhIface`). -/
@[expose] def canonAuthSigDdhPipe (W : CanonWidths)
    (sp : MapQueryPipeSpec pqAuthSigAndDdhIface (fun g e => canonAuthSigDdhQuery W g e)) :
    PipeBundle pqAtomicSig pqAtomicSig pqAtomicOps pqAtomicOps
      pqAuthSigAndDdhIface pqAuthSigAndDdhIface :=
  mapQueryPipe pqAuthSigAndDdhIface _ sp

/-- **Composed PQXDH `pqAuthPrimIface` 3-stage pipeline**:
`mapComp → reSampC → canonAuthPrimC` (over `reSampI pqAuthPrimIface fS` or pre-reSamp),
assembled via `PipeBundle.comp`. -/
@[expose] def pqxdhAuthPrimPipe {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ _}
    (H : OpsHom S₁ pqAtomicSig O₁ pqAtomicOps)
    (HI : IfaceHom S₁ pqAtomicSig I₁ pqAuthPrimIface H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → pqAtomicSig.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    (hIoW : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      pqAtomicOps.ioW (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x)) = O₁.ioW o x)
    (W : CanonWidths)
    (sp : MapQueryPipeSpec pqAuthPrimIface
      (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e))
    (fS : SampFn pqAuthPrimIface) (hSub : SampSuppSub fS)
    (hfin : ∀ A : AnsPred pqAuthPrimIface, GsuppFiniteAll pqAuthPrimIface A) :
    PipeBundle S₁ pqAtomicSig O₁ pqAtomicOps I₁ (reSampI pqAuthPrimIface fS) :=
  (mapCompPipe H HI ofDen hToOf hIoW).comp
    ((canonAuthPrimPipe W sp).comp (reSampPipe fS hSub hfin))

/-- **Composed PQXDH `pqAuthSigAndDdhIface` 3-stage pipeline**:
`mapComp → canonAuthSigDdhC → reSampC`, assembled via `PipeBundle.comp`. -/
@[expose] def pqxdhAuthSigDdhPipe {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ _}
    (H : OpsHom S₁ pqAtomicSig O₁ pqAtomicOps)
    (HI : IfaceHom S₁ pqAtomicSig I₁ pqAuthSigAndDdhIface H.fSort H.toDen)
    (ofDen : (b : S₁.Base) → pqAtomicSig.den (H.fSort b) → S₁.den b)
    (hToOf : ∀ b y, H.toDen b (ofDen b y) = y)
    (hIoW : ∀ (o : O₁.Op) (x : (O₁.dom o).denote),
      pqAtomicOps.ioW (H.fOp o) (castDen (H.dom_eq o) (toVal H.fSort H.toDen _ x)) = O₁.ioW o x)
    (W : CanonWidths)
    (sp : MapQueryPipeSpec pqAuthSigAndDdhIface (fun g e => canonAuthSigDdhQuery W g e))
    (fS : SampFn pqAuthSigAndDdhIface) (hSub : SampSuppSub fS)
    (hfin : ∀ A : AnsPred pqAuthSigAndDdhIface, GsuppFiniteAll pqAuthSigAndDdhIface A) :
    PipeBundle S₁ pqAtomicSig O₁ pqAtomicOps I₁ (reSampI pqAuthSigAndDdhIface fS) :=
  (mapCompPipe H HI ofDen hToOf hIoW).comp
    ((canonAuthSigDdhPipe W sp).comp (reSampPipe fS hSub hfin))

end PqxdhPipelines

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
