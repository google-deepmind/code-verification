/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec3  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindBudgetRAM  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindHandle2  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineLitBnd
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BitCopy
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindFuelSim2

/-!
# Compiled `redsHalted` Resource, Description, Per-Kind Fuel, and Restricted Halting Bounds (`HaltedCompBounds`, D1-2)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax

open scoped BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr OracleRAMTransducer
  TwoStageRAMTransducer RAMWordWindow RAMWidthOK Fits ramTime ramProgramBits)
open _root_.MainSecurity.RAMBound (adviceBudget ramTimeK ramQueryIOK ramTime0 RAMTwoStageTotalTime
  RAMKindBudget RAMKindBudget2)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction bits AtomicPureOp atomicSig atomicPureOps atomicE2EOps
  e2eKeyIndTargetIface e2eSessionTargetIface prefixCtxT keyIndQT keyIndRT keyIndQenc get_liftRen)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec bhE2ECostBudget
  bhE2ECostBudgetMin bhE2ECostBudgetByKind bhE2ECostBudgetByKindN bhKindCounts)
open _root_.CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open _root_.CryptoVerification.E2E.RAM (BhG SessG ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted
  redsHalted_kindRed_totalCost_le_min redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr renComp)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl RestQ withOpQ
  Iface.addRest qFree guardQ liftE liftC liftRed liftRed2 Comp.inlR inlRed inlRed2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (pqxdhRawPost pqxdhRawEntry e2ePbTake
  e2eRawTbl modelRawTbl e2eRest)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons exprNodes compNodes compLitW compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP
  GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK
  initPC_caps handlePC_caps finishPC_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps ExtWOp exprOpW
  compOpW compSize_le_two_dslCompSize compileComp_genW_op genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2 Red2Ops
  codecRC2_pre_and_frames)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode compileExpr exprLen
  exprReq exprExtra codeUn codeBin codeTern codeIte codeLet codeCaseOpt codeCaseSum
  blockAt_cast bits_pos)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampW SampL
  QueryCode QueryW concreteExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok
  concreteExtCodeC_extWC concreteExtCodeC_extLC)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase
  compilePhase_length compileRed)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC initPC handlePC finishPC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (codecRC2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB phaseOverhead
  compileRedB_tInit compileRedB_tStep compileRedB_tFin dsl_phase_cost_le_totalCost)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn asmCompileComp_okOn_on
  gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2 gen2_of_asmOn_ops)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  size_reSampR size_reSampR2 totalCost_reSampR2)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le_193 bits_capK_le_w)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF GenOKC.toF genCF_bind costAtS
  costAtS_le_cost eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (ramTwoStageTotalTime_withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
  (withKindFuels_compileCodecB_descBits withKindFuels2_compileRed2B_PW_descBits
   stageTimes_of_totalTime handlerFuels_le_of_totalTime)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (exprUnInl compUnInl compOpSizeCap
  compFullTbl compFullEMF)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (PostLe60 atomicE2EOps_one_le_cost
  modelRawTbl_postLe60 zeroStepAtZero zeroStepAtZero_descBits zeroStepAtZero_total
  zeroStepAtZero_tStep_le zeroStepAtZero_kindBudget hwPos compKindIface pureKindRedOf
  pureKindRedOf_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface
  liftPureRed2)

/-! ## 1. `sessionIOBound`, Codec-Parametric Pure-Lifted `redsHalted`, and Tight Size / Node Bounds -/

section SessionIOAndPureHalted

theorem five12_le_sessionIOBound (ℓ qep n : ℕ) : 512 ≤ sessionIOBound ℓ qep n := by
  simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; pm_omega

theorem nine_ell_le_of_ramWidthOK {w T ℓ qep n : ℕ} (hw : w ≤ 192)
    (hW : RAMWidthOK w T (sessionIOBound ℓ qep n)) : 9 * ℓ + 2 ≤ 2 ^ 193 := by
  unfold RAMWidthOK at hW; set M := (T + sessionIOBound ℓ qep n + 1) * (w + 1)
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hpow : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) (hW.trans hw)
  have hle : 18 * ℓ + 1 ≤ M :=
    (by simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; pm_omega :
      18 * ℓ + 1 ≤ T + sessionIOBound ℓ qep n + 1).trans (Nat.le_mul_of_pos_right _ (by pm_omega))
  have : (2 : ℕ) ^ 192 * 2 = 2 ^ 193 := by norm_num
  pm_omega

@[expose] def castHandle1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {σ Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.prod R₀ σ)) : Comp O I [σ, Q₁] (.prod R₁ σ) := hQ ▸ hR ▸ c

@[expose] def castPre2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {σ π ch Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.sum (.prod R₀ σ) (.prod ch (.prod π σ)))) :
    Comp O I [σ, Q₁] (.sum (.prod R₁ σ) (.prod ch (.prod π σ))) := hQ ▸ hR ▸ c

@[expose] def castRes2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {σ π rIn2 R₀ R₁ : Ty S₀} (hR : R₁ = R₀)
    (c : Comp O I [σ, π, rIn2] (.prod R₀ σ)) : Comp O I [σ, π, rIn2] (.prod R₁ σ) := hR ▸ c

@[expose] def withGameCodec1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {C₀ : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    (R : CostedReduction O I G C₀ rIn aIn aOut out) (Cd : GameCodec S₀ G)
    (hQ : Cd.Q = C₀.Q) (hR : Cd.R = C₀.R) : CostedReduction O I G Cd rIn aIn aOut out where
  σ := R.σ; init := R.init; handle := castHandle1 hQ hR R.handle; finish := R.finish

@[expose] def withGameCodec2 {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {C₀ : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G C₀ rIn aIn aOut ch rIn2 out) (Cd : GameCodec S₀ G)
    (hQ : Cd.Q = C₀.Q) (hR : Cd.R = C₀.R) :
    TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := R.init; handlePre := castPre2 hQ hR R.handlePre
  chDone := R.chDone; resume := castRes2 hR R.resume
  handlePost := castHandle1 hQ hR R.handlePost; finish := R.finish

@[simp] theorem castHandle1_cost {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σ Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.prod R₀ σ)) : (castHandle1 hQ hR c).cost = c.cost := by
  cases hQ; cases hR; rfl

@[simp] theorem castPre2_cost {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σ π ch Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.sum (.prod R₀ σ) (.prod ch (.prod π σ)))) :
    (castPre2 hQ hR c).cost = c.cost := by cases hQ; cases hR; rfl

@[simp] theorem castRes2_cost {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σ π rIn2 R₀ R₁ : Ty S₀} (hR : R₁ = R₀)
    (c : Comp O I [σ, π, rIn2] (.prod R₀ σ)) : (castRes2 hR c).cost = c.cost := by
  cases hR; rfl

@[simp] theorem withGameCodec1_size {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {C₀ : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    (R : CostedReduction O I G C₀ rIn aIn aOut out) (Cd : GameCodec S₀ G)
    (hQ : Cd.Q = C₀.Q) (hR : Cd.R = C₀.R) : (withGameCodec1 R Cd hQ hR).size = R.size := by
  have h1 : ∀ {Q₁ R₁} (hq : Q₁ = C₀.Q) (hr : R₁ = C₀.R), (castHandle1 hq hr R.handle).size = R.handle.size := fun hq hr => by cases hq; cases hr; rfl
  simp only [withGameCodec1, CostedReduction.size, h1 hQ hR]

@[simp] theorem withGameCodec2_size {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {C₀ : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G C₀ rIn aIn aOut ch rIn2 out) (Cd : GameCodec S₀ G)
    (hQ : Cd.Q = C₀.Q) (hR : Cd.R = C₀.R) : (withGameCodec2 R Cd hQ hR).size = R.size := by
  have h1 : ∀ {Q₁ R₁} (hq : Q₁ = C₀.Q) (hr : R₁ = C₀.R), (castPre2 hq hr R.handlePre).size = R.handlePre.size := fun hq hr => by cases hq; cases hr; rfl
  have h2 : ∀ {R₁} (hr : R₁ = C₀.R), (castRes2 hr R.resume).size = R.resume.size := fun hr => by cases hr; rfl
  have h3 : ∀ {Q₁ R₁} (hq : Q₁ = C₀.Q) (hr : R₁ = C₀.R), (castHandle1 hq hr R.handlePost).size = R.handlePost.size := fun hq hr => by cases hq; cases hr; rfl
  simp only [withGameCodec2, TwoStageCostedReduction.size, h1 hQ hR, h2 hR, h3 hQ hR]

private theorem withGameCodec1_totalCost_le {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {C₀ : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀} (R : CostedReduction O I G C₀ rIn aIn aOut out)
    (Cd : GameCodec S₀ G) (hQ : Cd.Q = C₀.Q) (hR : Cd.R = C₀.R)
    (hcc : Cd.codecCost ≤ C₀.codecCost) (q : ℕ) :
    (withGameCodec1 R Cd hQ hR).totalCost q ≤ R.totalCost q := by
  simp only [withGameCodec1, CostedReduction.totalCost, castHandle1_cost]
  have := Nat.mul_le_mul_left q (by pm_omega :
    max I.uCost (R.handle.cost + Cd.codecCost) ≤ max I.uCost (R.handle.cost + C₀.codecCost))
  pm_omega

private theorem liftRestRed2_totalCost_le60 {S₀ : Sig} {O : Ops S₀} {ι ι' κ : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀} (Rt : RestQ S₀ T')
    (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRestRed2 I Emb tbl stbl Rt R).totalCost q ≤ 122 * R.totalCost q := by
  have hInl : ∀ {Γ t} (c : Comp O (withOpQ I Emb tbl stbl) Γ t), (Comp.inlR _ Rt c).cost = c.cost :=
    fun c => by induction c <;> simp_all only [Comp.inlR, Comp.cost, Iface.addRest, Sum.elim_inl]
  have lc : ∀ {Γ t} (c : Comp O I Γ t), (liftC I Emb tbl stbl c).cost ≤ 122 * c.cost :=
    fun c => (Inst1.liftC_cost_le60 (I := I) (Emb := Emb) (tbl := tbl) (stbl := stbl) hc1 hP c).2
  have hi := lc R.init; have hp := lc R.handlePre; have hc := lc R.chDone
  have hr := lc R.resume; have ho := lc R.handlePost; have hf := lc R.finish
  have hmax : max I.uCost (max (liftC I Emb tbl stbl R.handlePre).cost
      (liftC I Emb tbl stbl R.handlePost).cost + Cd.codecCost) ≤
      122 * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) := by
    have : max (liftC I Emb tbl stbl R.handlePre).cost (liftC I Emb tbl stbl R.handlePost).cost ≤
        122 * max R.handlePre.cost R.handlePost.cost :=
      max_le (hp.trans (Nat.mul_le_mul_left 122 (le_max_left _ _)))
        (ho.trans (Nat.mul_le_mul_left 122 (le_max_right _ _)))
    pm_omega
  have hqm := Nat.mul_le_mul_left q hmax
  have hqr : q * (122 * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) =
      122 * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) := by ring
  dsimp only [liftRestRed2, inlRed2, liftRed2, TwoStageCostedReduction.totalCost]
  rw [hInl, hInl, hInl, hInl, hInl, hInl,
    show (Iface.addRest (withOpQ I Emb tbl stbl) Rt).uCost = I.uCost from rfl]; pm_omega

private theorem haltedPurePrefixRed2Cd_totalCost_of_un {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {qep w : ℕ} {hw : 0 < w}
    {b : SignalPqxdh.QueryBudget} {qStart qDR qInst k q B : ℕ}
    {Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ)}
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hcc : Cd.codecCost ≤ 64)
    (hUn : ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k).totalCost q ≤ B) :
    (withGameCodec2 (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw)
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k))) Cd hQ hR).totalCost q ≤ 122 * B := by
  have hW2 : ∀ (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw)
      (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool), (withGameCodec2 R Cd hQ hR).totalCost q ≤ R.totalCost q := fun R => by
    simp only [withGameCodec2, TwoStageCostedReduction.totalCost, castPre2_cost, castRes2_cost,
      castHandle1_cost]
    have := Nat.mul_le_mul_left q (by pm_omega :
      max (prefixLiftIface ℓ Pt MP w hw).uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) ≤
      max (prefixLiftIface ℓ Pt MP w hw).uCost (max R.handlePre.cost R.handlePost.cost + 64))
    pm_omega
  have hRe : (reSampR2 (e2eSessionReSampFn ℓ Pt w hw)
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k)).totalCost q ≤ B := by rw [totalCost_reSampR2]; exact hUn
  exact (hW2 _).trans <| (PureifyOps.pureifyRed2_totalCost _ _ q).le.trans <|
    (liftRestRed2_totalCost_le60 (I := Inst2.e2eSessionTargetIfaceR ℓ Pt w hw) _
      (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP) _ q).trans (Nat.mul_le_mul_left 122 hRe)

@[expose] def haltedPureKindRedCd (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R) :
    CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) (BhG S ℓ) Cd
      .unit .unit .bool .bool :=
  withGameCodec1 (pureKindRedOf S ℓ Pt MP w hw
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed) Cd hQ hR

@[expose] def haltedPurePrefixRed2Cd (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw) (BhG S ℓ) Cd
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  withGameCodec2 (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw)
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k))) Cd hQ hR

theorem haltedPureKindRedCd_totalCost_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hcc : Cd.codecCost ≤ 64) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    (haltedPureKindRedCd S ℓ Pt MP qep w hw b qStart qDR qInst Cd hQ hR).totalCost qTot ≤
      122 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
  (withGameCodec1_totalCost_le _ Cd hQ hR hcc _).trans
    (pureKindRedOf_totalCost_le S ℓ Pt MP w hw _
      (redsHalted_kindRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
        MP.sp.decT MP.sp.encT b qStart qs))

/-! ### Tight `.size` and `compNodes` bounds on `haltedPureKindRedCd` & `haltedPurePrefixRed2Cd` -/

private theorem exprNodes_le_size {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : exprNodes e ≤ e.size := by
  induction e with
  | nat n => have := bits_pos n; simp only [exprNodes, Expr.size]; pm_omega
  | mulK k _ _ | divK k _ _ | modK k _ _ => have := bits_pos k; simp only [exprNodes, Expr.size]; pm_omega
  | _ => simp only [exprNodes, Expr.size]; pm_omega

theorem compNodes_le_size {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) : compNodes c ≤ c.size := by
  induction c with
  | bind _ _ _ _ => simp only [compNodes, Comp.size]; pm_omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := exprNodes_le_size l; have := exprNodes_le_size mk
      simp only [compNodes, Comp.size]; pm_omega
  | ret e | sample _ e | query _ e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := exprNodes_le_size e; simp only [compNodes, Comp.size]; pm_omega

private theorem expr_one_le_size {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : 1 ≤ e.size :=
  (by cases e <;> simp only [exprNodes] <;> pm_omega : 1 ≤ exprNodes e).trans (exprNodes_le_size e)

@[simp] private theorem expr_renameM_size {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    {t : Ty S₀} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) : (e.renameM f).size = e.size := by
  induction e generalizing Γ₂ <;> simp_all only [Expr.renameM, Expr.size]

@[simp] private theorem comp_renameM_size {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u)
    (c : Comp O I Γ₁ t) : (c.renameM f).size = c.size := by
  induction c generalizing Γ₂ <;> simp_all only [Comp.renameM, Comp.size, expr_renameM_size]

@[simp] private theorem inlR_size {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) :
    (Comp.inlR I' Rt c).size = c.size := by
  induction c <;> simp_all only [Comp.inlR, Comp.size, Iface.addRest]; rfl

theorem e2eRawTbl_post_size_le35 (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (SessionPrim.sessPrimSpec ℓ Pt) T') (pp : TEmbed SignalPqxdh.primSpec T')
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op)
    (h : (e2eRawTbl ℓ Pt pe pp P C K decT encT o).isSome = true) :
    ((e2eRawTbl ℓ Pt pe pp P C K decT encT o).get h).post.size ≤ 35 := by
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | o | (o | o))
  · exact nomatch h
  · cases cc <;> dsimp only [e2eRawTbl, Option.get, Expr.size] <;> decide
  · dsimp only [e2eRawTbl, Option.get, Expr.size]; decide
  · dsimp only [e2eRawTbl, Option.get, Expr.size]; decide
  · dsimp only [e2eRawTbl, Option.get, Expr.size]; decide
  · dsimp only [e2eRawTbl, Option.get, Expr.size]; decide
  · cases o <;> dsimp only [e2eRawTbl, Option.get, pqxdhRawEntry, pqxdhRawPost, e2ePbTake,
      Expr.size, atomicE2EOps, Ops.sum, Sum.elim, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicPqxdhOps, atomicPureOps, AtomicPureOp.opSize] <;> decide

private theorem liftE_size_le40 {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    (stbl : SampQTbl I T') (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (_hstbl : ∀ s, stbl s = none) {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).size ≤ 40 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp only [liftE, Comp.size, Expr.size]; omega
  | nat n => have := bits_pos n; simp only [liftE, Comp.size, Expr.size]; omega
  | @op Γ' o a iha =>
      have := expr_one_le_size a; unfold liftE; split_ifs with h
      · simp only [Comp.size, Expr.size]
        have hp : (((tbl o).get h).postE Γ').size ≤ 35 := (expr_renameM_size _ _).le.trans (hpost o h)
        have hstep : 1 + 1 + ((((tbl o).get h).postE Γ').size + 1) + 1 ≤ 39 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hp 1) (1 + 1)) 1
        exact (Nat.add_le_add_right (Nat.add_le_add iha hstep) 1).trans (by omega)
      · simp only [guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | mulK k a iha | divK k a iha | modK k a iha =>
      have := bits_pos k; have := expr_one_le_size a
      simp only [liftE, guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      have := expr_one_le_size a
      simp only [liftE, guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
      have := expr_one_le_size a; have := expr_one_le_size b
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size] <;> omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have := expr_one_le_size a; have := expr_one_le_size b; have := expr_one_le_size c
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, Comp.wk2, comp_renameM_size] <;> omega

private theorem liftC_size_le80 {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    (stbl : SampQTbl I T') (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (hstbl : ∀ s, stbl s = none) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).size ≤ 80 * c.size := by
  induction c with
  | ret e => have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl e; simp only [liftC, Comp.size]; omega
  | bind _ _ _ _ => simp only [liftC, Comp.size]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
      have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl b; simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size] <;> omega
  | sample s e =>
      have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl e
      have hs : (stbl s).isSome = false := by rw [hstbl s]; rfl
      cases hq : qFree tbl e
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size, Expr.size]; omega
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size]
        change e.size + 1 ≤ 80 * (e.size + 1); omega
  | query _ e =>
      have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl e
      cases hq : qFree tbl e
      · simp only [liftC, hq, Bool.false_eq_true, ↓reduceIte, Comp.size, Expr.size]; omega
      · simp only [liftC, hq, ↓reduceIte, Comp.size]
        change e.size + 1 ≤ 80 * (e.size + 1); omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl l
      have := liftE_size_le40 (I := I) (Emb := Emb) stbl hpost hstbl mk
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size] <;> omega

private theorem bits_costBudget_le_192 {w T n costBudget q : ℕ}
    (hw : w ≤ 192) (hW : RAMWidthOK w T n) (hT : ramTime costBudget q n ≤ T) :
    bits costBudget ≤ 192 := by
  have hle : costBudget ≤ (T + n + 1) * (w + 1) := by
    have : costBudget ≤ ramTime costBudget q n := by simp only [ramTime, ramTimeK]; pm_omega
    have := Nat.le_mul_of_pos_right (T + n + 1) (by pm_omega : 0 < w + 1); pm_omega
  have := Nat.log_mono_right (b := 2) hle; unfold RAMWidthOK at hW; unfold bits; pm_omega

theorem redsHalted_kindRed_size_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (qep w nIO : ℕ)
    (hw : w ≤ 192) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed.size ≤ 611760 := by
  intro qDR qInst; let b_on := onlineClampedBudget b
  have hb := bits_costBudget_le_192 (costBudget := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    (q := b.q_total + qStart + qDR) hw hW (by dsimp only [modelRAMTime, qDR, qInst]; pm_omega)
  have hBits := ReductionDsl.SizeBudgetBridge.bits_mono
    (E2E.Dsl.CompositionHaltedRedsCost.bhE2ECostBudget_online_le_min S b qStart qDR qInst qep ℓ)
  dsimp only [redsHalted]
  exact (E2E.Dsl.KindRedHalted.kindRedHalted_size_le_leaf _ b_on qStart qInst qep).trans
    ((E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped_sizeBound_le _ b_on qStart qDR qInst qep).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 530 (hBits.trans hb)) 510000))

theorem redsHalted_prefixRed_size_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (qep w nIO : ℕ)
    (hw : w ≤ 192) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).size ≤ 1349600 := by
  intro qDR qInst; let b_on := onlineClampedBudget b; let nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hb := bits_costBudget_le_192 (costBudget := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    (q := b.q_total + qStart + qDR) hw hW (by dsimp only [modelRAMTime, qDR, qInst]; pm_omega)
  have hBits := ReductionDsl.SizeBudgetBridge.bits_mono
    (E2E.Dsl.CompositionHaltedRedsCost.bhE2ECostBudget_online_le_min S b qStart qDR qInst qep ℓ)
  have hSz₀ : 42 + 50 + 80 + E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedSize S b_on qStart +
      2 * E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedSize S qStart b_on +
      2 * E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedSize S b_on qStart +
      (E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedSize nInst + bits nInst + 30) +
      E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedSize b_on nInst +
      2 * E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmSize b_on qStart qInst qep +
      3 * bits qStart + 200 ≤ 1100000 + 1300 * bits (bhE2ECostBudget S b_on qStart qDR qInst qep ℓ) := by
    have := E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmSize_le S ℓ b_on qStart qDR qInst qep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -⟩ :=
      E2E.Dsl.CompositionHaltedWitness.params_bits_le_budget S b_on qStart qDR qInst qep ℓ
    dsimp only [nInst, E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedSize,
      E2E.Dsl.FreshnessSim.finishPrefixClampedSize,
      E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedSize,
      E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedSize,
      E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedSize,
      E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedSize]
    generalize bits (bhE2ECostBudget S b_on qStart qDR qInst qep ℓ) = bB at *; pm_omega
  have h1 := Nat.mul_le_mul_left 1300 (hBits.trans hb)
  dsimp only [redsHalted]
  refine (E2E.Dsl.PrefixRedHalted.prefixRedHalted_size_le_leaf _ b_on qStart qInst qep
    (lt_of_le_of_lt (Nat.min_le_left _ _) hk)).trans ?_
  dsimp only [nInst, b_on, onlineClampedBudget, E2E.Dsl.PrefixRedHalted.haltedPrefixSizeBound,
    E2E.Dsl.CompositionHaltedReds.prefixSubprogramsHalted] at hSz₀ h1 ⊢; pm_omega

theorem haltedPureKindRedCd_size_and_nodes_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedCd S ℓ Pt MP qep w (hwPos hw) b qStart qDR qInst Cd hQ hR
    Rk.size ≤ 50000000 ∧ compNodes Rk.init + compNodes Rk.handle + compNodes Rk.finish ≤ 50000000 := by
  intro qDR qInst Rk
  have hUn := redsHalted_kindRed_size_le S ℓ Pt MP.P MP.sp.C MP.sp.K qep w nIO hw.2 b qStart qs hW
    (decT := MP.sp.decT) (encT := MP.sp.encT)
  have hp := e2eRawTbl_post_size_le35 ℓ Pt
    (ReductionDsl.OpQueryModelSim.modelPE ℓ Pt (SignalPqxdh.keyIndSpec S))
    (ReductionDsl.OpQueryModelSim.modelPP ℓ Pt (SignalPqxdh.keyIndSpec S))
    MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let R₀ := reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw))
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).kindRed
  have hR0 : R₀.size ≤ 611760 := by dsimp only [R₀]; rw [size_reSampR]; exact hUn
  have hL : ∀ {Γ t} (c : Comp _ (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)) Γ t),
      (liftC _ (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP) (noStbl _) c).size ≤ 80 * c.size :=
    fun c => liftC_size_le80 (noStbl _) hp (fun _ => rfl) c
  have hLift : (liftRestRed (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw))
      (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
      (noStbl _) (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S)) R₀).size ≤ 80 * R₀.size := by
    have := hL R₀.init; have := hL R₀.handle; have := hL R₀.finish
    dsimp only [liftRestRed, inlRed, liftRed, CostedReduction.size]; simp only [inlR_size]; pm_omega
  have hSz : Rk.size ≤ 50000000 := by
    dsimp only [Rk, haltedPureKindRedCd]; rw [withGameCodec1_size]
    dsimp only [pureKindRedOf]; rw [PureifyOps.pureifyRed_size]; exact hLift.trans (by pm_omega)
  have := compNodes_le_size Rk.init; have := compNodes_le_size Rk.handle; have := compNodes_le_size Rk.finish
  have : Rk.init.size + Rk.handle.size + Rk.finish.size = Rk.size := rfl; exact ⟨hSz, by pm_omega⟩

theorem haltedPurePrefixRed2Cd_size_and_nodes_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw : RAMWordWindow w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Cd S ℓ Pt MP qep w (hwPos hw) b qStart qDR qInst k Cd hQ hR
    Rp.size ≤ 108000000 ∧
      compNodes Rp.init + compNodes Rp.handlePre + compNodes Rp.chDone + compNodes Rp.resume +
        compNodes Rp.handlePost + compNodes Rp.finish ≤ 108000000 := by
  intro qDR qInst Rp
  have hUn := redsHalted_prefixRed_size_le S ℓ Pt MP.P MP.sp.C MP.sp.K qep w nIO hw.2 b qStart qs
    hk hW (decT := MP.sp.decT) (encT := MP.sp.encT)
  have hp := e2eRawTbl_post_size_le35 ℓ Pt
    (ReductionDsl.OpQueryModelSim.modelPE ℓ Pt (SessG ℓ))
    (ReductionDsl.OpQueryModelSim.modelPP ℓ Pt (SessG ℓ))
    MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let R₀ := reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hw))
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k)
  have hR0 : R₀.size ≤ 1349600 := by rw [size_reSampR2]; exact hUn
  have hL : ∀ {Γ t} (c : Comp _ (reSampI (e2eSessionTargetIface ℓ Pt)
      (e2eSessionReSampFn ℓ Pt w (hwPos hw))) Γ t),
      (liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c).size ≤
        80 * c.size := fun c => liftC_size_le80 (noStbl _) hp (fun _ => rfl) c
  have hLift : (liftRestRed2 (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w (hwPos hw)))
      (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (e2eRest ℓ Pt (SessG ℓ))
      R₀).size ≤ 80 * R₀.size := by
    have := hL R₀.init; have := hL R₀.handlePre; have := hL R₀.chDone
    have := hL R₀.resume; have := hL R₀.handlePost; have := hL R₀.finish
    dsimp only [liftRestRed2, inlRed2, liftRed2, TwoStageCostedReduction.size]
    simp only [inlR_size]; pm_omega
  have hSz : Rp.size ≤ 108000000 :=
    ((withGameCodec2_size _ Cd hQ hR).trans (PureifyOps.pureifyRed2_size _ _)).le.trans
      (hLift.trans (by pm_omega))
  have := compNodes_le_size Rp.init; have := compNodes_le_size Rp.handlePre
  have := compNodes_le_size Rp.chDone; have := compNodes_le_size Rp.resume
  have := compNodes_le_size Rp.handlePost; have := compNodes_le_size Rp.finish
  have : Rp.init.size + Rp.handlePre.size + Rp.chDone.size + Rp.resume.size +
      Rp.handlePost.size + Rp.finish.size = Rp.size := rfl
  exact ⟨hSz, by pm_omega⟩

end SessionIOAndPureHalted

/-! ## 2. Size-Aware `compFullEMF` Bounds & `descBits ≤ 2 ^ 50` / `256 * descBits ≤ modelAdviceBudget` -/

section DescBitsAndCompFullEMF

structure ExtLSize {S₀ : Sig} {O : Ops S₀} (C : Nat) (E : ExtCode O) : Prop where
  findB : ∀ K la lb, E.findBLen K la lb ≤ la + lb + C
  anyB : ∀ K la lb, E.anyBLen K la lb ≤ la + lb + C
  mapB : ∀ K la lb, E.mapBLen K la lb ≤ la + lb + C
  foldrB : ∀ K la lb lc, E.foldrBLen K la lb lc ≤ la + lb + lc + C
  op : ∀ o la, E.opLen o la ≤ la + C + O.opSize o

theorem ExtLSize.mono {S₀ : Sig} {O : Ops S₀} {C₁ C₂ : Nat} {E : ExtCode O}
    (h : ExtLSize C₁ E) (hle : C₁ ≤ C₂) : ExtLSize C₂ E where
  findB K la lb := (h.findB K la lb).trans (by pm_omega)
  anyB K la lb := (h.anyB K la lb).trans (by pm_omega)
  mapB K la lb := (h.mapB K la lb).trans (by pm_omega)
  foldrB K la lb lc := (h.foldrB K la lb lc).trans (by pm_omega)
  op o la := (h.op o la).trans (by pm_omega)

private theorem exprLen_le_nodes_size {S₀ : Sig} {O : Ops S₀} {C : Nat} (E : ExtCode O)
    (hC : 52 ≤ C) (hL : ExtLSize C E) {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    exprLen E e ≤ C * exprNodes e + e.size := by
  induction e with
  | op o a _ => have := hL.op o (exprLen E a); simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | findB K l p _ _ => have := hL.findB K (exprLen E l) (exprLen E p); simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | anyB K l p _ _ => have := hL.anyB K (exprLen E l) (exprLen E p); simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | mapB K l p _ _ => have := hL.mapB K (exprLen E l) (exprLen E p); simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | foldrB K l z f _ _ _ => have := hL.foldrB K (exprLen E l) (exprLen E z) (exprLen E f); simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | _ => simp only [exprLen, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] at *; pm_omega

@[expose] def QueryLOn {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (C : Nat) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → qc.lQ g + 6 ≤ C

theorem compLen_concreteExtCodeC_le_nodes_size_on {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {C : Nat} {U : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hC : 104 ≤ C) (hEL : ExtLSize C E) (hsc : SampL C sc) (hqc : QueryLOn C U qc)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hU : QueriesIn U cm) :
    compLen E (concreteExtCodeC sc qc) cm ≤ C * compNodes cm + cm.size := by
  set EC := concreteExtCodeC (O := O) sc qc
  have hLC0 : ExtLC C (concreteExtCodeC (O := O) sc
      ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩) :=
    concreteExtCodeC_extLC sc _ hC hsc ⟨fun _ => by dsimp; pm_omega⟩
  have hE : ∀ {Γ' t'} (e : Expr O Γ' t'), exprLen E e ≤ C * exprNodes e + e.size :=
    fun e => exprLen_le_nodes_size E (by pm_omega) hEL e
  induction cm with
  | ret e => have := hE e; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one]; pm_omega
  | bind _ _ ihc ihk => have := ihc hU.1; have := ihk hU.2; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | ite b c d ihc ihd => have := hE b; have := ihc hU.1; have := ihd hU.2; have : EC.iteLen (exprLen E b) (compLen E EC c) (compLen E EC d) ≤ _ := hLC0.ite _ _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | caseOpt e n s ihn ihs => have := hE e; have := ihn hU.1; have := ihs hU.2; have : EC.caseOptLen (exprLen E e) (compLen E EC n) (compLen E EC s) ≤ _ := hLC0.caseOpt _ _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | caseSum e l r ihl ihr => have := hE e; have := ihl hU.1; have := ihr hU.2; have : EC.caseSumLen (exprLen E e) (compLen E EC l) (compLen E EC r) ≤ _ := hLC0.caseSum _ _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | sample s e => have := hE e; have : EC.sampleLen s (exprLen E e) ≤ _ := hLC0.sample s _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | query g e =>
      have := hE e
      have : EC.queryLen g (exprLen E e) ≤ exprLen E e + C := by
        have := hqc g hU; change exprLen E e + qc.lQ g + 6 ≤ exprLen E e + C; pm_omega
      simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | iter n e b ih => have := hE e; have := ih hU; have : EC.iterLen n (exprLen E e) (compLen E EC b) ≤ _ := hLC0.iter n _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | findM K l p ih => have := hE l; have := ih hU; have : EC.findMLen K (exprLen E l) (compLen E EC p) ≤ _ := hLC0.findM K _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | anyM K l p ih => have := hE l; have := ih hU; have : EC.anyMLen K (exprLen E l) (compLen E EC p) ≤ _ := hLC0.anyM K _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | mapM K l f ih => have := hE l; have := ih hU; have : EC.mapMLen K (exprLen E l) (compLen E EC f) ≤ _ := hLC0.mapM K _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | consumeFirstM K l p mk ih => have := hE l; have := hE mk; have := ih hU; have : EC.consumeFirstMLen K (exprLen E l) (compLen E EC p) (exprLen E mk) ≤ _ := hLC0.consumeFirstM K _ _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega
  | foldM K l z f ih => have := hE l; have := hE z; have := ih hU; have : EC.foldMLen K (exprLen E l) (exprLen E z) (compLen E EC f) ≤ _ := hLC0.foldM K _ _ _; simp only [compLen, compileComp.compLen, compNodes, Comp.size, Nat.mul_add, Nat.mul_one] at *; pm_omega

private theorem exprOpW_size_le {S₀ : Sig} {O : Ops S₀} (W A : Nat)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    exprOpW (fun o => W + A * O.opSize o) e ≤ W * exprNodes e + A * e.size := by
  induction e <;> simp only [exprOpW, exprNodes, Expr.size, Nat.mul_add, Nat.mul_one] <;> pm_omega

private theorem compOpW_size_le {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (W A : Nat) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    compOpW (fun o => W + A * O.opSize o) cm ≤ W * compNodes cm + A * cm.size := by
  induction cm with
  | bind _ _ _ _ => simp only [compOpW, compNodes, Comp.size, Nat.mul_add, Nat.mul_one]; pm_omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := exprOpW_size_le W A l; have := exprOpW_size_le W A mk
      simp only [compOpW, compNodes, Comp.size, Nat.mul_add, Nat.mul_one]; pm_omega
  | ret e | sample _ e | query _ e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := exprOpW_size_le W A e
      simp only [compOpW, compNodes, Comp.size, Nat.mul_add, Nat.mul_one]; pm_omega

/-! ### `(ℓ, Pt)`-generic constant-width `TblBnd` on `compMFTbl` & `compBaseMFTbl` at `N = 2 ^ 193` -/

private theorem atomicBytesTbl_bnd_386_gen (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (Compile.InlineBytesOps.atomicBytesTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 87 N (fun _ => 386) := by
  have hb0 := Compile.InlineBytesOps.atomicBytesTbl_bnd ℓ Pt w hN hwN
    (Compile.CompMFTable.compSz ℓ Pt w) (Compile.CompMFTable.compSz_bytes_ge ℓ Pt w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact genW_mono_L (Compile.InlineBytesOps.genW_cons hN hwN _ ga la ra La hA) (by pm_omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_drop hN hwN ga la ra La hA) (by pm_omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_cat hN hwN ga la ra La hA) (by pm_omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_takeN hN hwN ga la ra La hA) (by pm_omega)
    | (rename_i _ k; have := (bits_capK_le_w (k := (k : Nat)) (by pm_omega)).trans hw192
       exact genW_mono_L (Compile.InlineBytesOps.genW_take hN hwN _ ga la ra La hA)
         (by show La + (2 * bits (Compile.InlineBytesOps.capK w (k : Nat)) + 2) ≤ 386 + La; pm_omega))

private theorem atomicWrapWhisperTbl_bnd_386_gen (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (Compile.InlineWrapWhisper.atomicWrapWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 85 N (fun _ => 386) := by
  have hb0 := Compile.InlineWrapWhisper.atomicWrapWhisperTbl_bnd ℓ Pt w hN hwN
    (Compile.CompMFTable.compSz ℓ Pt w) (Compile.CompMFTable.compSz_wrapWhisper_ge ℓ Pt w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  have hbk := (bits_capK_le_w (k := (Compile.InlineWrapWhisper.wrapWhisperWireSpec ℓ Pt).k) (by pm_omega)).trans hw192
  exact genW_mono_L (Compile.InlineWrapWhisper.genW_wrap_small hN hwN
    (by show 1 + 2 * _root_.CryptoVerification.E2E.wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
    (by dsimp only [Compile.InlineWrapWhisper.wrapWhisperWireSpec] at hbk ⊢; pm_omega)

private theorem atomicWrapPreKeyTbl_bnd_386_gen (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (Compile.InlineWrapPreKey.atomicWrapPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 1060 N (fun _ => 386) := by
  have hb0 := Compile.InlineWrapPreKey.atomicWrapPreKeyTbl_bnd ℓ Pt w hw hN hwN
    (Compile.CompMFTable.compSz ℓ Pt w) (Compile.CompMFTable.compSz_wrapPreKey_ge ℓ Pt w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; have hbk := (bits_capK_le_w (k := Compile.InlineWrapPreKey.preKeyCap ℓ) (by pm_omega)).trans hw192
  exact genW_mono_L (Compile.InlineWrapPreKey.genW_wrapPreKey hw hN hwN ga la ra La hA) (by pm_omega)

private theorem atomicPlainTbl_bnd_zero_of_le (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 511 ≤ N) (hwN : w ≤ N) (hℓ : 9 * ℓ + 2 ≤ N) :
    TblBnd (Compile.InlinePlainOps.atomicPlainTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 87 N (fun _ => 0) := by
  have hN15 : 15 ≤ N := by pm_omega
  have hb0 := Compile.InlinePlainOps.atomicPlainTbl_bnd ℓ Pt w (by pm_omega) hN15 hwN
    (Compile.CompMFTable.compSz ℓ Pt w) (Compile.CompMFTable.compSz_plain_ge ℓ Pt w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · refine genW_un (rf := 2) (Lf := 0) hA (fun _ dst oF hd ho =>
      ⟨Compile.InlinePlainOps.plainDefaultFin_length w ℓ dst oF, (wideSum_of_smallP hN15 ?_).le⟩) (by pm_omega)
    have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by pm_omega)
    simp only [Compile.InlinePlainOps.plainDefaultFin, Compile.InlinePlainOps.plainDefaultSetup,
      Compile.InlinePlainOps.zeroLoop, Compile.InlinePlainOps.zeroBodyCode,
      Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
      SmallP, SmallF, true_and, and_true]; pm_omega
  · refine genW_un (rf := 2) (Lf := 0) hA (fun _ dst oF hd ho =>
      ⟨Compile.Templates.ConvFin.convFin_length w ℓ dst oF, (wideSum_of_smallP hN15 ?_).le⟩) (by pm_omega)
    have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 9 * ℓ + 1) (by pm_omega)
    simp only [Compile.Templates.ConvFin.convFin, Compile.Templates.ConvFin.openCode,
      Compile.Templates.ConvLoop.convLoop, Compile.Templates.ConvLoop.cbodyCode,
      Compile.Templates.BitCopy.rdCode, Compile.Templates.ConvLoop.fixCode,
      Compile.Templates.BitCopy.wrCode, Compile.Templates.ConvLoop.step8Code,
      Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
      SmallP, SmallF, true_and, and_true]; pm_omega
  · refine genW_un (rf := 2) (Lf := 0) hA (fun _ dst oF hd ho =>
      ⟨Compile.InlinePlainOps.btpFin_length w ℓ dst oF, ?_⟩) (by pm_omega)
    by_cases hcond : 9 * ℓ + 1 < 2 ^ w
    · simp only [Compile.InlinePlainOps.btpFin, Compile.InlinePlainOps.btpLen, hcond, ↓reduceIte] at ho ⊢
      have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by pm_omega)
      refine (wideSum_of_smallP hN15 ?_).le
      simp only [Compile.InlinePlainOps.btpSomeFin, Compile.InlinePlainOps.btpCheckCode,
        Compile.InlinePlainOps.btpValidArm, Compile.InlinePlainOps.btpValidSetup,
        Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
        Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
        Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
        Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
        SmallP, SmallF, true_and, and_true]; pm_omega
    · simp only [Compile.InlinePlainOps.btpFin, hcond, ↓reduceIte]
      refine (wideSum_of_smallP hN15 ?_).le
      simp only [Compile.InlinePlainOps.btpNoneFin, SmallP, SmallF, true_and, and_true]; pm_omega
  · refine genW_un (rf := 2) (Lf := 0) hA (fun _ dst oF hd ho =>
      ⟨Compile.Templates.DeconvLoop.deconvFin_length w ℓ dst oF, (wideSum_of_smallP hN15 ?_).le⟩) (by pm_omega)
    have := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by pm_omega)
    simp only [Compile.Templates.DeconvLoop.deconvFin, Compile.Templates.DeconvLoop.dopenCode,
      Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
      Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
      Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
      Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
      SmallP, SmallF, true_and, and_true]; pm_omega

private theorem to29322 {S₀ : Sig} {O : Ops S₀} {t : InlineTbl O}
    {f : ∀ o, (O.dom o).denote → Nat} {L N : Nat} {W : O.Op → Nat}
    (h : TblBnd t f 7 L N W) (hL : L ≤ 4221) (hW : ∀ o, W o ≤ 29322) :
    TblBnd t f 7 4221 N (fun _ => 29322) :=
  h.mono (fun _ _ => le_rfl) le_rfl hL hW

theorem compMFTbl_bnd_29322 (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 511 ≤ N) (hwN : w ≤ N) (hℓ : 9 * ℓ + 2 ≤ N) :
    TblBnd (Compile.CompMFTable.compMFTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 4221 N (fun _ => 29322) := by
  have hN15 : 15 ≤ N := by pm_omega
  have hPK : TblBnd (Compile.CompMFTable.compPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * Compile.CompMFTable.compSz ℓ Pt w o v)
      7 4221 N (fun _ => 29322) :=
    TblBnd.orElse (to29322 (Compile.InlineWireInner.atomicWireInnerTbl_bnd ℓ Pt w hN15 hwN _ (fun _ => le_rfl)) (by decide) (fun _ => by pm_omega)) <|
    TblBnd.orElse (to29322 (Compile.InlineParsePreKey.atomicParsePreKeyTbl_bnd ℓ Pt w hN15 hwN _ (fun _ => le_rfl)) (by decide) (fun _ => by pm_omega)) <|
    TblBnd.orElse (to29322 (Compile.InlinePartneredInner.atomicPartneredInnerTbl_bnd ℓ Pt w hN15 hwN _ (fun _ => le_rfl)) (by decide) (fun _ => by pm_omega)) <|
    TblBnd.orElse (to29322 (Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl_bnd ℓ Pt w hw hN15 hwN _ (Compile.CompMFTable.compSz_spqrJoin_ge ℓ Pt w)) le_rfl (fun _ => by pm_omega)) <|
      to29322 (Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl_bnd ℓ Pt w hw hwN _ (fun _ => le_rfl) (fun _ => le_rfl)) (by decide) (fun _ => Nat.zero_le _)
  exact TblBnd.orElse
    (TblBnd.orElse (to29322 (Compile.CompMFTable.compMFTbl0_bnd ℓ Pt w hw hN15 hwN) (by decide) (fun _ => by pm_omega)) <|
      TblBnd.orElse (to29322 (Compile.InlineLitBnd.atomicLitTbl_tblBnd_K ℓ Pt w Compile.CompMFTable.compLitK hw hN15 _) (by decide) (fun _ => by decide)) <|
      TblBnd.orElse (to29322 (Compile.InlineFixedLitOps.atomicFixedLitTbl_bnd ℓ Pt w hw hN15 _) (by decide) (fun _ => by decide)) <|
        to29322 (Compile.InlineBv512Lit.atomicBv512LitTbl_bnd1540 ℓ Pt w hw hN15 _) (by decide) (fun _ => by decide))
    (TblBnd.orElse
      (TblBnd.orElse (to29322 (Compile.InlineFinVal.atomicFinValTbl_bnd ℓ Pt w hN15 hwN _ (fun _ _ => le_rfl)) (by decide) (fun _ => Nat.zero_le _)) <|
        TblBnd.orElse (to29322 (Compile.InlineConvOps.atomicConvTbl_bnd ℓ Pt w (by pm_omega) hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineBeConvOps.atomicBeConvTbl_bnd16 ℓ Pt w hN15 _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineKeySerOps.atomicKeySerTbl_bnd ℓ Pt w (by pm_omega) hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineKeyDeserOps.atomicKeyDeserTbl_bnd84 ℓ Pt w (by pm_omega) hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl_bnd22 ℓ Pt w hN15 hwN _ (fun _ => le_rfl)) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (atomicPlainTbl_bnd_zero_of_le ℓ Pt w hw hN hwN hℓ) (by decide) (fun _ => Nat.zero_le _)) <|
        TblBnd.orElse (to29322 (atomicWrapWhisperTbl_bnd_386_gen ℓ Pt w hw hw192 hN15 hwN) (by decide) (fun _ => by decide)) <|
        TblBnd.orElse (to29322 (Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl_bnd ℓ Pt w hw hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN15 hwN _ (fun _ => le_rfl)) (by decide) (fun _ => Nat.zero_le _)) <|
        TblBnd.orElse (to29322 (atomicWrapPreKeyTbl_bnd_386_gen ℓ Pt w hw hw192 hN15 hwN) (by decide) (fun _ => by decide)) <|
        TblBnd.orElse (to29322 (Compile.InlineGhostStateSplit.atomicGhostStateFullTbl_bnd0 ℓ Pt w hN15 hwN _ (fun _ => le_rfl) (fun _ => le_rfl)) (by decide) (fun _ => Nat.zero_le _)) <|
          hPK)
      (TblBnd.orElse (to29322 (atomicBytesTbl_bnd_386_gen ℓ Pt w hw hw192 hN15 hwN) (by decide) (fun _ => by decide)) <|
        TblBnd.orElse (to29322 (Compile.InlineBytesLt.atomicBytesLtTbl_bnd ℓ Pt w hN15 hwN _ (fun _ _ _ => le_rfl)) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineDeconvOps.atomicDeconvTbl_bnd ℓ Pt w (by pm_omega) hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineVarintOps.atomicVarintTbl_bnd ℓ Pt w hN15 hwN _ (Compile.CompMFTable.compSz_varint_ge ℓ Pt w)) (by decide) (fun _ => by pm_omega)) <|
        TblBnd.orElse (to29322 (Compile.InlineWordConvExtra.atomicWordConvExtraTbl_bnd ℓ Pt w hw hN15 hwN _) (by decide) (fun _ => by pm_omega)) <|
          to29322 (Compile.InlineBytesAppend.atomicBytesAppendTbl_bnd ℓ Pt w hN15 hwN _ (Compile.CompMFTable.compSz_append_ge ℓ Pt w)) (by decide) (fun _ => by pm_omega)))

theorem atomicLitTbl_opSize_bounds (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w K : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : Compile.InlineLitOps.atomicLitTbl ℓ Pt w K o = some io) :
    (∀ ra, io.req ra ≤ ra + 7) ∧
      (∀ la, io.len la ≤ la + 14 + (atomicPureOps ℓ Pt).opSize o) ∧
      (∀ ga la ra La, GenW N ga la ra La →
        GenW N (io.code ga la) (io.len la) (io.req ra)
          (La + (10 + 54 * (atomicPureOps ℓ Pt).opSize o))) := by
  have hw0 : 0 < w := by pm_omega
  cases o <;> try cases h
  · rename_i m v; dsimp only [Compile.InlineLitOps.atomicLitTbl] at h; split at h <;> cases h
    refine ⟨fun ra => by show max 2 (ra + 1) ≤ ra + 7; pm_omega, fun la => ?_, fun ga la ra La hA => ?_⟩
    · show la + (4 * (Compile.InlineLitOps.litWords w _).length + 6) ≤ _
      rw [Compile.InlineLitOps.litWords_length hw0, Compile.InlineLitOps.sEnc_pbytes_length ℓ Pt m v]
      have := Compile.InlineLitOps.wordsFor_le64 (L := 9 * v.length + 1) hw
      change _ ≤ la + 14 + v.length; pm_omega
    · have hW := Compile.InlineLitOps.litW_litWords_le hw0 (@sEnc (atomicSig ℓ Pt) _ (.pbytes m) v)
      rw [Compile.InlineLitOps.sEnc_pbytes_length ℓ Pt m v] at hW
      exact genW_un hA (Compile.InlineLitOps.finW_lit hN _) (by change La + _ ≤ La + (10 + 54 * v.length); pm_omega)
  · rename_i m v; dsimp only [Compile.InlineLitOps.atomicLitTbl] at h; split at h <;> cases h
    refine ⟨fun ra => by show max 2 (ra + 1) ≤ ra + 7; pm_omega, fun la => ?_, fun ga la ra La hA => ?_⟩
    · show la + (4 * (Compile.InlineLitOps.litWords w _).length + 6) ≤ _
      rw [Compile.InlineLitOps.litWords_length hw0, Compile.InlineLitOps.sEnc_bytes_length ℓ Pt m v]
      have := Compile.InlineLitOps.wordsFor_le64 (L := 9 * v.length + 1) hw
      change _ ≤ la + 14 + v.length; pm_omega
    · have hW := Compile.InlineLitOps.litW_litWords_le hw0 (@sEnc (atomicSig ℓ Pt) _ (.bytes m) v)
      rw [Compile.InlineLitOps.sEnc_bytes_length ℓ Pt m v] at hW
      exact genW_un hA (Compile.InlineLitOps.finW_lit hN _) (by change La + _ ≤ La + (10 + 54 * v.length); pm_omega)

theorem compFullEMF_extBounds_193 (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hexReq : ∀ o io, extraTbl o = some io → ∀ ra, io.req ra ≤ ra + 7)
    (hexLen : ∀ o io, extraTbl o = some io →
      ∀ la, io.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize o)
    (hexW : ∀ o io, extraTbl o = some io → ∀ ga la ra La,
      GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (io.code ga la) (io.len la) (io.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize o) + La)) :
    ExtR 7 (compFullEMF ℓ Pt w extraTbl) ∧
      ExtLSize 8196 (compFullEMF ℓ Pt w extraTbl) ∧
      ExtWOp (2 ^ 193) (fun o => 190000 + 54 * (atomicPureOps ℓ Pt).opSize o)
        (compFullEMF ℓ Pt w extraTbl) := by
  have hN511 : 511 ≤ (2 : Nat) ^ 193 := by norm_num
  have hN15 : 15 ≤ (2 : Nat) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hMF := compMFTbl_bnd_29322 ℓ Pt w hw hw192 hN511 hwN hℓ
  have hLoopR := Compile.CompMFTable.loopBase_extR' ℓ Pt
  have hLoopL := Compile.LoopBaseW.loopBase_extL (atomicPureOps ℓ Pt) (C := 8196) (by decide)
  have hLoopW := Compile.LoopBaseW.loopBase_extWOp (atomicPureOps ℓ Pt) hN15
    (fun o => 190000 + 54 * (atomicPureOps ℓ Pt).opSize o)
  have hCases : ∀ o io, compFullTbl ℓ Pt w extraTbl o = some io →
      (Compile.CompMFTable.compMFTbl ℓ Pt w o = some io ∨
        Compile.InlineLitOps.atomicLitTbl ℓ Pt w compOpSizeCap o = some io) ∨
      extraTbl o = some io :=
    fun _ _ h => (Compile.InlineTblBnd.orElse_some h).imp Compile.InlineTblBnd.orElse_some id
  refine ⟨⟨hLoopR.findB, hLoopR.anyB, hLoopR.mapB, hLoopR.foldrB, fun o ra => ?_⟩,
    ⟨hLoopL.findB, hLoopL.anyB, hLoopL.mapB, hLoopL.foldrB, fun o la => ?_⟩,
    ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA => ?_⟩⟩
  · dsimp only [compFullEMF, inlineE]; cases h : compFullTbl ℓ Pt w extraTbl o with
    | none => rw [Compile.InlineOps.withInlineE_opReq_none _ _ h]; exact hLoopR.op o ra
    | some io =>
      rw [Compile.InlineOps.withInlineE_opReq_some _ _ h]
      rcases hCases o io h with (hm | hl) | he
      · exact hMF.req_le o io hm ra
      · exact (atomicLitTbl_opSize_bounds ℓ Pt w compOpSizeCap hw hN15 o io hl).1 ra
      · exact hexReq o io he ra
  · dsimp only [compFullEMF, inlineE]; cases h : compFullTbl ℓ Pt w extraTbl o with
    | none => rw [Compile.InlineOps.withInlineE_opLen_none _ _ h]; have := hLoopL.op o la; clear hN511 hN15 hwN hℓ hMF hLoopW hexW; pm_omega
    | some io =>
      rw [Compile.InlineOps.withInlineE_opLen_some _ _ h]
      rcases hCases o io h with (hm | hl) | he
      · have := hMF.len_le o io hm la; clear hN511 hN15 hwN hℓ hMF hLoopW hexW; pm_omega
      · exact ((atomicLitTbl_opSize_bounds ℓ Pt w compOpSizeCap hw hN15 o io hl).2.1 la).trans
          (Nat.add_le_add_right (Nat.add_le_add_left (by decide) la) _)
      · exact (hexLen o io he la).trans (Nat.add_le_add_right (Nat.add_le_add_left (by decide) la) _)
  · dsimp only [compFullEMF, inlineE, Compile.InlineOps.withInlineE]
    cases h : compFullTbl ℓ Pt w extraTbl o with
    | none => exact hLoopW.op o ga la ra La hA
    | some io =>
      rcases hCases o io h with (hm | hl) | he
      · exact genW_mono_L (hMF.genW o io hm ga la ra La hA)
          (by clear hN511 hN15 hwN hℓ hMF hLoopW hexW hA; pm_omega)
      · exact genW_mono_L ((atomicLitTbl_opSize_bounds ℓ Pt w compOpSizeCap hw hN15 o io hl).2.2 ga la ra La hA)
          (by clear hN511 hN15 hwN hℓ hMF hLoopW hexW hA; change La + (10 + 54 * o.opSize) ≤ 190000 + 54 * o.opSize + La; pm_omega)
      · exact hexW o io he ga la ra La hA

/-! ### Sharp `N = 2 ^ 193` `descBits ≤ 2 ^ 50` and `256 * descBits ≤ modelAdviceBudget` closures -/

theorem compilePhase_bits16_le_size_193 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w cP Wop Aop : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hw : w ≤ 2 ^ 193)
    (hEW : ExtWOp (2 ^ 193) (fun o => Wop + Aop * O.opSize o) E)
    (hECW : ExtWC (2 ^ 193) EC)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    (hp1 : pc.pre.length + pc.suf.length ≤ cP)
    (hp2 : wideSum (2 ^ 193) pc.pre + wideSum (2 ^ 193) pc.suf ≤ 0)
    (hp3 : ∀ k ∈ pc.offs, k ≤ 2 ^ 193)
    (hd : pc.dst + compReq E EC cm ≤ 2 ^ 193)
    (hl : pc.pre.length + compLen E EC cm ≤ 2 ^ 193)
    (hpLen : cP + compLen E EC cm + 1 ≤ 2 ^ 193) :
    ramProgramBits (compilePhase w E EC pc cm) ≤
      402 + 434 * (cP + compLen E EC cm + 1) + (4 + Aop) * cm.size + Wop * compNodes cm := by
  have hN : 15 ≤ (2 : Nat) ^ 193 := by norm_num
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length hp3 hd hl
  have hlen : (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 := by
    rw [compilePhase_length, h1]; pm_omega
  have hh : wideBits (2 ^ 193) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have : pc.ptr.val < 16 := pc.ptr.isLt
    have : pc.len.val < 16 := pc.len.isLt
    have : (16 : Nat) ≤ 2 ^ 193 := by norm_num
    dsimp only [wideBits, fmax]; exact ite_eq_left_iff.2 fun h => absurd (max_le (by pm_omega) (by pm_omega)) h
  have hwide : wideSum (2 ^ 193) (compilePhase w E EC pc cm) ≤
      compLitW cm + compOpW (fun o => Wop + Aop * O.opSize o) cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 193) [] = 0 from rfl]
    clear hN hw hp3 hd hl hpLen hh; pm_omega
  have hlit : compLitW cm ≤ 4 * cm.size := (compLitW_le cm).trans (by
    have := compSize_le_two_dslCompSize cm; have := dslCompSize_le_size cm
    clear hN hw hp2 hp3 hd hl hpLen hh hwide; pm_omega)
  have hop := compOpW_size_le Wop Aop cm
  have hprog := ramProgramBits16_le_193 (hlen.trans hpLen)
  have hmul := Nat.mul_le_mul_left 434 hlen
  have h4A : 4 * cm.size + Aop * cm.size = (4 + Aop) * cm.size := by ring
  clear hN hw hp2 hp3 hd hl hpLen hh hlen; linarith

end DescBitsAndCompFullEMF

/-! ## 3. Uniform `phaseOverhead` & `modelRAMTime` Bounds at `sessionIOBound` -/

section UniformTimeAtSessionIOBound

theorem haltedPureKindRedCd_time_le_modelRAMTime_sessionIO (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (B qep w n : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q)
    (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R) (hcc : Cd.codecCost ≤ 64)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw))
    (rc : RedCode) (ks : List Nat) {cX cW c0 : Nat}
    (hover :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤
        cX * c + cW * ((qTot + 1) * (sessionIOBound ℓ qep n + 1)) + c0)
    (hBK : B * 122 + cX ≤ 65536) (hcW : cW ≤ 1024) (hc0 : c0 ≤ 1024) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedCd S ℓ Pt MP qep w hw b qStart qDR qInst Cd hQ hR
    let P := zeroStepAtZero qTot (withKindFuels (compileRedB B w E EC Rk rc) ks)
    let Tm := modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n)
    P.tStep ≤ Tm ∧ P.tInit + qTot * P.tStep + P.tFin ≤ Tm := by
  intro qDR qInst qTot Rk P Tm
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  have hcost := haltedPureKindRedCd_totalCost_le S ℓ Pt MP qep w hw b qStart qs Cd hQ hR hcc
  have htot0 : (withKindFuels (compileRedB B w E EC Rk rc) ks).tInit +
      qTot * (withKindFuels (compileRedB B w E EC Rk rc) ks).tStep +
      (withKindFuels (compileRedB B w E EC Rk rc) ks).tFin ≤ Tm := by
    have hI : (compileRedB B w E EC Rk rc).tInit = B * Rk.init.cost + phaseOverhead rc.init := by
      simp only [compileRedB_tInit, phaseOverhead]; pm_omega
    have hS : (compileRedB B w E EC Rk rc).tStep = B * Rk.handle.cost + phaseOverhead rc.step := by
      simp only [compileRedB_tStep, phaseOverhead]; pm_omega
    have hF : (compileRedB B w E EC Rk rc).tFin = B * Rk.finish.cost + phaseOverhead rc.fin := by
      simp only [compileRedB_tFin, phaseOverhead]; pm_omega
    have hBcost : B * (Rk.init.cost + qTot * Rk.handle.cost + Rk.finish.cost) ≤ (B * 122) * c :=
      (Nat.mul_le_mul_left B ((dsl_phase_cost_le_totalCost Rk qTot).trans hcost)).trans_eq (by ring)
    have hB1 : B * Rk.init.cost + qTot * (B * Rk.handle.cost) + B * Rk.finish.cost ≤ (B * 122) * c := by
      have hmul : B * (Rk.init.cost + qTot * Rk.handle.cost + Rk.finish.cost) =
          B * Rk.init.cost + qTot * (B * Rk.handle.cost) + B * Rk.finish.cost := by ring
      pm_omega
    have hBKc := Nat.mul_le_mul_right c hBK
    have hWmul := Nat.mul_le_mul_right ((qTot + 1) * (sessionIOBound ℓ qep n + 1)) hcW
    rw [Nat.add_mul] at hBKc
    change (compileRedB B w E EC Rk rc).tInit + qTot * (compileRedB B w E EC Rk rc).tStep +
      (compileRedB B w E EC Rk rc).tFin ≤ ramTime c qTot (sessionIOBound ℓ qep n)
    rw [hI, hS, hF, show ramTime c qTot (sessionIOBound ℓ qep n) =
      65536 * c + 1024 * ((qTot + 1) * (sessionIOBound ℓ qep n + 1)) + 1024 by
      simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0], Nat.mul_add]
    dsimp only [c, qTot, qDR, qInst] at hover hB1 hBKc hWmul ⊢; pm_omega
  exact ⟨zeroStepAtZero_tStep_le qTot _ htot0, by dsimp only [P]; rw [zeroStepAtZero_total]; exact htot0⟩

end UniformTimeAtSessionIOBound

/-! ## 4. `exprCostAtL` / `compCostAtL`, Lifted `.roQuery` Bounds, and `RAMKindBudget(2)` -/

section CompCostAtLAndPerKindBudgets

@[expose] def exprCostAtL {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → Nat
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => 1
  | _, _, .nat n, _ => bits n
  | _, _, .mulK k a, ρ | _, _, .divK k a, ρ | _, _, .modK k a, ρ => exprCostAtL a ρ + bits k
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCostAtL a ρ + 1
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ =>
      exprCostAtL a ρ + exprCostAtL b ρ + 1
  | _, _, .appendL K a b, ρ => exprCostAtL a ρ + exprCostAtL b ρ + K + 1
  | _, _, .tget m i, ρ => exprCostAtL m ρ + exprCostAtL i ρ + 64
  | _, _, .tset m i a, ρ => exprCostAtL m ρ + exprCostAtL i ρ + exprCostAtL a ρ + 128
  | _, _, .letE x b, ρ => exprCostAtL x ρ + exprCostAtL b (.cons (x.eval ρ) ρ) + 1
  | _, _, .ite c a b, ρ => exprCostAtL c ρ + (if c.eval ρ then exprCostAtL a ρ else exprCostAtL b ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
      exprCostAtL e ρ + (match e.eval ρ with | none => exprCostAtL n ρ | some x => exprCostAtL s (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      exprCostAtL e ρ + (match e.eval ρ with | .inl x => exprCostAtL l (.cons x ρ) | .inr y => exprCostAtL r (.cons y ρ)) + 1
  | _, _, .op o a, _ => (Expr.op o a).cost
  | _, _, .findB K l p, _ => (Expr.findB K l p).cost
  | _, _, .anyB K l p, _ => (Expr.anyB K l p).cost
  | _, _, .mapB K l f, _ => (Expr.mapB K l f).cost
  | _, _, .foldrB K l z f, _ => (Expr.foldrB K l z f).cost

@[expose] def compCostAtL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, ρ => exprCostAtL e ρ + 1
  | _, _, .bind c k, ρ =>
      compCostAtL c ρ + (match c.pureEval? ρ with | some x => compCostAtL k (.cons x ρ) | none => k.cost) + 1
  | _, _, .ite b c d, ρ => exprCostAtL b ρ + (if b.eval ρ then compCostAtL c ρ else compCostAtL d ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
      exprCostAtL e ρ + (match e.eval ρ with | none => compCostAtL n ρ | some x => compCostAtL s (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      exprCostAtL e ρ + (match e.eval ρ with | .inl x => compCostAtL l (.cons x ρ) | .inr y => compCostAtL r (.cons y ρ)) + 1
  | _, _, .sample s e, _ => (Comp.sample (I := I) s e).cost
  | _, _, .query g e, _ => (Comp.query (O := O) g e).cost
  | _, _, .iter n e body, _ => (Comp.iter n e body).cost
  | _, _, .findM K l p, _ => (Comp.findM K l p).cost
  | _, _, .anyM K l p, _ => (Comp.anyM K l p).cost
  | _, _, .mapM K l f, _ => (Comp.mapM K l f).cost
  | _, _, .consumeFirstM K l p mk, _ => (Comp.consumeFirstM K l p mk).cost
  | _, _, .foldM K l z f, _ => (Comp.foldM K l z f).cost

private theorem costAt_le_exprCostAtL {S₀ : Sig} {O : Ops S₀}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) : e.costAt ρ ≤ exprCostAtL e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => exact Expr.costAt_le_cost _ ρ
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have := ih ρ; simp only [Expr.costAt, exprCostAtL]; pm_omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      have := iha ρ; have := ihb ρ; simp only [Expr.costAt, exprCostAtL]; pm_omega
  | tset _ _ _ ihm ihi iha =>
      have := ihm ρ; have := ihi ρ; have := iha ρ; simp only [Expr.costAt, exprCostAtL]; pm_omega
  | ite _ _ _ ihc iha ihb => have := ihc ρ; have := iha ρ; have := ihb ρ; simp only [Expr.costAt, exprCostAtL]; split <;> pm_omega
  | letE x _ ihx ihb => have := ihx ρ; have := ihb (.cons (x.eval ρ) ρ); simp only [Expr.costAt, exprCostAtL]; pm_omega
  | caseOpt e _ _ ihe ihn ihs => have := ihe ρ; simp only [Expr.costAt, exprCostAtL]; rcases e.eval ρ with _ | v <;> (dsimp only; first | (have := ihn ρ; pm_omega) | (have := ihs (.cons v ρ); pm_omega))
  | caseSum e _ _ ihe ihl ihr => have := ihe ρ; simp only [Expr.costAt, exprCostAtL]; rcases e.eval ρ with x | y <;> (dsimp only; first | (have := ihl (.cons x ρ); pm_omega) | (have := ihr (.cons y ρ); pm_omega))

private theorem exprCostAtL_le_cost {S₀ : Sig} {O : Ops S₀}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) : exprCostAtL e ρ ≤ e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => exact le_rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have := ih ρ; simp only [exprCostAtL, Expr.cost]; pm_omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      have := iha ρ; have := ihb ρ; simp only [exprCostAtL, Expr.cost]; pm_omega
  | tset _ _ _ ihm ihi iha =>
      have := ihm ρ; have := ihi ρ; have := iha ρ; simp only [exprCostAtL, Expr.cost]; pm_omega
  | ite _ _ _ ihc iha ihb => have := ihc ρ; have := iha ρ; have := ihb ρ; simp only [exprCostAtL, Expr.cost]; split <;> pm_omega
  | letE x _ ihx ihb => have := ihx ρ; have := ihb (.cons (x.eval ρ) ρ); simp only [exprCostAtL, Expr.cost]; pm_omega
  | caseOpt e _ _ ihe ihn ihs => have := ihe ρ; simp only [exprCostAtL, Expr.cost]; rcases e.eval ρ with _ | v <;> (dsimp only; first | (have := ihn ρ; pm_omega) | (have := ihs (.cons v ρ); pm_omega))
  | caseSum e _ _ ihe ihl ihr => have := ihe ρ; simp only [exprCostAtL, Expr.cost]; rcases e.eval ρ with x | y <;> (dsimp only; first | (have := ihl (.cons x ρ); pm_omega) | (have := ihr (.cons y ρ); pm_omega))

private theorem costAt_le_compCostAtL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) :
    c.costAt ρ ≤ compCostAtL c ρ := by
  induction c with
  | ret e => exact Nat.add_le_add_right (costAt_le_exprCostAtL e ρ) 1
  | bind c _ ihc ihk => have := ihc ρ; simp only [Comp.costAt, compCostAtL]; rcases c.pureEval? ρ with _ | x <;> (dsimp only; first | pm_omega | (have := ihk (.cons x ρ); pm_omega))
  | ite b _ _ ihc ihd => have := costAt_le_exprCostAtL b ρ; have := ihc ρ; have := ihd ρ; simp only [Comp.costAt, compCostAtL]; split <;> pm_omega
  | caseOpt e _ _ ihn ihs => have := costAt_le_exprCostAtL e ρ; simp only [Comp.costAt, compCostAtL]; rcases e.eval ρ with _ | x <;> (dsimp only; first | (have := ihn ρ; pm_omega) | (have := ihs (.cons x ρ); pm_omega))
  | caseSum e _ _ ihl ihr => have := costAt_le_exprCostAtL e ρ; simp only [Comp.costAt, compCostAtL]; rcases e.eval ρ with x | y <;> (dsimp only; first | (have := ihl (.cons x ρ); pm_omega) | (have := ihr (.cons y ρ); pm_omega))
  | _ => exact Comp.costAt_le_cost _ ρ

private theorem compCostAtL_le_costAtS {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) :
    compCostAtL c ρ ≤ costAtS c ρ := by
  induction c with
  | ret e => exact Nat.add_le_add_right (exprCostAtL_le_cost e ρ) 1
  | bind c _ ihc ihk => have := ihc ρ; simp only [compCostAtL, costAtS]; rcases c.pureEval? ρ with _ | x <;> (dsimp only; first | pm_omega | (have := ihk (.cons x ρ); pm_omega))
  | ite b _ _ ihc ihd => have := exprCostAtL_le_cost b ρ; have := ihc ρ; have := ihd ρ; simp only [compCostAtL, costAtS]; split <;> pm_omega
  | caseOpt e _ _ ihn ihs => have := exprCostAtL_le_cost e ρ; simp only [compCostAtL, costAtS]; rcases e.eval ρ with _ | x <;> (dsimp only; first | (have := ihn ρ; pm_omega) | (have := ihs (.cons x ρ); pm_omega))
  | caseSum e _ _ ihl ihr => have := exprCostAtL_le_cost e ρ; simp only [compCostAtL, costAtS]; rcases e.eval ρ with x | y <;> (dsimp only; first | (have := ihl (.cons x ρ); pm_omega) | (have := ihr (.cons y ρ); pm_omega))
  | _ => exact le_rfl

theorem compCostAtL_le_cost {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) :
    compCostAtL c ρ ≤ c.cost :=
  (compCostAtL_le_costAtS c ρ).trans (costAtS_le_cost c ρ)

/-! ### Invariance of `exprCostAtL` and `compCostAtL` across renamings, `inlR`, `compUnInl`, casts -/

private theorem get_liftRen_succ_cons {S₀ : Sig} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (w : Var (a :: Γ) u),
      (Env.cons x (Env.cons y ρ)).get (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ _) => Var.succ z) w) =
        (Env.cons x ρ).get w
  | _, .zero => rfl
  | _, .succ _ => rfl

private theorem exprCostAtL_renameM {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprCostAtL (e.renameM ξ) ρ₂ = exprCostAtL e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ _ | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | foldrB _ _ _ _ _ _ _ =>
      simp only [Expr.renameM, exprCostAtL, Expr.cost, Expr.renameM_cost]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [Expr.renameM, exprCostAtL, ih hξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [Expr.renameM, exprCostAtL, iha hξ, ihb hξ]
  | tset _ _ _ ihm ihi iha => simp only [Expr.renameM, exprCostAtL, ihm hξ, ihi hξ, iha hξ]
  | letE x _ ihx ihb => simp only [Expr.renameM, exprCostAtL, ihx hξ, Expr.renameM_eval x hξ]; rw [ihb (get_liftRen hξ (x.eval ρ₁))]
  | ite c _ _ ihc iha ihb => simp only [Expr.renameM, exprCostAtL, Expr.renameM_eval c hξ, ihc hξ, iha hξ, ihb hξ]
  | caseOpt e _ _ ihe ihn ihs =>
      simp only [Expr.renameM, exprCostAtL, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with | none => simp only [ihn hξ] | some v => simp only [ihs (get_liftRen hξ v)]
  | caseSum e _ _ ihe ihl ihr =>
      simp only [Expr.renameM, exprCostAtL, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with | inl x => simp only [ihl (get_liftRen hξ x)] | inr y => simp only [ihr (get_liftRen hξ y)]

theorem comp_renameM_pureEval? {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (c : Comp O I Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).pureEval? ρ₂ = c.pureEval? ρ₁ := by
  induction c generalizing Γ₂ with
  | ret e => simp only [Comp.renameM, Comp.pureEval?, Expr.renameM_eval e hξ]
  | bind c _ ihc ihk => simp only [Comp.renameM, Comp.pureEval?, ihc hξ]; cases c.pureEval? ρ₁ with | none => rfl | some x => exact ihk (get_liftRen hξ x)
  | ite b _ _ ihc ihd => simp only [Comp.renameM, Comp.pureEval?, Expr.renameM_eval b hξ, ihc hξ, ihd hξ]
  | caseOpt e _ _ ihn ihs => simp only [Comp.renameM, Comp.pureEval?, Expr.renameM_eval e hξ]; cases e.eval ρ₁ with | none => exact ihn hξ | some v => exact ihs (get_liftRen hξ v)
  | caseSum e _ _ ihl ihr => simp only [Comp.renameM, Comp.pureEval?, Expr.renameM_eval e hξ]; cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen hξ x) | inr y => exact ihr (get_liftRen hξ y)
  | _ => rfl

private theorem compCostAtL_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (c : Comp O I Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    compCostAtL (c.renameM ξ) ρ₂ = compCostAtL c ρ₁ := by
  induction c generalizing Γ₂ with
  | ret e => simp only [Comp.renameM, compCostAtL, exprCostAtL_renameM e hξ]
  | bind c _ ihc ihk =>
      simp only [Comp.renameM, compCostAtL, ihc hξ, comp_renameM_pureEval? c hξ, Comp.renameM_cost]
      cases c.pureEval? ρ₁ with | none => rfl | some x => simp only [ihk (get_liftRen hξ x)]
  | ite b _ _ ihc ihd => simp only [Comp.renameM, compCostAtL, Expr.renameM_eval b hξ, exprCostAtL_renameM b hξ, ihc hξ, ihd hξ]
  | caseOpt e _ _ ihn ihs =>
      simp only [Comp.renameM, compCostAtL, Expr.renameM_eval e hξ, exprCostAtL_renameM e hξ]
      cases e.eval ρ₁ with | none => simp only [ihn hξ] | some v => simp only [ihs (get_liftRen hξ v)]
  | caseSum e _ _ ihl ihr =>
      simp only [Comp.renameM, compCostAtL, Expr.renameM_eval e hξ, exprCostAtL_renameM e hξ]
      cases e.eval ρ₁ with | inl x => simp only [ihl (get_liftRen hξ x)] | inr y => simp only [ihr (get_liftRen hξ y)]
  | _ => simp only [Comp.renameM, compCostAtL, Expr.renameM_cost, Comp.renameM_cost, Comp.cost]

private theorem inlR_pureEval? {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I' Γ t) (ρ : Env Γ) : (Comp.inlR I' Rt c).pureEval? ρ = c.pureEval? ρ := by
  induction c with
  | bind c _ ihc ihk => simp only [Comp.inlR, Comp.pureEval?, ihc]; cases c.pureEval? ρ with | none => rfl | some x => exact ihk (.cons x ρ)
  | ite _ _ _ ihc ihd => simp only [Comp.inlR, Comp.pureEval?, ihc, ihd]
  | caseOpt e _ _ ihn ihs => simp only [Comp.inlR, Comp.pureEval?]; cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr => simp only [Comp.inlR, Comp.pureEval?]; cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | _ => rfl

@[simp] theorem compCostAtL_inlR {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I' Γ t) (ρ : Env Γ) : compCostAtL (Comp.inlR I' Rt c) ρ = compCostAtL c ρ := by
  have hcost : ∀ ⦃I'' : Iface S₀ T'⦄ ⦃Rt' : RestQ S₀ T'⦄ ⦃Δ : List (Ty S₀)⦄ ⦃u : Ty S₀⦄
      (d : Comp O I'' Δ u), (Comp.inlR I'' Rt' d).cost = d.cost := by
    intro _ _ _ _ d; induction d <;> simp_all only [Comp.inlR, Comp.cost, Iface.addRest, Sum.elim_inl]
  induction c with
  | ret _ => rfl
  | bind c k ihc ihk =>
      simp only [Comp.inlR, compCostAtL, ihc ρ, inlR_pureEval? Rt c ρ, hcost k]
      cases c.pureEval? ρ with | none => rfl | some x => simp only [ihk (.cons x ρ)]
  | ite _ _ _ ihc ihd => simp only [Comp.inlR, compCostAtL, ihc, ihd]
  | caseOpt e _ _ ihn ihs => simp only [Comp.inlR, compCostAtL]; cases e.eval ρ with | none => simp only [ihn ρ] | some x => simp only [ihs (.cons x ρ)]
  | caseSum e _ _ ihl ihr => simp only [Comp.inlR, compCostAtL]; cases e.eval ρ with | inl x => simp only [ihl (.cons x ρ)] | inr y => simp only [ihr (.cons y ρ)]
  | sample _ _ | query _ _ => simp only [Comp.inlR, compCostAtL, Comp.cost, Iface.addRest, Sum.elim_inl]
  | iter _ _ body | findM _ _ body | anyM _ _ body | mapM _ _ body
  | consumeFirstM _ _ body _ | foldM _ _ _ body => simp only [Comp.inlR, compCostAtL, Comp.cost]; rw [hcost body]

@[simp] theorem exprCostAtL_unInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀} :
    ∀ (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps PureifyOps.IsInlOp e) (ρ : Env Γ),
      exprCostAtL (exprUnInl e h) ρ = exprCostAtL e ρ
  | .var _, _, _ | .unit, _, _ | .bool _, _, _ | .nat _, _, _ | .none, _, _ | .nil, _, _ => rfl
  | .op (Sum.inl o) a, h, _ => by dsimp only [exprUnInl, exprCostAtL]; exact PureifyOps.exprUnInl_cost (.op (Sum.inl o) a) h
  | .op (Sum.inr _) _, h, _ => nomatch h.1
  | .findB _ _ _, h, _ | .anyB _ _ _, h, _ | .mapB _ _ _, h, _ | .foldrB _ _ _ _, h, _ => by
      dsimp only [exprUnInl, exprCostAtL]; exact PureifyOps.exprUnInl_cost _ h
  | .mulK _ a, h, ρ | .divK _ a, h, ρ | .modK _ a, h, ρ | .not a, h, ρ | .fst a, h, ρ
  | .snd a, h, ρ | .inl a, h, ρ | .inr a, h, ρ | .some a, h, ρ | .len a, h, ρ | .tconst a, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [exprCostAtL_unInl a h ρ]
  | .add a b, h, ρ | .sub a b, h, ρ | .lt a b, h, ρ | .eqN a b, h, ρ | .and a b, h, ρ
  | .pair a b, h, ρ | .cons a b, h, ρ | .take a b, h, ρ | .appendL _ a b, h, ρ | .tget a b, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [exprCostAtL_unInl a h.1 ρ, exprCostAtL_unInl b h.2 ρ]
  | .tset m i a, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [exprCostAtL_unInl m h.1 ρ, exprCostAtL_unInl i h.2.1 ρ, exprCostAtL_unInl a h.2.2 ρ]
  | .letE x b, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [PureifyOps.exprUnInl_eval, exprCostAtL_unInl x h.1 ρ, exprCostAtL_unInl b h.2 (.cons (x.eval ρ) ρ)]
  | .ite c a b, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [PureifyOps.exprUnInl_eval, exprCostAtL_unInl c h.1 ρ, exprCostAtL_unInl a h.2.1 ρ, exprCostAtL_unInl b h.2.2 ρ]
  | .caseOpt e n s, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [PureifyOps.exprUnInl_eval, exprCostAtL_unInl e h.1 ρ]
      cases e.eval ρ with | none => dsimp only; rw [exprCostAtL_unInl n h.2.1 ρ] | some v => dsimp only; rw [exprCostAtL_unInl s h.2.2 (.cons v ρ)]
  | .caseSum e l r, h, ρ => by
      dsimp only [exprUnInl, exprCostAtL]; rw [PureifyOps.exprUnInl_eval, exprCostAtL_unInl e h.1 ρ]
      cases e.eval ρ with | inl x => dsimp only; rw [exprCostAtL_unInl l h.2.1 (.cons x ρ)] | inr y => dsimp only; rw [exprCostAtL_unInl r h.2.2 (.cons y ρ)]

private theorem compUnInl_pureEval? {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps PureifyOps.IsInlOp c) (ρ : Env Γ) :
    (compUnInl c h).pureEval? ρ = c.pureEval? ρ := by
  induction c with
  | ret e => exact congrArg some (PureifyOps.exprUnInl_eval e h ρ)
  | bind c _ ihc ihk => simp only [compUnInl, Comp.pureEval?, ihc h.1 ρ]; cases c.pureEval? ρ with | none => rfl | some x => exact ihk h.2 (.cons x ρ)
  | ite _ _ _ ihc ihd => simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval, ihc h.2.1, ihd h.2.2]
  | caseOpt e _ _ ihn ihs => simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval]; cases e.eval ρ with | none => exact ihn h.2.1 ρ | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihl ihr => simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval]; cases e.eval ρ with | inl x => exact ihl h.2.1 (.cons x ρ) | inr y => exact ihr h.2.2 (.cons y ρ)
  | _ => rfl

@[simp] theorem compCostAtL_unInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps PureifyOps.IsInlOp c) (ρ : Env Γ) :
    compCostAtL (compUnInl c h) ρ = compCostAtL c ρ := by
  induction c with
  | ret e => simp only [compUnInl, compCostAtL, exprCostAtL_unInl e h ρ]
  | bind c _ ihc ihk =>
      simp only [compUnInl, compCostAtL, ihc h.1 ρ, compUnInl_pureEval? c h.1 ρ, PureifyOps.compUnInl_cost]
      cases c.pureEval? ρ with | none => rfl | some x => simp only [ihk h.2 (.cons x ρ)]
  | ite b _ _ ihc ihd => simp only [compUnInl, compCostAtL, PureifyOps.exprUnInl_eval, exprCostAtL_unInl b h.1 ρ, ihc h.2.1, ihd h.2.2]
  | caseOpt e _ _ ihn ihs => simp only [compUnInl, compCostAtL, PureifyOps.exprUnInl_eval, exprCostAtL_unInl e h.1 ρ]; cases e.eval ρ with | none => simp only [ihn h.2.1 ρ] | some v => simp only [ihs h.2.2 (.cons v ρ)]
  | caseSum e _ _ ihl ihr => simp only [compUnInl, compCostAtL, PureifyOps.exprUnInl_eval, exprCostAtL_unInl e h.1 ρ]; cases e.eval ρ with | inl x => simp only [ihl h.2.1 (.cons x ρ)] | inr y => simp only [ihr h.2.2 (.cons y ρ)]
  | _ => exact PureifyOps.compUnInl_cost _ h

/-! ### `noExecOpLoop` & `CompBoundL`: transferring `compCostAtL` across `reSampC` + `liftC` -/

@[expose] def noExecOpLoop {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → Bool
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => true
  | _, _, .op _ _, _ | _, _, .findB _ _ _, _ | _, _, .anyB _ _ _, _
  | _, _, .mapB _ _ _, _ | _, _, .foldrB _ _ _ _, _ => false
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => noExecOpLoop a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => noExecOpLoop a ρ && noExecOpLoop b ρ
  | _, _, .tset m i a, ρ => noExecOpLoop m ρ && noExecOpLoop i ρ && noExecOpLoop a ρ
  | _, _, .letE x b, ρ => noExecOpLoop x ρ && noExecOpLoop b (.cons (x.eval ρ) ρ)
  | _, _, .ite c a b, ρ => noExecOpLoop c ρ && (if c.eval ρ then noExecOpLoop a ρ else noExecOpLoop b ρ)
  | _, _, .caseOpt e n s, ρ =>
      noExecOpLoop e ρ && match e.eval ρ with | none => noExecOpLoop n ρ | some v => noExecOpLoop s (.cons v ρ)
  | _, _, .caseSum e l r, ρ =>
      noExecOpLoop e ρ && match e.eval ρ with | .inl x => noExecOpLoop l (.cons x ρ) | .inr y => noExecOpLoop r (.cons y ρ)

private theorem expr_one_le_costAt {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) : 1 ≤ e.costAt ρ := by
  induction e with
  | nat n => have := bits_pos n; simp only [Expr.costAt]; pm_omega
  | mulK k _ _ | divK k _ _ | modK k _ _ => have := bits_pos k; simp only [Expr.costAt]; pm_omega
  | op _ _ ih => have := ih ρ; simp only [Expr.costAt]; pm_omega
  | _ => simp only [Expr.costAt]; pm_omega

private theorem exprCostAtL_eq_costAt_of_noExecOpLoop {S₀ : Sig} {O : Ops S₀}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h : noExecOpLoop e ρ = true) : exprCostAtL e ρ = e.costAt ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => exact Bool.noConfusion h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [exprCostAtL, Expr.costAt, ih ρ h]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, iha ρ h.1, ihb ρ h.2]
  | tset _ _ _ ihm ihi iha =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, ihm ρ h.1.1, ihi ρ h.1.2, iha ρ h.2]
  | letE x _ ihx ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, ihx ρ h.1, ihb (.cons (x.eval ρ) ρ) h.2]
  | ite c _ _ ihc iha ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, ihc ρ h.1]
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [ihb ρ h.2]
      · simp only [hc, ↓reduceIte] at h ⊢; rw [iha ρ h.2]
  | caseOpt e _ _ ihe ihn ihs =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, ihe ρ h.1]
      rcases he : e.eval ρ with _ | v
      · simp only [he] at h ⊢; rw [ihn ρ h.2]
      · simp only [he] at h ⊢; rw [ihs (.cons v ρ) h.2]
  | caseSum e _ _ ihe ihl ihr =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      simp only [exprCostAtL, Expr.costAt, ihe ρ h.1]
      rcases he : e.eval ρ with x | y
      · simp only [he] at h ⊢; rw [ihl (.cons x ρ) h.2]
      · simp only [he] at h ⊢; rw [ihr (.cons y ρ) h.2]

private theorem get_liftRen_asb {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) (x : a.denote) :
    ∀ {u} (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
        (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hf v

private theorem renExpr_eval_env {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (renExpr f e).eval ρ₂ = e.eval ρ₁ := by
  induction e generalizing Γ₂ with
  | var v => exact hf v
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [renExpr, Expr.eval, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [renExpr, Expr.eval, iha hf, ihb hf]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb => simp only [renExpr, Expr.eval, ihc hf, iha hf, ihb hf]
  | letE x _ ihx ihb => simp only [renExpr, Expr.eval, ihx hf, ihb (get_liftRen_asb hf (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs => simp only [renExpr, Expr.eval, ihe hf]; cases e.eval ρ₁ with | none => exact ihn hf | some v => exact ihs (get_liftRen_asb hf v)
  | caseSum e _ _ ihe ihl ihr => simp only [renExpr, Expr.eval, ihe hf]; cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen_asb hf x) | inr y => exact ihr (get_liftRen_asb hf y)
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp => simp only [renExpr, Expr.eval, ihl hf]; congr 1; funext x; exact ihp (get_liftRen_asb hf x)
  | foldrB _ _ _ _ ihl ihz ihg => simp only [renExpr, Expr.eval, ihl hf, ihz hf]; congr 1; funext x acc; exact ihg (get_liftRen_asb (get_liftRen_asb hf acc) x)

private theorem renExpr_costAt_env {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    (renExpr f e).costAt ρ₂ = e.costAt ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [renExpr, Expr.costAt, ih hf]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [renExpr, Expr.costAt, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha => simp only [renExpr, Expr.costAt, ihm hf, ihi hf, iha hf]
  | findB _ _ _ ihl _ | anyB _ _ _ ihl _ | mapB _ _ _ ihl _ =>
      simp only [renExpr, Expr.costAt, ihl hf, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr_cost]
  | foldrB _ _ _ _ ihl ihz _ =>
      simp only [renExpr, Expr.costAt, ihl hf, ihz hf, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr_cost]
  | ite c _ _ ihc iha ihb => simp only [renExpr, Expr.costAt, renExpr_eval_env c hf, ihc hf, iha hf, ihb hf]
  | letE x _ ihx ihb => simp only [renExpr, Expr.costAt, renExpr_eval_env x hf, ihx hf, ihb (get_liftRen_asb hf (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs => simp only [renExpr, Expr.costAt, renExpr_eval_env e hf, ihe hf]; cases e.eval ρ₁ with | none => simp only [ihn hf] | some v => simp only [ihs (get_liftRen_asb hf v)]
  | caseSum e _ _ ihe ihl ihr => simp only [renExpr, Expr.costAt, renExpr_eval_env e hf, ihe hf]; cases e.eval ρ₁ with | inl x => simp only [ihl (get_liftRen_asb hf x)] | inr y => simp only [ihr (get_liftRen_asb hf y)]

private theorem renExpr_noExecOpLoop {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {f : ∀ {u}, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hf : ∀ {u} (v : Var Γ₁ u), ρ₂.get (f v) = ρ₁.get v) :
    noExecOpLoop (renExpr f e) ρ₂ = noExecOpLoop e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hf
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [renExpr, noExecOpLoop, iha hf, ihb hf]
  | tset _ _ _ ihm ihi iha => simp only [renExpr, noExecOpLoop, ihm hf, ihi hf, iha hf]
  | ite c _ _ ihc iha ihb => simp only [renExpr, noExecOpLoop, renExpr_eval_env c hf, ihc hf, iha hf, ihb hf]
  | letE x _ ihx ihb => simp only [renExpr, noExecOpLoop, renExpr_eval_env x hf, ihx hf, ihb (get_liftRen_asb hf (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs => simp only [renExpr, noExecOpLoop, renExpr_eval_env e hf, ihe hf]; cases e.eval ρ₁ with | none => simp only [ihn hf] | some v => simp only [ihs (get_liftRen_asb hf v)]
  | caseSum e _ _ ihe ihl ihr => simp only [renExpr, noExecOpLoop, renExpr_eval_env e hf, ihe hf]; cases e.eval ρ₁ with | inl x => simp only [ihl (get_liftRen_asb hf x)] | inr y => simp only [ihr (get_liftRen_asb hf y)]

private theorem renameM_noExecOpLoop {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (e : Expr O Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    noExecOpLoop (e.renameM ξ) ρ₂ = noExecOpLoop e ρ₁ := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hξ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [Expr.renameM, noExecOpLoop, iha hξ, ihb hξ]
  | tset _ _ _ ihm ihi iha => simp only [Expr.renameM, noExecOpLoop, ihm hξ, ihi hξ, iha hξ]
  | ite c _ _ ihc iha ihb => simp only [Expr.renameM, noExecOpLoop, Expr.renameM_eval c hξ, ihc hξ, iha hξ, ihb hξ]
  | letE x _ ihx ihb => simp only [Expr.renameM, noExecOpLoop, Expr.renameM_eval x hξ, ihx hξ, ihb (get_liftRen hξ (x.eval ρ₁))]
  | caseOpt e _ _ ihe ihn ihs => simp only [Expr.renameM, noExecOpLoop, Expr.renameM_eval e hξ, ihe hξ]; cases e.eval ρ₁ with | none => simp only [ihn hξ] | some v => simp only [ihs (get_liftRen hξ v)]
  | caseSum e _ _ ihe ihl ihr => simp only [Expr.renameM, noExecOpLoop, Expr.renameM_eval e hξ, ihe hξ]; cases e.eval ρ₁ with | inl x => simp only [ihl (get_liftRen hξ x)] | inr y => simp only [ihr (get_liftRen hξ y)]

private theorem wk1_pureEval? {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    (c.wk1 (a := a)).pureEval? (.cons x ρ) = c.pureEval? ρ :=
  comp_renameM_pureEval? (ξ := fun ⦃_⦄ v => .succ v) c (fun _ _ => rfl)

private theorem wk1_compCostAtL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    compCostAtL (c.wk1 (a := a)) (.cons x ρ) = compCostAtL c ρ :=
  compCostAtL_renameM (ξ := fun ⦃_⦄ v => .succ v) c (fun _ _ => rfl)

private theorem compCostAtL_bind_of_pureEval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) {x : t.denote}
    (h : c.pureEval? ρ = some x) :
    compCostAtL (.bind c k) ρ = compCostAtL c ρ + compCostAtL k (.cons x ρ) + 1 := by
  simp only [compCostAtL, h]

theorem liftE_noExecOpLoop {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h : noExecOpLoop e ρ = true) :
    (liftE I Emb tbl stbl e).pureEval? ρ = some (e.eval ρ) ∧
      compCostAtL (liftE I Emb tbl stbl e) ρ ≤ 6 * e.costAt ρ := by
  have h1 := expr_one_le_costAt e ρ
  have heq := exprCostAtL_eq_costAt_of_noExecOpLoop e ρ h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, by simp only [liftE, compCostAtL, heq]; pm_omega⟩
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ => exact Bool.noConfusion h
  | mulK k a iha | divK k a iha | modK k a iha =>
      simp only [noExecOpLoop] at h
      obtain ⟨pa, ca⟩ := iha ρ h (expr_one_le_costAt a ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop a ρ h)
      have := bits_pos k; simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · exact ⟨by simp only [Comp.pureEval?, pa, Option.bind_some, Expr.eval, Env.get], by rw [compCostAtL_bind_of_pureEval _ _ _ pa]; simp only [compCostAtL, exprCostAtL, Expr.costAt]; pm_omega⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      simp only [noExecOpLoop] at h
      obtain ⟨pa, ca⟩ := iha ρ h (expr_one_le_costAt a ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop a ρ h)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · exact ⟨by simp only [Comp.pureEval?, pa, Option.bind_some, Expr.eval, Env.get], by rw [compCostAtL_bind_of_pureEval _ _ _ pa]; simp only [compCostAtL, exprCostAtL, Expr.costAt]; pm_omega⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨pa, ca⟩ := iha ρ h.1 (expr_one_le_costAt a ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop a ρ h.1)
      obtain ⟨pb, cb⟩ := ihb ρ h.2 (expr_one_le_costAt b ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop b ρ h.2)
      have hwk_p := (wk1_pureEval? (liftE I Emb tbl stbl b) (a.eval ρ) ρ).trans pb
      have hwk_c := wk1_compCostAtL (liftE I Emb tbl stbl b) (a.eval ρ) ρ
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · exact ⟨by simp only [Comp.pureEval?, pa, hwk_p, Option.bind_some, Expr.eval, Env.get], by
          rw [compCostAtL_bind_of_pureEval _ _ _ pa, compCostAtL_bind_of_pureEval _ _ _ hwk_p, hwk_c]
          simp only [compCostAtL, exprCostAtL, Expr.costAt]; pm_omega⟩
  | tset m i a ihm ihi iha =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨pm, cm⟩ := ihm ρ h.1.1 (expr_one_le_costAt m ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop m ρ h.1.1)
      obtain ⟨pi, ci⟩ := ihi ρ h.1.2 (expr_one_le_costAt i ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop i ρ h.1.2)
      obtain ⟨pa, ca⟩ := iha ρ h.2 (expr_one_le_costAt a ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop a ρ h.2)
      have hwki_p := (wk1_pureEval? (liftE I Emb tbl stbl i) (m.eval ρ) ρ).trans pi
      have hwki_c := wk1_compCostAtL (liftE I Emb tbl stbl i) (m.eval ρ) ρ
      have hwka_p := (comp_renameM_pureEval? (ξ := fun ⦃_⦄ v => .succ (.succ v))
        (liftE I Emb tbl stbl a) (ρ₂ := .cons (i.eval ρ) (.cons (m.eval ρ) ρ)) (fun _ _ => rfl)).trans pa
      have hwka_c := compCostAtL_renameM (ξ := fun ⦃_⦄ v => .succ (.succ v))
        (liftE I Emb tbl stbl a) (ρ₂ := .cons (i.eval ρ) (.cons (m.eval ρ) ρ)) (fun _ _ => rfl)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · exact ⟨by simp only [Comp.pureEval?, pm, hwki_p, hwka_p, Option.bind_some, Expr.eval, Env.get], by
          rw [compCostAtL_bind_of_pureEval _ _ _ pm, compCostAtL_bind_of_pureEval _ _ _ hwki_p,
            compCostAtL_bind_of_pureEval _ _ _ hwka_p, hwki_c, hwka_c]
          simp only [compCostAtL, exprCostAtL, Expr.costAt]; pm_omega⟩
  | letE x b ihx ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨px, cx⟩ := ihx ρ h.1 (expr_one_le_costAt x ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop x ρ h.1)
      obtain ⟨pb, cb⟩ := ihb (.cons (x.eval ρ) ρ) h.2 (expr_one_le_costAt b _) (exprCostAtL_eq_costAt_of_noExecOpLoop b _ h.2)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · exact ⟨by simp only [Comp.pureEval?, px, pb, Option.bind_some, Expr.eval], by rw [compCostAtL_bind_of_pureEval _ _ _ px]; simp only [Expr.costAt]; pm_omega⟩
  | ite c a b ihc iha ihb =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨pc, cc⟩ := ihc ρ h.1 (expr_one_le_costAt c ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop c ρ h.1)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · cases hcv : c.eval ρ
        · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨pb, cb⟩ := ihb ρ h.2 (expr_one_le_costAt b ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop b ρ h.2)
          have hwk_p := (wk1_pureEval? (liftE I Emb tbl stbl b) (a := .bool) false ρ).trans pb
          have hwk_c := wk1_compCostAtL (liftE I Emb tbl stbl b) (a := .bool) false ρ
          exact ⟨by simp only [Comp.pureEval?, pc, Option.bind_some, hcv, Bool.false_eq_true, ↓reduceIte, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pc]
            simp only [compCostAtL, hcv, Bool.false_eq_true, ↓reduceIte, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩
        · simp only [hcv, ↓reduceIte] at h
          obtain ⟨pa, ca⟩ := iha ρ h.2 (expr_one_le_costAt a ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop a ρ h.2)
          have hwk_p := (wk1_pureEval? (liftE I Emb tbl stbl a) (a := .bool) true ρ).trans pa
          have hwk_c := wk1_compCostAtL (liftE I Emb tbl stbl a) (a := .bool) true ρ
          exact ⟨by simp only [Comp.pureEval?, pc, Option.bind_some, hcv, ↓reduceIte, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pc]
            simp only [compCostAtL, hcv, ↓reduceIte, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩
  | @caseOpt Γ' t₀ _ e n s ihe ihn ihs =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨pe, ce⟩ := ihe ρ h.1 (expr_one_le_costAt e ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop e ρ h.1)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · rcases hev : e.eval ρ with _ | v <;> simp only [hev] at h
        · obtain ⟨pn, cn⟩ := ihn ρ h.2 (expr_one_le_costAt n ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop n ρ h.2)
          have hwk_p := (wk1_pureEval? (liftE I Emb tbl stbl n) (a := .opt t₀) none ρ).trans pn
          have hwk_c := wk1_compCostAtL (liftE I Emb tbl stbl n) (a := .opt t₀) none ρ
          exact ⟨by simp only [Comp.pureEval?, pe, Option.bind_some, hev, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, hev, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩
        · obtain ⟨ps, cs⟩ := ihs (.cons v ρ) h.2 (expr_one_le_costAt s _) (exprCostAtL_eq_costAt_of_noExecOpLoop s _ h.2)
          have hwk_p := (comp_renameM_pureEval? (liftE I Emb tbl stbl s) (get_liftRen_succ_cons (b := .opt t₀) v (some v) ρ)).trans ps
          have hwk_c := compCostAtL_renameM (liftE I Emb tbl stbl s) (get_liftRen_succ_cons (b := .opt t₀) v (some v) ρ)
          exact ⟨by simp only [Comp.pureEval?, pe, Option.bind_some, hev, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, hev, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩
  | @caseSum Γ' t₁ t₂ _ e l r ihe ihl ihr =>
      simp only [noExecOpLoop, Bool.and_eq_true] at h
      obtain ⟨pe, ce⟩ := ihe ρ h.1 (expr_one_le_costAt e ρ) (exprCostAtL_eq_costAt_of_noExecOpLoop e ρ h.1)
      simp only [liftE, guardQ]; split_ifs
      · exact ⟨rfl, by simp only [compCostAtL, heq]; pm_omega⟩
      · rcases hev : e.eval ρ with x | y <;> simp only [hev] at h
        · obtain ⟨pl, cl⟩ := ihl (.cons x ρ) h.2 (expr_one_le_costAt l _) (exprCostAtL_eq_costAt_of_noExecOpLoop l _ h.2)
          have hwk_p := (comp_renameM_pureEval? (liftE I Emb tbl stbl l) (get_liftRen_succ_cons (b := .sum t₁ t₂) x (.inl x) ρ)).trans pl
          have hwk_c := compCostAtL_renameM (liftE I Emb tbl stbl l) (get_liftRen_succ_cons (b := .sum t₁ t₂) x (.inl x) ρ)
          exact ⟨by simp only [Comp.pureEval?, pe, Option.bind_some, hev, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, hev, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩
        · obtain ⟨pr, cr⟩ := ihr (.cons y ρ) h.2 (expr_one_le_costAt r _) (exprCostAtL_eq_costAt_of_noExecOpLoop r _ h.2)
          have hwk_p := (comp_renameM_pureEval? (liftE I Emb tbl stbl r) (get_liftRen_succ_cons (b := .sum t₁ t₂) y (.inr y) ρ)).trans pr
          have hwk_c := compCostAtL_renameM (liftE I Emb tbl stbl r) (get_liftRen_succ_cons (b := .sum t₁ t₂) y (.inr y) ρ)
          exact ⟨by simp only [Comp.pureEval?, pe, Option.bind_some, hev, hwk_p, Expr.eval, Env.get], by
            rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, hev, hwk_c, exprCostAtL, Expr.eval, Env.get, Expr.costAt]; pm_omega⟩

inductive CompBoundL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {u : Ty S₀}, Comp O I Γ u → Env Γ → Nat → Prop where
  | static {Γ : List (Ty S₀)} {u : Ty S₀} (c : Comp O I Γ u) (ρ : Env Γ) {D : Nat}
      (h : 122 * c.cost ≤ D) : CompBoundL c ρ D
  | bind_ret {Γ : List (Ty S₀)} {t u : Ty S₀} {e : Expr O Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {Dk D : Nat} (hno : noExecOpLoop e ρ = true)
      (hk : CompBoundL k (.cons (e.eval ρ) ρ) Dk) (hD : 6 * e.costAt ρ + Dk + 1 ≤ D) :
      CompBoundL (.bind (.ret e) k) ρ D
  | bind_cost {Γ : List (Ty S₀)} {t u : Ty S₀} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {Dc D : Nat} (hc : CompBoundL c ρ Dc) (hD : Dc + 122 * k.cost + 1 ≤ D) :
      CompBoundL (.bind c k) ρ D
  | ite {Γ : List (Ty S₀)} {u : Ty S₀} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {D₁ D₂ D : Nat} (hno : noExecOpLoop b ρ = true)
      (h₁ : b.eval ρ = true → CompBoundL c₁ ρ D₁) (h₂ : b.eval ρ = false → CompBoundL c₂ ρ D₂)
      (hD : 6 * b.costAt ρ + (if b.eval ρ then D₁ else D₂) + 3 ≤ D) :
      CompBoundL (.ite b c₁ c₂) ρ D
  | caseSum_inl {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {x : t₁.denote} {Dl D : Nat} (hno : noExecOpLoop e ρ = true)
      (he : e.eval ρ = .inl x) (hl : CompBoundL l (.cons x ρ) Dl)
      (hD : 6 * e.costAt ρ + Dl + 3 ≤ D) : CompBoundL (.caseSum e l r) ρ D
  | caseSum_inr {Γ : List (Ty S₀)} {t₁ t₂ u : Ty S₀}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {y : t₂.denote} {Dr D : Nat} (hno : noExecOpLoop e ρ = true)
      (he : e.eval ρ = .inr y) (hr : CompBoundL r (.cons y ρ) Dr)
      (hD : 6 * e.costAt ρ + Dr + 3 ≤ D) : CompBoundL (.caseSum e l r) ρ D

theorem CompBoundL.renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ₁ Γ₂ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ₁ u} {ρ₁ : Env Γ₁} {D : Nat}
    (h : CompBoundL c ρ₁ D) (f : ∀ {v}, Var Γ₁ v → Var Γ₂ v) {ρ₂ : Env Γ₂}
    (hf : ∀ {v} (x : Var Γ₁ v), ρ₂.get (f x) = ρ₁.get x) :
    CompBoundL (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) ρ₂ D := by
  induction h generalizing Γ₂ with
  | static _ _ hD => exact .static _ ρ₂ (by rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost]; exact hD)
  | bind_ret hno _ hD ihk =>
      exact .bind_ret (by rw [renExpr_noExecOpLoop _ hf]; exact hno)
        (by rw [renExpr_eval_env _ hf]; exact ihk _ (get_liftRen_asb hf _))
        (by rw [renExpr_costAt_env _ hf]; exact hD)
  | bind_cost _ hD ihc =>
      exact .bind_cost (ihc f hf)
        (by rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp_cost]; exact hD)
  | ite hno _ _ hD ih₁ ih₂ =>
      exact .ite (by rw [renExpr_noExecOpLoop _ hf]; exact hno)
        (fun hb => ih₁ (by rwa [renExpr_eval_env _ hf] at hb) f hf)
        (fun hb => ih₂ (by rwa [renExpr_eval_env _ hf] at hb) f hf)
        (by rw [renExpr_costAt_env _ hf, renExpr_eval_env _ hf]; exact hD)
  | caseSum_inl hno he _ hD ihl =>
      exact .caseSum_inl (by rw [renExpr_noExecOpLoop _ hf]; exact hno)
        (by rw [renExpr_eval_env _ hf]; exact he) (ihl _ (get_liftRen_asb hf _))
        (by rw [renExpr_costAt_env _ hf]; exact hD)
  | caseSum_inr hno he _ hD ihr =>
      exact .caseSum_inr (by rw [renExpr_noExecOpLoop _ hf]; exact hno)
        (by rw [renExpr_eval_env _ hf]; exact he) (ihr _ (get_liftRen_asb hf _))
        (by rw [renExpr_costAt_env _ hf]; exact hD)

theorem compCostAtL_liftC_reSampC_le_of_compBoundL {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (fn : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe60 tbl)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompBoundL c ρ D) :
    compCostAtL (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)) ρ ≤ D := by
  induction h with
  | static c ρ hD =>
      have hc := (Inst1.liftC_cost_le60 (I := reSampI I fn) (Emb := Emb) (tbl := tbl) (stbl := stbl)
        hc1 hP (reSampC fn c)).2
      rw [Compile.ReSamp.cost_reSampC] at hc; exact (compCostAtL_le_cost _ ρ).trans (hc.trans hD)
  | bind_ret hno _ hD ihk =>
      obtain ⟨pe, ce⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl _ _ hno
      dsimp only [reSampC, liftC]; rw [compCostAtL_bind_of_pureEval _ _ _ pe]; pm_omega
  | @bind_cost _ _ _ c0 k0 ρ0 _ _ _ hD ihc =>
      have hk := (Inst1.liftC_cost_le60 (I := reSampI I fn) (Emb := Emb) (tbl := tbl) (stbl := stbl)
        hc1 hP (reSampC fn k0)).2
      rw [Compile.ReSamp.cost_reSampC] at hk; simp only [reSampC, liftC, compCostAtL]
      rcases (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).pureEval? ρ0 with _ | x <;> dsimp only
      · pm_omega
      · have := (compCostAtL_le_cost _ (.cons x ρ0)).trans hk; pm_omega
  | @ite _ _ b0 c₁ c₂ ρ0 _ _ _ hno _ _ hD ih₁ ih₂ =>
      obtain ⟨pb, cb⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl b0 ρ0 hno
      have hbeq := exprCostAtL_eq_costAt_of_noExecOpLoop b0 ρ0 hno
      simp only [reSampC, liftC]; split_ifs
      · simp only [compCostAtL, hbeq]; cases hbv : b0.eval ρ0
        · have := ih₂ hbv; simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢; pm_omega
        · have := ih₁ hbv; simp only [hbv, ↓reduceIte] at hD ⊢; pm_omega
      · cases hbv : b0.eval ρ0
        · have := ih₂ hbv; have hwk := wk1_compCostAtL (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₂)) (a := .bool) false ρ0
          rw [compCostAtL_bind_of_pureEval _ _ _ pb]
          simp only [compCostAtL, hbv, Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get, exprCostAtL, hwk] at hD ⊢; pm_omega
        · have := ih₁ hbv; have hwk := wk1_compCostAtL (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₁)) (a := .bool) true ρ0
          rw [compCostAtL_bind_of_pureEval _ _ _ pb]
          simp only [compCostAtL, hbv, ↓reduceIte, Expr.eval, Env.get, exprCostAtL, hwk] at hD ⊢; pm_omega
  | @caseSum_inl _ t₁ t₂ _ e0 l0 _ ρ0 x0 _ _ hno he _ hD ihl =>
      obtain ⟨pe, ce⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
      have heeq := exprCostAtL_eq_costAt_of_noExecOpLoop e0 ρ0 hno
      simp only [reSampC, liftC]; split_ifs
      · simp only [compCostAtL, heeq, he]; pm_omega
      · have hwk := compCostAtL_renameM (liftC (reSampI I fn) Emb tbl stbl (reSampC fn l0))
          (get_liftRen_succ_cons (b := .sum t₁ t₂) x0 (.inl x0) ρ0)
        rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, he, Expr.eval, Env.get, exprCostAtL, hwk]; pm_omega
  | @caseSum_inr _ t₁ t₂ _ e0 _ r0 ρ0 y0 _ _ hno he _ hD ihr =>
      obtain ⟨pe, ce⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
      have heeq := exprCostAtL_eq_costAt_of_noExecOpLoop e0 ρ0 hno
      simp only [reSampC, liftC]; split_ifs
      · simp only [compCostAtL, heeq, he]; pm_omega
      · have hwk := compCostAtL_renameM (liftC (reSampI I fn) Emb tbl stbl (reSampC fn r0))
          (get_liftRen_succ_cons (b := .sum t₁ t₂) y0 (.inr y0) ρ0)
        rw [compCostAtL_bind_of_pureEval _ _ _ pe]; simp only [compCostAtL, he, Expr.eval, Env.get, exprCostAtL, hwk]; pm_omega

/-! ### `.roQuery` `CompBoundL` & `compCostAtL` bounds on `haltedPureKindRedCd` and `haltedPurePrefixRed2Cd` -/

private theorem noExecOpLoop_letE {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {x : Expr O Γ a} {e : Expr O (a :: Γ) b} {ρ : Env Γ} :
    noExecOpLoop (.letE x e) ρ = (noExecOpLoop x ρ && noExecOpLoop e (.cons (x.eval ρ) ρ)) := rfl

private theorem noExecOpLoop_and {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {a b : Expr O Γ .bool} {ρ : Env Γ} :
    noExecOpLoop (.and a b) ρ = (noExecOpLoop a ρ && noExecOpLoop b ρ) := rfl

private theorem costAt_letE {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {x : Expr O Γ a} {e : Expr O (a :: Γ) b} {ρ : Env Γ} :
    (Expr.letE x e).costAt ρ = x.costAt ρ + e.costAt (.cons (x.eval ρ) ρ) + 1 := rfl

private theorem costAt_and {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {a b : Expr O Γ .bool} {ρ : Env Γ} :
    (Expr.and a b).costAt ρ = a.costAt ρ + b.costAt ρ + 1 := rfl

private theorem noExecOpLoop_caseOpt_none {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t} {ρ : Env Γ}
    (he : e.eval ρ = none) :
    noExecOpLoop (.caseOpt e n s) ρ = (noExecOpLoop e ρ && noExecOpLoop n ρ) := by
  simp only [noExecOpLoop, he]

private theorem costAt_caseOpt_none {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t} {ρ : Env Γ}
    (he : e.eval ρ = none) :
    (Expr.caseOpt e n s).costAt ρ = e.costAt ρ + n.costAt ρ + 1 := by
  simp only [Expr.costAt, he]

private theorem noExecOpLoop_ite_false {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    (hc : c.eval ρ = false) :
    noExecOpLoop (.ite c a b) ρ = (noExecOpLoop c ρ && noExecOpLoop b ρ) := by
  simp only [noExecOpLoop, hc, Bool.false_eq_true, ↓reduceIte]

private theorem costAt_ite_false {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    (hc : c.eval ρ = false) :
    (Expr.ite c a b).costAt ρ = c.costAt ρ + b.costAt ρ + 1 := by
  simp only [Expr.costAt, hc, Bool.false_eq_true, ↓reduceIte]

private theorem auxLift_letE {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {a b : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (x : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ a)
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) (a :: Γ) b) :
    E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (.letE x e) =
      .letE (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) x)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) := rfl

private theorem auxLift_and {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    (a b : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ .bool) :
    E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (.and a b) =
      .and (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b) := rfl

private theorem auxLift_ite {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {t : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (c : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ .bool)
    (a b : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ t) :
    E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (.ite c a b) =
      .ite (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) c)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b) := rfl

private theorem auxLift_caseOpt {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {a t : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.opt a))
    (n : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ t)
    (s : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) (a :: Γ) t) :
    E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (.caseOpt e n s) =
      .caseOpt (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) n)
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) s) := rfl

private theorem simLift_eq_auxLift {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
      {t : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
      (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ t),
      E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e =
        E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | some _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | len _ ih | not _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | tconst _ ih =>
    exact congrArg _ ih
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | take _ _ ih1 ih2
  | and _ _ ih1 ih2 | eqN _ _ ih1 ih2 | lt _ _ ih1 ih2 | add _ _ ih1 ih2 | sub _ _ ih1 ih2
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    exact congrArg₂ _ ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    dsimp only [E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr]
    rw [ih1, ih2, ih3]
  | op o _ ih =>
    dsimp only [E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      E2E.Dsl.HaltedStartSessionSim.castExprTy, E2E.Dsl.HaltedPrefixSubprogsAux.castExpr]
    rw [ih]
    generalize E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o = hd
    generalize E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_cod (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o = hc
    rfl

private theorem auxLift_sumRight?_all {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {α β : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.sum α β))
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.sumRight? e)).eval ρ =
      (match (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with | .inl _ => none | .inr y => some y) ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.sumRight? e)) ρ =
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) ρ ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.sumRight? e)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).costAt ρ + 4 := by
  dsimp only [E2E.Dsl.E2EStateRepr.sumRight?, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, noExecOpLoop, Expr.costAt, Expr.v0, Env.get]
  cases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ <;>
    exact ⟨rfl, by simp only [Bool.and_true], by dsimp only; rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _⟩

private theorem auxLift_optSumLeft?_all {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {α β : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.opt (.sum α β)))
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumLeft? e)).eval ρ =
      (match (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with | none => none | some (.inl x) => some x | some (.inr _) => none) ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumLeft? e)) ρ =
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) ρ ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumLeft? e)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).costAt ρ + 6 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [E2E.Dsl.E2EStateRepr.optSumLeft?, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Expr.v0, Env.get]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _) <;> rfl
  · dsimp only [E2E.Dsl.E2EStateRepr.optSumLeft?, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, noExecOpLoop, Expr.v0, Env.get]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _) <;>
      simp only [Env.get, Bool.and_true]
  · unfold E2E.Dsl.E2EStateRepr.optSumLeft?
    rw [auxLift_caseOpt]
    dsimp only [Expr.costAt]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _)
    · change _ + 1 + 1 ≤ _; pm_omega
    · change _ + 4 + 1 ≤ _; pm_omega
    · change _ + 3 + 1 ≤ _; pm_omega

private theorem auxLift_optSumRight?_all {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {α β : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.opt (.sum α β)))
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumRight? e)).eval ρ =
      (match (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with | none => none | some (.inl _) => none | some (.inr y) => some y) ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumRight? e)) ρ =
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) ρ ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.optSumRight? e)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).costAt ρ + 6 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [E2E.Dsl.E2EStateRepr.optSumRight?, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Expr.v0, Env.get]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _) <;> rfl
  · dsimp only [E2E.Dsl.E2EStateRepr.optSumRight?, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, noExecOpLoop, Expr.v0, Env.get]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _) <;>
      simp only [Env.get, Bool.and_true]
  · unfold E2E.Dsl.E2EStateRepr.optSumRight?
    rw [auxLift_caseOpt]
    dsimp only [Expr.costAt]
    rcases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ with _ | (_ | _)
    · change _ + 1 + 1 ≤ _; pm_omega
    · change _ + 3 + 1 ≤ _; pm_omega
    · change _ + 4 + 1 ≤ _; pm_omega

private theorem auxLift_isSomeE_all {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {α : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.opt α))
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.isSomeE e)).eval ρ =
      ((E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ).isSome ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.isSomeE e)) ρ =
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) ρ ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.isSomeE e)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).costAt ρ + 2 := by
  dsimp only [E2E.Dsl.PqxdhSimTypes.isSomeE, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Expr.eval, noExecOpLoop, Expr.costAt]
  cases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ <;>
    exact ⟨rfl, by simp only [Bool.and_true], by simp only; pm_omega⟩

private theorem auxLift_orE_all {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    (a b : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.orE a b)).eval ρ =
      ((E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a).eval ρ || (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b).eval ρ) ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.orE a b)) ρ =
      (noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a) ρ && noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b) ρ) ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.orE a b)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a).costAt ρ + (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b).costAt ρ + 4 := by
  dsimp only [E2E.Dsl.PqxdhSimTypes.orE, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Expr.eval, noExecOpLoop, Expr.costAt]
  cases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) a).eval ρ <;>
    cases (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) b).eval ρ <;>
    exact ⟨rfl, rfl, by pm_omega⟩

private theorem auxLift_optMapE_none {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {α β : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ (.opt α))
    (f : Var (α :: Γ) α → Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) (α :: Γ) β)
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (he : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).eval ρ = none) :
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.optMapE e f)).eval ρ = none ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.optMapE e f)) ρ =
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) ρ ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.PqxdhSimTypes.optMapE e f)).costAt ρ ≤
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e).costAt ρ + 2 := by
  dsimp only [E2E.Dsl.PqxdhSimTypes.optMapE, E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.eval, noExecOpLoop, Expr.costAt]
  rw [he]; exact ⟨rfl, by simp only [Bool.and_true], by simp only; pm_omega⟩

private theorem auxLift_kqRoQuery_projs {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    (kqE : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S))
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (sec : SignalPqxdh.Bytes)
    (he : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) kqE).eval ρ = keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec))
    (hno : noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) kqE) ρ = true)
    (hc : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) kqE).costAt ρ ≤ 5) :
    let L {t} (e : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ t) :=
      E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e
    ((L (E2E.Dsl.E2EStateRepr.kqAsTestSession? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsTestSession? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsTestSession? kqE)).costAt ρ ≤ 70) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? kqE)).costAt ρ ≤ 80) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsInitiateOPK? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsInitiateOPK? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsInitiateOPK? kqE)).costAt ρ ≤ 40) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsInitiateNoOPK? kqE)).costAt ρ ≤ 46) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsAcceptOPK? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsAcceptOPK? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsAcceptOPK? kqE)).costAt ρ ≤ 52) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK? kqE)).costAt ρ ≤ 58) ∧
    ((L (E2E.Dsl.E2EStateRepr.kqAsCorruptIK? kqE)).eval ρ = none ∧ noExecOpLoop (L (E2E.Dsl.E2EStateRepr.kqAsCorruptIK? kqE)) ρ = true ∧ (L (E2E.Dsl.E2EStateRepr.kqAsCorruptIK? kqE)).costAt ρ ≤ 20) := by
  have r1 := auxLift_sumRight?_all kqE ρ
  rw [he, hno] at r1; dsimp only [keyIndQenc] at r1
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR1 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR1 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR1 kqE)).costAt ρ ≤ _ at r1
  have r2 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR1 kqE) ρ; rw [r1.1, r1.2.1] at r2
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR2 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR2 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR2 kqE)).costAt ρ ≤ _ at r2
  have r3 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR2 kqE) ρ; rw [r2.1, r2.2.1] at r3
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR3 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR3 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR3 kqE)).costAt ρ ≤ _ at r3
  have r4 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR3 kqE) ρ; rw [r3.1, r3.2.1] at r4
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR4 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR4 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR4 kqE)).costAt ρ ≤ _ at r4
  have r5 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR4 kqE) ρ; rw [r4.1, r4.2.1] at r5
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR5 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR5 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR5 kqE)).costAt ρ ≤ _ at r5
  have r6 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR5 kqE) ρ; rw [r5.1, r5.2.1] at r6
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR6 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR6 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR6 kqE)).costAt ρ ≤ _ at r6
  have r7 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR6 kqE) ρ; rw [r6.1, r6.2.1] at r7
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR7 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR7 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR7 kqE)).costAt ρ ≤ _ at r7
  have r8 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR7 kqE) ρ; rw [r7.1, r7.2.1] at r8
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR8 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR8 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR8 kqE)).costAt ρ ≤ _ at r8
  have r9 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR8 kqE) ρ; rw [r8.1, r8.2.1] at r9
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR9 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR9 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR9 kqE)).costAt ρ ≤ _ at r9
  have r10 := auxLift_optSumRight?_all (E2E.Dsl.E2EStateRepr.kqR9 kqE) ρ; rw [r9.1, r9.2.1] at r10
  change (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR10 kqE)).eval ρ = _ ∧
    noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR10 kqE)) ρ = true ∧
    (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (E2E.Dsl.E2EStateRepr.kqR10 kqE)).costAt ρ ≤ _ at r10
  have pTest := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR8 kqE) ρ; rw [r8.1, r8.2.1] at pTest
  have pRev := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR10 kqE) ρ; rw [r10.1, r10.2.1] at pRev
  have pInitO := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR4 kqE) ρ; rw [r4.1, r4.2.1] at pInitO
  have pInitN := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR5 kqE) ρ; rw [r5.1, r5.2.1] at pInitN
  have pAccO := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR6 kqE) ρ; rw [r6.1, r6.2.1] at pAccO
  have pAccN := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR7 kqE) ρ; rw [r7.1, r7.2.1] at pAccN
  have pCorr := auxLift_optSumLeft?_all (E2E.Dsl.E2EStateRepr.kqR1 kqE) ρ; rw [r1.1, r1.2.1] at pCorr
  exact ⟨⟨pTest.1, pTest.2.1, pTest.2.2.trans (by pm_omega)⟩, ⟨pRev.1, pRev.2.1, pRev.2.2.trans (by pm_omega)⟩,
    ⟨pInitO.1, pInitO.2.1, pInitO.2.2.trans (by pm_omega)⟩, ⟨pInitN.1, pInitN.2.1, pInitN.2.2.trans (by pm_omega)⟩,
    ⟨pAccO.1, pAccO.2.1, pAccO.2.2.trans (by pm_omega)⟩, ⟨pAccN.1, pAccN.2.1, pAccN.2.2.trans (by pm_omega)⟩,
    ⟨pCorr.1, pCorr.2.1, pCorr.2.2.trans (by pm_omega)⟩⟩

private theorem liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_and_costAt
    {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nPrins nInst : ℕ) (d : (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) :
    let τ0 : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
      .prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
    let e := E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := [τ0])
      (E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) nPrins nInst (Γ := [τ0]) (.fst (.var .zero)) (.snd (.var .zero)))
    noExecOpLoop e (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil) = true ∧
      e.costAt (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil) ≤ 700 := by
  dsimp only
  unfold E2E.Dsl.E2EStateRepr.kiQueryOkE E2E.Dsl.E2EStateRepr.bhDrvKiQueryOkE
    E2E.Dsl.PqxdhSimTypes.eLet E2E.Dsl.PqxdhSimTypes.eCaseOpt
  dsimp only [E2E.Dsl.PqxdhSimTypes.v, E2E.Dsl.PqxdhSimTypes.Ext.wk]
  rw [auxLift_letE, auxLift_and, auxLift_letE, auxLift_ite,
    auxLift_caseOpt, auxLift_caseOpt, auxLift_caseOpt, auxLift_caseOpt, auxLift_caseOpt]
  let τ0 : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
  let τ1 : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod (E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
  set ρ0 : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ0]) :=
    Env.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
  set ρ1 : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ0, τ0]) :=
    Env.cons ((E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (.pair (.fst (.var .zero)) (.snd (.var .zero)))).eval ρ0) ρ0
  set ρ2 : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ1, τ0, τ0]) :=
    Env.cons ((E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (.pair (E2E.Dsl.E2EStateRepr.drvBase (.fst (.var .zero))) (.snd (.var .zero)))).eval ρ1) ρ1
  let eK1 : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) [τ0, τ0]
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S) := .snd (.var .zero)
  let eK2 : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) [τ1, τ0, τ0]
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S) := .snd (.var .zero)
  have hρ1_snd : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) eK1).eval ρ1 =
      keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec) := by
    simp only [ρ1, ρ0, eK1, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
  have hρ2_snd : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) eK2).eval ρ2 =
      keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec) := by
    simp only [ρ2, eK2, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]
    exact hρ1_snd
  obtain ⟨_, _, _, _, hAccO1, _, hCorr1⟩ := auxLift_kqRoQuery_projs eK1 ρ1 sec
    hρ1_snd rfl (by simp only [eK1, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega)
  obtain ⟨hTest2, hRev2, hInitO2, hInitN2, _, _, _⟩ := auxLift_kqRoQuery_projs eK2 ρ2 sec
    hρ2_snd rfl (by simp only [eK2, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega)
  have hIsTest := auxLift_isSomeE_all (E2E.Dsl.E2EStateRepr.kqAsTestSession? eK2) ρ2
  have hIsRev := auxLift_isSomeE_all (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? eK2) ρ2
  have hOr := auxLift_orE_all
    (E2E.Dsl.PqxdhSimTypes.isSomeE (E2E.Dsl.E2EStateRepr.kqAsTestSession? eK2))
    (E2E.Dsl.PqxdhSimTypes.isSomeE (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? eK2)) ρ2
  have hOrEval : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (E2E.Dsl.PqxdhSimTypes.orE (E2E.Dsl.PqxdhSimTypes.isSomeE (E2E.Dsl.E2EStateRepr.kqAsTestSession? eK2))
        (E2E.Dsl.PqxdhSimTypes.isSomeE (E2E.Dsl.E2EStateRepr.kqAsRevealDhSecrets? eK2)))).eval ρ2 = false := by
    rw [hOr.1, hIsTest.1, hIsRev.1, hTest2.1, hRev2.1]; rfl
  have hAccHdr : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (E2E.Dsl.E2EStateRepr.kqAcceptHdr? eK2)).eval ρ2 = none ∧
      noExecOpLoop (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (E2E.Dsl.E2EStateRepr.kqAcceptHdr? eK2)) ρ2 = true ∧
      (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
      (E2E.Dsl.E2EStateRepr.kqAcceptHdr? eK2)).costAt ρ2 ≤ 150 := by
    unfold E2E.Dsl.E2EStateRepr.kqAcceptHdr? E2E.Dsl.PqxdhSimTypes.eLet E2E.Dsl.PqxdhSimTypes.eCaseOpt
    dsimp only [E2E.Dsl.PqxdhSimTypes.v, E2E.Dsl.PqxdhSimTypes.Ext.wk]
    rw [auxLift_letE, auxLift_caseOpt]
    set ρ3 : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt)
        [SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S, τ1, τ0, τ0]) :=
      Env.cons ((E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) eK2).eval ρ2) ρ2
    let eK3 : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
        [SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S, τ1, τ0, τ0]
        (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S) := .var .zero
    obtain ⟨_, _, _, _, hAO, hAN, _⟩ := auxLift_kqRoQuery_projs eK3 ρ3 sec
      (by simp only [ρ3, eK3, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, Env.get]; exact hρ2_snd)
      rfl (by simp only [eK3, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega)
    have hMap := auxLift_optMapE_none (E2E.Dsl.E2EStateRepr.kqAsAcceptNoOPK? eK3)
      (fun x => .snd (.snd (.snd (.var x)))) ρ3 hAN.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Expr.eval]; rw [hAO.1]; exact hMap.1
    · rw [noExecOpLoop_letE, noExecOpLoop_caseOpt_none hAO.1, hAO.2.1, hMap.2.1, hAN.2.1]; rfl
    · rw [costAt_letE, costAt_caseOpt_none hAO.1]
      have h0 : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) eK2).costAt ρ2 ≤ 5 := by
        simp only [eK2, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega
      have hAOc := hAO.2.2; have hANc := hAN.2.2; have hMapc := hMap.2.2
      dsimp only [eK3] at hAOc hANc hMapc; pm_omega
  constructor
  · rw [noExecOpLoop_letE, noExecOpLoop_and, noExecOpLoop_letE,
      noExecOpLoop_ite_false hOrEval,
      noExecOpLoop_caseOpt_none hInitO2.1, noExecOpLoop_caseOpt_none hInitN2.1,
      noExecOpLoop_caseOpt_none hAccHdr.1, noExecOpLoop_caseOpt_none hCorr1.1,
      noExecOpLoop_caseOpt_none hAccO1.1,
      hOr.2.1, hIsTest.2.1, hIsRev.2.1, hTest2.2.1, hRev2.2.1,
      hInitO2.2.1, hInitN2.2.1, hAccHdr.2.1, hCorr1.2.1, hAccO1.2.1]
    rfl
  · rw [costAt_letE, costAt_and, costAt_letE,
      costAt_ite_false hOrEval,
      costAt_caseOpt_none hInitO2.1, costAt_caseOpt_none hInitN2.1,
      costAt_caseOpt_none hAccHdr.1, costAt_caseOpt_none hCorr1.1,
      costAt_caseOpt_none hAccO1.1]
    have hC0 : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := [τ0]) (.pair (.fst (.var .zero)) (.snd (.var .zero)))).costAt ρ0 ≤ 10 := by
      simp only [E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega
    have hC1 : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := [τ0, τ0]) (.pair (E2E.Dsl.E2EStateRepr.drvBase (.fst (.var .zero))) (.snd (.var .zero)))).costAt ρ1 ≤ 10 := by
      simp only [E2E.Dsl.E2EStateRepr.drvBase, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, Expr.costAt]; omega
    have hCB : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := [τ1, τ0, τ0]) (.bool true)).costAt ρ2 = 1 := rfl
    have hCB1 : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := [τ0, τ0]) (.bool true)).costAt ρ1 = 1 := rfl
    have hOrc := hOr.2.2; have hIsTestc := hIsTest.2.2; have hIsRevc := hIsRev.2.2
    have hTest2c := hTest2.2.2; have hRev2c := hRev2.2.2; have hInitO2c := hInitO2.2.2
    have hInitN2c := hInitN2.2.2; have hAccHdrc := hAccHdr.2.2; have hCorr1c := hCorr1.2.2; have hAccO1c := hAccO1.2.2
    dsimp only [eK1, eK2, ρ1, ρ2] at hC1 hCB hCB1 hOrc hIsTestc hIsRevc hTest2c hRev2c hInitO2c hInitN2c hAccHdrc hCorr1c hAccO1c ⊢
    pm_omega

private theorem wkTop1_noExecOpLoop {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (e : Expr O [a] t) (x : a.denote) (ρ : Env Γ) :
    noExecOpLoop (Expr.wkTop1 e) (.cons x ρ) = noExecOpLoop e (.cons x .nil) :=
  renameM_noExecOpLoop e fun ⦃_⦄ v => by cases v with | zero => rfl | succ w => nomatch w

private theorem kiQueryOkClampedE_roQuery_noExecOpLoop {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (sec : SignalPqxdh.Bytes)
    (hσ : noExecOpLoop σE ρ = true) (hkq0 : noExecOpLoop kqE ρ = true)
    (hkq : kqE.eval ρ = keyIndQenc (.roQuery sec)) :
    noExecOpLoop (E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE (S := S) (Pt := Pt) (ℓ := ℓ)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b qStart σE kqE) ρ = true := by
  unfold E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE E2E.Dsl.HaltedStartSessionSim.kiQueryOkE
    E2E.Dsl.HaltedStartSessionSim.liftLet1E
  rw [noExecOpLoop_letE]
  have hp : noExecOpLoop (Expr.pair σE kqE) ρ = true := by
    simp only [noExecOpLoop, hσ, hkq0, Bool.and_self]
  rw [hp, Bool.true_and]
  have hev : (Expr.pair σE kqE).eval ρ = (σE.eval ρ, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) := by
    simp only [Expr.eval, hkq]
  rw [hev, wkTop1_noExecOpLoop, simLift_eq_auxLift]
  exact (liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_and_costAt _ _ (σE.eval ρ) sec).1

private theorem pqxdh1KeyRealStepClampedC_roQuery_compBoundL {S : SignalPqxdh.Setup}
    {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (qTot : ℕ)
    (σv : (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)).denote)
    (sec : SignalPqxdh.Bytes) :
    CompBoundL (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      (E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
        (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ) qTot
        (Γ := [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)])
        (E2E.Dsl.StartAndExtSmAux.drvSt (.fst .v0)) (.snd .v0)))
      (.cons (σv, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil :
        Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt)
          [.prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)]))
      22500 := by
  unfold E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedC E2E.Dsl.PqxdhSim.pqxdh1KeyRealStepClampedG
    E2E.Dsl.PqxdhSim.pqxdh1KeyRealBodyClampedG
  simp only [E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp, E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    E2E.Dsl.StartAndExtSmAux.drvSt, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine .bind_ret rfl (.bind_ret rfl
    (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl
      (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl (.caseSum_inr rfl rfl
        (.caseSum_inr rfl rfl (.caseSum_inl rfl rfl (.static _ _ ?_) (Dl := 22000) (by dsimp only [Expr.costAt]; pm_omega))
          (Dr := 22264) (by dsimp only [Expr.costAt]; pm_omega)) (Dr := 22276) (by dsimp only [Expr.costAt]; pm_omega))
        (Dr := 22288) (by dsimp only [Expr.costAt]; pm_omega)) (Dr := 22300) (by dsimp only [Expr.costAt]; pm_omega))
      (Dr := 22312) (by dsimp only [Expr.costAt]; pm_omega)) (Dr := 22324) (by dsimp only [Expr.costAt]; pm_omega))
      (Dr := 22336) (by dsimp only [Expr.costAt]; pm_omega)) (Dr := 22348) (by dsimp only [Expr.costAt]; pm_omega))
      (Dr := 22360) (by dsimp only [Expr.costAt]; pm_omega))
    (Dk := 22380) (by dsimp only [Expr.costAt]; pm_omega)) (D := 22500) (Dk := 22400) (by dsimp only [Expr.costAt]; pm_omega)
  dsimp only [E2E.Dsl.PqxdhSimBranches.ro1KeyRealB, E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks,
    E2E.Dsl.PqxdhSimTypes.bindV, E2E.Dsl.PqxdhSimTypes.rsE, E2E.Dsl.PqxdhSimTypes.rDrKeyE,
    E2E.Dsl.PqxdhSimTypes.v, E2E.Dsl.PqxdhSimTypes.Ext.wk, E2E.Dsl.TablesHonest.e2eCryptoOp]
  rw [E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
  dsimp only [SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps,
    SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
    SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCryptoOps,
    SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp.cost,
    Ops.sum, Sum.elim, Comp.cost, Expr.cost]; pm_omega

private theorem liftSessionComp_ite_bind {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ))}
    {a t : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ)}
    (c : Expr (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ .bool)
    (m : Comp (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ) Γ a)
    (k : Comp (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ) (a :: Γ) t)
    (f : Comp (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ) Γ t) :
    E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) (.ite c (.bind m k) f) =
      .ite (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) c)
        (.bind (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) m)
               (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) k))
        (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) f) := rfl

private theorem kiStepHaltedClampedC_roQuery_compBoundL {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart : ℕ) (b : SignalPqxdh.QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (sec : SignalPqxdh.Bytes)
    (hσ : noExecOpLoop σE ρ = true) (hkq0 : noExecOpLoop kqE ρ = true)
    (hkq : kqE.eval ρ = keyIndQenc (.roQuery sec)) :
    CompBoundL (E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC (S := S) (Pt := Pt) (ℓ := ℓ)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) qStart b σE kqE)
      ρ (6 * (σE.costAt ρ + kqE.costAt ρ) + 185000) := by
  let nInst := min qStart (min b.q_total S.N_send_tot)
  let τ0 : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) (SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndQT S)
  let τr : Ty (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ) :=
    .prod SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT (E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
  let ρ_b : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) [τ0]) :=
    .cons (σE.eval ρ, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) .nil
  obtain ⟨hOkNo, hOkCost⟩ := liftE2EExpr_kiQueryOkE_roQuery_noExecOpLoop_and_costAt
    (S := S) (Pt := Pt) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    b.q_total nInst (σE.eval ρ) sec
  let kMir : Comp (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT)
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSessionTargetIface ℓ) [τr, τ0]
      (.prod SpecLemmas.Reductions.E2E.CompositionCostedTables.keyIndRT (E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)) :=
    .ret (.pair (.fst .v0) (E2E.Dsl.E2EStateRepr.bhE2EMirrorE
      (E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
      (.snd (.var (.succ .zero))) (.fst .v0)))
  have hset := E2E.Dsl.M3Interfaces.cost_drvSetStE
    (O := SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) (S := S) (ℓ := ℓ)
    (Γ := [τr, τ0]) (.fst (.var (.succ .zero))) (.snd .v0)
  have hmir := E2E.Dsl.E2EStateRepr.cost_bhE2EMirrorE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := [τr, τ0])
    (E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
    (.snd (.var (.succ .zero))) (.fst .v0)
  have hkMir : (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) kMir).cost ≤ 1250 := by
    rw [E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]
    dsimp only [kMir, Comp.cost, Expr.cost, Expr.v0] at hset hmir ⊢; pm_omega
  have hBody : CompBoundL (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      (E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) qStart b)) ρ_b 183500 := by
    unfold E2E.Dsl.HaltedPrefixSubprogs.kiStepBodyClampedC
    dsimp only []
    rw [liftSessionComp_ite_bind]
    refine .ite hOkNo
      (fun _ => .bind_cost (pqxdh1KeyRealStepClampedC_roQuery_compBoundL b.q_total (σE.eval ρ) sec) (D := 178000) (by dsimp only [kMir] at hkMir; pm_omega))
      (fun _ => .static _ _ (D := 1300) (by rw [E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp_cost]; simp only [Comp.cost, Expr.cost, Expr.v0]; pm_omega))
      (by have : (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt)
            (E2E.Dsl.E2EStateRepr.kiQueryOkE b.q_total (min qStart (min b.q_total S.N_send_tot)) (Γ := [τ0]) (.fst .v0) (.snd .v0))).costAt ρ_b ≤ 700 := hOkCost
          split_ifs <;> pm_omega)
  dsimp only [E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp]
  refine .bind_cost (Dc := 6 * (σE.costAt ρ + kqE.costAt ρ) + 183600)
    (.bind_ret (by simp only [noExecOpLoop, hσ, hkq0, Bool.and_self]) ?_ (Dk := 183500) (by simp only [Expr.costAt]; pm_omega))
    (by simp only [Comp.cost, Expr.cost, Expr.v0]; pm_omega)
  dsimp only [Expr.eval]; rw [hkq]
  exact hBody.renComp Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Ren
    (fun {v} x => by cases x with | zero => rfl | succ w => nomatch w)

private theorem compCostAtL_castHandle1 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σ Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.prod R₀ σ)) (s : σ.denote) (q : Q₁.denote) :
    compCostAtL (castHandle1 hQ hR c) (.cons s (.cons q .nil)) =
      compCostAtL c (.cons s (.cons (hQ ▸ q) .nil)) := by
  cases hQ; cases hR; rfl

private theorem compCostAtL_castPre2 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {σ π ch Q₀ R₀ Q₁ R₁ : Ty S₀} (hQ : Q₁ = Q₀) (hR : R₁ = R₀)
    (c : Comp O I [σ, Q₀] (.sum (.prod R₀ σ) (.prod ch (.prod π σ))))
    (s : σ.denote) (q : Q₁.denote) :
    compCostAtL (castPre2 hQ hR c) (.cons s (.cons q .nil)) =
      compCostAtL c (.cons s (.cons (hQ ▸ q) .nil)) := by
  cases hQ; cases hR; rfl

private theorem kindHandleHalted_roQuery_compBoundL
    {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : E2E.Dsl.KindRedHalted.HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep okRoCost mirRoCost D : ℕ)
    (hD : 6 * okRoCost + 122 * (mirRoCost + 148) + 60 ≤ D)
    (hOkNo : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ subs.drvTy)
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (ρ : Env Γ) (sec : SignalPqxdh.Bytes),
      noExecOpLoop σE ρ = true → noExecOpLoop kqE ρ = true → kqE.eval ρ = keyIndQenc (.roQuery sec) →
      noExecOpLoop (subs.kiQueryOkE b qStart σE kqE) ρ = true)
    (hOkRo : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ subs.drvTy)
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (ρ : Env Γ) (sec : SignalPqxdh.Bytes),
      kqE.eval ρ = keyIndQenc (.roQuery sec) → (subs.kiQueryOkE b qStart σE kqE).costAt ρ ≤ σE.costAt ρ + kqE.costAt ρ + okRoCost)
    (hMirRo : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ subs.drvTy)
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
      (krE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndRT (ℓ := ℓ) (Pt := Pt))),
      (subs.mirrorE σE kqE krE).cost ≤ σE.cost + kqE.cost + krE.cost + mirRoCost)
    (s : (E2E.Dsl.KindRedHalted.drvKindHaltedTy subs).denote) (sec : SignalPqxdh.Bytes) :
    CompBoundL (E2E.Dsl.KindRedHalted.kindHandleHalted subs b qStart qDR qep)
      (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) D := by
  let Γ_ki : List (Ty (atomicSig ℓ Pt)) :=
    [keyIndQT (ℓ := ℓ) (Pt := Pt) S, Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S),
      E2E.Dsl.KindRedHalted.drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
  let ρ_ki : Env Γ_ki := .cons (keyIndQenc (.roQuery sec)) (.cons (.inl (keyIndQenc (.roQuery sec)))
    (.cons s (.cons (.inl (.inl (keyIndQenc (.roQuery sec)))) .nil)))
  dsimp only [E2E.Dsl.KindRedHalted.kindHandleHalted]
  refine .caseSum_inl rfl rfl ?_ (Dl := 6 * okRoCost + 122 * (mirRoCost + 148) + 45) (Nat.le_trans (by clear * -; pm_omega : 6 * 1 + _ + 3 ≤ _) hD)
  refine .caseSum_inl rfl rfl ?_ (Dl := 6 * okRoCost + 122 * (mirRoCost + 148) + 30) (by refine (?_ : 6 * 1 + _ + 3 ≤ _); clear * -; pm_omega)
  refine .ite (hOkNo (.fst .v2) .v0 ρ_ki sec rfl rfl rfl)
    (fun _ => .static _ _ (D := 122 * (mirRoCost + 148)) (by
      have hm := hMirRo (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ_ki) (.fst .v3) .v1 .v0
      simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v3, e2eKeyIndTargetIface] at hm ⊢
      clear * - hm; pm_omega))
    (fun _ => .static _ _ (D := 122 * 10) (by simp only [Comp.cost, Expr.cost, Expr.v2]; clear * -; pm_omega))
    (by have hok := hOkRo (Γ := Γ_ki) (.fst .v2) .v0 ρ_ki sec rfl
        dsimp only [ρ_ki] at hok; simp only [Expr.costAt, Expr.v0, Expr.v2] at hok ⊢
        have hIf : ∀ c : Bool, (if c = true then 122 * (mirRoCost + 148) else 122 * 10) ≤ 122 * (mirRoCost + 148) :=
          fun c => by cases c <;> simp only [↓reduceIte, Bool.false_eq_true, le_refl]; clear * -; pm_omega
        have hIf0 := hIf ((subs.kiQueryOkE b qStart (.fst .v2) .v0).eval ρ_ki)
        dsimp only [ρ_ki, Expr.v0, Expr.v2] at hIf0; clear * - hok hIf0; pm_omega)

private theorem prefixHandlePrePostHalted_roQuery_compBoundL
    {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : E2E.Dsl.PrefixRedHalted.HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep k : ℕ)
    (hKi : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ subs.drvTy)
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (ρ : Env Γ) (sec : SignalPqxdh.Bytes),
      noExecOpLoop σE ρ = true → noExecOpLoop kqE ρ = true → kqE.eval ρ = keyIndQenc (.roQuery sec) →
      CompBoundL (subs.kiStepC b σE kqE) ρ (6 * (σE.costAt ρ + kqE.costAt ρ) + 185000))
    (s : (E2E.Dsl.PrefixRedHalted.drvHaltedTy subs).denote) (sec : SignalPqxdh.Bytes) :
    CompBoundL (E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted subs b qStart qDR qep k)
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) (122 * 1689) ∧
      CompBoundL (E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted subs b qStart qDR qep k)
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil)) (122 * 1689) := by
  have hStep : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.PrefixRedHalted.drvHaltedTy subs))
      (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (ρ0 : Env Γ),
      noExecOpLoop σHE ρ0 = true → noExecOpLoop kqE ρ0 = true → σHE.costAt ρ0 = 1 → kqE.costAt ρ0 = 1 →
      kqE.eval ρ0 = keyIndQenc (.roQuery sec) →
      CompBoundL (E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC subs b σHE kqE) ρ0 187000 := fun σHE kqE ρ0 hσ hkq0 hσc hkqc hkq => by
    dsimp only [E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC]
    refine .bind_ret (by simp only [noExecOpLoop, hσ, hkq0, Bool.and_self]) (.bind_cost (Dc := 185030) ?_ (by simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1]; pm_omega))
      (Dk := 186900) (by simp only [Expr.costAt, hσc, hkqc]; pm_omega)
    convert hKi (.fst (.fst .v0)) (.snd .v0) (.cons (σHE.eval ρ0, kqE.eval ρ0) ρ0) sec rfl rfl hkq using 1
    all_goals first | simp only [Expr.costAt, Expr.v0] | rfl
  exact ⟨by dsimp only [E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted]
            exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl (.bind_cost (hStep .v2 .v0 _ rfl rfl rfl rfl rfl) (by simp only [Comp.cost, Expr.cost, Expr.v0]; pm_omega))
              (Dl := 187500) (by dsimp only [Expr.costAt, Expr.v0]; pm_omega)) (Dl := 188000) (by dsimp only [Expr.costAt, Expr.v1]; pm_omega),
         by dsimp only [E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted]
            exact .caseSum_inl rfl rfl (.caseSum_inl rfl rfl (hStep .v2 .v0 _ rfl rfl rfl rfl rfl) (by dsimp only [Expr.costAt, Expr.v0]; pm_omega))
              (Dl := 188000) (by dsimp only [Expr.costAt, Expr.v1]; pm_omega)⟩

theorem redsHalted_kindRed_roQuery_compBoundL (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
    (s : (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed.σ.denote)
    (sec : SignalPqxdh.Bytes) :
    CompBoundL
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed.handle
      (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) .nil))
      (122 * (2 * bits (onlineClampedBudget b).q_total + 1610)) :=
  kindHandleHalted_roQuery_compBoundL _ (onlineClampedBudget b) qStart qInst qep
    710 (2 * bits (onlineClampedBudget b).q_total + 1250) _ (by pm_omega)
    (fun σE kqE ρ0 sec0 hσ hkq0 hkq => kiQueryOkClampedE_roQuery_noExecOpLoop (onlineClampedBudget b) qStart σE kqE ρ0 sec0 hσ hkq0 hkq)
    (fun σE kqE ρ0 sec0 hkq => E2E.Dsl.CompositionHaltedRedsCost.kiQueryOkClampedE_roQuery_costAt_le (onlineClampedBudget b) qStart σE kqE ρ0 sec0 hkq)
    (fun σE kqE krE => E2E.Dsl.CompositionHaltedRedsCost.mirrorClampedE_cost_bits (onlineClampedBudget b) σE kqE krE) s sec

private theorem withGameCodec1_pureKindRedOf_handle_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (s : (withGameCodec1 (pureKindRedOf S ℓ Pt MP w hw R_orig) Cd hQ hR).σ.denote)
    (qVal : Cd.Q.denote) (q₀ : (e2eTargetGameCodec S ℓ Pt).Q.denote) {D : ℕ}
    (hq : hQ ▸ qVal = q₀) (hbnd : CompBoundL R_orig.handle (.cons s (.cons q₀ .nil)) D) :
    let Rk := withGameCodec1 (pureKindRedOf S ℓ Pt MP w hw R_orig) Cd hQ hR
    compCostAtL Rk.handle (.cons s (.cons qVal .nil)) ≤ D ∧ Rk.handle.costAt (.cons s (.cons qVal .nil)) ≤ D := by
  intro Rk; suffices hL : compCostAtL Rk.handle (.cons s (.cons qVal .nil)) ≤ D from ⟨hL, (costAt_le_compCostAtL Rk.handle _).trans hL⟩
  refine (compCostAtL_castHandle1 hQ hR _ s qVal).le.trans <|
    (congrArg (fun x => compCostAtL (pureKindRedOf S ℓ Pt MP w hw R_orig).handle (.cons s (.cons x .nil))) hq).le.trans <|
    ((compCostAtL_unInl _ _ _).trans (compCostAtL_unInl _ _ _)).le.trans <|
    (compCostAtL_inlR _ _ _).le.trans <|
    compCostAtL_liftC_reSampC_le_of_compBoundL (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw)
      (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
      (noStbl (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
      (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (modelRawTbl_postLe60 ℓ Pt (SignalPqxdh.keyIndSpec S) MP) hbnd

private theorem withGameCodec2_liftPureRed2_reSampR2_pre_post_le (S : SignalPqxdh.Setup)
    (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (s : (withGameCodec2 (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw) R_orig)) Cd hQ hR).σ.denote)
    (qVal : Cd.Q.denote) (q₀ : (e2eTargetGameCodec S ℓ Pt).Q.denote) {D : ℕ}
    (hq : hQ ▸ qVal = q₀)
    (hbnd : CompBoundL R_orig.handlePre (.cons s (.cons q₀ .nil)) D ∧ CompBoundL R_orig.handlePost (.cons s (.cons q₀ .nil)) D) :
    let Rp := withGameCodec2 (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw) R_orig)) Cd hQ hR
    compCostAtL Rp.handlePre (.cons s (.cons qVal .nil)) ≤ D ∧ compCostAtL Rp.handlePost (.cons s (.cons qVal .nil)) ≤ D ∧
      Rp.handlePre.costAt (.cons s (.cons qVal .nil)) ≤ D ∧ Rp.handlePost.costAt (.cons s (.cons qVal .nil)) ≤ D := by
  intro Rp
  suffices hLP : compCostAtL Rp.handlePre (.cons s (.cons qVal .nil)) ≤ D ∧ compCostAtL Rp.handlePost (.cons s (.cons qVal .nil)) ≤ D from
    ⟨hLP.1, hLP.2, (costAt_le_compCostAtL Rp.handlePre _).trans hLP.1, (costAt_le_compCostAtL Rp.handlePost _).trans hLP.2⟩
  let I_re := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw)
  constructor
  · exact (compCostAtL_castPre2 hQ hR _ s qVal).le.trans <|
      (congrArg (fun x => compCostAtL (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw) R_orig)).handlePre (.cons s (.cons x .nil))) hq).le.trans <|
      ((compCostAtL_unInl _ _ _).trans (compCostAtL_unInl _ _ _)).le.trans <| (compCostAtL_inlR _ _ _).le.trans <|
      compCostAtL_liftC_reSampC_le_of_compBoundL (I := e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw)
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_re)
        (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP) hbnd.1
  · exact (compCostAtL_castHandle1 hQ hR _ s qVal).le.trans <|
      (congrArg (fun x => compCostAtL (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw) R_orig)).handlePost (.cons s (.cons x .nil))) hq).le.trans <|
      ((compCostAtL_unInl _ _ _).trans (compCostAtL_unInl _ _ _)).le.trans <| (compCostAtL_inlR _ _ _).le.trans <|
      compCostAtL_liftC_reSampC_le_of_compBoundL (I := e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw)
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_re)
        (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP) hbnd.2

theorem haltedPureKindRedCd_roQuery_compCostAtL_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (s : (haltedPureKindRedCd S ℓ Pt MP qep w hw b qStart qDR qInst Cd hQ hR).σ.denote)
    (qVal : Cd.Q.denote) (sec : SignalPqxdh.Bytes)
    (hq : hQ ▸ qVal = (e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) :
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedCd S ℓ Pt MP qep w hw b qStart qDR qInst Cd hQ hR
    compCostAtL Rk.handle (.cons s (.cons qVal .nil)) ≤ 122 * (2 * bits b_on.q_total + 1610) ∧
      Rk.handle.costAt (.cons s (.cons qVal .nil)) ≤ 122 * (2 * bits b_on.q_total + 1610) :=
  withGameCodec1_pureKindRedOf_handle_le S ℓ Pt MP w hw
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).kindRed
    Cd hQ hR s qVal _ hq (redsHalted_kindRed_roQuery_compBoundL S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qep b qStart qDR qInst s sec)

theorem haltedPurePrefixRed2Cd_roQuery_compCostAtL_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (s : (haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw b qStart qDR qInst k Cd hQ hR).σ.denote)
    (qVal : Cd.Q.denote) (sec : SignalPqxdh.Bytes)
    (hq : hQ ▸ qVal = (e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl (.roQuery sec)))) :
    let Rp := haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw b qStart qDR qInst k Cd hQ hR
    compCostAtL Rp.handlePre (.cons s (.cons qVal .nil)) ≤ 122 * 1689 ∧
      compCostAtL Rp.handlePost (.cons s (.cons qVal .nil)) ≤ 122 * 1689 ∧
      Rp.handlePre.costAt (.cons s (.cons qVal .nil)) ≤ 122 * 1689 ∧
      Rp.handlePost.costAt (.cons s (.cons qVal .nil)) ≤ 122 * 1689 :=
  withGameCodec2_liftPureRed2_reSampR2_pre_post_le S ℓ Pt MP w hw
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    Cd hQ hR s qVal _ hq
    (prefixHandlePrePostHalted_roQuery_compBoundL _ (onlineClampedBudget b) qStart qInst qep _
      (fun σE kqE ρ0 sec0 hσ hkq0 hkq => kiStepHaltedClampedC_roQuery_compBoundL qStart (onlineClampedBudget b) σE kqE ρ0 sec0 hσ hkq0 hkq) s sec)

/-! ### Online `totalCost`, per-kind cost sum `≤ 122 * bhE2ECostBudgetByKindN`, & `RAMKindBudget(2)` -/

theorem haltedPurePrefixRed2Cd_online_totalCost_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hcc : Cd.codecCost ≤ 64) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qOn := bhKindCounts b qStart qDR 0
    (haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw b qStart qDR qInst k Cd hQ hR).totalCost qOn ≤
      122 * bhE2ECostBudget S (onlineClampedBudget b) qStart qDR qInst qep ℓ := by
  intro qDR qInst qOn
  have hUn : ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k).totalCost qOn ≤
      bhE2ECostBudget S (onlineClampedBudget b) qStart qDR qInst qep ℓ := by
    have hFam := (E2E.Dsl.CompositionHaltedReds.redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C
      MP.sp.K qep MP.sp.decT MP.sp.encT (onlineClampedBudget b) qStart qs).1.2 k hk
    have hEq : (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        (onlineClampedBudget b) qStart qDR qInst).prefixRed k =
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k := by
      dsimp only [redsHalted, onlineClampedBudget]; cases b; simp only [← min_assoc, min_self]
    dsimp only [qOn]; rw [E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero, ← hEq]; exact hFam.1
  exact haltedPurePrefixRed2Cd_totalCost_of_un hQ hR hcc hUn

theorem haltedPureKindRedCd_perKind_cost_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hcc : Cd.codecCost ≤ 64) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedCd S ℓ Pt MP qep w hw b qStart qDR qInst Cd hQ hR
    let cnt := bhKindCounts b qStart qDR
    (Rk.init.cost + Rk.finish.cost) + cnt 0 * Rk.handle.cost +
        cnt 1 * (122 * (2 * bits b_on.q_total + 1610)) ≤
      122 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst b_on Rk cnt
  have hUn : (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed.totalCost (cnt 0) ≤
      bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
    have hFam := (E2E.Dsl.CompositionHaltedReds.redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C
      MP.sp.K qep MP.sp.decT MP.sp.encT b_on qStart qs).1.1
    have hEq : (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b_on qStart qDR qInst).kindRed =
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).kindRed := by dsimp only [redsHalted, b_on, onlineClampedBudget]; cases b; simp only [← min_assoc, min_self]
    dsimp only [cnt]; rw [E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero, ← hEq]; exact hFam.1
  have hOn := (withGameCodec1_totalCost_le _ Cd hQ hR hcc (cnt 0)).trans
    (pureKindRedOf_totalCost_le S ℓ Pt MP w hw _ hUn)
  have hdsl := dsl_phase_cost_le_totalCost Rk (cnt 0)
  have hRo122 := Nat.mul_le_mul_left 122 (E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm
    (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR (2 * bits b_on.q_total + 1610)
    (by dsimp only [b_on, onlineClampedBudget]; pm_omega))
  change _ ≤ 122 * bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
  rw [E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
  dsimp only [Rk, haltedPureKindRedCd, cnt, qDR, qInst, b_on, bhKindCounts, E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget] at hOn hdsl hRo122 ⊢
  have : min b.q_ro b.q_total * (122 * (2 * bits (min b.q_on b.q_total) + 1610)) =
      122 * (min b.q_ro b.q_total * (2 * bits (min b.q_on b.q_total) + 1610)) := by ring
  pm_omega

theorem haltedPurePrefixRed2Cd_perKind_cost_le (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ))
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q) (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (hcc : Cd.codecCost ≤ 64) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw b qStart qDR qInst k Cd hQ hR
    let cnt := bhKindCounts b qStart qDR
    (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
        cnt 0 * max Rp.handlePre.cost Rp.handlePost.cost + cnt 1 * (122 * 1689) ≤
      244 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst Rp cnt
  have hOn := haltedPurePrefixRed2Cd_online_totalCost_le S ℓ Pt MP qep w hw b qStart qs hk Cd hQ hR hcc
  have hmul0 := Nat.mul_le_mul_left (cnt 0)
    ((Nat.le_add_right (max Rp.handlePre.cost Rp.handlePost.cost) Cd.codecCost).trans
      (Nat.le_max_right (prefixLiftIface ℓ Pt MP w hw).uCost _))
  have hdsl : (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
      cnt 0 * max Rp.handlePre.cost Rp.handlePost.cost ≤ 2 * Rp.totalCost (cnt 0) := by
    unfold TwoStageCostedReduction.totalCost; pm_omega
  have hRo122 := Nat.mul_le_mul_left 122 (E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm
    (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR 1689 (by pm_omega))
  change _ ≤ 244 * bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
  rw [E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
  dsimp only [Rp, cnt, qDR, qInst, bhKindCounts, E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget] at hOn hdsl hRo122 ⊢
  have : min b.q_ro b.q_total * (122 * 1689) = 122 * (min b.q_ro b.q_total * 1689) := by ring
  pm_omega

end CompCostAtLAndPerKindBudgets

/-! ## 5. Compiler Correctness for `compCostAtL` & Restricted `Chain(2)HaltsWithinWhere` Wrappers -/

section CompileCompOkAtLAndChainHaltsWhere

@[expose] def GenOKF {S₀ : Sig} {O : Ops S₀} (w : Nat) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) {Γ : List (Ty S₀)} {t : Ty S₀}
    (g : Gen) (len req : Nat) (F : Env Γ → Nat) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ExprOK w M enc p o len e offs dst room time

theorem GenOK.toF {S₀ : Sig} {O : Ops S₀} {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {B : Nat} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : Gen} {len req : Nat} {X : Env Γ → Nat} {e : Expr O Γ t}
    (h : GenOK w M enc B g len req X e) :
    GenOKF w M enc g len req (fun ρ => B * e.cost + X ρ) e := h

theorem GenOKF.mono {S₀ : Sig} {O : Ops S₀} {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {g : Gen} {len req : Nat} {F F' : Env Γ → Nat} {e : Expr O Γ t}
    (h : GenOKF w M enc g len req F e) (hF : ∀ ρ, F ρ ≤ F' ρ) :
    GenOKF w M enc g len req F' e := by
  obtain ⟨hl, time, hb, ok⟩ := h; exact ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩

private theorem blockAt_codeIte {p : RAMProgram numRegs} {offs : Slots} {dst o lc la lb : Nat}
    {gc ga gb : Gen} (hlC : (gc offs (dst + 1) o).length = lc)
    (hlB : (gb offs dst (o + (lc + 4) + 1)).length = lb)
    (hblk : BlockAt p o (codeIte gc ga gb lc la lb offs dst o)) :
    BlockAt p o (gc offs (dst + 1) o) ∧ BlockAt p (o + lc) (Compile.Templates.Branch.iteHead dst) ∧
    p[o + (lc + 4)]? = some (.branch (.lt Compile.Templates.Scalar.r3 Compile.Templates.Scalar.r2) (o + (lc + 4) + lb + 2)) ∧
    BlockAt p (o + (lc + 4) + 1) (gb offs dst (o + (lc + 4) + 1)) ∧
    p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))) ∧
    BlockAt p (o + (lc + 4) + lb + 2) (ga offs dst (o + (lc + 4) + lb + 2)) := by
  simp only [codeIte] at hblk
  exact ⟨hblk.left.left.left.left.left,
    blockAt_cast (o + lc) hblk.left.left.left.left.right (by rw [hlC]),
    BlockAt.singleton (blockAt_cast (o + (lc + 4)) hblk.left.left.left.right
      (by simp only [List.length_append, hlC, Compile.Templates.Branch.iteHead_length])),
    blockAt_cast (o + (lc + 4) + 1) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, Compile.Templates.Branch.iteHead_length]; pm_omega),
    BlockAt.singleton (blockAt_cast (o + (lc + 4) + 1 + lb) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB, Compile.Templates.Branch.iteHead_length]; pm_omega)),
    blockAt_cast (o + (lc + 4) + lb + 2) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB, Compile.Templates.Branch.iteHead_length]; pm_omega)⟩

private theorem blockAt_codeCaseOpt {p : RAMProgram numRegs} {offs : Slots} {dst o le ln ls : Nat}
    {ge gn gs : Gen} (hlE : (ge offs (dst + 1) o).length = le)
    (hlN : (gn offs dst (o + (le + 4) + 1)).length = ln)
    (hlS : (gs ((dst + 2) :: offs) (dst + 3) (o + (le + 4) + ln + 2 + 9)).length = ls)
    (hblk : BlockAt p o (codeCaseOpt ge gn gs le ln ls offs dst o)) :
    BlockAt p o (ge offs (dst + 1) o) ∧ BlockAt p (o + le) (Compile.Templates.Branch.iteHead dst) ∧
    p[o + (le + 4)]? = some (.branch (.lt Compile.Templates.Scalar.r3 Compile.Templates.Scalar.r2) (o + (le + 4) + ln + 2)) ∧
    BlockAt p (o + (le + 4) + 1) (gn offs dst (o + (le + 4) + 1)) ∧
    p[o + (le + 4) + 1 + ln]? = some (.jump (o + (le + 4) + (ln + 2 + (9 + ls + 6)))) ∧
    BlockAt p (o + (le + 4) + ln + 2) (Compile.Templates.Branch.payloadCopy dst 0 2) ∧
    BlockAt p (o + (le + 4) + ln + 2 + 9) (gs ((dst + 2) :: offs) (dst + 3) (o + (le + 4) + ln + 2 + 9)) ∧
    BlockAt p (o + (le + 4) + ln + 2 + 9 + ls) (Compile.Templates.Scalar.copyFin (dst + 3) dst) := by
  simp only [codeCaseOpt] at hblk
  exact ⟨hblk.left.left.left.left.left.left.left,
    blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE]),
    BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
      (by simp only [List.length_append, hlE, Compile.Templates.Branch.iteHead_length])),
    blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, Compile.Templates.Branch.iteHead_length]; pm_omega),
    BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, Compile.Templates.Branch.iteHead_length]; pm_omega)),
    blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, Compile.Templates.Branch.iteHead_length]; pm_omega),
    blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, Compile.Templates.Branch.iteHead_length, Compile.Templates.Branch.payloadCopy_length]; pm_omega),
    blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS, Compile.Templates.Branch.iteHead_length, Compile.Templates.Branch.payloadCopy_length]; pm_omega)⟩

private theorem blockAt_codeCaseSum {p : RAMProgram numRegs} {offs : Slots} {dst o le ll lr : Nat}
    {ge gl gr : Gen} (hlE : (ge offs (dst + 1) o).length = le)
    (hlL : (gl ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + 1 + 9)).length = ll)
    (hlR : (gr ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9)).length = lr)
    (hblk : BlockAt p o (codeCaseSum ge gl gr le ll lr offs dst o)) :
    BlockAt p o (ge offs (dst + 1) o) ∧ BlockAt p (o + le) (Compile.Templates.Branch.sumHead dst) ∧
    p[o + (le + 7)]? = some (.branch (.lt Compile.Templates.Scalar.r3 Compile.Templates.Scalar.r2) (o + (le + 7) + (9 + ll + 6) + 2)) ∧
    BlockAt p (o + (le + 7) + 1) (Compile.Templates.Branch.payloadCopy dst 1 2) ∧
    BlockAt p (o + (le + 7) + 1 + 9) (gl ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + 1 + 9)) ∧
    BlockAt p (o + (le + 7) + 1 + 9 + ll) (Compile.Templates.Scalar.copyFin (dst + 3) dst) ∧
    p[o + (le + 7) + 1 + (9 + ll + 6)]? = some (.jump (o + (le + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2) (Compile.Templates.Branch.payloadCopy dst 1 2) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2 + 9) (gr ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9)) ∧
    BlockAt p (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) (Compile.Templates.Scalar.copyFin (dst + 3) dst) := by
  simp only [codeCaseSum] at hblk
  exact ⟨hblk.left.left.left.left.left.left.left.left.left,
    blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE]),
    BlockAt.singleton (blockAt_cast (o + (le + 7)) hblk.left.left.left.left.left.left.left.right
      (by simp only [List.length_append, hlE, Compile.Templates.Branch.sumHead_length])),
    blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, Compile.Templates.Branch.sumHead_length]; pm_omega),
    blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length]; pm_omega),
    blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length]; pm_omega),
    BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6)) hblk.left.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega)),
    blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega),
    blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega),
    blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
      (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega)⟩

theorem ExprOK_ite_at {S₀ : Sig} {O : Ops S₀} {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {p : RAMProgram numRegs}
    {Γ : List (Ty S₀)} {t : Ty S₀} (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : Nat) (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room)
    (hC : ExprOK w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (Compile.Templates.Branch.iteHead dst))
    (hbr : p[o + (lc + 4)]? =
      some (.branch (.lt Compile.Templates.Scalar.r3 Compile.Templates.Scalar.r2) (o + (lc + 4) + lb + 2)))
    (hB : ExprOK w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : ExprOK w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    ExprOK w M enc p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) := by
  rw [show (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) =
      (fun ρ => tC ρ + (4 + ((if x.eval ρ then tA ρ else tB ρ) + 2))) from funext fun ρ => by pm_omega]
  refine Compile.Templates.Branch.caseGen (Expr.ite x a b) x (Compile.Templates.Branch.iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
    (fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom
    (fun ρ h => (Compile.Templates.Branch.fits_ite h).1) hC hhead
    (Compile.Templates.Branch.iteHead_length dst)
    (fun c => (Compile.Templates.Branch.iteHead_facts dst c).1)
    (fun c => (Compile.Templates.Branch.iteHead_facts dst c).2.1)
    (fun c => (Compile.Templates.Branch.iteHead_facts dst c).2.2.1)
    (fun c => (Compile.Templates.Branch.iteHead_facts dst c).2.2.2.2)
    (fun c => (Compile.Templates.Branch.iteHead_facts dst c).2.2.2.1)
    (fun ρ hb c hF _ => by
      have hpf := Compile.Templates.Scalar.pre_fits hF
      exact Compile.Templates.Branch.iteHead_safe dst _ (hpf.1 1 (by pm_omega)).1 (hpf.1 1 (by pm_omega)).2
        (by have := Compile.Templates.Scalar.fits_one hF; unfold Fits at this ⊢; pm_omega))
    hbr ?_ hj ?_
  · intro ρ hb ι spec _ _; cases hxv : x.eval ρ
    · obtain ⟨g, hg⟩ := Compile.Templates.Branch.ExprOK.arm hB ρ hb (spec := spec)
      exact ⟨g, hg.mono (fun c h => ⟨h.1, by dsimp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.2.1,
          by simpa only [hxv, Bool.false_eq_true, ↓reduceIte] using (Compile.Templates.Branch.fits_ite h.2.2.1).2⟩)
        (fun c c' _ ⟨hpc, h1, h2, hm, hr⟩ => ⟨hpc, h1, h2, hm, by rw [show (Expr.ite x a b).eval ρ = b.eval ρ by simp only [Expr.eval, hxv, Bool.false_eq_true, ↓reduceIte]]; exact hr⟩) (by simp only [Bool.false_eq_true, ↓reduceIte, le_refl])⟩
    · exact ⟨id, Compile.Templates.Branch.vacuous fun c ⟨_, _, hr, _, _⟩ => by simp only [Compile.Interface.Repr, ↓reduceIte] at hr; pm_omega⟩
  · intro ρ hb ι spec _ _; cases hxv : x.eval ρ
    · exact ⟨id, Compile.Templates.Branch.vacuous fun c ⟨_, _, hr, _, _⟩ => by simp only [Compile.Interface.Repr, Bool.false_eq_true, ↓reduceIte] at hr; pm_omega⟩
    · obtain ⟨g, hg⟩ := Compile.Templates.Branch.ExprOK.arm hA ρ hb (spec := spec)
      exact ⟨g, hg.mono (fun c h => ⟨h.1, by dsimp only [↓reduceIte] at h; exact h.2.1,
          by simpa only [hxv, ↓reduceIte] using (Compile.Templates.Branch.fits_ite h.2.2.1).2⟩)
        (fun c c' _ ⟨hpc, h1, h2, hm, hr⟩ => ⟨hpc, h1, h2, hm, by rw [show (Expr.ite x a b).eval ρ = a.eval ρ by simp only [Expr.eval, hxv, ↓reduceIte]]; exact hr⟩) (by simp only [↓reduceIte, le_refl])⟩

section ExprAtL

variable {S₀ : Sig} {O : Ops S₀} {w : Nat} {M : RAMMacros}
  {enc : (b : S₀.Base) → S₀.den b → List Bool} {B : Nat}

private theorem gen_unF {Γ : List (Ty S₀)} {t ta : Ty S₀} (e : Expr O Γ t) (a : Expr O Γ ta)
    {ga : Gen} {la ra : Nat} {Fa F : Env Γ → Nat} (fin : Slots → Nat → Nat → List (RAMInstr numRegs))
    (k tk : Nat) (hA : GenOKF w M enc ga la ra Fa a) (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : ∀ ρ, Fa ρ + tk ≤ F ρ)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA, 2 ≤ room →
      ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      ExprOK w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk)) :
    GenOKF w M enc (codeUn ga la fin) (la + k) (max 2 (ra + 1)) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  exact ⟨fun offs dst o => by simp only [codeUn, List.length_append, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; have := hcost ρ; dsimp only at *; pm_omega,
    fun p offs dst room o hr hblk => by
      simp only [codeUn] at hblk
      exact hok p offs dst room o tA (by pm_omega) (okA p offs (dst + 1) (room - 1) o (by pm_omega) hblk.left)
        (blockAt_cast (o + la) hblk.right (by rw [hlA]))⟩

private theorem gen_binF {Γ : List (Ty S₀)} {t ta tb : Ty S₀} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) {ga gb : Gen} {la lb ra rb : Nat} {Fa Fb F : Env Γ → Nat}
    (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (k tk : Nat)
    (hA : GenOKF w M enc ga la ra Fa a) (hB : GenOKF w M enc gb lb rb Fb b)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k) (hcost : ∀ ρ, Fa ρ + Fb ρ + tk ≤ F ρ)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA tB, 3 ≤ room →
      ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ExprOK w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk)) :
    GenOKF w M enc (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2))) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  exact ⟨fun offs dst o => by simp only [codeBin, List.length_append, hlA, hlB, hlen],
    fun ρ => tA ρ + tB ρ + tk, fun ρ => by have := hbA ρ; have := hbB ρ; have := hcost ρ; dsimp only at *; pm_omega,
    fun p offs dst room o hr hblk => by
      simp only [codeBin] at hblk
      exact hok p offs dst room o tA tB (by pm_omega) (okA p offs (dst + 1) (room - 1) o (by pm_omega) hblk.left.left)
        (okB p offs (dst + 2) (room - 2) (o + la) (by pm_omega) (blockAt_cast (o + la) hblk.left.right (by rw [hlA])))
        (blockAt_cast (o + la + lb) hblk.right (by simp only [List.length_append, hlA, hlB]; pm_omega))⟩

theorem compileExpr_okAtL {P : O.Op → Prop} (E : ExtCode O) (hE : ExtOKOn P w M enc B E)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), ExprOps P e →
      GenOKF w M enc (compileExpr w E e) (exprLen E e) (exprReq E e)
        (fun ρ => B * exprCostAtL e ρ + exprExtra E e ρ) e
  | _, _, .var _, h | _, _, .unit, h | _, _, .bool _, h | _, _, .nat _, h | _, _, .none, h
  | _, _, .nil, h | _, _, .op _ _, h | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h
  | _, _, .mapB _ _ _, h | _, _, .foldrB _ _ _ _, h => GenOK.toF (compileExpr_okOn E hE hB hw _ h)
  | _, _, .add a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.binFin (Compile.Templates.Scalar.addOp w) dst) 10 10 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_add a b _ _ _ _ _ _ _ _)
  | _, _, .sub a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.binFin (Compile.Templates.Scalar.subOp w) dst) 10 10 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_sub a b _ _ _ _ _ _ _ _)
  | _, _, .lt a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.binFin (Compile.Templates.Scalar.ltOp w) dst) 11 11 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_lt a b _ _ _ _ _ _ _ _)
  | _, _, .eqN a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.binFin (Compile.Templates.Scalar.eqOp w) dst) 15 15 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_eqN a b _ _ _ _ _ _ _ _)
  | _, _, .and a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.binFin (Compile.Templates.Scalar.andOp w) dst) 10 10 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_and a b _ _ _ _ _ _ _ _)
  | _, _, .pair a b, h => gen_binF _ a b (fun _ dst _ => Compile.Templates.Scalar.boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) 18 18 (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_pair a b _ _ _ _ _ _ _ _)
  | _, _, .cons x l, h => gen_binF _ x l (fun _ dst _ => Compile.Templates.Lists.consTail dst) 28 28 (compileExpr_okAtL E hE hB hw x h.1) (compileExpr_okAtL E hE hB hw l h.2) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Lists.cons_ok)
  | _, _, .tget m i, h => gen_binF _ m i (fun _ dst o => Compile.Templates.Tables.tgetTail w dst o) 26 (9 * w + 18) (compileExpr_okAtL E hE hB hw m h.1) (compileExpr_okAtL E hE hB hw i h.2) (fun _ => Compile.Templates.Tables.tgetTail_length w) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.Tables.tget_ok)
  | _, _, .appendL K a b, h => gen_binF _ a b (fun _ dst o => Compile.Templates.ListAppend.appendLTail K dst o) 37 (10 * K + 28) (compileExpr_okAtL E hE hB hw a h.1) (compileExpr_okAtL E hE hB hw b h.2) (fun _ => Compile.Templates.ListAppend.appendLTail_length K) (fun _ => by have := Nat.mul_le_mul_right K hB; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ _ => Compile.Templates.ListAppend.appendL_ok)
  | _, _, .mulK k a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.unFin (Compile.Templates.Scalar.mulKOp w k) dst) 8 8 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by have := Nat.mul_le_mul_left B (bits_pos k); simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_mulK k a _ _ _ _ _ _)
  | _, _, .divK k a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.unFin (Compile.Templates.Scalar.divKOp w k) dst) 8 8 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by have := Nat.mul_le_mul_left B (bits_pos k); simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_divK k a _ _ _ _ _ _)
  | _, _, .modK k a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.unFin (Compile.Templates.Scalar.modKOp w k) dst) 8 8 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by have := Nat.mul_le_mul_left B (bits_pos k); simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_modK k a _ _ _ _ _ _)
  | _, _, .not a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.unFin (Compile.Templates.Scalar.notOp w) dst) 8 8 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_not a _ _ _ _ _ _)
  | _, _, .fst a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.projFin 0 dst) 9 9 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_fst a _ _ _ _ _ _)
  | _, _, .snd a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.projFin 1 dst) 9 9 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_snd a _ _ _ _ _ _)
  | _, _, .inl a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.boxFin (.const 0) (.slot (dst + 1)) dst) 16 16 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_inl a _ _ _ _ _ _)
  | _, _, .inr a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.boxFin (.const 1) (.slot (dst + 1)) dst) 16 16 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_inr a _ _ _ _ _ _)
  | _, _, .some a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Scalar.boxFin (.slot (dst + 1)) (.const 0) dst) 16 16 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Scalar.ExprOK_some a _ _ _ _ _ _)
  | _, _, .tconst a, h => gen_unF _ a (fun _ dst _ => Compile.Templates.Tables.tconstTail dst) 13 13 (compileExpr_okAtL E hE hB hw a h) (fun _ _ _ => rfl) (fun _ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega) (fun _ _ _ _ _ _ => Compile.Templates.Tables.tconst_ok)
  | _, _, .len l, h => by
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtL E hE hB hw l h
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlL]; rfl, fun ρ => tL ρ + 5,
        fun ρ => by have := hbL ρ; dsimp only at this; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          exact Compile.Templates.Lists.len_ok (by omega)
            (okL p offs dst room o (by omega) hblk.left) (blockAt_cast (o + exprLen E l) hblk.right (by rw [hlL]))⟩
  | _, _, .take n l, h => by
      obtain ⟨hlN, tN, hbN, okN⟩ := compileExpr_okAtL E hE hB hw n h.1
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtL E hE hB hw l h.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlN, hlL]; rfl, fun ρ => tN ρ + tL ρ + 19,
        fun ρ => by have := hbN ρ; have := hbL ρ; dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          exact Compile.Templates.Lists.take_ok (by omega)
            (okN p offs dst room o (by omega) hblk.left.left)
            (okL p offs (dst + 1) (room - 1) (o + exprLen E n) (by omega) (blockAt_cast (o + exprLen E n) hblk.left.right (by rw [hlN])))
            (blockAt_cast (o + exprLen E n + exprLen E l) hblk.right (by simp only [List.length_append, hlN, hlL]; omega))⟩
  | _, _, .tset m i a, h => by
      obtain ⟨hlM, tM, hbM, okM⟩ := compileExpr_okAtL E hE hB hw m h.1
      obtain ⟨hlI, tI, hbI, okI⟩ := compileExpr_okAtL E hE hB hw i h.2.1
      obtain ⟨hlA, tA, hbA, okA⟩ := compileExpr_okAtL E hE hB hw a h.2.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, codeTern, List.length_append, hlM, hlI, hlA, Compile.Templates.Tables.tsetTail_length],
        fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
        fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega,
        fun p offs dst room o hr hblk => by
          simp only [compileExpr, codeTern] at hblk; dsimp only [exprReq] at hr
          exact Compile.Templates.Tables.tset_ok (by omega) (okM p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left)
            (okI p offs (dst + 2) (room - 2) (o + exprLen E m) (by omega) (blockAt_cast (o + exprLen E m) hblk.left.left.right (by rw [hlM])))
            (okA p offs (dst + 3) (room - 3) (o + exprLen E m + exprLen E i) (by omega) (blockAt_cast (o + exprLen E m + exprLen E i) hblk.left.right (by simp only [List.length_append, hlM, hlI]; omega)))
            (blockAt_cast (o + exprLen E m + exprLen E i + exprLen E a) hblk.right (by simp only [List.length_append, hlM, hlI, hlA]; omega))⟩
  | _, _, .letE x b, h => by
      obtain ⟨hlX, tX, hbX, okX⟩ := compileExpr_okAtL E hE hB hw x h.1
      obtain ⟨hlB, tB, hbB, okB⟩ := compileExpr_okAtL E hE hB hw b h.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, codeLet, List.length_append, hlX, hlB, Compile.Templates.Scalar.copyFin_length],
        fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6,
        fun ρ => by have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ); dsimp only at *; simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega,
        fun p offs dst room o hr hblk => by
          simp only [compileExpr, codeLet] at hblk; dsimp only [exprReq] at hr
          exact Compile.Templates.Branch.ExprOK_letE x b offs dst room o (exprLen E x) (exprLen E b) tX tB (by omega)
            (okX p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
            (okB p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + exprLen E x) (by omega) (blockAt_cast (o + exprLen E x) hblk.left.right (by rw [hlX])))
            (blockAt_cast (o + exprLen E x + exprLen E b) hblk.right (by simp only [List.length_append, hlX, hlB]; omega))⟩
  | _, _, .ite c a b, h => by
      obtain ⟨hlC, tC, hbC, okC⟩ := compileExpr_okAtL E hE hB hw c h.1
      obtain ⟨hlA, tA, hbA, okA⟩ := compileExpr_okAtL E hE hB hw a h.2.1
      obtain ⟨hlB, tB, hbB, okB⟩ := compileExpr_okAtL E hE hB hw b h.2.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, codeIte, List.length_append, List.length_cons, List.length_nil, hlC, hlA, hlB, Compile.Templates.Branch.iteHead_length]; omega,
        fun ρ => tC ρ + (if c.eval ρ then tA ρ else tB ρ) + 6,
        fun ρ => by
          have := hbC ρ; have := hbA ρ; have := hbB ρ; dsimp only at *
          have := le_max_left (exprExtra E a ρ) (exprExtra E b ρ); have := le_max_right (exprExtra E a ρ) (exprExtra E b ρ)
          simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; split_ifs <;> omega,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hC', hH, hbr, hB', hj, hA'⟩ := blockAt_codeIte (hlC _ _ _) (hlB _ _ _) hblk
          exact ExprOK_ite_at c a b offs dst room o (exprLen E c) (exprLen E a) (exprLen E b) tC tA tB (by omega)
            (okC p offs (dst + 1) (room - 1) o (by omega) hC') hH hbr
            (okB p offs dst room _ (by omega) hB') hj (okA p offs dst room _ (by omega) hA')⟩
  | _, _, .caseOpt e n s, h => by
      obtain ⟨hlE, tE, hbE, okE⟩ := compileExpr_okAtL E hE hB hw e h.1
      obtain ⟨hlN, tN, hbN, okN⟩ := compileExpr_okAtL E hE hB hw n h.2.1
      obtain ⟨hlS, tS, hbS, okS⟩ := compileExpr_okAtL E hE hB hw s h.2.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, codeCaseOpt, List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS, Compile.Templates.Branch.iteHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; omega,
        fun ρ => tE ρ + (4 + (Compile.Templates.Branch.caseOptArm e tN tS ρ + 2)),
        fun ρ => by
          have := hbE ρ; dsimp only at this; unfold Compile.Templates.Branch.caseOptArm
          rcases he : e.eval ρ with _ | v
          · have := hbN ρ; dsimp only at this; simp only [exprCostAtL, exprExtra, he, Option.elim, Nat.mul_add, Nat.mul_one]; omega
          · have := hbS (.cons v ρ); dsimp only at this; simp only [exprCostAtL, exprExtra, he, Option.elim, Nat.mul_add, Nat.mul_one]; omega,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hE', hH, hbr, hN', hj, hpc, hS', hfin⟩ := blockAt_codeCaseOpt (hlE _ _ _) (hlN _ _ _) (hlS _ _ _) hblk
          exact Compile.Templates.Branch.ExprOK_caseOpt e n s offs dst room o (exprLen E e) (exprLen E n) (exprLen E s) tE tN tS (by omega)
            (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
            (okN p offs dst room _ (by omega) hN') hj hpc (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin⟩
  | _, _, .caseSum e l r, h => by
      obtain ⟨hlE, tE, hbE, okE⟩ := compileExpr_okAtL E hE hB hw e h.1
      obtain ⟨hlL, tL, hbL, okL⟩ := compileExpr_okAtL E hE hB hw l h.2.1
      obtain ⟨hlR, tR, hbR, okR⟩ := compileExpr_okAtL E hE hB hw r h.2.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, codeCaseSum, List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; omega,
        fun ρ => tE ρ + (7 + (Compile.Templates.Branch.caseSumArm e tL tR ρ + 2)),
        fun ρ => by
          have := hbE ρ; dsimp only at this; unfold Compile.Templates.Branch.caseSumArm
          rcases he : e.eval ρ with x | y
          · have := hbL (.cons x ρ); dsimp only at this; simp only [exprCostAtL, exprExtra, he, Sum.elim_inl, Nat.mul_add, Nat.mul_one]; omega
          · have := hbR (.cons y ρ); dsimp only at this; simp only [exprCostAtL, exprExtra, he, Sum.elim_inr, Nat.mul_add, Nat.mul_one]; omega,
        fun p offs dst room o hr hblk => by
          dsimp only [exprReq] at hr
          obtain ⟨hE', hH, hbr, hpcL, hL', hfinL, hj, hpcR, hR', hfinR⟩ := blockAt_codeCaseSum (hlE _ _ _) (hlL _ _ _) (hlR _ _ _) hblk
          exact Compile.Templates.Branch.ExprOK_caseSum e l r offs dst room o (exprLen E e) (exprLen E l) (exprLen E r) tE tL tR (by omega)
            (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
            (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
            (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR⟩

end ExprAtL

/-! ### `concreteCompileComp_okAtL_on`, `concreteCompileComp_okAtOn_on`, and `RedGenOK(1)` on `concreteExtCodeC` -/

section CompAtL

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem genCF_ite_at {w B : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : Nat} {Fb Fc Fd : Env Γ → Nat}
    (hBc : GenOKF w M enc gb lb rb Fb b) (hC : GenOKCF w M enc A gc lc rc Fc c)
    (hD : GenOKCF w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCF w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd))) (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  exact ⟨fun offs dst o => by simp only [codeIte, List.length_append, List.length_cons, List.length_nil, hlB, hlC, hlD, Compile.Templates.Branch.iteHead_length]; pm_omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> pm_omega,
    fun p offs dst room o hr hblk => by
      obtain ⟨hB', hH, hbr, hD', hj, hC'⟩ := blockAt_codeIte (hlB _ _ _) (hlD _ _ _) hblk
      exact Compile.Templates.Comp.CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by pm_omega)
        (okB p offs (dst + 1) (room - 1) o (by pm_omega) hB') hH hbr
        (okD p offs dst room _ (by pm_omega) hD') hj (okC p offs dst room _ (by pm_omega) hC')⟩

private theorem genCF_caseOpt_at {w B : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Fe Fn : Env Γ → Nat} {Fs : Env (t :: Γ) → Nat}
    (hE : GenOKF w M enc ge le re Fe e) (hN : GenOKCF w M enc A gn ln rn Fn n)
    (hS : GenOKCF w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCF w M enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  exact ⟨fun offs dst o => by simp only [codeCaseOpt, List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS, Compile.Templates.Branch.iteHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega,
    fun ρ => tE ρ + (4 + (Compile.Templates.Branch.caseOptArm e tN tS ρ + 2)),
    fun ρ => by
      have : Compile.Templates.Branch.caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
        unfold Compile.Templates.Branch.caseOptArm; cases e.eval ρ with
        | none => have := hbN ρ; simp only [Option.elim]; pm_omega
        | some v => have := hbS (.cons v ρ); simp only [Option.elim]; pm_omega
      have := hbE ρ; dsimp only; pm_omega,
    fun p offs dst room o hr hblk => by
      obtain ⟨hE', hH, hbr, hN', hj, hpc, hS', hfin⟩ := blockAt_codeCaseOpt (hlE _ _ _) (hlN _ _ _) (hlS _ _ _) hblk
      exact Compile.Templates.Comp.CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by pm_omega)
        (okE p offs (dst + 1) (room - 1) o (by pm_omega) hE') hH hbr
        (okN p offs dst room _ (by pm_omega) hN') hj hpc (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) hS') hfin⟩

private theorem genCF_caseSum_at {w B : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t u v : Ty S₀} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr : Gen} {le ll lr re rl rr : Nat} {Fe : Env Γ → Nat}
    {Fl : Env (t :: Γ) → Nat} {Fr : Env (u :: Γ) → Nat}
    (hE : GenOKF w M enc ge le re Fe e) (hL : GenOKCF w M enc A gl ll rl Fl l)
    (hR : GenOKCF w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCF w M enc A (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B) (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  exact ⟨fun offs dst o => by simp only [codeCaseSum, List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR, Compile.Templates.Branch.sumHead_length, Compile.Templates.Branch.payloadCopy_length, Compile.Templates.Scalar.copyFin_length]; pm_omega,
    fun ρ => tE ρ + (7 + (Compile.Templates.Branch.caseSumArm e tL tR ρ + 2)),
    fun ρ => by
      have : Compile.Templates.Branch.caseSumArm e tL tR ρ ≤ Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
        unfold Compile.Templates.Branch.caseSumArm; cases e.eval ρ with
        | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; pm_omega
        | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; pm_omega
      have := hbE ρ; dsimp only; pm_omega,
    fun p offs dst room o hr hblk => by
      obtain ⟨hE', hH, hbr, hpcL, hL', hfinL, hj, hpcR, hR', hfinR⟩ := blockAt_codeCaseSum (hlE _ _ _) (hlL _ _ _) (hlR _ _ _) hblk
      exact Compile.Templates.Comp.CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by pm_omega)
        (okE p offs (dst + 1) (room - 1) o (by pm_omega) hE') hH hbr hpcL
        (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) hL') hfinL hj hpcR
        (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) hR') hfinR⟩

theorem concreteCompileComp_okAtL_on {B w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKCF w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hB28 : 28 ≤ B := by pm_omega
  have hmc := concreteCompMapCfmCode_ok (O := O) (I := I) (w := w) (M := M) (enc := enc) (A := A) hB
  have hExpr := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t') (he : ExprOps P e) =>
    compileExpr_okAtL (M := M) (enc := enc) E hE hB28 hw e he
  have hStatic := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} {cm' : Comp O I Γ' t'} {X' : Env Γ' → Nat}
      (hx : CompXB A E (concreteExtCodeC sc qc) cm' X') (ho : CompOps P cm') (hu : QueriesIn U cm') =>
    asmCompileComp_okOn_on E sc qc concreteCompMapCfmCode U hE hsc hqc hmc hB28 hw hx ho hu
  revert hO hU
  induction hX with
  | ret e _ h =>
      intro hO _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
      exact ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [compCostAtL, Nat.mul_add, Nat.mul_one] at *; pm_omega,
        fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
  | bind c k Xc _ X _ _ h ihc ihk =>
      intro hO hU
      refine (genCF_bind c k (fun ρ => B * (match c.pureEval? ρ with | some x => compCostAtL k (.cons x ρ) | none => k.cost) + (X ρ - Xc ρ))
        (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => ?_).mono fun ρ => ?_
      · have := (h ρ).2 x hx; rcases hp : c.pureEval? ρ with _ | x0
        · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; pm_omega
        · have hx0 := eq_of_mem_gsupp_of_pureEval? A hp hx; subst hx0; dsimp only; pm_omega
      · have := (h ρ).1; rcases hp : c.pureEval? ρ with _ | x0 <;> simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> pm_omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
      intro hO hU
      exact (genCF_ite_at b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by pm_omega)).mono fun ρ => by
        have h1 := h ρ; dsimp only [compCostAtL]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> pm_omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
      intro hO hU
      exact (genCF_caseOpt_at e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by pm_omega)).mono fun ρ => by
        have h1 := h ρ; dsimp only [compCostAtL]
        rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> pm_omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
      intro hO hU
      exact (genCF_caseSum_at e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by pm_omega)).mono fun ρ => by
        have h1 := h ρ; dsimp only [compCostAtL]
        rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> pm_omega
  | sample s e X h => exact fun hO hU => GenOKC.toF (hStatic (.sample s e X h) hO hU)
  | query g e X h => exact fun hO hU => GenOKC.toF (hStatic (.query g e X h) hO hU)
  | iter n e body Xb Y X hb hY h _ => exact fun hO hU => GenOKC.toF (hStatic (.iter n e body Xb Y X hb hY h) hO hU)
  | findM K l p Xp X hp h _ => exact fun hO hU => GenOKC.toF (hStatic (.findM K l p Xp X hp h) hO hU)
  | anyM K l p Xp X hp h _ => exact fun hO hU => GenOKC.toF (hStatic (.anyM K l p Xp X hp h) hO hU)
  | mapM K l f Xf X hf h _ => exact fun hO hU => GenOKC.toF (hStatic (.mapM K l f Xf X hf h) hO hU)
  | consumeFirstM K l p mk Xp X hp h _ => exact fun hO hU => GenOKC.toF (hStatic (.consumeFirstM K l p mk Xp X hp h) hO hU)
  | foldM K l z f Xf Y X hf hY h _ => exact fun hO hU => GenOKC.toF (hStatic (.foldM K l z f Xf Y X hf hY h) hO hU)

theorem concreteCompileComp_okAtOn_on {B w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKCF w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm :=
  (concreteCompileComp_okAtL_on E sc qc U hE hsc hqc hB hw hX hO hU).mono fun ρ =>
    Nat.add_le_add_right (Nat.mul_le_mul_left B (compCostAtL_le_costAtS cm ρ)) (X ρ)

theorem gen_of_concreteOn_ops {B w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hO : RedOps P R) (hU : RedQueriesIn U R) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (concreteExtCodeC sc qc) R :=
  gen_of_asmOn_ops E sc qc concreteCompMapCfmCode U R hE hsc hqc
    (concreteCompMapCfmCode_ok hB) hO hU (by pm_omega) hw

theorem gen2_of_concreteOn_ops {B w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hO : Red2Ops P R) (hU : RedQueriesIn2 U R) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (concreteExtCodeC sc qc) R :=
  gen2_of_asmOn_ops E sc qc concreteCompMapCfmCode U R hE hsc hqc
    (concreteCompMapCfmCode_ok hB) hO hU (by pm_omega) hw

end CompAtL

end CompileCompOkAtLAndChainHaltsWhere

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
