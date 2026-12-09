/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Session-Scale Proof-Producing `AutoAbsInt` Walkers (`Compile/AutoAbsInt/SessionWalker`)

Untrusted proof automation (`std3` axioms only — zero `native_decide`, zero `bv_decide`, zero
`unsafe`, zero `maxHeartbeats 0`, zero imports from `WordRAM/Session/*`).

Extends `Compile/AutoAbsInt/WalkerTactic` with five composable, fast `MetaM` proof-producing
tactics designed for Session-scale reductions (`WordRAM/Session/*`):

1. **`sess_work_arith`**: large-constant-safe work-bound & `Fits w _` arithmetic solver
   (eliminates `0 +` / `+ 0`, splits `Nat.add_le_add` / `Nat.max_le`, uses `norm_num` / `omega` /
   `Nat.pow_le_pow_right` without unary `Nat.add` kernel blowups).
2. **`sess_sat_proj`**: environment-destructuring + `NatRange.Sat` / `AbsVal.Sat` / `Shp.Le` /
   `And` projection & monotonicity solver (peels `Env.cons` layers automatically, extracts nested
   tuple projections `.1`/`.2` from local `Sat` hypotheses, and closes weakened shapes via
   `NatRange.sat_mono` + recursive `Shp.Le` solving).
3. **`sess_expr_fits`**: structural `exprFitsW` walker with O(1) `noGrowNatB` fast-path and
   modular helper dispatch.
4. **`sess_absint_expr` & `sess_absint_comp`**: full-coverage 32-`Expr` / 13-`Comp` upgraded
   `AutoAbsInt` walkers supporting `shpBaseAbs`, `mulK`/`divK`/`modK`/`appendL`/`mapB`/`foldrB`,
   sharp `min K L` `anyB`/`findB`, general `bind` without `AbsVal.Caps` (`autoOKAcc_bind_val`),
   `query`/`sample`/`iter`/`findM`/`anyM`/`mapM`/`consumeFirstM`/`foldM`/`renameM`, and automatic
   `ShapeOK` / `SessOK` bridging.
5. **`sess_sok_walk`**: generic proof-producing Hoare & lifted-AST walker supporting `ShapeOK`,
   `SessOK` (detected structurally with zero Session imports), lifted pipelines (`liftSessReE` /
   `liftSessReC` / `liftReE` / `liftReC`), `CompQFitOK`, `GPostOK`, and `SubstSrcOK` via modular
   `rules:=[...]`, `lemmas:=[...]`, `unfold:=[...]`, and `leaf:=...`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker

open Lean Meta Elab Tactic
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.AbsShape (ExprShapeOK ShapeOK ShapeOKAcc envHd
  envTl shapeOKAcc_of_shapeOK shapeOK_of_acc)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks autoExpr_bool autoExpr_fst autoExpr_inl autoExpr_inr autoExpr_len autoExpr_nat
  autoExpr_nil autoExpr_none autoExpr_not autoExpr_snd autoExpr_some autoExpr_tconst autoExpr_unit
  autoExpr_var_succ autoExpr_var_zero autoOKAcc_ret autoOK_of_acc)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (autoExpr_caseOpt_bot
  autoExpr_caseOpt_check autoExpr_caseOpt_none autoExpr_caseOpt_some autoExpr_caseSum_bot
  autoExpr_caseSum_check autoExpr_caseSum_inl autoExpr_caseSum_inr autoExpr_ite_check
  autoExpr_letE_work autoOKAcc_bind_query_acc autoOKAcc_bind_ret_acc autoOKAcc_caseOpt_acc
  autoOKAcc_caseOpt_bot autoOKAcc_caseOpt_none_acc autoOKAcc_caseOpt_some_acc
  autoOKAcc_caseSum_acc autoOKAcc_caseSum_bot autoOKAcc_caseSum_inl_acc autoOKAcc_caseSum_inr_acc
  autoOKAcc_ite_acc autoOKAcc_ite_bot autoOKAcc_ite_ff_acc autoOKAcc_ite_lt_nat_extract
  autoOKAcc_ite_tt_acc extractPathVar)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine (CompQFitOK GPostOK
  absEnvOfAEnv absValOfShp autoExpr_anyB_sharp_work autoExpr_appendL_work autoExpr_divK_work
  autoExpr_findB_sharp_work autoExpr_foldrB_const_work autoExpr_mapB_work autoExpr_modK_work
  autoExpr_mulK_work autoExpr_renameM autoOKAcc_anyM_acc autoOKAcc_bind_sample_acc
  autoOKAcc_bind_val autoOKAcc_consumeFirstM_acc autoOKAcc_findM_acc autoOKAcc_foldM_const_acc
  autoOKAcc_iter_const_acc autoOKAcc_mapM_acc autoOKAcc_query_acc autoOKAcc_renameM
  autoOKAcc_sample_acc exprFitsW_of_noGrowNatB noGrowNatB noOpB shapeOKAcc_bind_val
  shapeOK_bind_val shapeOK_of_autoOK_shp shapeOK_ret_noGrowNatB shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic (HelperTable assignExact
  autoExpr_add_work autoExpr_and_work autoExpr_caseOpt_join_work autoExpr_caseSum_join_work
  autoExpr_cons_le autoExpr_eqN_work autoExpr_inl_check autoExpr_inr_check autoExpr_ite_join_work
  autoExpr_lt_work autoExpr_none_check autoExpr_op_hook_work autoExpr_pair_check
  autoExpr_pair_work autoExpr_some_check autoExpr_sub_work autoExpr_take_work autoExpr_tget_work
  autoExpr_tset_le autoExpr_weaken_out autoOKAcc_ret_pair_check buildHelperTable dsimpGoalWith
  inspectBoolTag inspectPairFirstTag isNatZero isPathVarExpr natLitVal? peelBindersNoUnfold
  solveAbsLeaf solveBranchWork solveEqByDsimp solveSum3Work solveSumWork splitNatAdd
  stripZeroAddLhs tryAssumptionHead tryHelperOn unfoldOrApplyHelper unfoldToCtorStop)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)

/-! ## §1. Large-Constant-Safe Work & `Fits` Arithmetic Solver (`sess_work_arith`) -/

/-- Check if an expression is a concrete power `2 ^ k` or natural literal, or a small arithmetic
expression over literals (safe for `norm_num` / `omega`). -/
meta partial def isSmallClosedNat (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.nat?.isSome || e.isConstOf ``Nat.zero then true
  else if e.isAppOf ``OfNat.ofNat then true
  else if e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub || e.isAppOf ``HMul.hMul ||
          e.isAppOf ``HPow.hPow || e.isAppOf ``Max.max || e.isAppOf ``Min.min then
    let args := e.getAppArgs
    args.size ≥ 2 && isSmallClosedNat args[args.size - 2]! && isSmallClosedNat args[args.size - 1]!
  else false

/-- Collect all constant names occurring in an expression whose last name component matches
one of the given strings (e.g. `"envHd"`, `"envTl"`). -/
meta def collectEnvProjConsts (e : Expr) (acc : NameSet := {}) : NameSet :=
  e.foldConsts acc fun nm s =>
    match nm with
    | .str _ "envHd" | .str _ "envTl" => s.insert nm
    | _ => s

/-- Collect all constant names occurring inside the `Expr` argument of any `ReductionDsl.Expr.eval`
call (so AST macros like `ssMir`, `scBase`, `pGet`, `f8Gamma`, `ssChains`, `scKept` unfold
automatically without needing manual `unfold:=[...]` lists!). -/
meta partial def collectExprMacroConsts (e : Expr) (acc : NameSet := {}) : MetaM NameSet := do
  let mut s := acc
  let mut todo : List Expr := [e]
  let mut seen := 0
  while !todo.isEmpty && seen < 128 do
    seen := seen + 1
    let cur := todo.head!.cleanupAnnotations
    todo := todo.tail!
    if cur.isAppOf ``ReductionDsl.Expr.eval && cur.getAppArgs.size ≥ 5 then
      let astArg := cur.getAppArgs[4]!
      s := astArg.foldConsts s fun nm st =>
        match nm with
        | .str (.str `ReductionDsl "Expr") _
        | .str (.str `ReductionDsl "Var") _
        | .str (.str `ReductionDsl "Ty") _
        | .str `ReductionDsl _ => st
        | _ => st.insert nm
    else if cur.isApp then
      for a in cur.getAppArgs do todo := a :: todo
    else if cur.isForall || cur.isLambda then
      todo := cur.bindingDomain! :: cur.bindingBody! :: todo
  return s

/-- Collect local hypothesis fvars relevant to environment peeling / `Sat` projection
(skipping `SessOK` / `SubstSrcOK` / `∀` / large bundle hypotheses so `dsimpGoal` stays O(1)!). -/
meta def collectRelHypFVars (g : MVarId) : MetaM (Array FVarId) := do
  g.withContext do
    let mut letPreds : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || !ldecl.isLet then continue
      let ty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if ty.isForall then
        let dom := ty.bindingDomain!.cleanupAnnotations
        if dom.isAppOf ``ReductionDsl.Env then
          letPreds := letPreds.push ldecl.fvarId
    let mut out : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let ty ← instantiateMVars ldecl.type
      unless (← inferType ty).isProp do continue
      let tyC := ty.cleanupAnnotations
      if tyC.isForall then continue
      let hd := tyC.getAppFn.cleanupAnnotations
      if let some cn := hd.constName? then
        let s := cn.toString
        if s.endsWith "SessOK" || s.endsWith "SubstSrcOK" || s.endsWith "QuerySuite" ||
           s.endsWith "FitsW" || s.endsWith "CompQFit" || s.endsWith "GPostOK" then
          continue
      let isRel :=
        tyC.isAppOf ``And || tyC.isAppOf ``Sat ||
        (hd.isFVar && letPreds.contains hd.fvarId!) ||
        (Option.isSome <| tyC.find? fun e =>
          e.isConstOf ``ReductionDsl.Env.cons ||
          (match e.constName? with
           | some c => c.toString.endsWith ".envHd" || c.toString.endsWith ".envTl"
           | none => false))
      if isRel then
        out := out.push ldecl.fvarId
    return out

/-- Run `Lean.Meta.dsimpGoal` using `mkSimpContext` (so equation lemmas, `rfl` lemmas, matchers,
and default dsimp simprocs ALL fire!) ONLY on the target and `collectRelHypFVars` (with
`zetaDelta := true` so local `let`s unfold lazily only where used — O(1) heartbeats!). -/
meta def dsimpOnlyOnRel (lemmaStxs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (g : MVarId) : TacticM MVarId := do
  let relFVars ← collectRelHypFVars g
  setGoals [g]
  try
    let stx ←
      if lemmaStxs.isEmpty then
        `(tactic| dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only)
      else
        `(tactic| dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [$lemmaStxs,*])
    let res ← mkSimpContext stx (eraseLocal := false) (kind := .dsimp)
    let (res?, _) ← dsimpGoal g res.ctx res.simprocs (simplifyTarget := true) (fvarIdsToSimp := relFVars)
    return res?.getD g
  catch _ => return g

/-- Unfold user-specified definitions and local `let`-bindings ONLY in the goal and relevant hyps. -/
meta def dsimpUserUnfolds (unfoldIds : Array Ident) (g : MVarId) : TacticM MVarId := do
  let mut lemmaStxs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for uid in unfoldIds do
    lemmaStxs := lemmaStxs.push (← `(Lean.Parser.Tactic.simpLemma| $uid:ident))
  dsimpOnlyOnRel lemmaStxs g

/-- Unfold all `envHd` / `envTl` variants (both `AbsShape` and `Fig8LiftSOK` or any other module),
`Expr`-producing AST macros inside `Expr.eval`, `Expr.v0..v7`, `Env.get`, and optional `unfoldIds`
ONLY across the goal and relevant hypotheses (O(1) heartbeats even in 100-hyp contexts!). -/
meta def dsimpEnvAndUnfolds (unfoldIds : Array Ident) (g : MVarId) : TacticM MVarId := do
  let mut cur ← dsimpUserUnfolds unfoldIds g
  let relFVars ← collectRelHypFVars cur
  let (envConsts, macroConsts) ← cur.withContext do
    let gTy ← instantiateMVars (← cur.getType)
    let mut s := collectEnvProjConsts gTy {}
    let mut m ← collectExprMacroConsts gTy {}
    for fv in relFVars do
      let lty ← instantiateMVars (← fv.getDecl).type
      s := collectEnvProjConsts lty s
      m ← collectExprMacroConsts lty m
    return (s, m)
  let env ← getEnv
  let mut lemmaStxs : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for uid in unfoldIds do
    lemmaStxs := lemmaStxs.push (← `(Lean.Parser.Tactic.simpLemma| $uid:ident))
  let mut allNms : Array Name := #[
    ``ReductionDsl.Expr.eval, ``ReductionDsl.Expr.v0, ``ReductionDsl.Expr.v1,
    ``ReductionDsl.Expr.v2, ``ReductionDsl.Expr.v3,
    ``Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.env_get_cons_zero,
    ``Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.env_get_cons_succ,
    ``ReductionDsl.Env.get,
    ``Computational.Proofs.WordRAM.Compile.Auto.AbsShape.envHd,
    ``Computational.Proofs.WordRAM.Compile.Auto.AbsShape.envTl]
  let optionalNames : Array Name := #[
    `ReductionDsl.Expr.v4, `ReductionDsl.Expr.v5, `ReductionDsl.Expr.v6, `ReductionDsl.Expr.v7,
    `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd,
    `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl,
    `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons,
    `Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons]
  for nm in optionalNames do
    if env.contains nm then allNms := allNms.push nm
  for nm in envConsts do
    if !allNms.contains nm then allNms := allNms.push nm
  for nm in macroConsts do
    if !allNms.contains nm then
      if let some info := env.find? nm then
        if info.hasValue then
          let retTy := peelBindersNoUnfold info.type
          if retTy.cleanupAnnotations.isAppOf ``ReductionDsl.Expr then
            allNms := allNms.push nm
  for nm in allNms do
    let id := mkIdent nm
    lemmaStxs := lemmaStxs.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  cur ← dsimpOnlyOnRel lemmaStxs cur
  -- Second pass in case unfolding a macro exposed nested `Expr` macros (e.g. `pGet`, `eLet`)
  let macroConsts2 ← cur.withContext do
    collectExprMacroConsts (← instantiateMVars (← cur.getType)) {}
  let mut added2 := false
  for nm in macroConsts2 do
    if !allNms.contains nm then
      if let some info := env.find? nm then
        if info.hasValue then
          let retTy := peelBindersNoUnfold info.type
          if retTy.cleanupAnnotations.isAppOf ``ReductionDsl.Expr then
            allNms := allNms.push nm
            let id := mkIdent nm
            lemmaStxs := lemmaStxs.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
            added2 := true
  if added2 then
    cur ← dsimpOnlyOnRel lemmaStxs cur
  return cur

/-- Clear heavy non-arithmetic hypotheses (`SessOK`, `SubstSrcOK`, `Sat`, `EnvFitsW`, `QuerySuite`,
etc.) that do not appear in the goal, then destructure small arithmetic `And` conjunctions so
`omega` stays O(1) even in 100-hypothesis contexts! -/
meta def flattenAndHypsForOmega (g : MVarId) : TacticM MVarId := do
  let mut cur := g
  -- First try clearing heavy Prop hypotheses not referenced by the goal
  let heavyFVars : Array FVarId ← cur.withContext do
    let gTy ← instantiateMVars (← cur.getType)
    let mut toClear : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if !(← inferType hty).isProp then continue
      if hty.isAppOf ``LE.le || hty.isAppOf ``LT.lt || hty.isAppOf ``Eq || hty.isAppOf ``Fits then
        continue
      if gTy.containsFVar ldecl.fvarId then continue
      let hd := hty.getAppFn.cleanupAnnotations
      let isHeavy :=
        hty.isForall ||
        hty.isAppOf ``Sat ||
        (match hd.constName? with
         | some cn =>
             let s := cn.toString
             s.endsWith "SessOK" || s.endsWith "SubstSrcOK" || s.endsWith "QuerySuite" ||
             s.endsWith "FitsW" || s.endsWith "CompQFit" || s.endsWith "GPostOK" ||
             s.endsWith "Reach" || s.endsWith "WF" || s.endsWith "StepInv"
         | none => false)
      if isHeavy then
        toClear := toClear.push ldecl.fvarId
    return toClear
  for fv in heavyFVars.reverse do
    try
      cur ← cur.tryClear fv
    catch _ => pure ()
  for _ in [:6] do
    let found? ← cur.withContext do
      let mut res : Option FVarId := none
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hty.isAppOf ``And && hty.getAppArgs.size == 2 then
          let a := hty.getAppArgs[0]!.cleanupAnnotations
          let b := hty.getAppArgs[1]!.cleanupAnnotations
          if a.isAppOf ``LE.le || a.isAppOf ``LT.lt || a.isAppOf ``Eq || a.isAppOf ``Fits ||
             b.isAppOf ``LE.le || b.isAppOf ``LT.lt || b.isAppOf ``Eq || b.isAppOf ``Fits ||
             a.isAppOf ``And || b.isAppOf ``And then
            res := some ldecl.fvarId
            break
      return res
    match found? with
    | some fv =>
        let subgs ← cur.cases fv
        if hsz : subgs.size = 1 then
          cur := subgs[0].mvarId
        else break
    | none => break
  return cur

/-- Discharge `a ≤ b`, `a < b`, or `Fits w K` goals without unary Peano unfolding. -/
meta partial def solveWorkArith (g : MVarId) (depth : Nat := 12) : TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  if ← tryAssumptionHead g then return true
  -- `LE.le`: normalize `0 +` / `+ 0`, try `le_rfl`, `Nat.zero_le`, `max_le`, `add_le_add`, `mul_le_mul`, `omega`, `norm_num`
  if ty.isAppOf ``LE.le && ty.getAppArgs.size == 4 then
    let savedLe ← saveState
    try
      match ← stripZeroAddLhs g with
      | none => return true
      | some (g', lhs, rhs) =>
          let lhs ← g'.withContext do instantiateMVars lhs
          let rhs ← g'.withContext do instantiateMVars rhs
          if rhs.isMVar then
            rhs.mvarId!.assign lhs
            let _ ← g'.applyConst ``Nat.le_refl
            return true
          if ← isNatZero lhs then
            let _ ← g'.applyConst ``Nat.zero_le
            return true
          if lhs == rhs then
            let _ ← g'.applyConst ``Nat.le_refl
            return true
          if ← tryAssumptionHead g' then return true
          -- `max a b ≤ c`
          let lhsC := lhs.cleanupAnnotations
          if (lhsC.isAppOf ``Max.max && lhsC.getAppArgs.size == 4) ||
             (lhsC.isAppOf ``Nat.max && lhsC.getAppArgs.size == 2) then
            let savedMax ← saveState
            try
              let [g1, g2] ← g'.applyConst ``Nat.max_le | throwError ""
              let ok1 ← solveWorkArith g1 (depth - 1)
              let ok2 ← solveWorkArith g2 (depth - 1)
              if ok1 && ok2 then return true
              restoreState savedMax
            catch _ => restoreState savedMax
          -- `min a b ≤ c`: try left or right
          if (lhsC.isAppOf ``Min.min && lhsC.getAppArgs.size == 4) ||
             (lhsC.isAppOf ``Nat.min && lhsC.getAppArgs.size == 2) then
            let a1 := lhsC.getAppArgs[lhsC.getAppArgs.size - 2]!
            let a2 := lhsC.getAppArgs[lhsC.getAppArgs.size - 1]!
            let savedMinL ← saveState
            try
              let g1 ← g'.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[a1, rhs])
              if ← solveWorkArith g1.mvarId! (depth - 1) then
                let hmin ← g'.withContext do mkAppM ``Nat.min_le_left #[a1, a2]
                g'.assign (← g'.withContext do mkAppM ``Nat.le_trans #[hmin, g1])
                return true
              restoreState savedMinL
            catch _ => restoreState savedMinL
            let savedMinR ← saveState
            try
              let g2 ← g'.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[a2, rhs])
              if ← solveWorkArith g2.mvarId! (depth - 1) then
                let hmin ← g'.withContext do mkAppM ``Nat.min_le_right #[a1, a2]
                g'.assign (← g'.withContext do mkAppM ``Nat.le_trans #[hmin, g2])
                return true
              restoreState savedMinR
            catch _ => restoreState savedMinR
          -- `a ≤ max b c`: try left or right
          let rhsC := rhs.cleanupAnnotations
          if (rhsC.isAppOf ``Max.max && rhsC.getAppArgs.size == 4) ||
             (rhsC.isAppOf ``Nat.max && rhsC.getAppArgs.size == 2) then
            let b1 := rhsC.getAppArgs[rhsC.getAppArgs.size - 2]!
            let b2 := rhsC.getAppArgs[rhsC.getAppArgs.size - 1]!
            let saved ← saveState
            try
              let g1 ← g'.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[lhs, b1])
              if ← solveWorkArith g1.mvarId! (depth - 1) then
                let hmax ← g'.withContext do mkAppM ``Nat.le_max_left #[b1, b2]
                g'.assign (← g'.withContext do mkAppM ``Nat.le_trans #[g1, hmax])
                return true
              restoreState saved
            catch _ => restoreState saved
            let savedR ← saveState
            try
              let g2 ← g'.withContext do mkFreshExprMVar (← mkAppM ``LE.le #[lhs, b2])
              if ← solveWorkArith g2.mvarId! (depth - 1) then
                let hmax ← g'.withContext do mkAppM ``Nat.le_max_right #[b1, b2]
                g'.assign (← g'.withContext do mkAppM ``Nat.le_trans #[g2, hmax])
                return true
              restoreState savedR
            catch _ => restoreState savedR
          -- Try `omega` FIRST (fast on arbitrary-precision linear bounds!)
          let saved ← saveState
          try
            let gFlat ← flattenAndHypsForOmega g'
            setGoals [gFlat]
            evalTactic (← `(tactic| omega))
            if (← getGoals).isEmpty then return true
            restoreState saved
          catch _ => restoreState saved
          -- `a1 + a2 ≤ b1 + b2`
          if let (some _, some _) := (splitNatAdd lhs, splitNatAdd rhs) then
            let savedA ← saveState
            try
              let [g1, g2] ← g'.applyConst ``Nat.add_le_add | throwError ""
              let ok1 ← solveWorkArith g1 (depth - 1)
              let ok2 ← solveWorkArith g2 (depth - 1)
              if ok1 && ok2 then return true
              restoreState savedA
            catch _ => restoreState savedA
          -- `a1 * a2 ≤ b1 * b2`
          if lhsC.isAppOf ``HMul.hMul && rhsC.isAppOf ``HMul.hMul then
            let savedM ← saveState
            try
              let [g1, g2] ← g'.applyConst ``Nat.mul_le_mul | throwError ""
              let ok1 ← solveWorkArith g1 (depth - 1)
              let ok2 ← solveWorkArith g2 (depth - 1)
              if ok1 && ok2 then return true
              restoreState savedM
            catch _ => restoreState savedM
          -- Try `norm_num` if closed or linear
          let saved2 ← saveState
          try
            setGoals [g']
            evalTactic (← `(tactic| norm_num))
            if (← getGoals).isEmpty then return true
            restoreState saved2
          catch _ => restoreState saved2
          restoreState savedLe
          return false
    catch _ =>
      restoreState savedLe
      return false
  -- `Fits w K`: try local `Fits w M` with `K ≤ M`, or `64 ≤ w` + `K < 2 ^ 64`
  if ty.isAppOf ``Fits && ty.getAppArgs.size == 2 then
    let wExpr := ty.getAppArgs[0]!.cleanupAnnotations
    let kExpr := ty.getAppArgs[1]!.cleanupAnnotations
    -- Try monotonicity from any `hM : Fits w M` in local context when `K ≤ M`
    let fitHyps ← g.withContext do
      let mut res : Array (Expr × Expr) := #[]
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if hty.isAppOf ``Fits && hty.getAppArgs.size == 2 then
          if hty.getAppArgs[0]!.cleanupAnnotations == wExpr then
            res := res.push (ldecl.toExpr, hty.getAppArgs[1]!)
      return res
    for (hFit, mExpr) in fitHyps do
      let saved ← saveState
      try
        let leGoal ← g.withContext do
          mkFreshExprMVar (← mkAppM ``LE.le #[kExpr, mExpr])
        if ← solveWorkArith leGoal.mvarId! (depth - 1) then
          let pf ← g.withContext do mkAppM ``Nat.lt_of_le_of_lt #[leGoal, hFit]
          g.assign pf
          return true
        restoreState saved
      catch _ => restoreState saved
    -- Try `64 ≤ w` (or `c ≤ w`) via `Nat.pow_le_pow_right`
    let saved ← saveState
    try
      let gFlat ← flattenAndHypsForOmega g
      setGoals [gFlat]
      evalTactic (← `(tactic| (
        unfold MainSecurity.Fits;
        try dsimp only [ReductionDsl.Ty.denote] at *;
        first
        | omega
        | (norm_num; done)
        | (refine Nat.lt_of_lt_of_le (m := 2 ^ 64) ?_ (Nat.pow_le_pow_right (by decide) ?_);
           swap; omega; first | omega | (norm_num; done)))))
      if (← getGoals).isEmpty then return true
      restoreState saved
    catch _ => restoreState saved
    return false
  -- General `<` (including `K < 2 ^ w`!) or `=` fallback
  let saved ← saveState
  try
    let gFlat ← flattenAndHypsForOmega g
    setGoals [gFlat]
    evalTactic (← `(tactic| (
      try dsimp only [ReductionDsl.Ty.denote] at *;
      first
      | omega
      | (norm_num; done)
      | (refine Nat.lt_of_lt_of_le (m := 2 ^ 64) ?_ (Nat.pow_le_pow_right (by decide) ?_);
         swap; omega; first | omega | (norm_num; done)))))
    if (← getGoals).isEmpty then return true
    restoreState saved
  catch _ => restoreState saved
  return false

/-! ## §2. `NatRange.Shp.Le`, Environment Peeling, & `Sat` Projection Solver (`sess_sat_proj`) -/

/-- Recursively solve `NatRange.Shp.Le ty s₁ s₂` by splitting compound types and closing `Nat`
leaves via `solveWorkArith`. -/
meta partial def solveShpLe (g : MVarId) (depth : Nat := 24) : TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  if ty.isAppOf ``And && ty.getAppArgs.size == 2 then
    let savedAnd ← saveState
    try
      let [g1, g2] ← g.applyConst ``And.intro | throwError ""
      let ok1 ← solveShpLe g1 (depth - 1)
      let ok2 ← solveShpLe g2 (depth - 1)
      if ok1 && ok2 then return true
      restoreState savedAnd
      return false
    catch _ =>
      restoreState savedAnd
      return false
  if ty.isAppOf ``LE.le then
    return ← solveWorkArith g
  if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le && ty.getAppArgs.size == 4 then
    let s1 := ty.getAppArgs[2]!
    let s2 := ty.getAppArgs[3]!
    if s1 == s2 then
      try
        let _ ← g.applyConst ``Computational.Proofs.WordRAM.Compile.NatRange.le_refl
        return true
      catch _ => pure ()
    -- Unfold one step of `Shp.Le` on the concrete `Ty`
    let saved ← saveState
    try
      let g' ← g.withContext do
        let ty' ← whnfCore ty
        if ty' != ty then g.change ty'
        else
          -- Try unfolding the `Ty` argument so `Shp.Le` reduces
          let tyArg ← unfoldToCtorStop {} ty.getAppArgs[1]! 12
          let tyNew := mkAppN ty.getAppFn (ty.getAppArgs.set! 1 tyArg)
          let tyRed ← whnfCore tyNew
          if tyRed != ty then g.change tyRed else pure g
      let tyNow ← g'.withContext do instantiateMVars (← g'.getType)
      if tyNow != ty then
        let ok ← solveShpLe g' (depth - 1)
        if ok then return true
      restoreState saved
    catch _ => restoreState saved
  return false

/-- Decompose a product-projection expression `x.1.2.1...` into `(rootExpr, pathOfIsFst)` from
outermost-root to innermost projection. -/
meta partial def decomposeProdProj (e : Expr) : Expr × Array Bool :=
  let rec go (cur : Expr) (acc : List Bool) : Expr × List Bool :=
    let cur := cur.cleanupAnnotations
    match cur with
    | .proj ``Prod 0 inner => go inner (true :: acc)
    | .proj ``Prod 1 inner => go inner (false :: acc)
    | _ =>
        if cur.isAppOf ``Prod.fst && cur.getAppArgs.size == 3 then
          go cur.getAppArgs[2]! (true :: acc)
        else if cur.isAppOf ``Prod.snd && cur.getAppArgs.size == 3 then
          go cur.getAppArgs[2]! (false :: acc)
        else
          (cur, acc)
  let (root, path) := go e []
  (root, path.toArray)

/-- Flatten all `And`-conjuncts from local hypotheses into `(proofExpr, propType)` pairs. -/
meta partial def collectFlatHyps (g : MVarId) : MetaM (Array (Expr × Expr)) := do
  g.withContext do
    let mut out : Array (Expr × Expr) := #[]
    let rec pushHyp (pf : Expr) (ty : Expr) (fuel : Nat) (acc : Array (Expr × Expr)) :
        MetaM (Array (Expr × Expr)) := do
      if fuel == 0 then return acc
      let ty := (← instantiateMVars ty).cleanupAnnotations
      if ty.isAppOf ``And && ty.getAppArgs.size == 2 then
        let a := ty.getAppArgs[0]!
        let b := ty.getAppArgs[1]!
        let acc ← pushHyp (mkApp3 (mkConst ``And.left) a b pf) a (fuel - 1) acc
        pushHyp (mkApp3 (mkConst ``And.right) a b pf) b (fuel - 1) acc
      else
        return acc.push (pf, ty)
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if (← inferType ty).isProp then
        out ← pushHyp ldecl.toExpr ty 24 out
    return out

/-- Follow a sequence of `.1` / `.2` product projections through a `NatRange.Sat enc ty shp val`
proof term, returning `(projectedProof, projectedTy, projectedShp)`. -/
meta def projectSatProof (pf : Expr) (ty : Expr) (shp : Expr) (path : Array Bool) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let mut curPf := pf
  let mut curTy := ty
  let mut curShp := shp
  for isFst in path do
    let tyUnf ← unfoldToCtorStop {} curTy 16
    unless tyUnf.isAppOf ``ReductionDsl.Ty.prod && tyUnf.getAppArgs.size == 3 do
      return none
    let t1 := tyUnf.getAppArgs[1]!
    let t2 := tyUnf.getAppArgs[2]!
    let shpUnf ← unfoldToCtorStop {} curShp.cleanupAnnotations 16
    let (s1, s2) ←
      if shpUnf.isAppOf ``Prod.mk && shpUnf.getAppArgs.size == 4 then
        pure (shpUnf.getAppArgs[2]!, shpUnf.getAppArgs[3]!)
      else
        pure (← mkAppM ``Prod.fst #[curShp], ← mkAppM ``Prod.snd #[curShp])
    let nextPf ←
      if isFst then mkAppM ``And.left #[curPf]
      else mkAppM ``And.right #[curPf]
    curPf := nextPf
    curTy := if isFst then t1 else t2
    curShp := if isFst then s1 else s2
  return some (curPf, curTy, curShp)

/-- Try to extract a `Nat` or `List.length` upper bound from local `Sat` hypotheses when the goal
is an arithmetic inequality (`LE.le`/`LT.lt`/`Fits`) mentioning a projected field `root.1.2...`. -/
meta def tryArithFromSat (hyps : Array (Expr × Expr)) (g : MVarId) : TacticM Bool := do
  if ← solveWorkArith g then return true
  let ty ← g.withContext do instantiateMVars (← g.getType)
  -- Collect candidate expressions `(e, isLen)` occurring in `ty` whose root matches a local `Sat` hyp
  let mut cands : Array (Expr × Bool) := #[]
  let mut todo : List Expr := [ty]
  let mut seen := 0
  while !todo.isEmpty && seen < 64 do
    seen := seen + 1
    let cur := todo.head!.cleanupAnnotations
    todo := todo.tail!
    if cur.isAppOf ``List.length && cur.getAppArgs.size == 2 then
      cands := cands.push (cur.getAppArgs[1]!, true)
    else if cur.isProj || cur.isAppOf ``Prod.fst || cur.isAppOf ``Prod.snd || cur.isFVar then
      cands := cands.push (cur, false)
    else if cur.isApp then
      for a in cur.getAppArgs do
        todo := a :: todo
  let saved ← saveState
  let mut curG := g
  let mut added := false
  for (vE, isLen) in cands do
    let (vRoot, vPath) := decomposeProdProj vE
    for (hpf, hty) in hyps do
      if hty.isAppOf ``Sat && hty.getAppArgs.size == 5 then
        let (hRoot, hPath) := decomposeProdProj hty.getAppArgs[4]!
        if hRoot == vRoot && hPath.size ≤ vPath.size && hPath == vPath[:hPath.size].toArray then
          let remPath := vPath[hPath.size:].toArray
          let proj? ← curG.withContext do
            try projectSatProof hpf hty.getAppArgs[2]! hty.getAppArgs[3]! remPath
            catch _ => pure none
          if let some (projPf, curTy, _) := proj? then
            let curTyU ← curG.withContext do unfoldToCtorStop {} curTy 8
            if isLen && curTyU.isAppOf ``ReductionDsl.Ty.list then
              try
                let lenPf ← curG.withContext do mkAppM ``And.left #[projPf]
                let lenTy ← curG.withContext do inferType lenPf
                let (_, nextG) ← curG.assert `hSatLen lenTy lenPf |>.bind (·.intro1)
                curG := nextG
                added := true
              catch _ => pure ()
            else if !isLen && curTyU.isAppOf ``ReductionDsl.Ty.nat then
              try
                let natTy ← curG.withContext do inferType projPf
                let (_, nextG) ← curG.assert `hSatNat natTy projPf |>.bind (·.intro1)
                curG := nextG
                added := true
              catch _ => pure ()
  if added then
    if ← solveWorkArith curG then return true
    restoreState saved
  return false

/-- Try to close a single `NatRange.Sat enc ty shp val` (or `And`/`∀`/`ite`/`LE`/`Fits`) goal
using flattened local `Sat` hypotheses (with exact projection along `.1`/`.2` chains, `split_ifs`,
`List.cons` / `Option.some` / `Option.none` / `Sum` unfolding, and automatic `sat_mono` + `solveShpLe`). -/
meta partial def solveSatGoal (hyps : Array (Expr × Expr)) (g : MVarId) (depth : Nat := 16) :
    TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  if ty.isAppOf ``And && ty.getAppArgs.size == 2 then
    let savedAnd ← saveState
    try
      let [g1, g2] ← g.applyConst ``And.intro | throwError ""
      let ok1 ← solveSatGoal hyps g1 (depth - 1)
      let ok2 ← solveSatGoal hyps g2 (depth - 1)
      if ok1 && ok2 then return true
      restoreState savedAnd
      return false
    catch _ =>
      restoreState savedAnd
      return false
  if ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``Fits then
    return ← tryArithFromSat hyps g
  if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le then
    return ← solveShpLe g
  -- Direct match in flattened hypotheses (syntactic first, then reducible defeq)
  for (hpf, hty) in hyps do
    if hty == ty then
      g.assign hpf
      return true
  for (hpf, hty) in hyps do
    if ← g.withContext do withTransparency .reducible (isDefEq hty ty) then
      g.assign hpf
      return true
  -- Universal quantifier `∀ x, v = some x → ...` / `∀ x, v = .inl x → ...` / `∀ y, v = .inr y → ...`
  if ty.isForall then
    let saved ← saveState
    try
      let (fvars, g1) ← g.intros
      -- Check if the last introduced hypothesis is an equality `v = some x` / `v = .inl x` / `v = .inr y`
      let mut gCur := g1
      for fv in fvars do
        let eqTy? ← gCur.withContext do
          let ldecl ← fv.getDecl
          let t := (← instantiateMVars ldecl.type).cleanupAnnotations
          if t.isEq then pure (some (t.getAppArgs[1]!.cleanupAnnotations, t.getAppArgs[2]!.cleanupAnnotations))
          else pure none
        if let some (lhs, rhs) := eqTy? then
          if rhs.isAppOf ``Option.some || rhs.isAppOf ``Sum.inl || rhs.isAppOf ``Sum.inr then
            -- Find any `Sat` hyp on `lhs` (or projection chain to `lhs`) and rewrite `lhs = rhs`!
            let hypsNow ← collectFlatHyps gCur
            let (vRoot, vPath) := decomposeProdProj lhs
            for (hpf, hty) in hypsNow do
              if hty.isAppOf ``Sat && hty.getAppArgs.size == 5 then
                let (hRoot, hPath) := decomposeProdProj hty.getAppArgs[4]!
                if hRoot == vRoot && hPath.size ≤ vPath.size && hPath == vPath[:hPath.size].toArray then
                  let remPath := vPath[hPath.size:].toArray
                  let proj? ← gCur.withContext do
                    try projectSatProof hpf hty.getAppArgs[2]! hty.getAppArgs[3]! remPath
                    catch _ => pure none
                  if let some (projPf, curTy, curShp) := proj? then
                    let encE := hty.getAppArgs[1]!
                    try
                      let curTyU ← gCur.withContext do unfoldToCtorStop {} curTy 12
                      let curShpU ← gCur.withContext do unfoldToCtorStop {} curShp 12
                      let satRhsTy ← gCur.withContext do
                        if rhs.isAppOf ``Option.some && rhs.getAppArgs.size == 2 &&
                           curTyU.isAppOf ``ReductionDsl.Ty.opt && curTyU.getAppArgs.size == 2 then
                          mkAppM ``Sat #[encE, curTyU.getAppArgs[1]!, curShpU, rhs.getAppArgs[1]!]
                        else if rhs.isAppOf ``Sum.inl && rhs.getAppArgs.size == 3 &&
                                curTyU.isAppOf ``ReductionDsl.Ty.sum && curTyU.getAppArgs.size == 3 then
                          let s1 ← if curShpU.isAppOf ``Prod.mk && curShpU.getAppArgs.size == 4
                            then pure curShpU.getAppArgs[2]! else mkAppM ``Prod.fst #[curShpU]
                          mkAppM ``Sat #[encE, curTyU.getAppArgs[1]!, s1, rhs.getAppArgs[2]!]
                        else if rhs.isAppOf ``Sum.inr && rhs.getAppArgs.size == 3 &&
                                curTyU.isAppOf ``ReductionDsl.Ty.sum && curTyU.getAppArgs.size == 3 then
                          let s2 ← if curShpU.isAppOf ``Prod.mk && curShpU.getAppArgs.size == 4
                            then pure curShpU.getAppArgs[3]! else mkAppM ``Prod.snd #[curShpU]
                          mkAppM ``Sat #[encE, curTyU.getAppArgs[2]!, s2, rhs.getAppArgs[2]!]
                        else
                          mkAppM ``Sat #[encE, curTyU, curShpU, rhs]
                      let eqPf := Expr.fvar fv
                      let rwPf ← gCur.withContext do
                        mkEqMP (← mkCongrArg (← mkAppM ``Sat #[encE, curTy, curShp]) eqPf) projPf
                      let (_, gNext) ← gCur.assert `hSatUnwrap satRhsTy rwPf |>.bind (·.intro1)
                      gCur := gNext
                      break
                    catch _ => pure ()
      let hyps1 ← collectFlatHyps gCur
      if ← solveSatGoal hyps1 gCur (depth - 1) then return true
      restoreState saved
    catch _ => restoreState saved
  -- `NatRange.Sat S enc t s v`
  if ty.isAppOf ``Sat && ty.getAppArgs.size == 5 then
    let encE := ty.getAppArgs[1]!
    let tE := ty.getAppArgs[2]!
    let sE := ty.getAppArgs[3]!
    let vE := ty.getAppArgs[4]!.cleanupAnnotations
    -- Trivial `unit` / `bool`
    let tUnf ← g.withContext do unfoldToCtorStop {} tE 12
    if tUnf.isAppOf ``ReductionDsl.Ty.unit || tUnf.isAppOf ``ReductionDsl.Ty.bool then
      g.assign (mkConst ``True.intro); return true
    -- `ite` on `vE` (e.g. `pGet` / `pSet` branching on `qB : Bool`) via pure `SessionEngine.sat_ite`!
    if vE.isAppOf ``ite then
      let saved ← saveState
      try
        let [gT, gF] ← g.applyConst ``Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine.sat_ite
          { newGoals := .nonDependentOnly } | throwError ""
        let okT ← solveSatGoal hyps gT (depth - 1)
        let okF ← solveSatGoal hyps gF (depth - 1)
        if okT && okF then return true
        restoreState saved
      catch _ => restoreState saved
    -- Empty list `[]`
    if vE.isAppOf ``List.nil then
      let saved ← saveState
      try
        setGoals [g]
        evalTactic (← `(tactic| exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩))
        if (← getGoals).isEmpty then return true
        restoreState saved
      catch _ => restoreState saved
    -- `Option.none`
    if vE.isAppOf ``Option.none then
      g.assign (mkConst ``True.intro); return true
    -- `Option.some x`
    if vE.isAppOf ``Option.some && vE.getAppArgs.size == 2 &&
       tUnf.isAppOf ``ReductionDsl.Ty.opt && tUnf.getAppArgs.size == 2 then
      let saved ← saveState
      try
        let tyNew ← g.withContext do mkAppM ``Sat #[encE, tUnf.getAppArgs[1]!, sE, vE.getAppArgs[1]!]
        let g' ← g.change tyNew
        if ← solveSatGoal hyps g' (depth - 1) then return true
        restoreState saved
      catch _ => restoreState saved
    -- `List.cons x xs`
    if vE.isAppOf ``List.cons && vE.getAppArgs.size == 3 then
      let saved ← saveState
      try
        setGoals [g]
        evalTactic (← `(tactic| (
          refine ⟨?_, fun _e _he => ?_⟩
          · simp only [List.length_cons]
          · rcases List.mem_cons.mp _he with rfl | _hm)))
        let subGs ← getGoals
        let mut allOk := true
        for sg in subGs do
          let hypsS ← collectFlatHyps sg
          if !(← solveSatGoal hypsS sg (depth - 1)) then
            allOk := false
            break
        if allOk then return true
        restoreState saved
      catch _ => restoreState saved
    -- `Prod.mk a b` (unfold `tE` and `sE` cleanly before splitting `And.intro`!)
    if vE.isAppOf ``Prod.mk && vE.getAppArgs.size == 4 &&
       tUnf.isAppOf ``ReductionDsl.Ty.prod && tUnf.getAppArgs.size == 3 then
      let saved ← saveState
      try
        let sUnf ← g.withContext do unfoldToCtorStop {} sE.cleanupAnnotations 16
        let (s1, s2) ← g.withContext do
          if sUnf.isAppOf ``Prod.mk && sUnf.getAppArgs.size == 4 then
            pure (sUnf.getAppArgs[2]!, sUnf.getAppArgs[3]!)
          else
            pure (← mkAppM ``Prod.fst #[sE], ← mkAppM ``Prod.snd #[sE])
        let tyAnd ← g.withContext do
          mkAppM ``And #[
            ← mkAppM ``Sat #[encE, tUnf.getAppArgs[1]!, s1, vE.getAppArgs[2]!],
            ← mkAppM ``Sat #[encE, tUnf.getAppArgs[2]!, s2, vE.getAppArgs[3]!]]
        let gCh ← g.change tyAnd
        let [g1, g2] ← gCh.applyConst ``And.intro | throwError ""
        let ok1 ← solveSatGoal hyps g1 (depth - 1)
        let ok2 ← solveSatGoal hyps g2 (depth - 1)
        if ok1 && ok2 then return true
        restoreState saved
      catch _ => restoreState saved
    -- Projection chain from a local `Sat` hypothesis!
    let (vRoot, vPath) := decomposeProdProj vE
    for (hpf, hty) in hyps do
      if hty.isAppOf ``Sat && hty.getAppArgs.size == 5 then
        let (hRoot, hPath) := decomposeProdProj hty.getAppArgs[4]!
        let rootEq ←
          if hRoot == vRoot then pure true
          else g.withContext do withTransparency .reducible (isDefEq hRoot vRoot)
        if rootEq && hPath.size ≤ vPath.size && hPath == vPath[:hPath.size].toArray then
          let remPath := vPath[hPath.size:].toArray
          let saved ← saveState
          try
            let some (projPf, _, curShp) ← g.withContext do
              projectSatProof hpf hty.getAppArgs[2]! hty.getAppArgs[3]! remPath | throwError ""
            -- First try exact match (reducible)
            let pfTy ← g.withContext do inferType projPf
            if ← g.withContext do withTransparency .reducible (isDefEq pfTy ty) then
              g.assign projPf
              return true
            -- Otherwise apply `sat_mono` and prove `Shp.Le curShp sE`
            let leGoal ← g.withContext do
              let leTy ← mkAppM ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le #[tE, curShp, sE]
              mkFreshExprMVar leTy
            if ← solveShpLe leGoal.mvarId! then
              let monoPf ← g.withContext do
                mkAppM ``sat_mono #[encE, tE, curShp, sE, vE, leGoal, projPf]
              if ← g.withContext do withTransparency .reducible (isDefEq (← inferType monoPf) ty) then
                g.assign monoPf
                return true
            restoreState saved
          catch _ => restoreState saved
  return false

/-- Peel all concrete `Env.cons` layers of a variable `ρ : Env (t :: ... :: Γ)` (never splitting
polymorphic tail `Env Γ`). -/
meta partial def peelEnvCons (g : MVarId) (envFVar : FVarId) (fuel : Nat := 16) :
    MetaM MVarId := do
  if fuel == 0 then return g
  let envTy ← g.withContext do
    let ldecl ← envFVar.getDecl
    instantiateMVars ldecl.type
  let envTy := envTy.cleanupAnnotations
  unless envTy.isAppOf ``ReductionDsl.Env && envTy.getAppArgs.size == 2 do return g
  let ctxTy ← g.withContext do unfoldToCtorStop {} envTy.getAppArgs[1]! 8
  unless ctxTy.isAppOf ``List.cons do return g
  let newEnvTy := mkAppN envTy.getAppFn (envTy.getAppArgs.set! 1 ctxTy)
  let g0 ← if newEnvTy != envTy then g.replaceLocalDeclDefEq envFVar newEnvTy else pure g
  let subgoals ← g0.cases envFVar
  if hsz : subgoals.size = 1 then
    let sg := subgoals[0]
    let fields := sg.fields
    if fields.size ≥ 2 then
      if let .fvar tailId := fields[fields.size - 1]! then
        return ← peelEnvCons sg.mvarId tailId (fuel - 1)
    return sg.mvarId
  return g

/-- Find the first `Env` local variable whose context list is a `List.cons` and peel it. -/
meta def peelAllEnvVars (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  for _ in [:8] do
    let found? ← cur.withContext do
      let mut res : Option FVarId := none
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if ty.isAppOf ``ReductionDsl.Env && ty.getAppArgs.size == 2 then
          let ctxTy ← unfoldToCtorStop {} ty.getAppArgs[1]! 8
          if ctxTy.isAppOf ``List.cons then
            res := some ldecl.fvarId
            break
      return res
    match found? with
    | some fv => cur ← peelEnvCons cur fv
    | none => break
  return cur

/-- Peels `∀ ρ, P ρ → EnvFitsW ... ρ → ...`, destructures `Env.cons`, simplifies `Expr.eval` /
`Env.get` / `envHd` / `envTl` (plus optional `unfold` defs), and closes `Sat`/`Shp.Le`/`And`
leaves automatically! -/
meta def runSessSatProj (unfoldIds : Array Ident) (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let mut cur := g
  -- Introduce leading binders if the goal starts with `∀ ρ : Env ..., ...`
  let ty0 ← cur.withContext do instantiateMVars (← cur.getType)
  if ty0.isForall then
    let (_, cur') ← cur.intros
    cur := cur'
  cur ← dsimpUserUnfolds unfoldIds cur
  cur ← peelAllEnvVars cur
  cur ← dsimpEnvAndUnfolds unfoldIds cur
  let hyps ← collectFlatHyps cur
  let ok ← solveSatGoal hyps cur
  if ok then
    setGoals []
    return true
  else
    setGoals [cur]
    return false

/-! ## §3. Structural `exprFitsW` Walker (`sess_expr_fits`) -/

/-- Structural `exprFitsW` closer: tries `noGrowNatB` O(1) fast path first, then registered
helper lemmas, then splits `Expr` constructors cleanly. -/
meta partial def stepExprFits (unfoldIds : Array Ident) (helpers : HelperTable)
    (g : MVarId) (depth : Nat := 40) : TacticM Bool := do
  if ← g.isAssigned then return true
  if depth == 0 then return false
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  if ty.isAppOf ``Fits || ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt then
    return ← solveWorkArith g
  if ty.isAppOf ``And && ty.getAppArgs.size == 2 then
    let savedAnd ← saveState
    try
      let [g1, g2] ← g.applyConst ``And.intro | throwError ""
      let ok1 ← stepExprFits unfoldIds helpers g1 (depth - 1)
      let ok2 ← stepExprFits unfoldIds helpers g2 (depth - 1)
      if ok1 && ok2 then return true
      restoreState savedAnd
      return false
    catch _ =>
      restoreState savedAnd
      return false
  unless ty.isAppOf ``exprFitsW && ty.getAppArgs.size == 7 do
    return false
  let wE := ty.getAppArgs[2]!
  let encE := ty.getAppArgs[3]!
  let eRaw := ty.getAppArgs[5]!
  let rhoE := ty.getAppArgs[6]!
  -- 1. Try O(1) `noGrowNatB K e = true` against any `Fits w K` in local context!
  let fitHyps ← g.withContext do
    let mut res : Array (Expr × Expr) := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let hty := (← instantiateMVars ldecl.type).cleanupAnnotations
      if hty.isAppOf ``Fits && hty.getAppArgs.size == 2 then
        if hty.getAppArgs[0]!.cleanupAnnotations == wE.cleanupAnnotations then
          res := res.push (ldecl.toExpr, hty.getAppArgs[1]!)
    return res
  for (hFitK, kE) in fitHyps do
    let saved ← saveState
    try
      let ngEq ← g.withContext do
        let ng ← mkAppM ``noGrowNatB #[kE, eRaw]
        mkEq ng (mkConst ``Bool.true)
      let ngMVar ← g.withContext do mkFreshExprMVar ngEq
      ngMVar.mvarId!.refl
      let pf ← g.withContext do
        mkAppM ``exprFitsW_of_noGrowNatB #[wE, kE, encE, hFitK, eRaw, ngMVar, rhoE]
      g.assign pf
      return true
    catch _ => restoreState saved
  -- 2. Try registered helper lemmas matching head of `eRaw`
  let eHead := eRaw.cleanupAnnotations.getAppFn.constName?
  for (hOpt, lem) in helpers.entries do
    if hOpt.isNone || hOpt == eHead then
      let saved ← saveState
      try
        let subgs ← g.apply lem { newGoals := .nonDependentOnly }
        let mut allOk := true
        for sg in subgs do
          if !(← stepExprFits unfoldIds helpers sg (depth - 1)) then
            if !(← solveWorkArith sg) then
              allOk := false
              break
        if allOk then return true
        restoreState saved
      catch _ => restoreState saved
  -- 3. Unfold `eRaw` to constructor (stopping at helper heads) and reduce `exprFitsW` one step
  let eCtor ← g.withContext do unfoldToCtorStop helpers.stopHeads eRaw 16
  match eCtor.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var | some ``ReductionDsl.Expr.unit
  | some ``ReductionDsl.Expr.bool | some ``ReductionDsl.Expr.none
  | some ``ReductionDsl.Expr.nil =>
      g.assign (mkConst ``True.intro); return true
  | some ``ReductionDsl.Expr.nat =>
      let savedNat ← saveState
      try
        let g' ← g.withContext do g.change (← whnfCore (mkAppN ty.getAppFn (ty.getAppArgs.set! 5 eCtor)))
        if ← solveWorkArith g' then return true
        restoreState savedNat
        return false
      catch _ =>
        restoreState savedNat
        return false
  | some ``ReductionDsl.Expr.not | some ``ReductionDsl.Expr.fst | some ``ReductionDsl.Expr.snd
  | some ``ReductionDsl.Expr.inl | some ``ReductionDsl.Expr.inr | some ``ReductionDsl.Expr.some
  | some ``ReductionDsl.Expr.len | some ``ReductionDsl.Expr.tconst
  | some ``ReductionDsl.Expr.sub | some ``ReductionDsl.Expr.lt | some ``ReductionDsl.Expr.eqN
  | some ``ReductionDsl.Expr.and | some ``ReductionDsl.Expr.pair | some ``ReductionDsl.Expr.take
  | some ``ReductionDsl.Expr.tget | some ``ReductionDsl.Expr.tset | some ``ReductionDsl.Expr.letE
  | some ``ReductionDsl.Expr.add | some ``ReductionDsl.Expr.mulK | some ``ReductionDsl.Expr.divK
  | some ``ReductionDsl.Expr.modK | some ``ReductionDsl.Expr.cons | some ``ReductionDsl.Expr.appendL =>
      let savedCtor ← saveState
      try
        let tyNew := mkAppN ty.getAppFn (ty.getAppArgs.set! 5 eCtor)
        let tyRed ← g.withContext do whnfCore tyNew
        if tyRed != ty then
          let g' ← g.change tyRed
          if ← stepExprFits unfoldIds helpers g' (depth - 1) then return true
        restoreState savedCtor
        return false
      catch _ =>
        restoreState savedCtor
        return false
  | _ => return false

/-! ## §4. Upgraded Full-Coverage `Expr` / `Comp` `AutoAbsInt` Walkers (`sess_absint_expr`, `sess_absint_comp`) -/

/-- If `gLe` has type `AbsVal.Le B t lhs ?rhs` with `?rhs` an unassigned metavariable,
unify `?rhs := lhs` so downstream subgoals see a concrete abstract value. -/
meta def assignAbsValLeRhsIfMVar (gLe : MVarId) : MetaM Unit := do
  if ← gLe.isAssigned then return
  let ty ← gLe.withContext do instantiateMVars (← gLe.getType)
  let ty := ty.cleanupAnnotations
  if ty.isAppOf ``AbsVal.Le && ty.getAppArgs.size ≥ 6 then
    let args := ty.getAppArgs
    let lhs := args[args.size - 2]!
    let rhs := args[args.size - 1]!.cleanupAnnotations
    if let .mvar rhsId := rhs then
      if !(← rhsId.isAssigned) then
        let _ ← gLe.withContext do isDefEq rhs lhs

/-- Resolve an unassigned `?U` in `gla : AbsVal.Le B t aa ?U` and `glb : AbsVal.Le B t ab ?U`
(used by `appendL` synthesis): prefers `aa` when `aa ≡ ab`, otherwise builds `AbsVal.join B t aa ab`
normalized via `dsimpJoin?` and closes `gla`/`glb` directly via `AbsVal.le_join_left/right`. -/
meta def resolveAppendElemLe (dsimpJoin? : Option Syntax) (leaves : IO.Ref (Array MVarId))
    (gla glb : MVarId) : TacticM Unit := do
  let tyA ← gla.withContext do instantiateMVars (← gla.getType)
  let tyB ← glb.withContext do instantiateMVars (← glb.getType)
  let tyAC := tyA.cleanupAnnotations
  let tyBC := tyB.cleanupAnnotations
  if tyAC.isAppOf ``AbsVal.Le && tyAC.getAppArgs.size == 6 &&
     tyBC.isAppOf ``AbsVal.Le && tyBC.getAppArgs.size == 6 then
    let argsA := tyAC.getAppArgs
    let argsB := tyBC.getAppArgs
    let aa := argsA[4]!
    let ab := argsB[4]!
    let uE := argsA[5]!.cleanupAnnotations
    if let .mvar uId := uE then
      if !(← uId.isAssigned) then
        let eqSame ← gla.withContext do
          if aa == ab then pure true
          else withTransparency .reducible (isDefEq aa ab)
        if eqSame then
          let _ ← gla.withContext do isDefEq uE aa
          leaves.modify (·.push gla)
          leaves.modify (·.push glb)
          return
        let saved ← saveState
        try
          let jE := mkAppN (mkConst ``AbsVal.join) #[argsA[0]!, argsA[1]!, argsA[2]!, argsA[3]!, aa, ab]
          let (uNorm, eqMVar) ← gla.withContext do
            let uNorm ← mkFreshExprMVar (some (← inferType aa))
            let eqMVar ← mkFreshExprSyntheticOpaqueMVar (← mkEq jE uNorm)
            pure (uNorm, eqMVar)
          solveEqByDsimp dsimpJoin? eqMVar.mvarId!
          let _ ← gla.withContext do isDefEq uE uNorm
          let pfL ← gla.withContext do
            let baseL := mkAppN (mkConst ``AbsVal.le_join_left)
              #[argsA[0]!, argsA[1]!, argsA[2]!, argsA[3]!, aa, ab]
            let predL := mkAppN (mkConst ``AbsVal.Le)
              #[argsA[0]!, argsA[1]!, argsA[2]!, argsA[3]!, aa]
            mkEqMP (← mkCongrArg predL eqMVar) baseL
          let pfR ← glb.withContext do
            let baseR := mkAppN (mkConst ``AbsVal.le_join_right)
              #[argsA[0]!, argsA[1]!, argsA[2]!, argsA[3]!, aa, ab]
            let predR := mkAppN (mkConst ``AbsVal.Le)
              #[argsA[0]!, argsA[1]!, argsA[2]!, argsA[3]!, ab]
            mkEqMP (← mkCongrArg predR eqMVar) baseR
          gla.assign pfL
          glb.assign pfR
          return
        catch _ =>
          restoreState saved
  leaves.modify (·.push gla)
  leaves.modify (·.push glb)

/-- If an `AutoOK ... c ?bp ?w` predicate goal has an unassigned `BoolAbs` target `?bp`
(as in `findM`, `anyM`, `consumeFirstM`), instantiate `?bp := BoolAbs.top` so branching predicates
check cleanly without MVar clashes across arms. -/
meta def assignBoolAbsTargetTop (gp : MVarId) : MetaM Unit := do
  if ← gp.isAssigned then return
  let ty ← gp.withContext do instantiateMVars (← gp.getType)
  let tyC := ty.cleanupAnnotations
  if tyC.isAppOf ``AutoOK && tyC.getAppArgs.size ≥ 2 then
    let bp := tyC.getAppArgs[tyC.getAppArgs.size - 2]!.cleanupAnnotations
    if let .mvar bpId := bp then
      if !(← bpId.isAssigned) then
        let _ ← gp.withContext do isDefEq bp (mkConst ``BoolAbs.top)

mutual

/-- Synthesize a scrutinee `AutoExprOK` subgoal `(scrMVar, scrU, scrW)` for Session `caseOpt`/`caseSum`,
staying inside `stepSessExprSynth`. -/
meta partial def synthSessExprScr (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId))
    (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) : TacticM (Expr × Expr × Expr) := do
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) tyArgs[0]! tyArgs[3]! tyArgs[4]! scrTy))
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy ← g.withContext do
    mkAppOptM ``AutoExprOK #[some tyArgs[0]!, some tyArgs[1]!, some tyArgs[2]!, some tyArgs[3]!,
      some tyArgs[4]!, some tyArgs[5]!, some tyArgs[6]!, some scrTy,
      some tyArgs[8]!, some scr, some scrU, some scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves scrMVar.mvarId!
  return (scrMVar, scrU, scrW)

/-- Full-coverage bottom-up `AutoExprOK w enc B opW ε e ?U ?w` synthesizer handling all 37
`ReductionDsl.Expr` constructors plus `Expr.renameM` natively (never dropping out to
`WalkerTactic.stepExprSynth`). -/
meta partial def stepSessExprSynth (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOK do
    throwError "sess_absint_expr: expected `AutoExprOK` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let eRaw := args[args.size - 3]!
  let e ← match ← unfoldOrApplyHelper helpers leaves g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            let a' := ty'.cleanupAnnotations.getAppArgs
            if a'[a'.size - 2]!.isMVar then
              stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
            else
              stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.var =>
      let v ← g.withContext do unfoldToCtorStop {} e.getAppArgs.back!
      match v.getAppFn.constName? with
      | some ``ReductionDsl.Var.zero => let _ ← applyRule ``autoExpr_var_zero
      | some ``ReductionDsl.Var.succ =>
          let [g'] ← applyRule ``autoExpr_var_succ | throwError "sess_absint_expr: var.succ"
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
      | _ => throwError "sess_absint_expr: cannot reduce Var `{v}`"
  | some ``ReductionDsl.Expr.unit => let _ ← applyRule ``autoExpr_unit
  | some ``ReductionDsl.Expr.bool => let _ ← applyRule ``autoExpr_bool
  | some ``ReductionDsl.Expr.nat =>
      let [gf] ← applyRule ``autoExpr_nat | throwError "sess_absint_expr: nat"
      leaves.modify (·.push gf)
  | some ``ReductionDsl.Expr.not =>
      let [ge] ← applyRule ``autoExpr_not | throwError "sess_absint_expr: not"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.and =>
      let [ga, gb, gw] ← applyRule ``autoExpr_and_work | throwError "sess_absint_expr: and"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.add =>
      let [ga, gb, gf, gw] ← applyRule ``autoExpr_add_work | throwError "sess_absint_expr: add"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      leaves.modify (·.push gf)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.sub =>
      let [ga, gb, gw] ← applyRule ``autoExpr_sub_work | throwError "sess_absint_expr: sub"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.mulK =>
      let [gK, ga, gf, gw] ← applyRule ``autoExpr_mulK_work | throwError "sess_absint_expr: mulK"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      leaves.modify (·.push gf)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.divK =>
      let [gK, ga, gw] ← applyRule ``autoExpr_divK_work | throwError "sess_absint_expr: divK"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.modK =>
      let [gK, ga, gw] ← applyRule ``autoExpr_modK_work | throwError "sess_absint_expr: modK"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.lt =>
      let [ga, gb, gw] ← applyRule ``autoExpr_lt_work | throwError "sess_absint_expr: lt"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.eqN =>
      let [ga, gb, gw] ← applyRule ``autoExpr_eqN_work | throwError "sess_absint_expr: eqN"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.pair =>
      let [ga, gb, gw] ← applyRule ``autoExpr_pair_work | throwError "sess_absint_expr: pair"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.fst =>
      let [gp] ← applyRule ``autoExpr_fst | throwError "sess_absint_expr: fst"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
  | some ``ReductionDsl.Expr.snd =>
      let [gp] ← applyRule ``autoExpr_snd | throwError "sess_absint_expr: snd"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
  | some ``ReductionDsl.Expr.none => let _ ← applyRule ``autoExpr_none
  | some ``ReductionDsl.Expr.some =>
      let [ge] ← applyRule ``autoExpr_some | throwError "sess_absint_expr: some"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.inl =>
      let [ge] ← applyRule ``autoExpr_inl | throwError "sess_absint_expr: inl"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.inr =>
      let [ge] ← applyRule ``autoExpr_inr | throwError "sess_absint_expr: inr"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.nil => let _ ← applyRule ``autoExpr_nil
  | some ``ReductionDsl.Expr.len =>
      let [gl] ← applyRule ``autoExpr_len | throwError "sess_absint_expr: len"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
  | some ``ReductionDsl.Expr.take =>
      let [gn, gl, gw] ← applyRule ``autoExpr_take_work | throwError "sess_absint_expr: take"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.cons =>
      let [gx, gl, gLe, gL, gw] ← applyRule ``autoExpr_cons_le | throwError "sess_absint_expr: cons"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      leaves.modify (·.push gLe)
      leaves.modify (·.push gL)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.appendL =>
      let [gK, ga, gb, gla, glb, gw] ← applyRule ``autoExpr_appendL_work |
        throwError "sess_absint_expr: appendL"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      resolveAppendElemLe dsimpJoin? leaves gla glb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.tconst =>
      let [ge] ← applyRule ``autoExpr_tconst | throwError "sess_absint_expr: tconst"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
  | some ``ReductionDsl.Expr.tget =>
      let [gm, gi, gw] ← applyRule ``autoExpr_tget_work | throwError "sess_absint_expr: tget"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gm
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gi
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.tset =>
      let [gm, gi, gv, gLe, gw] ← applyRule ``autoExpr_tset_le | throwError "sess_absint_expr: tset"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gm
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gi
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gv
      leaves.modify (·.push gLe)
      solveSum3Work leaves gw
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gb, gw] ← applyRule ``autoExpr_letE_work | throwError "sess_absint_expr: letE"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.anyB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExpr_anyB_sharp_work | throwError "sess_absint_expr: anyB"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.findB =>
      let [gK, gl, gp, gw] ← applyRule ``autoExpr_findB_sharp_work | throwError "sess_absint_expr: findB"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gp
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.mapB =>
      let [gK, gl, gf, gw] ← applyRule ``autoExpr_mapB_work | throwError "sess_absint_expr: mapB"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gf
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.foldrB =>
      let [gK, gl, gz, gzLe, gf, gw] ← applyRule ``autoExpr_foldrB_const_work |
        throwError "sess_absint_expr: foldrB"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gz
      assignAbsValLeRhsIfMVar gzLe
      leaves.modify (·.push gzLe)
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gf
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.renameM =>
      let [gXi, he] ← applyRule ``autoExpr_renameM | throwError "sess_absint_expr: renameM"
      leaves.modify (·.push gXi)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves he
  | some ``ReductionDsl.Expr.op =>
      setGoals [g]
      let fn ← g.withContext do elabTerm (← `(autoExpr_op_hook_work $H $hH)) none
      let [ge, gCond, gOut, gIo, gWork, gCap, gFit, gw] ←
        g.apply fn { newGoals := .nonDependentOnly } | throwError "sess_absint_expr: op"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gIo
      solveEqByDsimp dsimpHooks? gWork
      if let some gCond' ← dsimpGoalWith dsimpHooks? gCond then
        leaves.modify (·.push gCond')
      if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then
        leaves.modify (·.push gCap')
      leaves.modify (·.push gFit)
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gEq, gwa, gwb] ← applyRule ``autoExpr_ite_join_work |
        throwError "sess_absint_expr: ite"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gc
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveEqByDsimp dsimpJoin? gEq
      solveBranchWork leaves gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ←
        synthSessExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExpr_caseOpt_none | throwError "sess_absint_expr: caseOpt.none"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
          solveSumWork leaves gw
      | some ``OptTag.some =>
          let [ge, gs, gw] ← applyRule ``autoExpr_caseOpt_some | throwError "sess_absint_expr: caseOpt.some"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveSumWork leaves gw
      | _ =>
          let [ge, gn, gs, gEq, gwn, gws] ← applyRule ``autoExpr_caseOpt_join_work |
            throwError "sess_absint_expr: caseOpt"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gn
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveEqByDsimp dsimpJoin? gEq
          solveBranchWork leaves gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, _) ←
        synthSessExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gl, gw] ← applyRule ``autoExpr_caseSum_inl | throwError "sess_absint_expr: caseSum.inl"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
          solveSumWork leaves gw
      | some ``SumTag.inr =>
          let [ge, gr, gw] ← applyRule ``autoExpr_caseSum_inr | throwError "sess_absint_expr: caseSum.inr"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveSumWork leaves gw
      | _ =>
          let [ge, gl, gr, gEq, gwl, gwr] ← applyRule ``autoExpr_caseSum_join_work |
            throwError "sess_absint_expr: caseSum"
          assignExact ge scrMVar
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveEqByDsimp dsimpJoin? gEq
          solveBranchWork leaves gwl gwr
  | _ =>
      throwError "sess_absint_expr: unsupported Expr head `{e.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-- Full-coverage top-down checking mode for `AutoExprOK w enc B opW ε e U wCap`: checks control
flow, intro forms, `foldrB`, and `renameM` directly against `U` and weakens all other constructors
via `stepSessExprSynth`, staying 100% inside the Session walkers. -/
meta partial def stepSessExprCheck (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoExprOK do
    throwError "sess_absint_expr: expected `AutoExprOK` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let eRaw := args[args.size - 3]!
  let wCap := args[args.size - 1]!
  let e ← match ← unfoldOrApplyHelper helpers leaves g eRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            let a' := ty'.cleanupAnnotations.getAppArgs
            if a'[a'.size - 2]!.isMVar then
              stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
            else
              stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr e => pure e
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match e.getAppFn.constName? with
  | some ``ReductionDsl.Expr.letE =>
      let [gx, gb, gw] ← applyRule ``autoExpr_letE_work | throwError "sess_absint_expr check: letE"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gx
      let tyW ← gw.withContext do instantiateMVars (← gw.getType)
      let some (wx, wb) := splitNatAdd tyW.getAppArgs[2]! |
        do stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb; solveSumWork leaves gw; return
      if !wCap.isMVar && wb.isMVar && (← isNatZero wx) then
        wb.mvarId!.assign wCap
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.ite =>
      let [gc, ga, gb, gwa, gwb] ← applyRule ``autoExpr_ite_check |
        throwError "sess_absint_expr check: ite"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gc
      let tyWa ← gwa.withContext do instantiateMVars (← gwa.getType)
      let tyWb ← gwb.withContext do instantiateMVars (← gwb.getType)
      if let (some (wc, wa), some (_, wb)) := (splitNatAdd tyWa.getAppArgs[2]!, splitNatAdd tyWb.getAppArgs[2]!) then
        if !wCap.isMVar && (← isNatZero wc) then
          if wa.isMVar then wa.mvarId!.assign wCap
          if wb.isMVar then wb.mvarId!.assign wCap
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ga
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
      solveBranchWork leaves gwa gwb
  | some ``ReductionDsl.Expr.caseOpt =>
      let eArgs := e.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ←
        synthSessExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gn, gw] ← applyRule ``autoExpr_caseOpt_none | throwError "sess_absint_expr check: caseOpt.none"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wn) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wn.isMVar && (← isNatZero scrW) then wn.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gn
          solveSumWork leaves gw
      | some ``OptTag.some =>
          let [ge, gs, gw] ← applyRule ``autoExpr_caseOpt_some | throwError "sess_absint_expr check: caseOpt.some"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, ws) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && ws.isMVar && (← isNatZero scrW) then ws.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveSumWork leaves gw
      | _ =>
          let [ge, gn, gs, gwn, gws] ← applyRule ``autoExpr_caseOpt_check |
            throwError "sess_absint_expr check: caseOpt"
          assignExact ge scrMVar
          let tyWn ← gwn.withContext do instantiateMVars (← gwn.getType)
          let tyWs ← gws.withContext do instantiateMVars (← gws.getType)
          if let (some (_, wn), some (_, ws)) := (splitNatAdd tyWn.getAppArgs[2]!, splitNatAdd tyWs.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZero scrW) then
              if wn.isMVar then wn.mvarId!.assign wCap
              if ws.isMVar then ws.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gn
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gs
          solveBranchWork leaves gwn gws
  | some ``ReductionDsl.Expr.caseSum =>
      let eArgs := e.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! eArgs[eArgs.size - 6]! eArgs[eArgs.size - 5]!
      let (scrMVar, scrU, scrW) ←
        synthSessExprScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy eArgs[eArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoExpr_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gl, gw] ← applyRule ``autoExpr_caseSum_inl | throwError "sess_absint_expr check: caseSum.inl"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wl) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wl.isMVar && (← isNatZero scrW) then wl.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gl
          solveSumWork leaves gw
      | some ``SumTag.inr =>
          let [ge, gr, gw] ← applyRule ``autoExpr_caseSum_inr | throwError "sess_absint_expr check: caseSum.inr"
          assignExact ge scrMVar
          let tyW ← gw.withContext do instantiateMVars (← gw.getType)
          if let some (_, wr) := splitNatAdd tyW.getAppArgs[2]! then
            if !wCap.isMVar && wr.isMVar && (← isNatZero scrW) then wr.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveSumWork leaves gw
      | _ =>
          let [ge, gl, gr, gwl, gwr] ← applyRule ``autoExpr_caseSum_check |
            throwError "sess_absint_expr check: caseSum"
          assignExact ge scrMVar
          let tyWl ← gwl.withContext do instantiateMVars (← gwl.getType)
          let tyWr ← gwr.withContext do instantiateMVars (← gwr.getType)
          if let (some (_, wl), some (_, wr)) := (splitNatAdd tyWl.getAppArgs[2]!, splitNatAdd tyWr.getAppArgs[2]!) then
            if !wCap.isMVar && (← isNatZero scrW) then
              if wl.isMVar then wl.mvarId!.assign wCap
              if wr.isMVar then wr.mvarId!.assign wCap
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gl
          stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gr
          solveBranchWork leaves gwl gwr
  | some ``ReductionDsl.Expr.pair =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ga, gb, gw] ← applyRule ``autoExpr_pair_check | throwError "sess_absint_expr check: pair"
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ga
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gb
        solveSumWork leaves gw
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "sess_absint_expr check: weaken"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.none =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        if wCap.isMVar then wCap.mvarId!.assign (mkNatLit 0)
        let [gTag] ← applyRule ``autoExpr_none_check | throwError "sess_absint_expr check: none"
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "sess_absint_expr check: weaken"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.some =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_some_check | throwError "sess_absint_expr check: some"
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "sess_absint_expr check: weaken"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.inl =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_inl_check | throwError "sess_absint_expr check: inl"
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "sess_absint_expr check: weaken"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.inr =>
      let uRaw := args[args.size - 2]!
      let u ← g.withContext do unfoldToCtorStop {} uRaw 8
      if u.isAppOf ``Prod.mk then
        let [ge, gTag] ← applyRule ``autoExpr_inr_check | throwError "sess_absint_expr check: inr"
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gTag)
      else
        let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out | throwError "sess_absint_expr check: weaken"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Expr.foldrB =>
      let [gK, gl, gz, gzLe, gf, gw] ← applyRule ``autoExpr_foldrB_const_work |
        throwError "sess_absint_expr check: foldrB"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gz
      assignAbsValLeRhsIfMVar gzLe
      leaves.modify (·.push gzLe)
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves gf
      solveSumWork leaves gw
  | some ``ReductionDsl.Expr.renameM =>
      let [gXi, he] ← applyRule ``autoExpr_renameM | throwError "sess_absint_expr check: renameM"
      leaves.modify (·.push gXi)
      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves he
  | _ =>
      let [ge, gLe, gW] ← applyRule ``autoExpr_weaken_out |
        throwError "sess_absint_expr check: weaken"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      leaves.modify (·.push gLe)
      solveSumWork leaves gW

end

/-- Synthesize a scrutinee `AutoExprOK` subgoal from an `AutoOKAcc` goal, staying inside
`stepSessExprSynth`. -/
meta def synthSessCompScr (H hH : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId))
    (g : MVarId) (tyArgs : Array Expr) (scrTy scr : Expr) : TacticM (Expr × Expr) := do
  let sE := tyArgs[0]!
  let opWE ← g.withContext do mkProjection tyArgs[10]! `f
  let scrU ← g.withContext do
    mkFreshExprMVar (some (mkApp4 (mkConst ``AbsVal) sE tyArgs[6]! tyArgs[7]! scrTy))
  let scrW ← g.withContext do mkFreshExprMVar (some (mkConst ``Nat))
  let scrGoalTy ← g.withContext do
    mkAppOptM ``AutoExprOK #[some sE, some tyArgs[1]!, some tyArgs[5]!, some tyArgs[6]!,
      some tyArgs[7]!, some opWE, some tyArgs[11]!, some scrTy,
      some tyArgs[13]!, some scr, some scrU, some scrW]
  let scrMVar ← g.withContext do mkFreshExprSyntheticOpaqueMVar scrGoalTy
  stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves scrMVar.mvarId!
  return (scrMVar, scrU)

/-- Full-coverage 13-constructor + `Comp.renameM` `AutoOKAcc` walker handling `ret`, `bind`
(`ret`/`query`/`sample`/general `autoOKAcc_bind_val`), `ite` (with `.lt` path refinement and
`BoolAbs` dead-branch pruning), `caseOpt`, `caseSum`, `query`, `sample`, `iter`, `findM`, `anyM`,
`mapM`, `consumeFirstM`, `foldM`, and `renameM` natively (never dropping out to
`WalkerTactic.stepCompAcc`). -/
meta partial def stepSessCompAcc (H G hH hS hQ : Term) (dsimpHooks? dsimpJoin? : Option Syntax)
    (helpers : HelperTable) (leaves : IO.Ref (Array MVarId)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  if ← tryAssumptionHead g then return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  unless ty.isAppOf ``AutoOKAcc && ty.getAppArgs.size ≥ 15 do
    throwError "sess_absint_comp: expected `AutoOKAcc` goal, got{indentD (MessageData.ofGoal g)}"
  let args := ty.getAppArgs
  let cRaw := args[args.size - 4]!
  let uRaw := args[args.size - 3]!
  let c ← match ← unfoldOrApplyHelper helpers leaves g cRaw with
    | .inl gs =>
        for g' in gs do
          let ty' ← g'.withContext do instantiateMVars (← g'.getType)
          if ty'.cleanupAnnotations.isAppOf ``AutoOKAcc then
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves g'
          else if ty'.cleanupAnnotations.isAppOf ``AutoOK then
            let [g'Acc] ← g'.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
              throwError "sess_absint_comp: helper autoOK_of_acc"
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves g'Acc
          else if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
            let a' := ty'.cleanupAnnotations.getAppArgs
            if a'[a'.size - 2]!.isMVar then
              stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
            else
              stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
          else
            leaves.modify (·.push g')
        return
    | .inr c => pure c
  let applyRule (nm : Name) : MetaM (List MVarId) :=
    g.applyConst nm { newGoals := .nonDependentOnly }
  match c.getAppFn.constName? with
  | some ``ReductionDsl.Comp.ret =>
      let eRaw := c.getAppArgs.back!
      let e ← g.withContext do unfoldToCtorStop helpers.stopHeads eRaw
      let uUnf ← g.withContext do unfoldToCtorStop {} uRaw 8
      if e.getAppFn.constName? == some ``ReductionDsl.Expr.pair && uUnf.isAppOf ``Prod.mk then
        let [g1, g2, gPair, gW] ← applyRule ``autoOKAcc_ret_pair_check |
          throwError "sess_absint_comp: ret pair"
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g1
        stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g2
        solveSumWork leaves gPair
        solveSumWork leaves gW
      else
        let [ge, gLe, gW] ← applyRule ``autoOKAcc_ret | throwError "sess_absint_comp: ret"
        stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
        assignAbsValLeRhsIfMVar gLe
        leaves.modify (·.push gLe)
        solveSumWork leaves gW
  | some ``ReductionDsl.Comp.query =>
      setGoals [g]
      let fn ← g.withContext do elabTerm (← `(autoOKAcc_query_acc $G $hQ)) none
      let [ge, gDom, gOut, gWork, gCap, gLe, gW] ←
        g.apply fn { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: query"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gWork
      if let some gD ← dsimpGoalWith dsimpHooks? gDom then leaves.modify (·.push gD)
      if let some gC ← dsimpGoalWith dsimpHooks? gCap then leaves.modify (·.push gC)
      assignAbsValLeRhsIfMVar gLe
      leaves.modify (·.push gLe)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.sample =>
      setGoals [g]
      let fn ← g.withContext do elabTerm (← `(autoOKAcc_sample_acc $G $hS)) none
      let [ge, gCond, gOut, gWork, gCap, gLe, gW] ←
        g.apply fn { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: sample"
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      solveEqByDsimp dsimpHooks? gOut
      solveEqByDsimp dsimpHooks? gWork
      if let some gC ← dsimpGoalWith dsimpHooks? gCond then leaves.modify (·.push gC)
      if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then leaves.modify (·.push gCap')
      assignAbsValLeRhsIfMVar gLe
      leaves.modify (·.push gLe)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.bind =>
      let cArgs := c.getAppArgs
      let c1 ← g.withContext do unfoldToCtorStop helpers.stopHeads cArgs[cArgs.size - 2]!
      match c1.getAppFn.constName? with
      | some ``ReductionDsl.Comp.ret =>
          let [ge, gUsed, gk] ← applyRule ``autoOKAcc_bind_ret_acc |
            throwError "sess_absint_comp: bind ret"
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
      | some ``ReductionDsl.Comp.query =>
          setGoals [g]
          let fn ← g.withContext do elabTerm (← `(autoOKAcc_bind_query_acc $G $hQ)) none
          let [ge, gDom, gOut, gWork, gCap, gUsed, gCapLe, gk] ←
            g.apply fn { newGoals := .nonDependentOnly } |
            throwError "sess_absint_comp: bind query"
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
          solveEqByDsimp dsimpHooks? gOut
          solveEqByDsimp dsimpHooks? gWork
          if let some gDom' ← dsimpGoalWith dsimpHooks? gDom then leaves.modify (·.push gDom')
          if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then leaves.modify (·.push gCap')
          solveSumWork leaves gUsed
          leaves.modify (·.push gCapLe)
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
      | some ``ReductionDsl.Comp.sample =>
          setGoals [g]
          let fn ← g.withContext do elabTerm (← `(autoOKAcc_bind_sample_acc $G $hS)) none
          let [ge, gCond, gOut, gWork, gCap, gUsed, gCapLe, gk] ←
            g.apply fn { newGoals := .nonDependentOnly } |
            throwError "sess_absint_comp: bind sample"
          stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
          solveEqByDsimp dsimpHooks? gOut
          solveEqByDsimp dsimpHooks? gWork
          if let some gC ← dsimpGoalWith dsimpHooks? gCond then leaves.modify (·.push gC)
          if let some gCap' ← dsimpGoalWith dsimpHooks? gCap then leaves.modify (·.push gCap')
          solveSumWork leaves gUsed
          leaves.modify (·.push gCapLe)
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
      | _ =>
          -- General `bind c1 k`: use `autoOKAcc_bind_val` (zero `AbsVal.Caps` obligation!)
          let [gc1, gUsed, gCapLe, gk] ← applyRule ``autoOKAcc_bind_val |
            throwError "sess_absint_comp: bind"
          if !(← tryAssumptionHead gc1) then
            let c1Head := c1.getAppFn.constName?
            match ← tryHelperOn helpers c1Head leaves gc1 with
            | some gs =>
                for g' in gs do
                  let ty' ← g'.withContext do instantiateMVars (← g'.getType)
                  if ty'.cleanupAnnotations.isAppOf ``AutoOKAcc then
                    stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves g'
                  else if ty'.cleanupAnnotations.isAppOf ``AutoOK then
                    let [g'Acc] ← g'.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
                      throwError "sess_absint_comp: bind helper autoOK_of_acc"
                    stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves g'Acc
                  else if ty'.cleanupAnnotations.isAppOf ``AutoExprOK then
                    let a' := ty'.cleanupAnnotations.getAppArgs
                    if a'[a'.size - 2]!.isMVar then
                      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves g'
                    else
                      stepSessExprCheck H hH dsimpHooks? dsimpJoin? helpers leaves g'
                  else
                    leaves.modify (·.push g')
            | none =>
                let [gc1Acc] ← gc1.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
                  throwError "sess_absint_comp: bind c1 autoOK_of_acc"
                stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc1Acc
          solveSumWork leaves gUsed
          leaves.modify (·.push gCapLe)
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gk
  | some ``ReductionDsl.Comp.ite =>
      let cArgs := c.getAppArgs
      let bRaw := cArgs[cArgs.size - 3]!
      let b ← g.withContext do unfoldToCtorStop helpers.stopHeads bRaw
      let mut didRefine := false
      if b.getAppFn.constName? == some ``ReductionDsl.Expr.lt then
        let ltArgs := b.getAppArgs
        let lhs := ltArgs[ltArgs.size - 2]!
        let rhs ← g.withContext do unfoldToCtorStop {} ltArgs[ltArgs.size - 1]!
        if rhs.getAppFn.constName? == some ``ReductionDsl.Expr.nat &&
           (← g.withContext (isPathVarExpr lhs)) then
          let saved ← Tactic.saveState
          let extracted? : Option (MVarId × MVarId × MVarId × MVarId × MVarId) ← try
            let [gHex, gLhs, gFk, gUsed, gc, gd] ← applyRule ``autoOKAcc_ite_lt_nat_extract |
              pure none
            setGoals [gHex]
            evalTactic (← `(tactic| dsimp only [extractPathVar,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compFst,
              Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.PathProj.compSnd]; rfl))
            if (← gHex.isAssigned) && (← getMVars (mkMVar gHex)).isEmpty then
              pure (some (gLhs, gFk, gUsed, gc, gd))
            else
              pure none
          catch _ =>
            pure none
          match extracted? with
          | none => saved.restore
          | some (gLhs, gFk, gUsed, gc, gd) =>
              stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gLhs
              leaves.modify (·.push gFk)
              solveSumWork leaves gUsed
              let gc' ← do
                setGoals [gc]
                evalTactic (← `(tactic| dsimp only [
                  Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt,
                  Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsVal.refineNatLt]))
                getMainGoal
              stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc'
              stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
              didRefine := true
      if !didRefine then
        let boolTy := mkApp (mkConst ``Ty.bool) args[0]!
        let (bMVar, btMVar) ←
          synthSessCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args boolTy bRaw
        match ← g.withContext (inspectBoolTag btMVar) with
        | some ``BoolAbs.bot =>
            let pf ← g.withContext do mkAppM ``autoOKAcc_ite_bot #[bMVar]
            g.assign pf
        | some ``BoolAbs.tt =>
            let [gb, gUsed, gc] ← applyRule ``autoOKAcc_ite_tt_acc | throwError "sess_absint_comp: ite.tt"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc
        | some ``BoolAbs.ff =>
            let [gb, gUsed, gd] ← applyRule ``autoOKAcc_ite_ff_acc | throwError "sess_absint_comp: ite.ff"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
        | _ =>
            let [gb, gUsed, gc, gd] ← applyRule ``autoOKAcc_ite_acc | throwError "sess_absint_comp: ite"
            assignExact gb bMVar
            solveSumWork leaves gUsed
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gc
            stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gd
  | some ``ReductionDsl.Comp.caseOpt =>
      let cArgs := c.getAppArgs
      let optTy := mkApp2 (mkConst ``Ty.opt) args[0]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ←
        synthSessCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args optTy cArgs[cArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``OptTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKAcc_caseOpt_bot #[scrMVar]
          g.assign pf
      | some ``OptTag.none =>
          let [ge, gUsed, gn] ← applyRule ``autoOKAcc_caseOpt_none_acc |
            throwError "sess_absint_comp: caseOpt.none"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gn
      | some ``OptTag.some =>
          let [ge, gUsed, gs] ← applyRule ``autoOKAcc_caseOpt_some_acc |
            throwError "sess_absint_comp: caseOpt.some"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gs
      | _ =>
          let [ge, gUsed, gn, gs] ← applyRule ``autoOKAcc_caseOpt_acc |
            throwError "sess_absint_comp: caseOpt"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gn
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gs
  | some ``ReductionDsl.Comp.caseSum =>
      let cArgs := c.getAppArgs
      let sumTy := mkApp3 (mkConst ``Ty.sum) args[0]! cArgs[cArgs.size - 6]! cArgs[cArgs.size - 5]!
      let (scrMVar, scrU) ←
        synthSessCompScr H hH dsimpHooks? dsimpJoin? helpers leaves g args sumTy cArgs[cArgs.size - 3]!
      match ← g.withContext (inspectPairFirstTag scrU) with
      | some ``SumTag.bot =>
          let pf ← g.withContext do mkAppM ``autoOKAcc_caseSum_bot #[scrMVar]
          g.assign pf
      | some ``SumTag.inl =>
          let [ge, gUsed, gl] ← applyRule ``autoOKAcc_caseSum_inl_acc |
            throwError "sess_absint_comp: caseSum.inl"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gl
      | some ``SumTag.inr =>
          let [ge, gUsed, gr] ← applyRule ``autoOKAcc_caseSum_inr_acc |
            throwError "sess_absint_comp: caseSum.inr"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gr
      | _ =>
          let [ge, gUsed, gl, gr] ← applyRule ``autoOKAcc_caseSum_acc |
            throwError "sess_absint_comp: caseSum"
          assignExact ge scrMVar
          solveSumWork leaves gUsed
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gl
          stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gr
  | some ``ReductionDsl.Comp.iter =>
      let [gn, ge, gInit, gBody, gOut, gW] ← applyRule ``autoOKAcc_iter_const_acc |
        throwError "sess_absint_comp: iter"
      leaves.modify (·.push gn)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves ge
      let (ae?, inv?, u?) ← gOut.withContext do
        let tInit := (← instantiateMVars (← gInit.getType)).cleanupAnnotations
        let tOut := (← instantiateMVars (← gOut.getType)).cleanupAnnotations
        let ae? := if tInit.isAppOf ``AbsVal.Le && tInit.getAppArgs.size ≥ 6 then
          some tInit.getAppArgs[tInit.getAppArgs.size - 2]! else none
        let inv? := if tOut.isAppOf ``AbsVal.Le && tOut.getAppArgs.size ≥ 6 then
          some tOut.getAppArgs[tOut.getAppArgs.size - 2]!.cleanupAnnotations else none
        let u? := if tOut.isAppOf ``AbsVal.Le && tOut.getAppArgs.size ≥ 6 then
          some tOut.getAppArgs[tOut.getAppArgs.size - 1]!.cleanupAnnotations else none
        return (ae?, inv?, u?)
      let walkBody : TacticM Unit := do
        let [gBodyAcc] ← gBody.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
          throwError "sess_absint_comp: iter autoOK_of_acc"
        stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gBodyAcc
      match inv?, u?, ae? with
      | some (.mvar invId), some uE, some aeE =>
          let invE := mkMVar invId
          if !(← invId.isAssigned) then
            if !uE.isMVar then
              let savedInv ← saveState
              let savedLeaves ← leaves.get
              try
                let _ ← gOut.withContext do isDefEq invE uE
                walkBody
              catch _ =>
                restoreState savedInv
                leaves.set savedLeaves
                let _ ← gInit.withContext do isDefEq invE aeE
                walkBody
            else
              let _ ← gInit.withContext do isDefEq invE aeE
              let _ ← gOut.withContext do isDefEq uE aeE
              walkBody
          else
            walkBody
      | _, _, _ => walkBody
      leaves.modify (·.push gInit)
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.findM =>
      let [gK, gl, gp, gOut, gW] ← applyRule ``autoOKAcc_findM_acc |
        throwError "sess_absint_comp: findM"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      assignBoolAbsTargetTop gp
      let [gpAcc] ← gp.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: findM"
      stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gpAcc
      assignAbsValLeRhsIfMVar gOut
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.anyM =>
      let [gK, gl, gp, gOut, gW] ← applyRule ``autoOKAcc_anyM_acc |
        throwError "sess_absint_comp: anyM"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      assignBoolAbsTargetTop gp
      let [gpAcc] ← gp.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: anyM"
      stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gpAcc
      assignAbsValLeRhsIfMVar gOut
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.mapM =>
      let [gK, gl, gf, gOut, gW] ← applyRule ``autoOKAcc_mapM_acc |
        throwError "sess_absint_comp: mapM"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      -- If outer `U` is concrete `(L_out, U_elem)`, check `gf` against `U_elem` when `?au` is MVar
      gOut.withContext do
        let tOut := (← instantiateMVars (← gOut.getType)).cleanupAnnotations
        if tOut.isAppOf ``AbsVal.Le && tOut.getAppArgs.size == 6 then
          let lhsOut := tOut.getAppArgs[4]!.cleanupAnnotations
          let rhsOut ← unfoldToCtorStop {} tOut.getAppArgs[5]!.cleanupAnnotations 8
          if lhsOut.isAppOf ``Prod.mk && lhsOut.getAppArgs.size ≥ 4 &&
             rhsOut.isAppOf ``Prod.mk && rhsOut.getAppArgs.size ≥ 4 then
            let auMVar := lhsOut.getAppArgs[3]!.cleanupAnnotations
            let uElem := rhsOut.getAppArgs[3]!
            if let .mvar auId := auMVar then
              if !(← auId.isAssigned) && !uElem.cleanupAnnotations.isMVar then
                let _ ← isDefEq auMVar uElem
      let [gfAcc] ← gf.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: mapM"
      stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gfAcc
      assignAbsValLeRhsIfMVar gOut
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.consumeFirstM =>
      let [gK, gl, gp, gmk, gLeMk, gOut, gW] ← applyRule ``autoOKAcc_consumeFirstM_acc |
        throwError "sess_absint_comp: consumeFirstM"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      assignBoolAbsTargetTop gp
      let [gpAcc] ← gp.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: consumeFirstM"
      stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gpAcc
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gmk
      leaves.modify (·.push gLeMk)
      assignAbsValLeRhsIfMVar gOut
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.foldM =>
      let [gK, gl, gz, gzLe, gf, gOut, gW] ← applyRule ``autoOKAcc_foldM_const_acc |
        throwError "sess_absint_comp: foldM"
      leaves.modify (·.push gK)
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gl
      stepSessExprSynth H hH dsimpHooks? dsimpJoin? helpers leaves gz
      let (az?, inv?, u?) ← gOut.withContext do
        let tInit := (← instantiateMVars (← gzLe.getType)).cleanupAnnotations
        let tOut := (← instantiateMVars (← gOut.getType)).cleanupAnnotations
        let az? := if tInit.isAppOf ``AbsVal.Le && tInit.getAppArgs.size ≥ 6 then
          some tInit.getAppArgs[tInit.getAppArgs.size - 2]! else none
        let inv? := if tOut.isAppOf ``AbsVal.Le && tOut.getAppArgs.size ≥ 6 then
          some tOut.getAppArgs[tOut.getAppArgs.size - 2]!.cleanupAnnotations else none
        let u? := if tOut.isAppOf ``AbsVal.Le && tOut.getAppArgs.size ≥ 6 then
          some tOut.getAppArgs[tOut.getAppArgs.size - 1]!.cleanupAnnotations else none
        return (az?, inv?, u?)
      let walkStep : TacticM Unit := do
        let [gfAcc] ← gf.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
          throwError "sess_absint_comp: foldM autoOK_of_acc"
        stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves gfAcc
      match inv?, u?, az? with
      | some (.mvar invId), some uE, some azE =>
          let invE := mkMVar invId
          if !(← invId.isAssigned) then
            if !uE.isMVar then
              let savedInv ← saveState
              let savedLeaves ← leaves.get
              try
                let _ ← gOut.withContext do isDefEq invE uE
                walkStep
              catch _ =>
                restoreState savedInv
                leaves.set savedLeaves
                let _ ← gzLe.withContext do isDefEq invE azE
                walkStep
            else
              let _ ← gzLe.withContext do isDefEq invE azE
              let _ ← gOut.withContext do isDefEq uE azE
              walkStep
          else
            walkStep
      | _, _, _ => walkStep
      leaves.modify (·.push gzLe)
      leaves.modify (·.push gOut)
      solveSumWork leaves gW
  | some ``ReductionDsl.Comp.renameM =>
      let [gXi, hc] ← applyRule ``autoOKAcc_renameM | throwError "sess_absint_comp: renameM"
      leaves.modify (·.push gXi)
      stepSessCompAcc H G hH hS hQ dsimpHooks? dsimpJoin? helpers leaves hc
  | _ =>
      throwError "sess_absint_comp: unsupported Comp head `{c.getAppFn}` in{indentD (MessageData.ofGoal g)}"

/-! ## §5. Generic Proof-Producing Hoare & Lifted-AST Walker (`sess_sok_walk`) -/

/-- Extract the AST term inside a Hoare-style goal (`SessOK`, `ShapeOK`, `ShapeOKAcc`,
`SubstSrcOK`, `CompQFitOK`, `GPostOK`, etc.) by finding the first argument whose type is
`Comp ...` or `Expr ...`, and stripping outer lifted-pipeline wrappers (`liftSessReC`,
`liftSessReE`, `liftReC`, `liftReE`, etc.) to expose the source AST! -/
meta def extractHoareAst? (ty : Expr) : MetaM (Option (Expr × Bool)) := do
  let ty := ty.cleanupAnnotations
  let args := ty.getAppArgs
  for arg in args do
    let argTy ← try instantiateMVars (← inferType arg) catch _ => continue
    let argTyC := argTy.cleanupAnnotations
    if argTyC.isAppOf ``ReductionDsl.Comp then
      -- Check if `arg` is a lifted wrapper `wrapper ... innerAst`
      let aC := arg.cleanupAnnotations
      let aArgs := aC.getAppArgs
      if aArgs.size ≥ 1 then
        let lastArg := aArgs.back!.cleanupAnnotations
        let lastTy ← try instantiateMVars (← inferType lastArg) catch _ => pure argTyC
        let lastTyC := lastTy.cleanupAnnotations
        if lastTyC.isAppOf ``ReductionDsl.Expr then
          return some (lastArg, true) -- lifted Expr!
        if lastTyC.isAppOf ``ReductionDsl.Comp then
          return some (lastArg, false) -- lifted Comp!
      return some (arg, false)
  return none

/-- Indexed rule table for `sess_sok_walk`: maps AST constructor/helper head names to candidate
combinator proof terms. -/
structure HoareRuleTable where
  stopHeads : NameSet := {}
  /-- Rules indexed by exact AST head constant name (`Option.none` = wildcard fallback). -/
  entries : Array (Option Name × Expr) := #[]
  /-- Optional consequence/weakening combinator (e.g. `SessOK.conseq`, `ShapeOK.conseq`). -/
  conseqRule? : Option Expr := none
  /-- Optional pure-expression fast-path rule (e.g. `sessOK_liftSessReE_noOpArithCons`). -/
  pureRule? : Option Expr := none

/-- Build a `HoareRuleTable` from user-supplied terms in `g`'s local context. -/
meta def buildHoareRuleTable (g : MVarId) (terms : Array Term) (conseqTerm? pureTerm? : Option Term) :
    TacticM HoareRuleTable := do
  let mut stopHeads : NameSet := {}
  let mut entries : Array (Option Name × Expr) := #[]
  for t in terms do
    let e ← g.withContext do elabTerm t none
    let ty ← g.withContext do instantiateMVars (← inferType e)
    let body := peelBindersNoUnfold ty
    let head? ← g.withContext do
      match ← extractHoareAst? body with
      | some (ast, _) =>
          let fn := ast.cleanupAnnotations.getAppFn.cleanupAnnotations
          pure fn.constName?
      | none => pure none
    if let some n := head? then
      stopHeads := stopHeads.insert n
    entries := entries.push (head?, e)
  let conseqRule? ← match conseqTerm? with
    | some t => some <$> (g.withContext do elabTerm t none)
    | none => pure none
  let pureRule? ← match pureTerm? with
    | some t => some <$> (g.withContext do elabTerm t none)
    | none => pure none
  return { stopHeads, entries, conseqRule?, pureRule? }

/-- If a side goal is a consequence-identity goal `∀ ρ, P ρ → ?P' ρ` or
`∀ ρ y, P ρ → ?Q' ρ y → Q ρ y` whose target metavariable (`?P'` or `?Q'`) is still unassigned,
close it immediately by identity (`fun _ hp => hp` or `fun _ _ _ hq => hq`) so the inner Hoare
subgoals see the concrete precondition / postcondition! -/
meta def tryCloseUnassignedConseqId (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let body := peelBindersNoUnfold ty
  -- Check `∀ ρ, P ρ → ?P' ρ`
  if body.getAppFn.isMVar then
    let saved ← saveState
    try
      setGoals [g]
      evalTactic (← `(tactic| exact fun _ hp => hp))
      if (← getGoals).isEmpty then return true
      restoreState saved
    catch _ => restoreState saved
  -- Check `∀ ρ y, P ρ → ?Q' ρ y → Q ρ y`
  let saved2 ← saveState
  try
    let isQId ← g.withContext do
      forallTelescopeReducing ty fun xs _ => do
        if xs.size == 4 then
          let hqTy ← instantiateMVars (← inferType xs[3]!)
          return hqTy.cleanupAnnotations.getAppFn.isMVar
        return false
    if isQId then
      setGoals [g]
      evalTactic (← `(tactic| exact fun _ _ _ hq => hq))
      if (← getGoals).isEmpty then return true
    restoreState saved2
  catch _ => restoreState saved2
  return false

/-- Forward `Sat`-shape synthesis when a pure-expression side goal has an unassigned postcondition
metavariable `?Q : Env Γ → t.denote → Prop`: inspects `e.eval ρ` after peeling `Env.cons`, finds
the matching `Sat` / predicate from `P ρ`, assigns `?Q`, and closes the goal! -/
meta def trySynthPurePostMVar (unfoldIds : Array Ident) (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let ty ← g.withContext do instantiateMVars (← g.getType)
  -- Expect `∀ ρ, P ρ → EnvFitsW ... ρ → ?Q ρ (e.eval ρ)` where `?Q` is an unassigned mvar
  let mvarInfo? ← g.withContext do
    forallTelescopeReducing ty fun xs body => do
      let bC := body.cleanupAnnotations
      if xs.size ≥ 3 && bC.getAppFn.isMVar && bC.getAppArgs.size == 2 then
        let qMVar := bC.getAppFn.mvarId!
        if !(← qMVar.isAssigned) then
          return some (qMVar, xs[0]!, bC.getAppArgs[1]!)
      return none
  let some (qMVar, _, _) := mvarInfo? | return false
  let saved ← saveState
  try
    -- Peek at `e.eval ρ` inside a copy of `g` with `Env.cons` peeled & simplified
    let (_, g1) ← g.intros
    let g2 ← peelAllEnvVars g1
    let g3 ← dsimpEnvAndUnfolds unfoldIds g2
    let ty3 ← g3.withContext do instantiateMVars (← g3.getType)
    let vE := ty3.cleanupAnnotations.getAppArgs.back!.cleanupAnnotations
    let vTy ← g3.withContext do instantiateMVars (← inferType vE)
    let hyps ← collectFlatHyps g3
    -- Build candidate `Q := fun _ x => ...`
    let qCand? : Option Expr ← g3.withContext do
      if vTy.isConstOf ``Bool || vTy.isConstOf ``Unit || vTy.isConstOf ``PUnit then
        return some (← withLocalDeclD `ρ (← inferType (← mkFreshExprMVar none)) fun _ => pure (mkConst ``True))
      -- 1. Try projecting a `Sat` hyp onto `vE`
      let (vRoot, vPath) := decomposeProdProj vE
      for (hpf, hty) in hyps do
        if hty.isAppOf ``Sat && hty.getAppArgs.size == 5 then
          let (hRoot, hPath) := decomposeProdProj hty.getAppArgs[4]!
          let rootEq ←
            if hRoot == vRoot then pure true
            else withTransparency .reducible (isDefEq hRoot vRoot)
          if rootEq && hPath.size ≤ vPath.size && hPath == vPath[:hPath.size].toArray then
            let remPath := vPath[hPath.size:].toArray
            if let some (_, curTy, curShp) ←
                (try projectSatProof hpf hty.getAppArgs[2]! hty.getAppArgs[3]! remPath catch _ => pure none) then
              -- Check `curShp` does not mention local peeled fvars (only outer params!)
              let encE := hty.getAppArgs[1]!
              let satFn ← mkAppM ``Sat #[encE, curTy, curShp]
              return some satFn
      return none
    restoreState saved
    -- Assign `?Q` cleanly in the outer context of `qMVar`
    let qTy ← qMVar.getType
    let assigned ← qMVar.withContext do
      forallTelescopeReducing qTy fun qxs _ => do
        if qxs.size == 2 then
          match qCand? with
          | some satFn =>
              if satFn.isAppOf ``Sat then
                try
                  let body ← mkAppM' satFn #[qxs[1]!]
                  if ← isTypeCorrect body then
                    let lam ← mkLambdaFVars qxs body
                    if ← isDefEq (← inferType lam) qTy then
                      qMVar.assign lam
                      return true
                catch _ => pure ()
              let lam ← mkLambdaFVars qxs (mkConst ``True)
              if ← isDefEq (← inferType lam) qTy then
                qMVar.assign lam
                return true
              return false
          | none =>
              let lam ← mkLambdaFVars qxs (mkConst ``True)
              if ← isDefEq (← inferType lam) qTy then
                qMVar.assign lam
                return true
              return false
        return false
    if assigned then
      if ← runSessSatProj unfoldIds g then return true
      restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Try to close a non-Hoare side goal (work bound, `Sat` projection, `exprFitsW`, `Fits`, `qFree`,
`rfl`, `trivial`, or optional user `leaf` tactic). Returns `true` iff completely closed. -/
meta def tryCloseSideGoal (unfoldIds : Array Ident) (leafTac? : Option Syntax)
    (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro); return true
  if ← tryAssumptionHead g then return true
  -- Reflexivity (`qFree ... = true`, `noOpB ... = true`, etc.)
  if ty.isEq then
    let saved ← saveState
    try g.refl; return true catch _ => restoreState saved
  -- Work / `Fits` arithmetic
  if ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``Fits then
    let savedW ← saveState
    try
      if ← solveWorkArith g then return true
      restoreState savedW
    catch _ => restoreState savedW
  -- `Shp.Le`
  if ty.isAppOf ``Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le then
    let savedS ← saveState
    try
      if ← solveShpLe g then return true
      restoreState savedS
    catch _ => restoreState savedS
  -- `exprFitsW`
  if ty.isAppOf ``exprFitsW then
    let savedF ← saveState
    try
      if ← stepExprFits unfoldIds {} g then return true
      restoreState savedF
    catch _ => restoreState savedF
  -- Forward synthesis if `?Q` is unassigned in `∀ ρ, P ρ → EnvFitsW ... ρ → ?Q ρ (e.eval ρ)`
  let savedP ← saveState
  try
    if ← trySynthPurePostMVar unfoldIds g then return true
    restoreState savedP
  catch _ => restoreState savedP
  -- `Sat` / `∀ ρ, P ρ → ...` projection
  let saved ← saveState
  try
    if ← runSessSatProj unfoldIds g then return true
    restoreState saved
  catch _ => restoreState saved
  -- User-supplied leaf tactic
  if let some tac := leafTac? then
    let saved2 ← saveState
    try
      setGoals [g]
      evalTactic tac
      if (← getGoals).isEmpty then return true
      restoreState saved2
    catch _ => restoreState saved2
  return false

/-- Recursive Hoare / lifted-AST proof walker. Unfolds macros in `unfoldIds` (stopping at
registered rule/lemma heads), tries exact head-matched rules first (wrapping with smart `conseq`
when work/postcondition differ), tries the `pure` fast-path on `noOpB` expressions (with automatic
forward `?Q`/`?B` synthesis), and leaves any genuine domain-specific obligations cleanly! -/
meta partial def stepHoareWalk (rt : HoareRuleTable) (unfoldIds : Array Ident)
    (leafTac? : Option Syntax) (residuals : IO.Ref (Array MVarId))
    (g : MVarId) (depth : Nat := 64) : TacticM Unit := do
  if ← g.isAssigned then return
  if depth == 0 then
    residuals.modify (·.push g); return
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let astInfo? ← g.withContext do extractHoareAst? ty
  -- Not a Hoare goal: try closing as a side goal
  let some (astRaw, isExpr) := astInfo? | do
    if !(← tryCloseSideGoal unfoldIds leafTac? g) then
      residuals.modify (·.push g)
    return
  -- 1. Try direct assumption (e.g. `hst`, `hq`, `hf8` already in context!)
  if ← tryAssumptionHead g then return
  -- Helper: try closing any unassigned work-bound mvar `B` at the end of a Hoare goal with `0`
  let tryAssignZeroWork (curG : MVarId) : MetaM Unit := do
    let t ← curG.withContext do instantiateMVars (← curG.getType)
    let args := t.cleanupAnnotations.getAppArgs
    if !args.isEmpty then
      let last := args.back!.cleanupAnnotations
      if let .mvar lastId := last then
        if !(← lastId.isAssigned) then
          let lastTy ← curG.withContext do inferType last
          if lastTy.isConstOf ``Nat then
            lastId.assign (mkNatLit 0)
  -- 2. Inspect AST head (unfolding non-stophead definitions if needed)
  let astHeadRaw := astRaw.cleanupAnnotations.getAppFn.cleanupAnnotations.constName?
  let tryApplyEntries (head? : Option Name) (curG : MVarId) : TacticM Bool := do
    for (rHead?, rExpr) in rt.entries do
      if rHead? == head? || rHead?.isNone then
        let saved ← saveState
        try
          let subgs ← curG.apply rExpr { newGoals := .nonDependentOnly }
          for sg in subgs do
            stepHoareWalk rt unfoldIds leafTac? residuals sg (depth - 1)
          return true
        catch _ => restoreState saved
        -- If direct apply failed because work/postcondition differs, try via smart `conseq`!
        if let some conseqE := rt.conseqRule? then
          let saved2 ← saveState
          try
            let conseqGs ← curG.apply conseqE { newGoals := .nonDependentOnly }
            if !conseqGs.isEmpty then
              let innerG := conseqGs.head!
              let tailGs := conseqGs.tail!
              let innerSubgs ← innerG.apply rExpr { newGoals := .nonDependentOnly }
              -- Unify unassigned `?P_inner`/`?Q_inner` by identity BEFORE walking `innerSubgs`!
              let mut remTail : List MVarId := []
              for cg in tailGs do
                if !(← tryCloseUnassignedConseqId cg) then
                  remTail := remTail ++ [cg]
              for sg in innerSubgs do
                stepHoareWalk rt unfoldIds leafTac? residuals sg (depth - 1)
              for cg in remTail do
                if !(← tryCloseSideGoal unfoldIds leafTac? cg) then
                  residuals.modify (·.push cg)
              return true
            restoreState saved2
          catch _ => restoreState saved2
    return false
  if astHeadRaw.isSome then
    if ← tryApplyEntries astHeadRaw g then return
  -- If `astRaw` is `Comp.ret e`, also try rules matching `e`'s head (since `liftSessReC (.ret e) = liftSessReE e`)!
  let mut effectiveIsExpr := isExpr
  if !isExpr && astHeadRaw == some ``ReductionDsl.Comp.ret then
    let rArgs := astRaw.cleanupAnnotations.getAppArgs
    if !rArgs.isEmpty then
      effectiveIsExpr := true
      let innerHead := rArgs.back!.cleanupAnnotations.getAppFn.cleanupAnnotations.constName?
      if innerHead.isSome then
        if ← tryApplyEntries innerHead g then return
  -- 3. If it's an `Expr` (or `Comp.ret e`), try the `pure` fast-path if provided
  if effectiveIsExpr then
    if let some pureE := rt.pureRule? then
      let saved ← saveState
      try
        tryAssignZeroWork g
        let subgs ← g.apply pureE { newGoals := .nonDependentOnly }
        let mut allClosed := true
        for sg in subgs do
          if !(← tryCloseSideGoal unfoldIds leafTac? sg) then
            allClosed := false
            break
        if allClosed then return
        restoreState saved
      catch _ => restoreState saved
  -- 4. Unfold definitions in `unfoldIds` at the goal if present, then retry
  if !unfoldIds.isEmpty then
    let saved ← saveState
    setGoals [g]
    try
      for uid in unfoldIds do
        try evalTactic (← `(tactic| dsimp only [$uid:ident])) catch _ => pure ()
      let gs ← getGoals
      if let some g' := gs.head? then
        let ty' ← g'.withContext do instantiateMVars (← g'.getType)
        if ty' != ty then
          stepHoareWalk rt unfoldIds leafTac? residuals g' (depth - 1)
          return
      restoreState saved
    catch _ => restoreState saved
  -- 5. Unfold AST head one constructor step (if not a stopHead)
  let astCtor ← g.withContext do unfoldToCtorStop rt.stopHeads astRaw 8
  let astHeadCtor := astCtor.cleanupAnnotations.getAppFn.cleanupAnnotations.constName?
  if astHeadCtor != astHeadRaw && astHeadCtor.isSome then
    if ← tryApplyEntries astHeadCtor g then return
  -- Leave cleanly as residual subgoal
  residuals.modify (·.push g)

/-! ## §6. User-Facing Tactic Commands -/

declare_syntax_cat sessUnfoldArg
syntax "unfold:=[" ident,* "]" : sessUnfoldArg
declare_syntax_cat sessLemmasArg
syntax "lemmas:=[" term,* "]" : sessLemmasArg
declare_syntax_cat sessConseqArg
syntax "conseq:=" term : sessConseqArg
declare_syntax_cat sessPureArg
syntax "pure:=" term : sessPureArg
declare_syntax_cat sessLeafArg
syntax "leaf:=" tacticSeq : sessLeafArg

/-- Large-constant-safe work-bound & `Fits w _` arithmetic solver. -/
elab (name := sessWorkArithTac) "sess_work_arith" : tactic => do
  let g ← getMainGoal
  if ← solveWorkArith g then
    setGoals []
  else
    throwError "sess_work_arith: failed to close{indentD (MessageData.ofGoal g)}"

/-- Introduce environment binders, peel all concrete `Env.cons` layers, and simplify `envHd` /
`envTl` / `Env.get` / `Expr.eval` + optional `unfold:=[...]` across all hypotheses and goal. -/
elab (name := sessEnvPeelTac)
    "sess_env_peel" uArg:optional(sessUnfoldArg) : tactic => do
  let g ← getMainGoal
  let unfoldIds : Array Ident := match uArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let mut cur := g
  let ty0 ← cur.withContext do instantiateMVars (← cur.getType)
  if ty0.isForall then
    let (_, cur') ← cur.intros
    cur := cur'
  cur ← dsimpUserUnfolds unfoldIds cur
  cur ← peelAllEnvVars cur
  cur ← dsimpEnvAndUnfolds unfoldIds cur
  setGoals [cur]

/-- Environment-peeling + `NatRange.Sat` / `Shp.Le` / `And` projection & monotonicity solver. -/
elab (name := sessSatProjTac)
    "sess_sat_proj" uArg:optional(sessUnfoldArg) : tactic => do
  let g ← getMainGoal
  let unfoldIds : Array Ident := match uArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  if !(← runSessSatProj unfoldIds g) then
    let rem ← getGoals
    throwError "sess_sat_proj: could not close{indentD (MessageData.ofGoal (rem.headD g))}"

/-- Structural `exprFitsW` solver with `noGrowNatB` O(1) fast-path and helper dispatch. -/
elab (name := sessExprFitsTac)
    "sess_expr_fits" uArg:optional(sessUnfoldArg) lArg:optional(sessLemmasArg) : tactic => do
  let g ← getMainGoal
  let unfoldIds : Array Ident := match uArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTable g lemTerms
  if ← stepExprFits unfoldIds helpers g then
    setGoals []
  else
    throwError "sess_expr_fits: could not close{indentD (MessageData.ofGoal g)}"

/-- Upgraded full-coverage 37-`Expr` (+ `renameM`) `AutoExprOK` proof-producing walker. -/
elab (name := sessAbsintExprTac)
    "sess_absint_expr " H:term:max hH:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic => do
  let g0 ← getMainGoal
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let baseRaw? := bArg.map (fun s => s.raw.getArg 1)
  let leafRaw? := leafArg.map (fun s => s.raw.getArg 1)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTable g0 lemTerms
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepSessExprCheck H hH hooksRaw? joinRaw? helpers leaves g0
  for leaf in (← leaves.get) do
    if !(← solveWorkArith leaf) then
      solveAbsLeaf baseRaw? leafRaw? leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "sess_absint_expr: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

/-- Upgraded full-coverage 13-`Comp` (+ `renameM`) `AutoOK` / `AutoOKAcc` proof-producing walker. -/
elab (name := sessAbsintCompTac)
    "sess_absint_comp " H:term:max G:term:max hH:term:max hS:term:max hQ:term:max
    hArg:optional(absintHooksArg) jArg:optional(absintJoinArg)
    bArg:optional(absintBaseArg) lArg:optional(absintLemmasArg)
    leafArg:optional(absintLeafArg) : tactic => do
  let g0 ← getMainGoal
  let g0 ← do
    let tyRaw ← g0.withContext do instantiateMVars (← g0.getType)
    if tyRaw.cleanupAnnotations.isLet then
      let tyZ ← g0.withContext do zetaReduce tyRaw
      g0.change tyZ
    else
      pure g0
  let ty0 ← g0.withContext do instantiateMVars (← g0.getType)
  let gAcc ←
    if ty0.cleanupAnnotations.isAppOf ``AutoOKAcc then
      pure g0
    else
      let [gA] ← g0.applyConst ``autoOK_of_acc { newGoals := .nonDependentOnly } |
        throwError "sess_absint_comp: expected `AutoOK` or `AutoOKAcc` goal"
      pure gA
  let hooksRaw? := hArg.map (fun s => s.raw.getArg 1)
  let joinRaw? := jArg.map (fun s => s.raw.getArg 1)
  let baseRaw? := bArg.map (fun s => s.raw.getArg 1)
  let leafRaw? := leafArg.map (fun s => s.raw.getArg 1)
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let helpers ← buildHelperTable gAcc lemTerms
  let leaves ← IO.mkRef (#[] : Array MVarId)
  stepSessCompAcc H G hH hS hQ hooksRaw? joinRaw? helpers leaves gAcc
  for leaf in (← leaves.get) do
    if !(← solveWorkArith leaf) then
      solveAbsLeaf baseRaw? leafRaw? leaf
  let leftover ← getMVars (mkMVar g0)
  if !leftover.isEmpty then
    throwError "sess_absint_comp: {leftover.size} unassigned metavariable(s); first:{indentD (MessageData.ofGoal leftover[0]!)}"
  setGoals []

/-- Generic proof-producing Hoare & lifted-AST walker (`ShapeOK`, `SessOK`, `liftSessReE`,
`liftSessReC`, `liftReE`, `liftReC`, `SubstSrcOK`, `CompQFitOK`, `GPostOK`). Leaves only
genuine domain-specific obligations that cannot be closed by `sess_work_arith` / `sess_sat_proj` /
`sess_expr_fits` / `leaf:=...`. -/
elab (name := sessSokWalkTac)
    "sess_sok_walk" uArg:optional(sessUnfoldArg) lArg:optional(sessLemmasArg)
    cArg:optional(sessConseqArg) pArg:optional(sessPureArg)
    leafArg:optional(sessLeafArg) : tactic => do
  let g0 ← getMainGoal
  let unfoldIds : Array Ident := match uArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let lemTerms : Array Term := match lArg with
    | some s => (s.raw.getArg 1).getSepArgs.map (⟨·⟩)
    | none => #[]
  let conseqTerm? : Option Term := cArg.map (fun s => ⟨s.raw.getArg 1⟩)
  let pureTerm? : Option Term := pArg.map (fun s => ⟨s.raw.getArg 1⟩)
  let leafTac? := leafArg.map (fun s => s.raw.getArg 1)
  let rt ← buildHoareRuleTable g0 lemTerms conseqTerm? pureTerm?
  let residuals ← IO.mkRef (#[] : Array MVarId)
  stepHoareWalk rt unfoldIds leafTac? residuals g0
  let rem ← residuals.get
  let mut openRem : List MVarId := []
  for r in rem do
    if !(← r.isAssigned) then
      openRem := openRem ++ [r]
  setGoals openRem

/-- 1-line structural induction solver for 32-constructor `ReductionDsl.Expr` or 13-constructor
`ReductionDsl.Comp` homomorphisms, bounds, `renameM`, `liftStaticE/C`, `noOp`, `qFree`, etc.
Pass the recursive definitions to unfold inside `[...]`. -/
syntax "sess_ast_ind" Lean.Parser.Tactic.elimTarget "with" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sess_ast_ind $x with [$lemmas,*]) =>
    `(tactic| (
      induction $x <;>
      simp only [$lemmas,*, Bool.and_eq_true, and_imp, Nat.add_assoc, Nat.add_zero, Nat.zero_add] at * <;>
      (try first
        | rfl
        | trivial
        | assumption
        | omega
        | (repeat' constructor <;> first | trivial | assumption | omega)
        | simp_all only [Bool.and_eq_true])))

/-! ## §7. Private Smoke & Rollback Regression Tests -/

section RegressionTests

open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)

/-- Smoke test 1: nested Session `Expr` constructors (`mulK`, `divK`, `modK`) inside standard
`letE` and `pair` stay inside the Session walker without dropping back to `WalkerTactic`. -/
private theorem test_sess_absint_expr_nested_mulK_in_letE_pair
    {S : Sig} {O : Ops S} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}
    (_H : OpAbsHooks O B) (_hH : _H.Sound w opW) (hw : 64 ≤ w) :
    AutoExprOK w enc B opW (.cons (⟨10, false⟩ : NatAbs) .nil)
      (Expr.letE (.mulK 2 .v0) (.pair (.divK 2 .v0) (.modK 3 .v0)) : Expr O [.nat] (.prod .nat .nat))
      (⟨20, false⟩, ⟨20, false⟩) 0 := by
  sess_absint_expr _H _hH leaf:= omega

/-- Smoke test 2: `foldrB` nested inside `letE` with `mulK` / `divK` inside the fold body, plus
`appendL` and `mapB`. -/
private theorem test_sess_absint_expr_foldrB_appendL_mapB
    {S : Sig} {O : Ops S} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}
    (_H : OpAbsHooks O B) (_hH : _H.Sound w opW) (hw : 64 ≤ w) :
    AutoExprOK w enc B opW (.cons (4, (⟨10, false⟩ : NatAbs)) .nil)
      (Expr.letE
        (.appendL 6 (.mapB 4 .v0 (.divK 2 .v0)) .v0)
        (.foldrB 6 .v0 (.nat 0) (.divK 2 (.mulK 2 .v0))) :
        Expr O [.list .nat] .nat)
      ⟨20, false⟩ 0 := by
  sess_absint_expr _H _hH leaf:= omega

/-- Smoke test 3: nested Session `Comp.iter` inside `Comp.ite` (with `.lt` path refinement) and
Session `divK`/`modK` expressions inside `Comp.ret`. -/
private theorem test_sess_absint_comp_iter_in_ite
    {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (_H : OpAbsHooks O B) (_G : IfAbsHooks I B)
    (_hH : _H.Sound w W.f) (_hS : _G.SmpSound w W.s) (_hQ : _G.QuerySound w A Q W.q)
    (hw : 64 ≤ w) :
    AutoOK w enc B A Q W (.cons (⟨100, false⟩ : NatAbs) .nil)
      (Comp.ite (.lt .v0 (.nat 5))
        (.iter 3 .v0 (.ret (.divK 2 .v0)))
        (.ret (.modK 4 .v0)) : Comp O I [.nat] .nat)
      ⟨100, false⟩ 0 := by
  sess_absint_comp _H _G _hH _hS _hQ

/-- Smoke test 4: nested Session `Comp.foldM` inside `Comp.bind` with `mulK` / `divK` inside both
the fold step and the bind continuation. -/
private theorem test_sess_absint_comp_foldM_in_bind
    {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (_H : OpAbsHooks O B) (_G : IfAbsHooks I B)
    (_hH : _H.Sound w W.f) (_hS : _G.SmpSound w W.s) (_hQ : _G.QuerySound w A Q W.q)
    (hw : 64 ≤ w) :
    AutoOK w enc B A Q W (.cons (4, (⟨10, true⟩ : NatAbs)) .nil)
      (Comp.bind
        (.foldM 4 .v0 (.nat 10) (.ret (.divK 2 .v0)))
        (.ret (.mulK 2 .v0)) : Comp O I [.list .nat] .nat)
      ⟨20, false⟩ 0 := by
  sess_absint_comp _H _G _hH _hS _hQ leaf:= omega

/-- Local assertion tactics verifying that failing closers leave the main goal completely
unassigned (clean `saveState`/`restoreState` rollback). -/
local elab "assert_rollback_work_arith" : tactic => do
  let g ← getMainGoal
  let ok ← solveWorkArith g
  if ok then throwError "assert_rollback_work_arith: expected solveWorkArith to fail"
  if ← g.isAssigned then
    throwError "assert_rollback_work_arith: solveWorkArith mutated goal without rollback"

local elab "assert_rollback_expr_fits" : tactic => do
  let g ← getMainGoal
  let ok ← stepExprFits #[] {} g
  if ok then throwError "assert_rollback_expr_fits: expected stepExprFits to fail"
  if ← g.isAssigned then
    throwError "assert_rollback_expr_fits: stepExprFits mutated goal without rollback"

local elab "assert_rollback_side_goal" : tactic => do
  let g ← getMainGoal
  let ok ← tryCloseSideGoal #[] none g
  if ok then throwError "assert_rollback_side_goal: expected tryCloseSideGoal to fail"
  if ← g.isAssigned then
    throwError "assert_rollback_side_goal: tryCloseSideGoal mutated goal without rollback"

/-- Rollback regression 1: failing `0 + max a b ≤ c` leaves goal unassigned in both
`solveWorkArith` (`stripZeroAddLhs` + `Nat.max_le`) and `tryCloseSideGoal`. -/
private theorem test_rollback_max_le (P : Prop) (a b c : Nat)
    (h : P → 0 + max a b ≤ c) (hp : P) : 0 + max a b ≤ c := by
  assert_rollback_work_arith
  assert_rollback_side_goal
  exact h hp

/-- Rollback regression 2: failing `stepExprFits` (`.nat` and compound `.add` arms) and
`tryCloseSideGoal` leave the `exprFitsW` goal unassigned. -/
private theorem test_rollback_expr_fits {S : Sig} {O : Ops S} (P : Prop)
    (w k : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (h1 : P → exprFitsW w enc (.nat k : Expr O [] .nat) .nil)
    (h2 : P → exprFitsW w enc (.add (.nat k) (.nat k) : Expr O [] .nat) .nil)
    (hp : P) :
    exprFitsW w enc (.nat k : Expr O [] .nat) .nil ∧
    exprFitsW w enc (.add (.nat k) (.nat k) : Expr O [] .nat) .nil := by
  constructor
  · assert_rollback_expr_fits
    assert_rollback_side_goal
    exact h1 hp
  · assert_rollback_expr_fits
    assert_rollback_side_goal
    exact h2 hp

/-- Rollback regression 3: failing `Shp.Le` (`And.intro`) in `tryCloseSideGoal` leaves goal
unassigned. -/
private theorem test_rollback_shp_le {S : Sig} (P : Prop) (a b c d : Nat)
    (h : P → Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (S := S) (.prod .nat .nat) (a, b) (c, d))
    (hp : P) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le (S := S) (.prod .nat .nat) (a, b) (c, d) := by
  assert_rollback_side_goal
  exact h hp

end RegressionTests

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
