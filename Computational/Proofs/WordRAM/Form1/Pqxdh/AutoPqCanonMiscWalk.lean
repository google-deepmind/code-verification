/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Head-Dispatched Proof-Producing Tactics for `WR-PQ-CANON-MISC` (`AutoPqCanonMiscWalk`)

**Not trusted.** Untrusted proof-automation module (`Computational/Proofs/`, `std3` axioms only —
zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero trial-and-error backtracking).

Provides lightweight, zero-`Computational`-import head-dispatched tactics reusable across the
`PqCanonAuth*`, `PqCanonKi*`, and `CanonKi*` stacks:
* `auto_omega`: clean-context `omega` that strips non-arithmetic hypotheses and irrelevant `let`s
  so `omega` runs in milliseconds on large proof contexts without hitting `maxRecDepth`.
* `simple_ok_walk`: zero-reduction head-dispatched `ExprSimpleOK` AST walker.
* `mgsupp_peel h with earlyTac`: head-dispatched `gsupp (wireEval (mapComp ...))` spine peeler
  for `letV`/`ite`/`caseOpt`/`caseSum`/`bind`/`ret` chains.
* `mdynx_peel`: head-dispatched `dynX ... (mapComp ...)` spine peeler for zero-work `letV`/`ite`/
  `caseOpt`/`ret` prefixes.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscWalk

open Lean Meta Elab Tactic

/-! ## §1. Clean-Context `auto_omega` -/

/-- Strip non-arithmetic hypotheses and non-`Nat` `let` bindings so `omega` only sees scalar
arithmetic facts and avoids `maxRecDepth` regressions on large contexts. -/
meta def clearNonArithHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  let lctx ← cur.withContext getLCtx
  for decl? in lctx.decls.toList.reverse do
    let some decl := decl? | continue
    if decl.isImplementationDetail then continue
    let keep ← cur.withContext do
      let ty ← instantiateMVars decl.type
      let ty := ty.cleanupAnnotations
      if !(← isProp ty) then
        return true
      let fn := ty.getAppFn.constName?
      return fn == some ``LE.le || fn == some ``LT.lt || fn == some ``Eq ||
        fn == some ``GE.ge || fn == some ``GT.gt || fn == some ``Ne
    if !keep then
      try cur ← cur.clear decl.fvarId catch _ => pure ()
  let lctx2 ← cur.withContext getLCtx
  for decl? in lctx2.decls.toList.reverse do
    let some decl := decl? | continue
    if decl.isImplementationDetail || !decl.isLet then continue
    let isNat ← cur.withContext do
      let ty ← instantiateMVars decl.type
      return ty.cleanupAnnotations.isConstOf ``Nat
    if !isNat then
      try cur ← cur.clear decl.fvarId catch _ => pure ()
  return cur

/-- Drop arithmetic hypotheses whose free variables are disjoint from the goal target. -/
meta def clearDisjointArithHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  let goalFVars ← cur.withContext do
    let ty ← instantiateMVars (← cur.getType)
    return (Lean.collectFVars {} ty).fvarSet
  let lctx ← cur.withContext getLCtx
  for decl? in lctx.decls.toList.reverse do
    let some decl := decl? | continue
    if decl.isImplementationDetail then continue
    let drop ← cur.withContext do
      let ty ← instantiateMVars decl.type
      if !(← isProp ty) then return false
      let hypFVars := (Lean.collectFVars {} ty).fvarSet
      return hypFVars.any (fun fv => !goalFVars.contains fv)
    if drop then
      try cur ← cur.clear decl.fvarId catch _ => pure ()
  return cur

syntax (name := autoOmegaTac) "auto_omega" : tactic

elab_rules : tactic
  | `(tactic| auto_omega) => do
      let g ← getMainGoal
      let gClean ← clearNonArithHyps g
      let saved ← saveState
      let ok ← try
        let gLocal ← clearDisjointArithHyps gClean
        setGoals [gLocal]
        evalTactic (← `(tactic| omega))
        pure true
      catch _ =>
        restoreState saved
        pure false
      if !ok then
        setGoals [gClean]
        evalTactic (← `(tactic| omega))

/-! ## §2. Head-Dispatched `ExprSimpleOK` Walker (`simple_ok_walk`) -/

/-- Resolve an unqualified identifier in the caller's environment (including private decls in the
current module). -/
private meta def resolveCallerConst (shortName : Name) : TacticM Name := do
  resolveGlobalConstNoOverload (mkIdent shortName)

/-- Recursively prove `ExprSimpleOK M ?D e` by dispatching on the head of `e` (zero backtracking). -/
private meta partial def walkSimpleExpr (g : MVarId) : TacticM Unit := do
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    if args.size < 5 then
      throwError "simple_ok_walk: expected `ExprSimpleOK` goal, got {ty}"
    let mut e := args.back!.consumeMData
    while e.isLet do
      e := e.letBody!.instantiate1 e.letValue!
      e := e.consumeMData
    let fn := e.getAppFn.constName?
    -- Check if an existing local hypothesis already closes the goal directly.
    if fn.isNone then
      try
        setGoals [g]
        evalTactic (← `(tactic| assumption))
        return
      catch _ => pure ()
    let applyNamed := fun (short : Name) => do
      let nm ← resolveCallerConst short
      g.applyConst nm { newGoals := .nonDependentOnly }
    match fn with
    | some `ReductionDsl.Expr.var
    | some `ReductionDsl.Expr.v0 | some `ReductionDsl.Expr.v1 | some `ReductionDsl.Expr.v2
    | some `ReductionDsl.Expr.v3 | some `ReductionDsl.Expr.v4 | some `ReductionDsl.Expr.v5
    | some `ReductionDsl.Expr.v6 | some `ReductionDsl.Expr.v7 =>
        let _ ← applyNamed `exprSimpleOK_var
    | some `ReductionDsl.Expr.fst =>
        let [g1] ← applyNamed `exprSimpleOK_fst | throwError "simple_ok_walk: fst mismatch"
        walkSimpleExpr g1
    | some `ReductionDsl.Expr.snd =>
        let [g1] ← applyNamed `exprSimpleOK_snd | throwError "simple_ok_walk: snd mismatch"
        walkSimpleExpr g1
    | some `ReductionDsl.Expr.pair =>
        let [g1, g2] ← applyNamed `exprSimpleOK_pair | throwError "simple_ok_walk: pair mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
    | some `ReductionDsl.Expr.lt =>
        let [g1, g2] ← applyNamed `exprSimpleOK_lt | throwError "simple_ok_walk: lt mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
    | some `ReductionDsl.Expr.eqN =>
        let [g1, g2] ← applyNamed `exprSimpleOK_eqN | throwError "simple_ok_walk: eqN mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
    | some `ReductionDsl.Expr.tget =>
        let [g1, g2] ← applyNamed `exprSimpleOK_tget | throwError "simple_ok_walk: tget mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
    | some `ReductionDsl.Expr.tset =>
        let [g1, g2, g3] ← applyNamed `exprSimpleOK_tset | throwError "simple_ok_walk: tset mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
        walkSimpleExpr g3
    | some `ReductionDsl.Expr.ite =>
        let [g1, g2, g3] ← applyNamed `exprSimpleOK_ite | throwError "simple_ok_walk: ite mismatch"
        walkSimpleExpr g1
        walkSimpleExpr g2
        walkSimpleExpr g3
    | some `ReductionDsl.Expr.add =>
        let gs ← applyNamed `exprSimpleOK_add_nat
        match gs with
        | [gC, g1] =>
            setGoals [gC]
            (try evalTactic (← `(tactic| assumption))
             catch _ => evalTactic (← `(tactic| decide)))
            walkSimpleExpr g1
        | _ => throwError "simple_ok_walk: add_nat mismatch"
    | some `ReductionDsl.Expr.nat =>
        let [gC] ← applyNamed `exprSimpleOK_nat | throwError "simple_ok_walk: nat mismatch"
        setGoals [gC]
        (try evalTactic (← `(tactic| assumption))
         catch _ => evalTactic (← `(tactic| decide)))
    | some `ReductionDsl.Expr.letE =>
        let [gB, gF, g1, g2] ← applyNamed `exprSimpleOK_letE | throwError "simple_ok_walk: letE mismatch"
        setGoals [gB]; evalTactic (← `(tactic| rfl))
        setGoals [gF]
        (try evalTactic (← `(tactic| exact Nat.zero_le _))
         catch _ => evalTactic (← `(tactic| decide)))
        walkSimpleExpr g1
        walkSimpleExpr g2
    | some nm =>
        let last := nm.getString!
        if last == "nodeHeightE" then
          let [g1, g2] ← applyNamed `exprSimpleOK_nodeHeightE | throwError "simple_ok_walk: nodeHeightE"
          walkSimpleExpr g1
          walkSimpleExpr g2
        else if last == "mkShapeNodeE" then
          let [g1, g2, g3] ← applyNamed `exprSimpleOK_mkShapeNodeE | throwError "simple_ok_walk: mkShapeNodeE"
          walkSimpleExpr g1
          walkSimpleExpr g2
          walkSimpleExpr g3
        else if last == "joinHeightE" then
          let [gM, g1, g2] ← applyNamed `exprSimpleOK_joinHeightE | throwError "simple_ok_walk: joinHeightE"
          setGoals [gM]
          (try evalTactic (← `(tactic| assumption))
           catch _ => evalTactic (← `(tactic| decide)))
          walkSimpleExpr g1
          walkSimpleExpr g2
        else
          setGoals [g]
          evalTactic (← `(tactic| assumption))
    | none =>
        setGoals [g]
        evalTactic (← `(tactic| assumption))

syntax (name := simpleOkWalkTac) "simple_ok_walk" : tactic

elab_rules : tactic
  | `(tactic| simple_ok_walk) => do
      let g ← getMainGoal
      let monoNm ← resolveCallerConst `exprSimpleOK_mono
      let [gM, gD, gE] ← g.applyConst monoNm { newGoals := .nonDependentOnly } |
        throwError "simple_ok_walk: failed to apply `exprSimpleOK_mono`"
      setGoals [gM]; evalTactic (← `(tactic| exact Nat.le_refl _))
      walkSimpleExpr gE
      setGoals [gD]
      (try evalTactic (← `(tactic| decide))
       catch _ => evalTactic (← `(tactic| auto_omega)))
      setGoals []

/-! ## §3. Head-Dispatched `mgsupp` Spine Peeler (`mgsupp_peel`) -/

/-- Extract the inner `Comp` AST inside `rs ∈ gsupp _ _ (wireEval (mapComp _ c) ρ)`. -/
private meta def extractMapCompFromGsupp (hypTy : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars hypTy
  -- Membership.mem (gsupp I A (wireEval (mapComp tl c) ρ)) x
  let args := ty.getAppArgs
  for a in args do
    let a := a.consumeMData
    if a.getAppFn.constName?.map (·.getString!) == some "gsupp" then
      for ga in a.getAppArgs do
        let ga := ga.consumeMData
        if ga.getAppFn.constName?.map (·.getString!) == some "wireEval" then
          for wa in ga.getAppArgs do
            let wa := wa.consumeMData
            if wa.getAppFn.constName?.map (·.getString!) == some "mapComp" then
              let margs := wa.getAppArgs
              if margs.size > 0 then
                return some margs.back!.consumeMData.headBeta
  return none

/-- Shared helper for `mgsupp_peel` and `mgsupp_peel_binds`. -/
private meta def runMgsuppPeel (peelBinds : Bool) (maxSteps : Nat) (hId : Ident)
    (earlyTac : TSyntax `Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  let mut fuel : Nat := maxSteps
  while fuel > 0 do
    fuel := fuel - 1
    let g ← getMainGoal
    let some fvarId ← g.withContext do
      return (← getLCtx).findFromUserName? hId.getId |>.map (·.fvarId)
      | break
    let hypTy ← g.withContext do fvarId.getType
    let some c ← g.withContext do extractMapCompFromGsupp hypTy | break
    let headStr := c.getAppFn.constName?.map (·.getString!)
    match headStr with
    | some "letV" | some "letC" =>
        let lemId := mkIdent `mgsupp_let_free
        evalTactic (← `(tactic| refine $lemId _ _ _ $hId fun _ $hId => ?_))
    | some "ite" =>
        let lemId := mkIdent `mgsupp_ite
        let saved ← saveState
        try
          evalTactic (← `(tactic| refine $lemId _ _ _ $hId (fun _ => ?_) fun _ $hId => ?_))
          let gs ← getGoals
          if h : gs.length ≥ 2 then
            setGoals [gs[0]]
            evalTactic earlyTac
            if (← getGoals).isEmpty then
              setGoals gs.tail!
            else
              restoreState saved; break
          else
            restoreState saved; break
        catch _ =>
          restoreState saved; break
    | some "caseOpt" | some "caseOptV" =>
        let lemId := mkIdent `mgsupp_caseOpt
        let saved ← saveState
        try
          evalTactic (← `(tactic| refine $lemId _ _ _ $hId (fun _ => ?_) fun _ _ $hId => ?_))
          let gs ← getGoals
          if h : gs.length ≥ 2 then
            setGoals [gs[0]]
            evalTactic earlyTac
            if (← getGoals).isEmpty then
              setGoals gs.tail!
            else
              restoreState saved; break
          else
            restoreState saved; break
        catch _ =>
          restoreState saved; break
    | some "caseSum" | some "caseSumV" =>
        let lemId := mkIdent `mgsupp_caseSum
        let saved ← saveState
        try
          evalTactic (← `(tactic| refine $lemId _ _ _ $hId (fun _ _ => ?_) fun _ _ $hId => ?_))
          let gs ← getGoals
          if h : gs.length ≥ 2 then
            setGoals [gs[0]]
            evalTactic earlyTac
            if (← getGoals).isEmpty then
              setGoals gs.tail!
            else
              restoreState saved; break
          else
            restoreState saved; break
        catch _ =>
          restoreState saved; break
    | some "bind" | some "bindV" =>
        if peelBinds then
          let lemId := mkIdent `mgsupp_bind_k
          evalTactic (← `(tactic| refine $lemId _ _ _ $hId fun _ _ $hId => ?_))
        else
          break
    | _ => break

/-- Peel `letV`/`letC`/`ite`/`caseOpt`/`caseSum` constructors from a `gsupp (wireEval (mapComp ...))`
hypothesis `h`, discharging early-return branches via `earlyTac`. Optional `num` caps peel steps. -/
syntax (name := mgsuppPeelTac) "mgsupp_peel " (num)? ident " using " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| mgsupp_peel $[$n?]? $hId using $earlyTac) =>
      let maxSteps := n?.map (·.getNat) |>.getD 200
      runMgsuppPeel false maxSteps hId earlyTac

/-- Same as `mgsupp_peel`, but ALSO peels `.bind`/`bindV` (via `mgsupp_bind_k`). -/
syntax (name := mgsuppPeelBindsTac) "mgsupp_peel_binds " (num)? ident (" using " tacticSeq)? : tactic

elab_rules : tactic
  | `(tactic| mgsupp_peel_binds $[$n?]? $hId $[using $earlyTac]?) => do
      let maxSteps := n?.map (·.getNat) |>.getD 200
      let tac ← match earlyTac with
        | some t => pure t
        | none => `(Lean.Parser.Tactic.tacticSeq| fail)
      runMgsuppPeel true maxSteps hId tac

/-! ## §4. Head-Dispatched `dynX` Spine Peeler (`mdynx_peel`) -/

/-- Extract the inner `Comp` AST inside `dynX ... (mapComp _ c) ρ ≤ M`. -/
private meta def extractMapCompFromDynX (goalTy : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars goalTy
  let args := ty.getAppArgs
  for a in args do
    let a := a.consumeMData
    if a.getAppFn.constName?.map (·.getString!) == some "dynX" then
      for da in a.getAppArgs do
        let da := da.consumeMData
        if da.getAppFn.constName?.map (·.getString!) == some "mapComp" then
          let margs := da.getAppArgs
          if margs.size > 0 then
            return some margs.back!.consumeMData.headBeta
  return none

/-- Peel zero-work `letV`/`letC` / `ite` (early `mret_zero` branch) / `caseOpt` (early `mret_zero`
none branch) / `ret` steps off a `dynX ... (mapComp _ c) ρ ≤ M` goal. Stops cleanly at any non-zero
expression, `bind`, or branch that cannot be closed by `mret_zero`. -/
syntax (name := mdynxPeelTac) "mdynx_peel" (num)? : tactic

elab_rules : tactic
  | `(tactic| mdynx_peel $[$n?]?) => do
      let mut fuel : Nat := n?.map (·.getNat) |>.getD 100
      while fuel > 0 do
        fuel := fuel - 1
        let g ← getMainGoal
        let some c ← g.withContext do extractMapCompFromDynX (← g.getType) | break
        let headStr := c.getAppFn.constName?.map (·.getString!)
        match headStr with
        | some "letV" | some "letC" =>
            let lemId := mkIdent `mlet_zero
            let saved ← saveState
            try
              evalTactic (← `(tactic| refine $lemId _ _ _ (by rfl) fun _ => ?_))
            catch _ =>
              restoreState saved
              break
        | some "ite" =>
            let lemId := mkIdent `mite_zero
            let retId := mkIdent `mret_zero
            let saved ← saveState
            try
              evalTactic (← `(tactic| refine $lemId _ _ _ _ (by rfl) (fun _ => $retId _ _ (by rfl)) fun _ => ?_))
            catch _ =>
              restoreState saved
              break
        | some "caseOpt" | some "caseOptV" =>
            let lemId := mkIdent `mcaseOpt_zero
            let retId := mkIdent `mret_zero
            let saved ← saveState
            try
              evalTactic (← `(tactic| refine $lemId _ _ _ _ (by rfl) (fun _ => $retId _ _ (by rfl)) fun _ _ => ?_))
            catch _ =>
              restoreState saved
              break
        | some "ret" =>
            let retId := mkIdent `mret_zero
            let saved ← saveState
            try
              evalTactic (← `(tactic| exact $retId _ _ (by rfl)))
              break
            catch _ =>
              restoreState saved
              break
        | _ => break

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscWalk
