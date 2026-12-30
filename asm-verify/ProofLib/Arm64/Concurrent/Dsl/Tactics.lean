/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Dsl.Core
public import ProofLib.Arm64.Concurrent.Dsl.Macro
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public meta import Lean

/-!
# Concurrent Specification DSL Tactics (`ProofLib.Arm64.Concurrent.Dsl.Tactics`)

- **Layer / Role**: Untrusted AArch64 concurrency proof tactics (`Role::Proof`, `0` TCB edits).
- **Purpose**: Integrates `MtFnSpec`, `MtFnTriple`, `MtFnTripleWith`, and first-class persistent
  `FnSpecAtMt` seamlessly with `ProofLib.Arm64.Concurrent.Lib.Ipm` (`MT-IPM`):
  - **`mt_spec_unfold`**: definitionally unfolds `MtFnTriple` / `MtFnTripleWith` / `FnSpecAtMt` /
    `mtFnPre` / `mtFnCont` and normalizes `wpModeStop .div` / `wpModeStop .tot` to `wpStop` / `twpStop`.
  - **`mt_spec_start [as pat]`**: enters `MT-IPM` from a `MtFnTriple`, `MtFnTripleWith`, or
    `ctx ⊢ FnSpecAtMt` goal, introducing `(x, tid, E, rb, r, hMask, hStk, hPre)` and unpacking
    the entry precondition and continuation cleanly.
  - **`mt_call h [with wit]`**: invokes a first-class `FnSpecAtMt` hypothesis (in `Δp` or `Δs`),
    a `MtFnTriple`, a `MtFnTripleWith`, or a `ctx ⊢ FnSpecAtMt` theorem inside `MT-IPM`,
    automatically bridging `wpModeStop` ↔ `wpStop`/`twpStop`, auto-discharging trivial pure
    obligations (`True`, `rfl`), and framing matching spatial/persistent hypotheses.
  - **`mt_spec_ret hCont`**: specializes a callee's CPS continuation hypothesis `hCont` to the
    current thread's `regsOwnAt` register bank and frames away matching return resources.
-/

set_option autoImplicit false

local stepindex Nat

public section

syntax (name := mtSpecUnfoldTac) "mt_spec_unfold" : tactic
syntax (name := mtSpecStartTac) "mt_spec_start" (" as " mtPat)? : tactic
syntax (name := mtCallTac) "mt_call" colGt term (" with " colGt term)? : tactic
syntax (name := mtSpecRetTac) "mt_spec_ret" colGt ident : tactic

namespace ProofLib.Arm64.Concurrent.Dsl

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep (MachineRegs)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-- Leibniz equality uncurrying nested wands in `MtIPropFor Extra` (`(A -∗ B -∗ Q) = ((A ∗ B) -∗ Q)`),
    used by `mt_spec_ret` to collapse multi-argument CPS continuations for `mt_apply`. -/
theorem mt_wand_uncurry {Extra : Nat → Iris.GFunctor} (A B Q : MtIPropFor Extra) :
    iprop(A -∗ B -∗ Q) = iprop((A ∗ B) -∗ Q) :=
  mtIProp_antisymm
    (wand_intro (sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans (wand_elim .rfl))))
    (wand_intro (wand_intro (sep_assoc.mp.trans (wand_elim .rfl))))

meta section Tactics

open Lean Meta Elab Tactic

/-- Parse `MtEnvsEntails Δp Δs Q` returning `(Extra, Δp, Δs, Q)`. -/
private def parseMtIpmGoal? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  match e.consumeMData.getAppFnArgs with
  | (``MtEnvsEntails, #[extra, dp, ds, q]) => return some (extra, dp, ds, q)
  | _ => return none

/-- Flatten an `MtEnv` tree into `(name, prop)` leaves. -/
private partial def collectMtEnvLeaves (env : Expr) : Array (String × Expr) :=
  match env.consumeMData.getAppFnArgs with
  | (``MtEnv.leaf, #[_, nmExpr, prop]) =>
    match nmExpr with
    | .lit (.strVal s) => #[(s, prop)]
    | _ => #[]
  | (``MtEnv.node, #[_, l, r]) => collectMtEnvLeaves l ++ collectMtEnvLeaves r
  | _ => #[]

private def findMtEnvLeaf? (env : Expr) (name : String) : Option Expr :=
  (collectMtEnvLeaves env).findSome? fun (n, p) => if n == name then some p else none

/-- Find the first `regsOwnAt tid rb` leaf in `Δs` matching `tid`, returning `rb`. -/
private def findRegsOwnAt? (ds : Expr) (tid : Expr) : MetaM (Option Expr) := do
  for (_, prop) in collectMtEnvLeaves ds do
    match (← instantiateMVars prop).consumeMData.getAppFnArgs with
    | (``AtomSep.MtIris.regsOwnAt, #[_, t, rb]) =>
      if ← isDefEq t tid then
        return some rb
    | _ => pure ()
  return none

/-- Find the first `exclMonAt tid r` leaf in `Δs` matching `tid`, returning `r`. -/
private def findExclMonAt? (ds : Expr) (tid : Expr) : MetaM (Option Expr) := do
  for (_, prop) in collectMtEnvLeaves ds do
    match (← instantiateMVars prop).consumeMData.getAppFnArgs with
    | (``AtomSep.MtIris.exclMonAt, #[_, t, r]) =>
      if ← isDefEq t tid then
        return some r
    | _ => pure ()
  return none

private inductive WpHeadKind where
  | div  -- `wpStop`
  | tot  -- `twpStop`
  | mode (m : Expr)  -- `wpModeStop m`

/-- Parse `wpStop` / `twpStop` / `wpModeStop` goal head, returning `(kind, prog, stop, tid, E, pc)`. -/
private def parseWpGoal? (q : Expr) :
    MetaM (Option (WpHeadKind × Expr × Expr × Expr × Expr × Expr)) := do
  let q ← instantiateMVars q
  match q.consumeMData.getAppFnArgs with
  | (``AtomSep.MtIris.wpStop, #[_, prog, stop, tid, eMask, pc]) =>
    return some (.div, prog, stop, tid, eMask, pc)
  | (``AtomSep.MtIris.twpStop, #[_, prog, stop, tid, eMask, pc]) =>
    return some (.tot, prog, stop, tid, eMask, pc)
  | (``AtomSep.MtIris.wpModeStop, #[_, m, prog, stop, tid, eMask, pc]) =>
    return some (.mode m, prog, stop, tid, eMask, pc)
  | _ => return none

/-- Attempt to discharge a pure side-condition metavariable automatically (`True.intro`, `rfl`,
    `assumption`) under `.default` transparency; if still open, reduce its target to WHNF when
    it is a projection/match on `MtFnSpec` so the remaining subgoal is human-readable. -/
private def tryDischargePure (mvar : MVarId) : MetaM Bool := do
  if ← mvar.isAssigned then return true
  mvar.withContext do
    let ty ← withTransparency .default do whnf (← instantiateMVars (← mvar.getType))
    if ty.isConstOf ``True then
      mvar.assign (mkConst ``True.intro)
      return true
    match ty.eq? with
    | some (_, lhs, rhs) =>
      if ← withTransparency .default (isDefEq lhs rhs) then
        mvar.assign (← mkEqRefl lhs)
        return true
    | none => pure ()
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if ← withTransparency .default (isDefEq ldecl.type ty) then
        mvar.assign ldecl.toExpr
        return true
    return false

/-- Build witness `x : α` from optional syntax `wit?`, defaulting to `Unit.unit` when `α = Unit`. -/
private def elabCallWitness (α : Expr) (wit? : Option Term) : TacticM Expr := do
  match wit? with
  | some w => elabTerm w (some α)
  | none =>
    let αWhnf ← whnf (← instantiateMVars α)
    if αWhnf.isConstOf ``Unit || αWhnf.isConstOf ``PUnit then
      return mkConst ``Unit.unit
    else
      mkFreshExprMVar (some α)

/-- Extract the head constant name of a `spec : MtFnSpec ...` term if it is a named `def`. -/
private def specConstName? (spec : Expr) : MetaM (Option Name) := do
  let spec ← instantiateMVars spec
  match spec.consumeMData.getAppFn with
  | .const nm _ =>
    if nm == ``MtFnSpec.mk then return none
    return some nm
  | _ => return none

/-- Simplify `mtFnPre`/`mtFnCont` (and optional named spec `def`) and rewrite concrete
    `wpModeStop_{div,tot}` on the current goal (and optionally in `hMask`/`hStk`/`hPre`). -/
private def simpSpecNames (specName? : Option Name) (withHyps : Bool) : TacticM Unit := do
  let mut idents : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  let baseNames : Array Name := #[
    ``ProofLib.Arm64.Concurrent.Dsl.mtFnPre,
    ``ProofLib.Arm64.Concurrent.Dsl.mtFnCont,
    ``ProofLib.Arm64.Concurrent.Dsl.StackMode.prePure,
    ``ProofLib.Arm64.Concurrent.Dsl.CalleeMode.holds
  ]
  let names := match specName? with
    | some nm => #[nm] ++ baseNames
    | none => baseNames
  for nm in names do
    let id := mkIdent nm
    idents := idents.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
  if withHyps then
    let hMaskId := mkIdent `hMask
    let hStkId := mkIdent `hStk
    let hPreId := mkIdent `hPre
    evalTactic (← `(tactic| dsimp only [$idents,*] at $hMaskId $hStkId $hPreId ⊢))
  else
    evalTactic (← `(tactic| dsimp only [$idents,*]))
  evalTactic (← `(tactic| try simp only [AtomSep.MtIris.wpModeStop_div, AtomSep.MtIris.wpModeStop_tot]))

/-- Simplify a remaining open pure subgoal `mvar` so `MtFnSpec.*` projections and spec `def`s
    are unfolded cleanly for the user. -/
private def cleanPureGoal (specName? : Option Name) (mvar : MVarId) : TacticM MVarId := do
  let saved ← getGoals
  setGoals [mvar]
  let mut idents : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  let baseNames : Array Name := #[
    ``ProofLib.Arm64.Concurrent.Dsl.StackMode.prePure,
    ``ProofLib.Arm64.Concurrent.Dsl.CalleeMode.holds
  ]
  let names := match specName? with
    | some nm => #[nm] ++ baseNames
    | none => baseNames
  for nm in names do
    let id := mkIdent nm
    idents := idents.push (← `(Lean.Parser.Tactic.simpLemma| $id:term))
  evalTactic (← `(tactic| try dsimp only [$idents,*]))
  let out ← match ← getGoals with
    | [g'] => pure g'
    | _ => pure mvar
  setGoals saved
  return out

/-- Finish applying a call lemma `prf : P ⊢ Q` inside `MT-IPM`, framing matching hypotheses and
    appending any remaining pure side-condition goals. -/
private def applyCallEntails (mvarId : MVarId) (extra dp ds Q prf : Expr)
    (specName? : Option Name) (pureGoals : List MVarId) : TacticM Unit := do
  let prfTy ← instantiateMVars (← inferType prf)
  let (``Iris.BI.BIBase.Entails, #[_, _, p, q']) := prfTy.consumeMData.getAppFnArgs
    | throwError "mt_call: internal error — expected entailment, got `{prfTy}`"
  unless ← isDefEq q' Q do
    throwError "mt_call: call conclusion `{q'}` does not match goal `{Q}`"
  let gs ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.apply_entails) #[extra, dp, ds, p, Q, prf])
  match gs with
  | gMain :: _ =>
    replaceMainGoal [gMain]
    simpSpecNames specName? false
    evalTactic (← `(tactic| try mt_frame))
    let remMain ← getGoals
    let mut openPure : List MVarId := []
    for pg in pureGoals do
      if !(← tryDischargePure pg) then
        let pg' ← cleanPureGoal specName? pg
        openPure := openPure ++ [pg']
    setGoals (openPure ++ remMain)
  | [] =>
    let mut openPure : List MVarId := []
    for pg in pureGoals do
      if !(← tryDischargePure pg) then
        let pg' ← cleanPureGoal specName? pg
        openPure := openPure ++ [pg']
    setGoals openPure

/-- Peel outer `∀` binders off `fnExpr` with fresh metavariables, stopping as soon as the type
    head is `MtFnTriple`, `MtFnTripleWith`, or `Iris.BI.BIBase.Entails` without unfolding them. -/
private partial def peelForallsUntilTriple (fnExpr : Expr) :
    MetaM (Expr × Array MVarId × Expr) :=
  loop fnExpr #[]
where
  loop (e : Expr) (mvars : Array MVarId) : MetaM (Expr × Array MVarId × Expr) := do
    let ty ← instantiateMVars (← inferType e)
    match ty.consumeMData.getAppFnArgs with
    | (``MtFnTriple, _) | (``MtFnTripleWith, _) | (``Iris.BI.BIBase.Entails, _) =>
      return (e, mvars, ty)
    | _ =>
      match ty.consumeMData with
      | .forallE _ d _ _ =>
        let mv ← mkFreshExprMVar (some d)
        loop (mkApp e mv) (mvars.push mv.mvarId!)
      | _ =>
        let tyW ← whnf ty
        match tyW.consumeMData.getAppFnArgs with
        | (``MtFnTriple, _) | (``MtFnTripleWith, _) | (``Iris.BI.BIBase.Entails, _) =>
          return (e, mvars, tyW)
        | _ => return (e, mvars, ty)

/-- Unfold an expression's head until it reveals `MtFnTriple`, `MtFnTripleWith`, or `Entails`. -/
private def whnfToTripleOrEntails (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e.consumeMData.getAppFnArgs with
  | (``MtFnTriple, _) | (``MtFnTripleWith, _) | (``Iris.BI.BIBase.Entails, _) => return e
  | _ => whnf e

elab_rules : tactic
  | `(tactic| mt_spec_unfold) => do
    evalTactic (← `(tactic|
      dsimp only [ProofLib.Arm64.Concurrent.Dsl.MtFnTriple,
        ProofLib.Arm64.Concurrent.Dsl.MtFnTripleWith,
        ProofLib.Arm64.Concurrent.Dsl.FnSpecAtMt,
        ProofLib.Arm64.Concurrent.Dsl.mtFnPre,
        ProofLib.Arm64.Concurrent.Dsl.mtFnCont,
        ProofLib.Arm64.Concurrent.Dsl.StackMode.prePure,
        ProofLib.Arm64.Concurrent.Dsl.CalleeMode.holds]))
    evalTactic (← `(tactic|
      try simp only [AtomSep.MtIris.wpModeStop_div, AtomSep.MtIris.wpModeStop_tot]))

  | `(tactic| mt_spec_start $[as $pat]?) => do
    let g ← getMainGoal
    let gTy ← g.withContext do whnfToTripleOrEntails (← g.getType)
    let mut specName? : Option Name := none
    match gTy.consumeMData.getAppFnArgs with
    | (``Iris.BI.BIBase.Entails, #[_, _, lhs, rhs]) =>
      match (← g.withContext do instantiateMVars rhs).consumeMData.getAppFnArgs with
      | (``FnSpecAtMt, #[_, _, _, _, spec]) =>
        specName? ← g.withContext do specConstName? spec
        let lhsWhnf ← g.withContext do instantiateMVars lhs
        if lhsWhnf.consumeMData.isAppOf ``Iris.BI.BIBase.emp then
          evalTactic (← `(tactic| refine ProofLib.Arm64.Concurrent.Dsl.FnSpecAtMt.of_mtFnTriple ?_))
        else
          evalTactic (← `(tactic| refine ProofLib.Arm64.Concurrent.Dsl.FnSpecAtMt.of_mtFnTripleWith ?_))
      | _ => throwError "mt_spec_start: RHS `{rhs}` is not `FnSpecAtMt`"
    | (``MtFnTriple, #[_, _, _, _, spec]) =>
      specName? ← g.withContext do specConstName? spec
    | (``MtFnTripleWith, #[_, _, _, _, _, spec]) =>
      specName? ← g.withContext do specConstName? spec
    | _ =>
      throwError "mt_spec_start: goal `{gTy}` is not `MtFnTriple`, `MtFnTripleWith`, or `_ ⊢ FnSpecAtMt`"
    evalTactic (← `(tactic|
      dsimp only [ProofLib.Arm64.Concurrent.Dsl.MtFnTriple,
        ProofLib.Arm64.Concurrent.Dsl.MtFnTripleWith]))
    let xId := mkIdent `x
    let tidId := mkIdent `tid
    let eId := mkIdent `E
    let rbId := mkIdent `rb
    let rId := mkIdent `r
    let hMaskId := mkIdent `hMask
    let hStkId := mkIdent `hStk
    let hPreId := mkIdent `hPre
    evalTactic (← `(tactic| intro $xId $tidId $eId $rbId $rId $hMaskId $hStkId $hPreId))
    simpSpecNames specName? true
    match pat with
    | some p => evalTactic (← `(tactic| mt_start as $p))
    | none   => evalTactic (← `(tactic| mt_start))

  | `(tactic| mt_call $fn:term $[with $wit:term]?) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, dp, ds, Q) ← parseMtIpmGoal? (← mvarId.getType)
        | throwError "mt_call: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
      let some (wpKind, _prog, stop, tid, eMask, entry) ← parseWpGoal? Q
        | throwError "mt_call: goal `{Q}` is not `wpStop`, `twpStop`, or `wpModeStop`"
      let rb ← match ← findRegsOwnAt? ds tid with
        | some r => pure r
        | none => mkFreshExprMVar (some (mkConst ``AtomSep.MachineRegs))
      let exclR ← match ← findExclMonAt? ds tid with
        | some r => pure r
        | none => elabTerm (← `((none : AtomSep.MtIris.ExclRes))) (some (mkConst ``AtomSep.MtIris.ExclRes))
      -- Case 1: IPM hypothesis `FnSpecAtMt` in `Δp` or `Δs`
      if fn.raw.isIdent then
        let nm := fn.raw.getId.toString
        let hypProp? := findMtEnvLeaf? dp nm <|> findMtEnvLeaf? ds nm
        if let some hypProp := hypProp? then
          let hypProp ← instantiateMVars hypProp
          if let (``FnSpecAtMt, #[_, α, stopH, entryH, spec]) := hypProp.consumeMData.getAppFnArgs then
            unless ← isDefEq stopH stop do
              throwError "mt_call: `{nm}` stop predicate `{stopH}` does not match goal `{stop}`"
            unless ← isDefEq entryH entry do
              throwError "mt_call: `{nm}` entry `{entryH}` does not match goal `{entry}`"
            let x ← elabCallWitness α wit
            let hMaskMV ← mkFreshExprMVar (some (← mkAppM ``MtFnSpec.maskOk #[spec, x, eMask]))
            let hStkMV ← mkFreshExprMVar (some (← mkAppM ``StackMode.prePure #[← mkAppM ``MtFnSpec.stack #[spec, x], rb]))
            let hPreMV ← mkFreshExprMVar (some (← mkAppM ``MtFnSpec.prePure #[spec, x, tid, eMask, rb]))
            let prf ← match wpKind with
              | .div =>
                let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.div)
                mkAppOptM ``FnSpecAtMt.apply_call_div
                  #[some extra, some α, some stop, some entry, some spec, some hmode,
                    some x, some tid, some eMask, some rb, some exclR,
                    some hMaskMV, some hStkMV, some hPreMV]
              | .tot =>
                let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.tot)
                mkAppOptM ``FnSpecAtMt.apply_call_tot
                  #[some extra, some α, some stop, some entry, some spec, some hmode,
                    some x, some tid, some eMask, some rb, some exclR,
                    some hMaskMV, some hStkMV, some hPreMV]
              | .mode _ =>
                mkAppOptM ``FnSpecAtMt.apply_call
                  #[some extra, some α, some stop, some entry, some spec,
                    some x, some tid, some eMask, some rb, some exclR,
                    some hMaskMV, some hStkMV, some hPreMV]
            let specNm? ← specConstName? spec
            applyCallEntails mvarId extra dp ds Q prf specNm?
              [hMaskMV.mvarId!, hStkMV.mvarId!, hPreMV.mvarId!]
            return
      -- Case 2: Lean term of type `MtFnTriple`, `MtFnTripleWith`, or `_ ⊢ FnSpecAtMt`
      let fnExpr ← elabTerm fn none
      let (appliedFn, mvars, innerTy) ← peelForallsUntilTriple fnExpr
      let makeCall (isWith : Bool) (tripleExpr : Expr) (α stopH entryH spec : Expr)
          (ctx? : Option Expr) : TacticM Unit := do
        unless ← isDefEq stopH stop do
          throwError "mt_call: triple stop `{stopH}` does not match goal `{stop}`"
        unless ← isDefEq entryH entry do
          throwError "mt_call: triple entry `{entryH}` does not match goal `{entry}`"
        let x ← elabCallWitness α wit
        let hMaskMV ← mkFreshExprMVar (some (← mkAppM ``MtFnSpec.maskOk #[spec, x, eMask]))
        let hStkMV ← mkFreshExprMVar (some (← mkAppM ``StackMode.prePure #[← mkAppM ``MtFnSpec.stack #[spec, x], rb]))
        let hPreMV ← mkFreshExprMVar (some (← mkAppM ``MtFnSpec.prePure #[spec, x, tid, eMask, rb]))
        let prf ← match isWith, wpKind with
          | false, .div =>
            let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.div)
            mkAppOptM ``MtFnTriple.apply_call_div
              #[some extra, some α, some stop, some entry, some spec, some tripleExpr, some hmode,
                some x, some tid, some eMask, some rb, some exclR,
                some hMaskMV, some hStkMV, some hPreMV]
          | false, .tot =>
            let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.tot)
            mkAppOptM ``MtFnTriple.apply_call_tot
              #[some extra, some α, some stop, some entry, some spec, some tripleExpr, some hmode,
                some x, some tid, some eMask, some rb, some exclR,
                some hMaskMV, some hStkMV, some hPreMV]
          | false, .mode _ =>
            pure (mkAppN tripleExpr #[x, tid, eMask, rb, exclR, hMaskMV, hStkMV, hPreMV])
          | true, .div =>
            let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.div)
            mkAppOptM ``MtFnTripleWith.apply_call_div
              #[some extra, some α, ctx?, some stop, some entry, some spec, some tripleExpr, some hmode,
                some x, some tid, some eMask, some rb, some exclR,
                some hMaskMV, some hStkMV, some hPreMV]
          | true, .tot =>
            let hmode ← mkEqRefl (mkConst ``AtomSep.MtIris.WpMode.tot)
            mkAppOptM ``MtFnTripleWith.apply_call_tot
              #[some extra, some α, ctx?, some stop, some entry, some spec, some tripleExpr, some hmode,
                some x, some tid, some eMask, some rb, some exclR,
                some hMaskMV, some hStkMV, some hPreMV]
          | true, .mode _ =>
            pure (mkAppN tripleExpr #[x, tid, eMask, rb, exclR, hMaskMV, hStkMV, hPreMV])
        let mut unassigned : List MVarId := []
        for g in mvars.toList do
          if !(← g.isAssigned) then
            if !(← tryDischargePure g) then
              unassigned := unassigned ++ [g]
        let specNm? ← specConstName? spec
        applyCallEntails mvarId extra dp ds Q prf specNm?
          (unassigned ++ [hMaskMV.mvarId!, hStkMV.mvarId!, hPreMV.mvarId!])
      match innerTy.consumeMData.getAppFnArgs with
      | (``MtFnTriple, #[_, α, stopH, entryH, spec]) =>
        makeCall false appliedFn α stopH entryH spec none
      | (``MtFnTripleWith, #[_, α, ctx, stopH, entryH, spec]) =>
        makeCall true appliedFn α stopH entryH spec (some ctx)
      | (``Iris.BI.BIBase.Entails, #[_, _, lhs, rhs]) =>
        match (← instantiateMVars rhs).consumeMData.getAppFnArgs with
        | (``FnSpecAtMt, #[_, α, stopH, entryH, spec]) =>
          if lhs.consumeMData.isAppOf ``Iris.BI.BIBase.emp then
            let tripleExpr ← mkAppOptM ``FnSpecAtMt.to_mtFnTriple
              #[some extra, some α, some stopH, some entryH, some spec, some appliedFn]
            makeCall false tripleExpr α stopH entryH spec none
          else
            let tripleExpr ← mkAppOptM ``FnSpecAtMt.to_mtFnTripleWith
              #[some extra, some α, some lhs, none, some stopH, some entryH, some spec, some appliedFn]
            makeCall true tripleExpr α stopH entryH spec (some lhs)
        | _ => throwError "mt_call: `{fn}` has type `{innerTy}`, expected `MtFnTriple`, `MtFnTripleWith`, or `FnSpecAtMt`"
      | _ =>
        throwError "mt_call: `{fn}` has type `{innerTy}`, expected `MtFnTriple`, `MtFnTripleWith`, or `FnSpecAtMt`"

  | `(tactic| mt_spec_ret $hCont:ident) => do
    let mvarId ← getMainGoal
    let rb'? ← mvarId.withContext do
      let some (_, _, ds, Q) ← parseMtIpmGoal? (← mvarId.getType)
        | throwError "mt_spec_ret: goal is not in `MtEnvsEntails` form"
      let some (_, _, _, tid, _, _) ← parseWpGoal? Q
        | throwError "mt_spec_ret: goal `{Q}` is not `wpStop`, `twpStop`, or `wpModeStop`"
      findRegsOwnAt? ds tid
    if let some rb' := rb'? then
      let nm ← mvarId.withContext do mkFreshUserName `mtRetRb
      let g1 ← mvarId.define nm (mkConst ``AtomSep.MachineRegs) rb'
      let (_, g2) ← g1.intro1P
      replaceMainGoal [g2]
      let nmId := mkIdent nm
      evalTactic (← `(tactic| mt_specialize $hCont with %$nmId))
      evalTactic (← `(tactic| dsimp only [$nmId:term]))
      evalTactic (← `(tactic| clear $nmId))
    evalTactic (← `(tactic| try simp only [ProofLib.Arm64.Concurrent.Dsl.mt_wand_uncurry]))
    evalTactic (← `(tactic| mt_apply $hCont))
    evalTactic (← `(tactic| try mt_frame))

end Tactics

end ProofLib.Arm64.Concurrent.Dsl
