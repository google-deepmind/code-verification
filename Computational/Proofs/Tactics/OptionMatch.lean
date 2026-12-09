/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic

/-!
# Option Matches as Eliminators (`option_match_to_elim`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.OptionMatch`). Rewrites non-dependent `Option`
`match` expressions, `Option.bind`, monadic `Bind.bind` on `Option`, `Option.any`, and
`Option.toList` in the goal (under binders and nested) to `Option.elim`.

## Main definitions

* `option_match_to_elim`: rewrites supported `Option` matches and combinators to `Option.elim`.
-/

public meta section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.OptionMatch

open Lean Meta Elab Tactic

/-- Close `lhs = rhs` by `rfl` after splitting generalized `Option` discriminants. -/
private partial def closeByOptionCases (goal : MVarId) : List FVarId → MetaM Unit
  | [] => goal.refl
  | fv :: rest => do
    try
      goal.refl
    catch _ =>
      for sub in ← goal.cases fv do
        let rest' := rest.filterMap fun id =>
          match sub.subst.get id with
          | .fvar id' => some id'
          | _ => none
        closeByOptionCases sub.mvarId rest'

/-- Prove `lhs = rhs` by case analysis on the `Option` discriminants. -/
private def eqByCases (lhs rhs : Expr) (discrs : Array Expr) : MetaM Expr := withDefault do
  let optDiscrs ← discrs.filterM fun d => return (← whnfR (← inferType d)).isAppOfArity ``Option 1
  let goal ← mkFreshExprMVar (← mkEq lhs rhs)
  let (fvars, generalized) ← goal.mvarId!.generalize (optDiscrs.map fun d => { expr := d })
  closeByOptionCases generalized fvars.toList
  instantiateMVars goal

/-- Convert a non-dependent `MatcherApp` on `Option` discriminants into nested `Option.elim`. -/
private partial def evalOptionMatcher? (m : MatcherApp) (idx : Nat)
    (fixedDiscrs : Array Expr) : MetaM (Option Expr) := do
  if idx > 0 then
    let candidate := fixedDiscrs ++ m.discrs.extract idx m.discrs.size
    if let .reduced res ← reduceMatcher? { m with discrs := candidate }.toExpr then
      return some res.headBeta
  if idx ≥ m.discrs.size then return none
  let discr := m.discrs[idx]!
  let .app (.const ``Option _) α ← whnfR (← inferType discr) | return none
  let some noneBr ← evalOptionMatcher? m (idx + 1) (fixedDiscrs.push (← mkNone α))
    | return none
  let some someFn ← withLocalDeclD `x α fun p => do
    let someTerm ← mkAppOptM ``Option.some #[α, p]
    if let some sb ← evalOptionMatcher? m (idx + 1) (fixedDiscrs.push someTerm) then
      return some (← mkLambdaFVars #[p] sb)
    return none
    | return none
  return some (← mkAppOptM ``Option.elim #[α, ← inferType noneBr, discr, noneBr, someFn])

/-- The `Option.elim` form of `Option.bind`, monadic `Bind.bind` on `Option`, `Option.any`,
`Option.toList`, or a non-dependent `match` on `Option` discriminants, with its proof. -/
private def optionMatch? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Option.bind 4 then
    let #[α, β, discr, f] := e.getAppArgs | return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, ← mkNone β, f]
      return some { expr := rhs, proof? := some (← eqByCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Bind.bind 6 then
    let #[monad, _, α, β, discr, f] := e.getAppArgs | return none
    unless (← whnfR monad).isConstOf ``Option do return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, ← mkNone β, f]
      return some { expr := rhs, proof? := some (← eqByCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.any 3 then
    let #[α, p, discr] := e.getAppArgs | return none
    try
      let rhs ← mkAppOptM ``Option.elim #[α, mkConst ``Bool, discr, mkConst ``Bool.false, p]
      return some { expr := rhs, proof? := some (← eqByCases e rhs #[discr]) }
    catch _ => return none
  if e.isAppOfArity ``Option.toList 2 then
    let #[α, discr] := e.getAppArgs | return none
    try
      let nil ← mkAppOptM ``List.nil #[α]
      let consFn ← withLocalDeclD `x α fun x => do
        mkLambdaFVars #[x] (← mkAppOptM ``List.cons #[α, x, nil])
      let rhs ← mkAppOptM ``Option.elim #[α, ← inferType e, discr, nil, consFn]
      return some { expr := rhs, proof? := some (← eqByCases e rhs #[discr]) }
    catch _ => return none
  let some m ← matchMatcherApp? e | return none
  unless m.discrs.size ≥ 1 && m.alts.size ≥ 2 && m.remaining.isEmpty do return none
  unless (← whnfR (← inferType m.discrs[0]!)).isAppOfArity ``Option 1 do return none
  let dependent ← lambdaTelescope m.motive fun xs body =>
    xs.anyM fun x => do
      return body.containsFVar x.fvarId! ||
        (← xs.anyM fun y => return (← inferType y).containsFVar x.fvarId!)
  if dependent then return none
  try
    let some rhs ← evalOptionMatcher? m 0 #[] | return none
    return some { expr := rhs, proof? := some (← eqByCases e rhs m.discrs) }
  catch _ => return none

/-- Rewrite every supported non-dependent `Option` match, `Option.bind`, monadic `Bind.bind` on
`Option`, `Option.any`, and `Option.toList` in the goal to `Option.elim`. -/
syntax (name := optionMatchToElim) "option_match_to_elim" : tactic

@[inherit_doc optionMatchToElim]
elab_rules : tactic | `(tactic| option_match_to_elim) => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let methods : Simp.Methods := {
      pre := fun e => do
        match ← optionMatch? e with
        | some r => return .visit r
        | none => return .continue }
    let (result, _) ← Simp.main target (← Simp.mkContext) (methods := methods)
    if result.expr == target then
      throwError "option_match_to_elim: no option match in the goal"
    replaceMainGoal [← applySimpResultToTarget goal target result]

end Computational.Proofs.Tactics.OptionMatch
