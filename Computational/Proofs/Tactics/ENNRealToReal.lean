/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Tactics.ENNRealToRealDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.Finiteness
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import VCVio.EvalDist.MeasureTVDist.Basic
public import VCVio.EvalDist.Monad.Bool
public meta import Lean.Elab.Tactic.Location
public meta import Lean.Elab.Tactic.SolveByElim

/-!
# Reading a Finite `ℝ≥0∞` Statement in `ℝ` (`ennreal_to_real`)

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.ENNRealToReal` and
`CslibFrontier.Probability.PMF.Finiteness`) with VCVio finiteness rules for `Measure`,
`Measure.boolDist`, `Measure.boolBias`, and `measureETVDist`.

For a goal or hypothesis `a R b` in `ℝ≥0∞` (`R ∈ {≤, <, =, ≠}`), `ennreal_to_real` proves the
required sides finite via `finiteness`, transfers the relation to `a.toReal R b.toReal`, and pushes
`ENNReal.toReal` to the leaves via the `ennreal_toReal` simp set.

## Main definitions

* `ennreal_to_real`, `ennreal_to_real at h₁ h₂ ⊢`: transfer `ℝ≥0∞` relations to `ℝ` and push
  `ENNReal.toReal`.
* `ennreal_to_real using e`: transfer both goal and `e`, then close the goal with `e`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.ENNRealToReal

open scoped ENNReal

/-- A finite sum of finite `ℝ≥0∞` terms is finite, registered as a `finiteness` rule. -/
@[aesop (rule_sets := [finiteness]) safe -10 apply]
protected theorem sum_ne_top {α : Type*} {s : Finset α} {f : α → ℝ≥0∞}
    (h : ∀ a ∈ s, f a ≠ ∞) : ∑ a ∈ s, f a ≠ ∞ :=
  ENNReal.sum_ne_top.mpr h

/-- Push `ENNReal.toReal` inside `if … then … else …`. -/
@[ennreal_toReal]
theorem toReal_ite (p : Prop) [Decidable p] (a b : ENNReal) :
    (if p then a else b).toReal = if p then a.toReal else b.toReal :=
  apply_ite ENNReal.toReal p a b

attribute [aesop (rule_sets := [finiteness]) safe -10 apply]
  PMF.apply_ne_top
  MeasureTheory.Measure.boolDist_ne_top
  MeasureTheory.Measure.boolBias_ne_top
  measureETVDist_ne_top

attribute [aesop (rule_sets := [finiteness]) unsafe 75% apply] ENNReal.prod_ne_top

attribute [ennreal_toReal]
  ENNReal.toReal_add ENNReal.toReal_mul ENNReal.toReal_sum
  ENNReal.toReal_prod ENNReal.toReal_pow ENNReal.toReal_inv ENNReal.toReal_div
  ENNReal.toReal_natCast ENNReal.toReal_ofNat ENNReal.toReal_one ENNReal.toReal_zero
  ENNReal.toReal_ofReal ENNReal.toReal_sub_of_le ENNReal.tsum_toReal_eq ENNReal.coe_toReal

attribute [ennreal_toReal ←] ENNReal.toReal_rpow

add_aesop_rules safe -20 tactic (rule_sets := [finiteness])
  (by apply ne_top_of_lt; with_reducible assumption)

attribute [aesop (rule_sets := [finiteness]) unsafe 50%] Aesop.BuiltinRules.applyHyps

open Lean Meta Elab Tactic

/-- Discharges side conditions of the `ennreal_toReal` simp set (`x ≠ ∞` by `finiteness`;
inequalities by `assumption`, `solve_by_elim`, `positivity`, `norm_cast`). -/
syntax (name := ennrealSide) "ennreal_to_real_side" : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_real_side) => do
    let (_, goal) ← (← getMainGoal).intros
    replaceMainGoal [goal]
    let type := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let tactic ← if type.isAppOf ``Ne || type.isAppOf ``Not then `(tactic| finiteness)
      else `(tactic| first | assumption | solve_by_elim (maxDepth := 3) | positivity | norm_cast)
    try
      withoutRecover (evalTactic tactic)
    catch _ => throwError "ennreal_to_real: side condition not found"
    unless (← getUnsolvedGoals).isEmpty do
      throwError "ennreal_to_real: side condition not found"

private meta inductive Rel where
  | le | lt | eq | ne

private meta def matchRel? (e : Expr) : MetaM (Option (Rel × Expr × Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  let ifENNReal (α : Expr) (r : Rel × Expr × Expr) : MetaM (Option (Rel × Expr × Expr)) := do
    return if (← whnfR α).isConstOf ``ENNReal then some r else none
  match_expr e with
  | LE.le α _ a b => ifENNReal α (.le, a, b)
  | LT.lt α _ a b => ifENNReal α (.lt, a, b)
  | Eq α a b => ifENNReal α (.eq, a, b)
  | Ne α a b => ifENNReal α (.ne, a, b)
  | Not p =>
    match_expr p.cleanupAnnotations with
    | Eq α a b => ifENNReal α (.ne, a, b)
    | _ => return none
  | _ => return none

private meta def proveNeTop (e : Expr) : TacticM Expr := do
  let type ← mkAppM ``Ne #[e, mkConst ``Top.top [0] |>.app (mkConst ``ENNReal) |>.app
    (← synthInstance (mkApp (mkConst ``Top [0]) (mkConst ``ENNReal)))]
  let saved ← saveState
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  try
    let rest ← Tactic.run goal.mvarId! (evalTactic (← `(tactic| finiteness)))
    unless rest.isEmpty do throwError "unsolved goals"
    instantiateMVars goal
  catch _ =>
    saved.restore
    let goal ← mkFreshExprSyntheticOpaqueMVar type
    let rest ← try
        Tactic.run goal.mvarId! (evalTactic (← `(tactic| finiteness_nonterminal)))
      catch _ => pure [goal.mvarId!]
    let left ← rest.mapM fun g => g.withContext do
      addMessageContext m!"{indentExpr (← instantiateMVars (← g.getType))}"
    saved.restore
    throwError "ennreal_to_real: could not show that{indentExpr e}\nis finite. \
      `finiteness` is left with{MessageData.joinSep left ""}\n\
      Add the missing fact as a hypothesis, or register it as a `finiteness` rule."

private meta def bridge (rel : Rel) (a b : Expr) : TacticM (Expr × Expr) := do
  let a := a.cleanupAnnotations
  let b := b.cleanupAnnotations
  match rel with
  | .le =>
    let iff ← if a.isAppOfArity ``ENNReal.ofReal 1 then
        let fwd ← mkAppOptM ``ENNReal.ofReal_le_iff_le_toReal
          #[some a.appArg!, some b, some (← proveNeTop b)]
        mkAppM ``Iff.symm #[fwd]
      else
        mkAppM ``ENNReal.toReal_le_toReal #[← proveNeTop a, ← proveNeTop b]
    let some (real, _) := (← inferType iff).iff? | throwError "ennreal_to_real: internal error"
    return (iff, real)
  | .lt =>
    let iff ← mkAppM ``ENNReal.toReal_lt_toReal #[← proveNeTop a, ← proveNeTop b]
    let some (real, _) := (← inferType iff).iff? | throwError "ennreal_to_real: internal error"
    return (iff, real)
  | .eq =>
    let iff ← mkAppM ``ENNReal.toReal_eq_toReal_iff' #[← proveNeTop a, ← proveNeTop b]
    let some (real, _) := (← inferType iff).iff? | throwError "ennreal_to_real: internal error"
    return (iff, real)
  | .ne =>
    let eqIff ← mkAppM ``ENNReal.toReal_eq_toReal_iff' #[← proveNeTop a, ← proveNeTop b]
    let iff ← mkAppM ``not_congr #[eqIff]
    let real ← mkAppM ``Ne #[← mkAppM ``ENNReal.toReal #[a], ← mkAppM ``ENNReal.toReal #[b]]
    return (iff, real)

private meta def transferGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (rel, a, b) ← matchRel? (← goal.getType) | return false
  let (iff, real) ← bridge rel a b
  let new ← mkFreshExprSyntheticOpaqueMVar real (← goal.getTag)
  goal.assign (← mkAppM ``Iff.mp #[iff, new])
  replaceMainGoal [new.mvarId!]
  return true

private meta def transferHyp (fvarId : FVarId) : TacticM Bool := withMainContext do
  let h := mkFVar fvarId
  let some (rel, a, b) ← matchRel? (← fvarId.getType) | return false
  let a := a.cleanupAnnotations
  let b := b.cleanupAnnotations
  let (proof, type?) ← match rel with
    | .le =>
      if a.isAppOfArity ``ENNReal.ofReal 1 then
        let iff ← mkAppOptM ``ENNReal.ofReal_le_iff_le_toReal
          #[some a.appArg!, some b, some (← proveNeTop b)]
        pure (← mkAppM ``Iff.mp #[iff, h], none)
      else
        pure (← mkAppM ``ENNReal.toReal_mono #[← proveNeTop b, h], none)
    | .lt =>
      pure (← mkAppM ``ENNReal.toReal_strict_mono #[← proveNeTop b, h], none)
    | .eq => pure (← mkCongrArg (mkConst ``ENNReal.toReal) h, none)
    | .ne =>
      let eqIff ← mkAppM ``ENNReal.toReal_eq_toReal_iff' #[← proveNeTop a, ← proveNeTop b]
      let iff ← mkAppM ``not_congr #[eqIff]
      let real ← mkAppM ``Ne #[← mkAppM ``ENNReal.toReal #[a], ← mkAppM ``ENNReal.toReal #[b]]
      pure (← mkAppM ``Iff.mpr #[iff, h], some real)
  replaceMainGoal [(← (← getMainGoal).replace fvarId proof type?).mvarId]
  return true

private meta def toRealOfSum? (e : Expr) : Option Expr :=
  let isSum (x : Expr) := x.isAppOf ``HAdd.hAdd || x.isAppOf ``Finset.sum
  (e.find? fun t => t.isAppOfArity ``ENNReal.toReal 1 && !t.hasLooseBVars && isSum t.appArg!).map
    (·.appArg!)

private meta def run (loc : Option (TSyntax ``Parser.Tactic.location)) (failIfUnchanged : Bool) :
    TacticM Unit := withMainContext do
  let mut changed := false
  let (hyps, type) ← match expandOptLocation (mkOptionalNode loc) with
    | .wildcard => throwError "ennreal_to_real: `at *` is not supported; name the hypotheses"
    | .targets hyps type => pure (hyps, type)
  for hyp in hyps do
    if ← transferHyp (← getFVarId hyp) then changed := true
  if type then
    if ← transferGoal then changed := true
  let before ← getUnsolvedGoals
  evalTactic (← `(tactic|
    simp -failIfUnchanged (disch := ennreal_to_real_side) only [ennreal_toReal] $[$loc]?))
  if failIfUnchanged && !changed && before == (← getUnsolvedGoals) then
    withMainContext do
      let mut statements ← hyps.mapM fun hyp => do (← getFVarId hyp).getType
      if type then statements := statements.push (← getMainTarget)
      for statement in statements do
        if let some sum := toRealOfSum? (← instantiateMVars statement) then
          discard <| proveNeTop sum
      throwError "ennreal_to_real made no progress: no `ℝ≥0∞` relation to transfer and no \
        `toReal` to push."

/-- Transfer finite `ℝ≥0∞` relations (`≤`, `<`, `=`, `≠`) to `ℝ` and push `ENNReal.toReal` to
the leaves using the `ennreal_toReal` simp set. -/
syntax (name := ennrealToReal) "ennreal_to_real" (Parser.Tactic.location)? : tactic

@[tactic_alt ennrealToReal]
syntax (name := ennrealToRealUsing) "ennreal_to_real" " using " term : tactic

elab_rules : tactic
  | `(tactic| ennreal_to_real $[$loc]?) => run loc true

elab_rules : tactic
  | `(tactic| ennreal_to_real using $e) => do
    let h := mkIdent (← mkFreshUserName `h)
    evalTactic (← `(tactic| have $h:ident := $e))
    run (← `(Parser.Tactic.location| at $h:ident ⊢)) false
    evalTactic (← `(tactic| exact $h))

end Computational.Proofs.Tactics.ENNRealToReal
