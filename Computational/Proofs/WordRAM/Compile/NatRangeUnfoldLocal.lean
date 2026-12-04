/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
import Computational.Proofs.WordRAM.Compile.NatRangeUnfold

/-!
# `natr_unfold_local`: goal-local unfolding of DSL programs

Untrusted proof automation. Like `natr_unfold` (`NatRangeUnfold`), but the DSL program
definitions to unfold are collected from the goal itself rather than from the whole environment.
-/

public section

open Lean Meta Elab Tactic

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnfoldLocal

/-- Is `n` a DSL program definition in the sense of `dslDefs`? -/
meta def isDslDef (n : Name) : MetaM Bool := do
  let pref : List Name := [`SignalPqxdh.Security.ReductionDsl, `Computational.Proofs.SignalPqxdh,
    `ReductionDsl]
  unless pref.any (·.isPrefixOf n) do return false
  if n.isInternalDetail then return false
  if n.getString! ∈ ["mapSampCast", "mapSampH", "compRename", "exprRename"] then return false
  let some ci := (← getEnv).find? n | return false
  unless ci matches .defnInfo _ do return false
  try
    forallTelescope ci.type fun _ b => do
      let b ← whnfR b
      pure (b.getAppFn.constName? == some ``ReductionDsl.Expr ||
            b.getAppFn.constName? == some ``ReductionDsl.Comp)
  catch _ => pure false

/-- `natr_unfold_local [extra decls]`: like `natr_unfold`, but the DSL definitions are collected
from the goal itself (iterating while unfolding exposes new ones), not from the environment, so
its cost is proportional to the goal. Used at the leaves of `sok_walk`, whose programs are
already unfolded except for a few helpers. Fails if no `simp` round makes progress. -/
syntax "natr_unfold_local" "[" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| natr_unfold_local [ $xs,* ]) => do
    let mut base : SimpTheorems := {}
    for x in xs.getElems do
      let n ← realizeGlobalConstNoOverloadWithInfo x
      if (← getEnv).find? n |>.any (·.isDefinition) then
        base ← base.addDeclToUnfold n
      else
        base ← base.addConst n
    let mut seen : NameSet := {}
    let mut progress := false
    for _ in [0:64] do
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let cs := ty.getUsedConstants.qsort Name.lt
      let mut thms := base
      for n in cs do
        if seen.contains n then
          thms ← thms.addDeclToUnfold n
        else if ← isDslDef n then
          seen := seen.insert n
          thms ← thms.addDeclToUnfold n
      let ctx ← Simp.mkContext (config := { maxSteps := 10000000 }) (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let before ← getMainGoal
      let r ← observing? (simpLocation ctx {} none (.targets #[] true))
      if r.isNone then break
      let gs ← getGoals
      match gs with
      | [] => progress := true; break
      | g' :: _ => if g' == before then break else progress := true
    unless progress do throwError "natr_unfold_local: no progress"

end Computational.Proofs.WordRAM.Compile.NatRangeUnfoldLocal
