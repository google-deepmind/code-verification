/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.NatRangePq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangeRename  -- proof-setup: allow-public-import

/-!
# `natr_unfold`: bulk unfolding of DSL programs for `NatRange` walks

Untrusted proof automation. `natr_unfold [ids]` runs `simp only` with every definition in the
reduction-DSL namespaces whose result type is a `ReductionDsl.Expr`/`Comp` term marked for
unfolding (computed from the environment at the call site, so it covers programs in files
imported after this one), plus the listed extra declarations. It is used to reduce
`(aComp w H IH env prog).2` for a concrete PQXDH program to a conjunction of arithmetic leaf
obligations. `mapSampCast`/`mapSampH` are excluded: their cast leaves a stuck `match`; callers
supply `rfl` lemmas `mapSampCast tl s = mapSamp ai s` instead. `compRename`/`exprRename` are
excluded: callers pass `aComp_compRename`/`aExpr_exprRename` (`NatRangeRename`), which walk the
renamed body once under the pulled-back environment instead of unfolding the renaming through it.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnfold

open Lean Meta Elab Tactic

/-- Definitions (in DSL namespaces) whose result type is a `ReductionDsl.Expr`/`Comp` term. -/
meta def dslDefs : MetaM (Array Name) := do
  let env ← getEnv
  let pref : List Name := [`SignalPqxdh.Security.ReductionDsl, `Computational.Proofs.SignalPqxdh,
    `ReductionDsl]
  -- Prefix filter first (cheap), then sort by name so the simp set is independent of the
  -- environment's hash-map iteration order.
  let cands := env.constants.fold (init := #[]) fun acc n ci =>
    if pref.any (·.isPrefixOf n) then acc.push (n, ci) else acc
  let cands := cands.qsort (fun a b => Name.lt a.1 b.1)
  let mut out := #[]
  for (n, ci) in cands do
    unless ci matches .defnInfo _ do continue
    if n.isInternalDetail then continue
    if n.getString! ∈ ["mapSampCast", "mapSampH", "compRename", "exprRename"] then continue
    let ok ← try
        forallTelescope ci.type fun _ b => do
          let b ← whnfR b
          pure (b.getAppFn.constName? == some ``ReductionDsl.Expr ||
                b.getAppFn.constName? == some ``ReductionDsl.Comp)
      catch _ => pure false
    if ok then out := out.push n
  return out

/-- `natr_unfold [extra decls]`: `simp only` unfolding every DSL program definition. -/
syntax "natr_unfold" "[" ident,* "]" : tactic
elab_rules : tactic
  | `(tactic| natr_unfold [ $xs,* ]) => do
    let ns ← dslDefs
    let mut thms : SimpTheorems := {}
    for n in ns do
      thms ← thms.addDeclToUnfold n
    for x in xs.getElems do
      let n ← realizeGlobalConstNoOverloadWithInfo x
      if (← getEnv).find? n |>.any (·.isDefinition) then
        thms ← thms.addDeclToUnfold n
      else
        thms ← thms.addConst n
    let ctx ← Simp.mkContext (config := { maxSteps := 10000000 }) (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    _ ← simpLocation ctx {} none (.targets #[] true)

end Computational.Proofs.WordRAM.Compile.NatRangeUnfold
