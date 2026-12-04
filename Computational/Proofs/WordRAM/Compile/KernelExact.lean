/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.ElabTerm

/-!
# `kernel_exact`

Kernel-checked `exact` (companion of `LenAIRfl.kernel_rfl`): `kernel_exact t` elaborates `t`
without an expected type and closes the goal with it. The definitional equality of the type of `t`
with the goal is checked only by the kernel when the declaration is added (a mismatch is a kernel
error, never an unsound proof). Used where the goal mentions environment lookups through long
`letV` spines (`Expr.eval` on deep `Env.cons` chains) that are cheap in the kernel but expensive in
the elaborator's `whnf`/`isDefEq`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.KernelExact

open Lean Elab Tactic Meta in
/-- Kernel-checked `exact`: elaborates `t` without an expected type and closes the goal with it;
the type of `t` is checked against the goal only by the kernel. -/
elab "kernel_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Lean.Elab.Tactic.elabTerm t none
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "kernel_exact: term has unassigned metavariables"
  g.assign e
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Kernel-checked `change`: `kernel_change T` replaces the goal by `T` without the elaborator's
`isDefEq` check; the definitional equality of `T` with the goal is checked only by the kernel when
the declaration is added. If the goal still contains metavariables it falls back to `change`. -/
elab "kernel_change " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let gty ← instantiateMVars (← g.getType)
  if gty.hasExprMVar then
    evalTactic (← `(tactic| change $t))
  else
    let ty ← instantiateMVars (← Lean.Elab.Tactic.elabTerm t none)
    if ty.hasExprMVar then throwError "kernel_change: type has unassigned metavariables"
    let g' ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
    g.assign g'
    replaceMainGoal [g'.mvarId!]

open Lean Elab Tactic Meta in
/-- Kernel-checked `rfl`: closes an mvar-free goal `a = b` by `Eq.refl a` (checked only by the
kernel); falls back to `rfl` when the goal is not an equation or still contains metavariables. -/
elab "kernel_rfl'" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  match ty.eq? with
  | some (_, a, b) =>
    if a.hasExprMVar || b.hasExprMVar then evalTactic (← `(tactic| rfl))
    else
      g.assign (← mkEqRefl a)
      replaceMainGoal []
  | none => evalTactic (← `(tactic| rfl))

/-! ## Controls -/

/-- Positive control: a term whose type is only definitionally equal to the goal is accepted. -/
theorem kernel_exact_accepts_defeq : (2 : Nat) + 2 = 4 := by kernel_exact (rfl : (4 : Nat) = 4)

/--
error: (kernel) declaration type mismatch, 'Computational.Proofs.WordRAM.Compile.KernelExact.kernel_exact_rejects_false' has type
  4 = 4
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs (error) in
/-- Negative control: an ill-typed term is a kernel error. -/
theorem kernel_exact_rejects_false : (2 : Nat) + 2 = 5 := by kernel_exact (rfl : (4 : Nat) = 4)

/-- Positive control: `kernel_change` to a definitionally equal statement is accepted. -/
theorem kernel_change_accepts_defeq (n : Nat) (h : n ≤ 4) : n ≤ 2 + 2 := by
  kernel_change n ≤ 4
  exact h

/--
error: (kernel) declaration type mismatch, 'Computational.Proofs.WordRAM.Compile.KernelExact.kernel_change_rejects_false' has type
  4 = 4
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs (error) in
/-- Negative control: `kernel_change` to a non-defeq statement is a kernel error. -/
theorem kernel_change_rejects_false : (2 : Nat) + 2 = 5 := by
  kernel_change (4 : Nat) = 4
  rfl

/-- Positive control: `kernel_rfl'` closes a definitional equation. -/
theorem kernel_rfl'_accepts_defeq : (2 : Nat) + 2 = 4 := by kernel_rfl'

/--
error: (kernel) declaration type mismatch, 'Computational.Proofs.WordRAM.Compile.KernelExact.kernel_rfl'_rejects_false' has type
  2 + 2 = 2 + 2
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs (error) in
/-- Negative control: `kernel_rfl'` on a false equation is a kernel error. -/
theorem kernel_rfl'_rejects_false : (2 : Nat) + 2 = 5 := by kernel_rfl'

end Computational.Proofs.WordRAM.Compile.KernelExact
