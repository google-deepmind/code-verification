/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.Basic

/-!
# `kernel_rfl`

Closes a goal `lhs = rhs` with `Eq.refl lhs` without the elaborator's definitional check; the kernel
checks `lhs ≡ rhs` when the declaration is added (a failing check is a kernel error, never an
unsound proof). Used for the `LenAI` `ListsOK` checks on concrete reduction programs, whose
evaluation is cheap in the kernel but times out in `whnf` (the programs are open in `S`, `b`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.LenAIRfl

open Lean Elab Tactic Meta in
/-- `lhs = rhs` by `Eq.refl lhs`, checked by the kernel only. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, _) := t.eq? | throwError "kernel_rfl: goal is not an equation"
  g.assign (← mkEqRefl l)
  replaceMainGoal []

/-! ## Negative control: a false claim is a kernel error -/

/--
error: (kernel) declaration type mismatch, 'Computational.Proofs.WordRAM.Compile.LenAIRfl.kernel_rfl_rejects_false' has type
  2 + 2 = 2 + 2
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs (error) in
theorem kernel_rfl_rejects_false : (2 : Nat) + 2 = 5 := by kernel_rfl

end Computational.Proofs.WordRAM.Compile.LenAIRfl
