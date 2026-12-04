/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Kernel Reflexivity Tactic (`LibsignalBinary.Proofs.Common.RflKernel`)

Provides `rfl_kernel`, which closes an equality goal `lhs = rhs` by assigning `@Eq.refl _ lhs`
directly to the goal metavariable so the Lean kernel verifies definitional equality without
elaborator WHNF unfolding.
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Common.RflKernel

open Lean Meta Elab Tactic

/-- Close `lhs = rhs` by assigning `mkEqRefl lhs` directly for kernel verification. -/
scoped elab "rfl_kernel" : tactic => do
  let g ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
    | throwError "rfl_kernel: expected equality goal"
  g.assign (← mkEqRefl lhs)
  replaceMainGoal []

end LibsignalBinary.Proofs.Common.RflKernel
