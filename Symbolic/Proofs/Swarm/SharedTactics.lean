/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Shared Swarm Proof Tactics

Defines the `sym_zeta_simp` tactic macro (`simp only` with zeta/beta/eta/proj/iota reduction
disabled and `failIfUnchanged := false`) with zero proof-library imports.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.SharedTactics

/-- `simp only` with zeta/beta/eta/proj/iota reduction disabled and `failIfUnchanged := false`. -/
macro "sym_zeta_simp" " [" args:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [$args,*] $(loc)?)

end Symbolic.Proofs.Swarm.SharedTactics
