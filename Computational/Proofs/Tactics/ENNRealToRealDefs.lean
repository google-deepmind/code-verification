/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# The `ennreal_toReal` Simp Set Declaration

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.ENNRealToReal.Init`). Declares the
`ennreal_toReal` simp attribute in a dedicated `*Defs` module so
`Computational.Proofs.Tactics.ENNRealToReal` and downstream modules can tag `.toReal` push-down
lemmas.
-/

public meta section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.ENNRealToRealDefs

/-- The simp set `ennreal_toReal` pushes `ENNReal.toReal` towards the leaves of a finite `ℝ≥0∞`
expression (through `+`, `*`, `∑`, `∏`, `∑'`, `^`, `⁻¹`, `/`, `-`, `if … then … else …`, numerals,
casts, and `ENNReal.ofReal`). Used by `ennreal_to_real`. -/
register_simp_attr ennreal_toReal

end Computational.Proofs.Tactics.ENNRealToRealDefs
