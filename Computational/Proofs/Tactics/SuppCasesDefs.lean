/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# The `supp_norm` Simp Set Declaration

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.SuppCases.Init`). Declares the `supp_norm`
simp attribute in a dedicated `*Defs` module so `Computational.Proofs.Tactics.SuppCases` and
downstream modules can register support normalization lemmas.
-/

public meta section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.SuppCasesDefs

/-- The simp set `supp_norm` rewrites a membership in the support of a Mathlib `PMF` or a VCVio
`OracleComp` / `ProbComp` program built with `bind`, `map`, `pure`, `if`, and uniform draws into
existentials over intermediate results and equations for returned values. -/
register_simp_attr supp_norm

end Computational.Proofs.Tactics.SuppCasesDefs
