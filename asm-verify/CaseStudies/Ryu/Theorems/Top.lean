/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Top
import CaseStudies.Ryu.Proofs.Math.Declarative
import CaseStudies.Ryu.Proofs.Math.Interval
import CaseStudies.Ryu.Proofs.V2.Link

/-!
# End-to-End Theorems for `CaseStudies.Ryu` (`CaseStudies.Ryu.Theorems.Top`)

Exports the closed, zero-`sorry` end-to-end whole-binary theorem (`ryu_cli_correct`) and
mathematical adequacy theorems (`ryuRender64Declarative_ok`, `ryuIntervalIffRoundsTo64_ok`,
`ryuRender32Declarative_ok`, `ryuIntervalIffRoundsTo32_ok`) (`Role::Theorems`).
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu.Theorems

/-- End-to-end total-correctness and memory-safety theorem for `ryu_cli.elf`. -/
theorem ryu_cli_correct : _root_.CaseStudies.Ryu.RyuCliStmt :=
  _root_.CaseStudies.Ryu.Proofs.V2.ryu_cli_correct_proof

theorem ryuRender64Declarative_ok : _root_.CaseStudies.Ryu.RyuRender64DeclarativeStmt :=
  _root_.CaseStudies.Ryu.ryuRender64Declarative_ok

theorem ryuIntervalIffRoundsTo64_ok : _root_.CaseStudies.Ryu.RyuIntervalIffRoundsTo64Stmt :=
  _root_.CaseStudies.Ryu.ryuIntervalIffRoundsTo64_ok

theorem ryuRender32Declarative_ok : _root_.CaseStudies.Ryu.RyuRender32DeclarativeStmt :=
  _root_.CaseStudies.Ryu.ryuRender32Declarative_ok

theorem ryuIntervalIffRoundsTo32_ok : _root_.CaseStudies.Ryu.RyuIntervalIffRoundsTo32Stmt :=
  _root_.CaseStudies.Ryu.ryuIntervalIffRoundsTo32_ok

end CaseStudies.Ryu.Theorems

end
