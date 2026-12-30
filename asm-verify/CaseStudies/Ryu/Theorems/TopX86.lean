/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.TopX86
import CaseStudies.Ryu.Proofs.X86.Link

/-!
# End-to-End Whole-Binary x86-64 Correctness Theorem (`CaseStudies.Ryu.Theorems.TopX86`)

Exports the closed, zero-`sorry` whole-binary x86-64 theorem
`ryu_cli_x86_verified : RyuCliStmtX86` (`Role::Theorems`), backed by
`CaseStudies.Ryu.Proofs.X86.Link`.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu

/-- End-to-end total-correctness and memory-safety theorem for `ryu_cli_x86_64.elf`. -/
theorem ryu_cli_x86_verified : RyuCliStmtX86 :=
  _root_.CaseStudies.Ryu.Proofs.X86.ryu_cli_x86_correct_proof

end CaseStudies.Ryu

end
