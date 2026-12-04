/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.PphRealDagDefs
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified Real-Primitive DAG Nodes `70..84` (`PromotedPrekeyHeadersCli`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open scoped LibsignalBinary.Proofs.Common.RflKernel

theorem pph_nodes_ok_70 : realNodeOk157 70 = true := by rfl_kernel
theorem pph_nodes_ok_71 : realNodeOk157 71 = true := by rfl_kernel
theorem pph_nodes_ok_72_5 : (List.range' 72 5).all realNodeOk157 = true := by rfl_kernel
theorem pph_nodes_ok_77_8 : (List.range' 77 8).all realNodeOk157 = true := by rfl_kernel

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
