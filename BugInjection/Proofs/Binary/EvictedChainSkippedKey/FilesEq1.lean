/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceCalls -- proof-setup: allow-public-import
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.FastInputs -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
Input and stdout equality bridges (`evInp5..9_eq`, `evC*_eq`) between
`ImplTraceCalls` and `FastInputs` for `EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp5 evC5Out evInp6 evC6Out evInp7 evC7Out evInp8 evC8Out evInp9 evC9Out
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastInp5 evFastOut5 evFiles2 evFastInp6 evFastOut6 evFiles5 evFastInp7 evFastOut7 evFiles4 evFastInp8 evFastOut8 evFiles7 evFastInp9 evFastOut9 evFiles6
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp5_eq : evInp5 evFiles2 = evFastInp5 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC5Out_eq : evC5Out = evFastOut5 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp6_eq : evInp6 evFiles5 = evFastInp6 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC6Out_eq : evC6Out = evFastOut6 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp7_eq : evInp7 evFiles4 = evFastInp7 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC7Out_eq : evC7Out = evFastOut7 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp8_eq : evInp8 evFiles7 = evFastInp8 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC8Out_eq : evC8Out = evFastOut8 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp9_eq : evInp9 evFiles6 = evFastInp9 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC9Out_eq : evC9Out = evFastOut9 := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq1
