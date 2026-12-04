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
Input and stdout equality bridges (`evInp20..24_eq`, `evC*_eq`) between
`ImplTraceCalls` and `FastInputs` for `EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq4

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp20 evC20Out evInp21 evC21Out evInp22 evC22Out evInp23 evC23Out evInp24 evC24Out
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastInp20 evFastOut20 evFiles19 evFastInp21 evFastOut21 evFiles18 evFastInp22 evFastOut22 evFiles21 evFastInp23 evFastOut23 evFiles20 evFastInp24 evFastOut24 evFiles23
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp20_eq : evInp20 evFiles19 = evFastInp20 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC20Out_eq : evC20Out = evFastOut20 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp21_eq : evInp21 evFiles18 = evFastInp21 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC21Out_eq : evC21Out = evFastOut21 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp22_eq : evInp22 evFiles21 = evFastInp22 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC22Out_eq : evC22Out = evFastOut22 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp23_eq : evInp23 evFiles20 = evFastInp23 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC23Out_eq : evC23Out = evFastOut23 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp24_eq : evInp24 evFiles23 = evFastInp24 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC24Out_eq : evC24Out = evFastOut24 := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq4
