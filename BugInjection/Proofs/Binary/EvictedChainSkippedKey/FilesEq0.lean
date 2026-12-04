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
Input and stdout equality bridges (`evInp0..4_eq`, `evC*_eq`) between
`ImplTraceCalls` and `FastInputs` for `EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp0 evInp1 evC1Out evInp2 evC2Out evInp3 evC3Out evInp4 evC4Out
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastInp0 evFastInp1 evFastOut1 evFiles0 evFastInp2 evFastOut2 evFiles1 evFastInp3 evFastOut3 evFastInp4 evFastOut4 evFiles3
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp0_eq : evInp0 = evFastInp0 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp1_eq : evInp1 evFiles0 = evFastInp1 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC1Out_eq : evC1Out = evFastOut1 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp2_eq : evInp2 evFiles1 = evFastInp2 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC2Out_eq : evC2Out = evFastOut2 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp3_eq : evInp3 = evFastInp3 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC3Out_eq : evC3Out = evFastOut3 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp4_eq : evInp4 evFiles3 = evFastInp4 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC4Out_eq : evC4Out = evFastOut4 := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq0
