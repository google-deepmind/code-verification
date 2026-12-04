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
Input and stdout equality bridges (`evInp15..19_eq`, `evC*_eq`) between
`ImplTraceCalls` and `FastInputs` for `EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq3

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp15 evC15Out evInp16 evC16Out evInp17 evC17Out evInp18 evC18Out evInp19 evC19Out
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastInp15 evFastOut15 evFiles12 evFastInp16 evFastOut16 evFiles15 evFastInp17 evFastOut17 evFiles14 evFastInp18 evFastOut18 evFiles17 evFastInp19 evFastOut19 evFiles16
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp15_eq : evInp15 evFiles12 = evFastInp15 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC15Out_eq : evC15Out = evFastOut15 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp16_eq : evInp16 evFiles15 = evFastInp16 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC16Out_eq : evC16Out = evFastOut16 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp17_eq : evInp17 evFiles14 = evFastInp17 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC17Out_eq : evC17Out = evFastOut17 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp18_eq : evInp18 evFiles17 = evFastInp18 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC18Out_eq : evC18Out = evFastOut18 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp19_eq : evInp19 evFiles16 = evFastInp19 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC19Out_eq : evC19Out = evFastOut19 := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq3
