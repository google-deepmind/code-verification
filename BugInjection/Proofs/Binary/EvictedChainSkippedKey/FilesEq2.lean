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
Input and stdout equality bridges (`evInp10..14_eq`, `evC*_eq`) between
`ImplTraceCalls` and `FastInputs` for `EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq2

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp10 evC10Out evInp11 evC11Out evInp12 evC12Out evInp13 evC13Out evInp14 evC14Out
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFastInp10 evFastOut10 evFiles9 evFastInp11 evFastOut11 evFiles8 evFastInp12 evFastOut12 evFiles11 evFastInp13 evFastOut13 evFiles10 evFastInp14 evFastOut14 evFiles13
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp10_eq : evInp10 evFiles9 = evFastInp10 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC10Out_eq : evC10Out = evFastOut10 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp11_eq : evInp11 evFiles8 = evFastInp11 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC11Out_eq : evC11Out = evFastOut11 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp12_eq : evInp12 evFiles11 = evFastInp12 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC12Out_eq : evC12Out = evFastOut12 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp13_eq : evInp13 evFiles10 = evFastInp13 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC13Out_eq : evC13Out = evFastOut13 := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evInp14_eq : evInp14 evFiles13 = evFastInp14 := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem evC14Out_eq : evC14Out = evFastOut14 := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesEq2
