/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceValid -- proof-setup: allow-public-import
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.FastInputs -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
Exit-file snapshot validity proofs (`evFiles*_valid`) for calls [20, 21, 23] of
`EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesValid4

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidCall20Files ValidCall21Files ValidCall23Files
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFiles20 evFiles21 evFiles23
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles20_valid : ValidCall20Files evFiles20 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles21_valid : ValidCall21Files evFiles21 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles23_valid : ValidCall23Files evFiles23 = true := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesValid4
