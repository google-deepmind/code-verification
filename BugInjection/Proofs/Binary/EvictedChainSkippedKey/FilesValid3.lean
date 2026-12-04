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
Exit-file snapshot validity proofs (`evFiles*_valid`) for calls [15, 16, 17, 18, 19] of
`EvictedChainSkippedKeyCli`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesValid3

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidCall15Files ValidCall16Files ValidCall17Files ValidCall18Files ValidCall19Files
)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FastInputs (
  evFiles15 evFiles16 evFiles17 evFiles18 evFiles19
)

public section
set_option autoImplicit false

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles15_valid : ValidCall15Files evFiles15 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles16_valid : ValidCall16Files evFiles16 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles17_valid : ValidCall17Files evFiles17 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles18_valid : ValidCall18Files evFiles18 = true := by rfl_kernel

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 1600000 in
theorem evFiles19_valid : ValidCall19Files evFiles19 = true := by rfl_kernel

end

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.FilesValid3
