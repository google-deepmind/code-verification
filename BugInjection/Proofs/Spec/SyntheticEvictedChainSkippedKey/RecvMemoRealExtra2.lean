/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra -- proof-setup: allow-public-import

/-! # Cross-Role `extraOwnSalt` MAC Non-Collision Shard 2 (`k = 23`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra2

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
  (checkExtraSlice checkExtraSlice_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra (extraOwnSalt23)

public section

set_option autoImplicit false

private theorem ex23_0 : checkExtraSlice 23 0 57 extraOwnSalt23 = true := by rfl_kernel
private theorem ex23_1 : checkExtraSlice 23 57 2 extraOwnSalt23 = true := by rfl_kernel
private theorem ex23_2 : checkExtraSlice 23 59 2 extraOwnSalt23 = true := by rfl_kernel
private theorem ex23_3 : checkExtraSlice 23 61 2 extraOwnSalt23 = true := by rfl_kernel
private theorem ex23_4 : checkExtraSlice 23 63 2 extraOwnSalt23 = true := by rfl_kernel
private theorem ex23_5 : checkExtraSlice 23 65 9 extraOwnSalt23 = true := by rfl_kernel

attribute [local irreducible] checkExtraSlice

theorem extraOwnSalt_ok_23 : checkExtraSlice 23 0 74 extraOwnSalt23 = true :=
  checkExtraSlice_trans
    (checkExtraSlice_trans (checkExtraSlice_trans ex23_0 ex23_1) ex23_2)
    (checkExtraSlice_trans (checkExtraSlice_trans ex23_3 ex23_4) ex23_5)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra2
