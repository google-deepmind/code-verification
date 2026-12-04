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

/-! # Cross-Role `extraOwnSalt` MAC Non-Collision Shard 1 (`k = 19`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
  (checkExtraSlice checkExtraSlice_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra (extraOwnSalt19)

public section

set_option autoImplicit false

private theorem ex19_0 : checkExtraSlice 19 0 38 extraOwnSalt19 = true := by rfl_kernel
private theorem ex19_1 : checkExtraSlice 19 38 2 extraOwnSalt19 = true := by rfl_kernel
private theorem ex19_2 : checkExtraSlice 19 40 2 extraOwnSalt19 = true := by rfl_kernel
private theorem ex19_3 : checkExtraSlice 19 42 2 extraOwnSalt19 = true := by rfl_kernel
private theorem ex19_4 : checkExtraSlice 19 44 30 extraOwnSalt19 = true := by rfl_kernel

attribute [local irreducible] checkExtraSlice

theorem extraOwnSalt_ok_19 : checkExtraSlice 19 0 74 extraOwnSalt19 = true :=
  checkExtraSlice_trans
    (checkExtraSlice_trans (checkExtraSlice_trans ex19_0 ex19_1) ex19_2)
    (checkExtraSlice_trans ex19_3 ex19_4)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra1
