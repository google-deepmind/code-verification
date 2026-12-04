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

/-! # Cross-Role `extraOwnSalt` MAC Non-Collision Shard 0 (`k ∈ {7, 11, 15}`) -/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
  (checkExtraSlice checkExtraSlice_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra
  (extraOwnSalt7 extraOwnSalt11 extraOwnSalt15)

public section

set_option autoImplicit false

private theorem ex7_0 : checkExtraSlice 7 0 5 extraOwnSalt7 = true := by rfl_kernel
private theorem ex7_1 : checkExtraSlice 7 5 69 extraOwnSalt7 = true := by rfl_kernel

private theorem ex11_0 : checkExtraSlice 11 0 12 extraOwnSalt11 = true := by rfl_kernel
private theorem ex11_1 : checkExtraSlice 11 12 2 extraOwnSalt11 = true := by rfl_kernel
private theorem ex11_2 : checkExtraSlice 11 14 60 extraOwnSalt11 = true := by rfl_kernel

private theorem ex15_0 : checkExtraSlice 15 0 23 extraOwnSalt15 = true := by rfl_kernel
private theorem ex15_1 : checkExtraSlice 15 23 2 extraOwnSalt15 = true := by rfl_kernel
private theorem ex15_2 : checkExtraSlice 15 25 2 extraOwnSalt15 = true := by rfl_kernel
private theorem ex15_3 : checkExtraSlice 15 27 47 extraOwnSalt15 = true := by rfl_kernel

attribute [local irreducible] checkExtraSlice

theorem extraOwnSalt_ok_7 : checkExtraSlice 7 0 74 extraOwnSalt7 = true :=
  checkExtraSlice_trans ex7_0 ex7_1

theorem extraOwnSalt_ok_11 : checkExtraSlice 11 0 74 extraOwnSalt11 = true :=
  checkExtraSlice_trans (checkExtraSlice_trans ex11_0 ex11_1) ex11_2

theorem extraOwnSalt_ok_15 : checkExtraSlice 15 0 74 extraOwnSalt15 = true :=
  checkExtraSlice_trans (checkExtraSlice_trans ex15_0 ex15_1) (checkExtraSlice_trans ex15_2 ex15_3)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra0
