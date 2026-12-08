/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import

/-! # Worst-Case SPQR State Encoding Heap Budgets (`Cli.SpqrSendStateEncode5`)
Worst-case physical-page and VA-slot heap budgets for `PqRatchetState` encoding in
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5

open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)

/-- Worst-case physical bytes needed to allocate any serialized SPQR state buffer (`≤ 1,360,000` B). -/
@[expose] def spqrEncodeMaxPhysNeed : Nat := 1380352

/-- Worst-case `vaSlots` needed to allocate any serialized SPQR state buffer (`max(32, 12) = 32`). -/
@[expose] def spqrEncodeMaxSlotsNeed : Nat := 32

theorem mallocPhysCost_le_spqrEncodeMaxPhysNeed {n : Nat} (hn : n ≤ 1360000) :
    mallocPhysCost n ≤ spqrEncodeMaxPhysNeed := by
  unfold spqrEncodeMaxPhysNeed mallocPhysCost; split
  · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem mallocSlotsCost_le_spqrEncodeMaxSlotsNeed (n : Nat) :
    mallocSlotsCost n ≤ spqrEncodeMaxSlotsNeed := by
  unfold spqrEncodeMaxSlotsNeed mallocSlotsCost; split <;> omega

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5
