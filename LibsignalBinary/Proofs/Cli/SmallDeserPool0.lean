/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import

/-!
# Shared `.gib2` Pool Helpers & `realloc` Bridges (`Cli.SmallDeserPool0`)

Thin compatibility facade re-exporting shared `.gib2` allocator helpers and `realloc` bridges from
`Common.PoolPotentialCore` in [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SmallDeserPool0

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (freeMetaSupply isFreeSlot groupFreeSlots classFreeSlots isClonePoolSc)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (ZeroMaskNoFree zeroMaskNoFree_of_inv slottedChoice_le_5_of_le_64
   groupsSlotRel_preserves_free groupFreeSlots_replicate_free)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (filter_len_set_free_to_nonfree filter_map_set_eq_cond map_sum_set_eq
   medIterCnt exactAllocSlotCnt_eq_medIterCnt)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (large_root_pgLen_fin proc_pageAlignUp_eq mallocngHeapCoreP_rebudget
   mallocngHeapP_rebudget mallocngHeapPAt_gib2_with_bound)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (gib2IfacePred_shiftMono gib2IfacePred_slot_bound gib2IfacePred_slotted
   gib2IfacePred_mmap gib2IfacePred_free)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (gib2IfacePred_inplace gib2IfacePred_mremap libc_realloc_null_p_gib2_sym_ok
   realloc_null_p_gib2_sym_ok libc_realloc_grow_p_gib2_sym_ok)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (realloc_grow_p_gib2_sym_ok)

end LibsignalBinary.Proofs.Cli.SmallDeserPool0
