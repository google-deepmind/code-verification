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
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreClone -- proof-setup: allow-public-import

/-!
# Amortized `MallocngHeapP` Potential Foundations (`Protocol.PoolAlloc1`)

Thin compatibility facade re-exporting clone-pool and `.gib2` allocator foundations from
`Common.PoolPotentialCore` and `Common.PoolPotentialCoreClone` in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc1

open AtomSep (VaGranularity)
open VerifiedLibraries.Mallocng.Pure (reallocPhysCost mmapAllocPageBytes)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (freeMetaSupply isFreeSlot groupFreeSlots classFreeSlots isClonePoolSc)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (gib2IfacePred_shiftMono gib2IfacePred_slot_bound gib2IfacePred_slotted
   gib2IfacePred_mmap gib2IfacePred_free)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (gib2IfacePred_inplace gib2IfacePred_mremap mallocngHeapCoreP_rebudget
   mallocngHeapP_rebudget mallocngHeapPAt_gib2_with_bound)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (libc_realloc_null_p_gib2_sym_ok realloc_null_p_gib2_sym_ok
   libc_realloc_grow_p_gib2_sym_ok realloc_grow_p_gib2_sym_ok)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (amortizedAllocPhys amortizedAllocSlots amortizedAllocPhys_le_mallocPhysCost
   amortizedAllocSlots_le_mallocSlotsCost metaCredit)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (slotMetaCredit64 metaCredit_le slotMetaCredit64_le cloneScWeight cloneSlotWeight64)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (cloneTrackedClasses clonePoolCredit cloneSlotCredit64 clonePoolCredit_le cloneSlotCredit64_le)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (CLONE_WARMUP_PHYS CLONE_WARMUP_SLOTS)

theorem mmapAllocPageBytes_le_gib2_of_reallocPhysCost {n pa : Nat}
    (hp : reallocPhysCost n ≤ pa) (hcap : pa ≤ VaGranularity.slotBytes .gib2) :
    mmapAllocPageBytes n 4080 ≤ VaGranularity.slotBytes .gib2 :=
  VerifiedLibraries.Mallocng.mmapAllocPageBytes_le_gib2_of_reallocPhysCost hp hcap

end LibsignalBinary.Proofs.Protocol.PoolAlloc1
