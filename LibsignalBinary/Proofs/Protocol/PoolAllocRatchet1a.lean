/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet -- proof-setup: allow-public-import

/-!
# Pure `RatchetPoolPred` Foundations & `AllocSlotStepTrace` Induction (`Protocol.PoolAllocRatchet1a`)

Thin compatibility facade re-exporting medium-root potential definitions and `AllocSlotStepTrace`
conservation from `Common.PoolPotentialCore` and `Common.PoolPotentialCoreRatchet` in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

open VerifiedLibraries.Mallocng (Gib2IfacePred)
open VerifiedLibraries.Mallocng.Pure (MallocngState MallocngStateInv)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet (RatchetPoolPred ratchetPoolPred_init_gen)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (isMedSc isMedSc_iff medSlotWeight maxMedSlab groupNonFreeSlots)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (isNewRootAt isNewMedRoot newRootPhysAt newRootNonFreeAt newMedPhysSum)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (newMedSlots32 map_set_eq_of_eq all_zero_of_sum_zero)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
  (metaCredit41 slotMetaCredit32 metaCredit41_le slotMetaCredit32_le metaSupplyStep_ratchet_pot)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
  (metaSupplyStep_ratchet_drop NewMedRootsWf MedCarvedStateOk RatchetPoolPred
   ratchetPoolPred_shiftMono)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
  (ratchetPoolPred_slot_bound newMedPhysSum_eq_filter_sum newMedSlots32_64_le_physSum
   ratchetPoolPred_pe_se_floor cloneDepth)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
  (cloneDepth_le_3 groupsSlotRel_med_eq set_med_props set_nonfree_step medCarved_bump_at)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet
  (MappedZeroFreeAt allocSlotStepTrace_ratchet_step)

theorem ratchetPoolPred_init {st : MallocngState} {paFloor saFloor pa pe sa se : Nat}
    (hinv : MallocngStateInv st) (hpe : paFloor + 55556000 ≤ pe) (hse : saFloor + 28313 ≤ se)
    (hgib : Gib2IfacePred st pa pe sa se) :
    RatchetPoolPred st.nextGroupId paFloor saFloor 25000 st pa pe sa se := by
  have hp : paFloor + 256000 + 2212 * 25000 ≤ pe := by
    rw [Nat.add_assoc, show 256000 + 2212 * 25000 = 55556000 from rfl]; exact hpe
  have hs : 32 * (saFloor + 64) + 1892 + 36 * 25000 ≤ 32 * se := by
    have hmul : 32 * (saFloor + 28313) ≤ 32 * se := Nat.mul_le_mul_left 32 hse
    rw [Nat.mul_add] at hmul ⊢
    have h906 : 32 * 64 + 1892 + 36 * 25000 ≤ 32 * 28313 := by decide
    omega
  exact ratchetPoolPred_init_gen (remSeeds := 25000) hinv hp hs hgib

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a
