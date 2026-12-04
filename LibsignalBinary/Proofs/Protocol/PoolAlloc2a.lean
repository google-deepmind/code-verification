/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreClone -- proof-setup: allow-public-import

/-!
# Pure `CodecClonePred` Potential-Conservation Step Proofs (`Protocol.PoolAlloc2a`)

Thin compatibility facade re-exporting clone-pool step conservation lemmas from
`Common.PoolPotentialCore` and `Common.PoolPotentialCoreClone` in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc2a

open VerifiedLibraries.Mallocng.Pure (GroupDesc)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (groupFreeSlots)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (ZeroMaskNoFree zeroMaskNoFree_of_inv groupsSlotRel_preserves_free
   groupFreeSlots_replicate_free filter_len_set_free_to_nonfree)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (filter_map_set_eq_cond map_sum_set_eq slottedChoice_le_5_of_le_64
   medIterCnt exactAllocSlotCnt_eq_medIterCnt)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (large_root_pgLen_fin proc_pageAlignUp_eq)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (metaSupplyStep_drop allocSlotStepTrace_clone_pot amortizedAllocSlots64
   amortizedAllocSlots64_le_mallocSlotsCost amortizedAllocSlots64_le_64_mul)
export LibsignalBinary.Proofs.Common.PoolPotentialCoreClone
  (slottedOpenStep_clone_pot64 mmap63OpenStep_clone_pot64)

theorem filter_sum_set_sub1 :
    ∀ (gs : List GroupDesc) {i : Nat} (hi : i < gs.length) (g' : GroupDesc),
      g'.sc = (gs[i]'hi).sc → groupFreeSlots g' + 1 = groupFreeSlots (gs[i]'hi) →
      (((gs.set i g').filter (·.sc == (gs[i]'hi).sc)).map groupFreeSlots).sum + 1 =
        ((gs.filter (·.sc == (gs[i]'hi).sc)).map groupFreeSlots).sum
  | [], _, hi, _, _, _ => nomatch hi
  | _ :: _, 0, _, _, hsc, hsub => by
    simp only [List.getElem_cons_zero] at hsc hsub ⊢; dsimp only [List.set, List.filter]; simp [hsc]; omega
  | g0 :: tl, j + 1, hi, g', hsc, hsub => by
    have hj := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ] at hsc hsub ⊢
    have ih := filter_sum_set_sub1 tl hj g' hsc hsub
    dsimp only [List.set, List.filter]; cases (g0.sc == (tl[j]'hj).sc) <;> simp <;> omega

end LibsignalBinary.Proofs.Protocol.PoolAlloc2a
