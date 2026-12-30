/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileSlab
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds

/-!
# Profile-Parametric Pure Amortized Pool Invariant & Slotted Allocation (`SlabPoolProfileInv`)

Defines `SlabPoolStateInvAt (cfg : SlabPoolProfile)` over `SlabPoolProfileSlab` and `SlabPoolInv`:
1. `SlabPoolStateInvAt` structure, initial witness `SlabPoolStateInvAt_init`, and budget/headroom
   lemmas (`.shiftMono`, `.of_budget_sum_le`, `.rebudget_zero`, `.tempTable_none_of_ge_nextAllocId`,
   `.liveTempCount_le`, `.mmap63_bounds`, `.slabBounds`, `.to_slabPoolInv`, `.pre_call_headroom`,
   `.final_rebudget`).
2. `SlabPoolStateInv.toAt` embedding `SlabPoolStateInv DEFAULT_SLAB_BOUNDS` into
   `SlabPoolStateInvAt DEFAULT_SLAB_PROFILE`.
3. `alloc_temp_step_at`, `SlabPoolStateInvAt_alloc_slotted`, and
   `SlabPoolStateInvAt_live_block_mmap_le`.

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `SlabPoolStateInvAt`, Initial Witness, & Headroom -/

/-- Inductive amortized allocator state invariant parameterized by `cfg : SlabPoolProfile`,
    pairing `PurePoolBudget` and ghost `tempTable` with `MallocngState` and open
    `(physAvail, physExtra, slotsAvail, slotsExtra)`. -/
structure SlabPoolStateInvAt (cfg : SlabPoolProfile) (b : PurePoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) (st : MallocngState)
    (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop where
  cfg_valid : cfg.Valid
  budget_bounds : b.BudgetBoundsAt cfg
  state_inv : MallocngStateInv st
  pool_inv : PoolStructInv st
  phys_conserved : cfg.bounds.physInit ≤ physAvail + physExtra + heapPhysUsed st
  slots_conserved : cfg.bounds.slotsInit ≤ slotsAvail + slotsExtra + heapSlotsUsed st
  meta_areas_le : st.metaAreas.length ≤ cfg.invMaxMetaAreas
  root_valid : ∀ g ∈ st.groups, RootGroupValid g
  small_nested_valid : ∀ g ∈ st.groups, SmallNestedChildValid st g
  med_nested_le : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159
  cold_root_le : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0
  cold_small_le : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0
  slotted_req_lt : ∀ g ∈ st.groups, g.sc < 48 → ∀ req ∈ groupUserAllocReqs g, req < MMAP_THRESHOLD
  mmap63_req_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC → ∀ req ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ req
  live_mmap_cap : liveMmapCapSum st ≤ b.mmapPhysCapSum
  live_mmap_cnt : liveMmapCount st ≤ b.mmapCount
  temp_dom : ∀ aid, (tempTable aid).isSome = true → aid < st.nextAllocId
  temp_live_subset : ∀ aid ∈ allUserAllocIds st, (tempTable aid).isSome = true → tempTable aid = some [1#8]
  temp_witness : ∃ tempIds : List Nat,
    tempIds.Nodup ∧ tempIds.length = b.tempUsed ∧
    (∀ aid, tempTable aid = some [1#8] ↔ aid ∈ tempIds)
  paid_witness : ∃ paid : List Nat,
    paid.length = 48 ∧
    paid.sum ≤ b.permSlottedCount + b.structSlottedCount ∧
    paidWeightSum paid ≤ b.permSlottedWeight + b.structSlottedWeight ∧
    (∀ c < 48, nonTempUserAllocSlotsAt st tempTable c ≤ paid.getD c 0) ∧
    (∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paid c + cfg.tempSlackAt c)

/-- @[inv_witness SlabPoolStateInvAt reachable]
    Initial `.bss` `MallocngState.empty` satisfies `SlabPoolStateInvAt cfg` at `PurePoolBudget.init`. -/
theorem SlabPoolStateInvAt_init {cfg : SlabPoolProfile} (hcfg : cfg.Valid) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT)
    (hphys : cfg.bounds.physInit ≤ physAvail + physExtra)
    (hslots : cfg.bounds.slotsInit ≤ slotsAvail + slotsExtra) :
    SlabPoolStateInvAt cfg PurePoolBudget.init (fun _ => none) (.empty brk0)
      physAvail physExtra slotsAvail slotsExtra where
  cfg_valid := hcfg
  budget_bounds := PurePoolBudget.BudgetBoundsAt_init cfg
  state_inv := MallocngStateInv_init hmin hlim
  pool_inv := PoolStructInv_empty brk0
  phys_conserved := by simp [heapUsed_empty]; omega
  slots_conserved := by simp [heapUsed_empty]; omega
  meta_areas_le := by simp [MallocngState.empty]
  root_valid := by intro _ hg; simp [MallocngState.empty] at hg
  small_nested_valid := by intro _ hg; simp [MallocngState.empty] at hg
  med_nested_le := by intro _ _ _; simp [nestedSlotsAtSc, MallocngState.empty]
  cold_root_le := by intro _ _; simp [coldRootSlotsAt, MallocngState.empty]
  cold_small_le := by intro _ _; simp [coldSmallNestedSlotsAt, MallocngState.empty]
  slotted_req_lt := by intro _ hg; simp [MallocngState.empty] at hg
  mmap63_req_ge := by intro _ hg; simp [MallocngState.empty] at hg
  live_mmap_cap := by simp [liveMmapCapSum, MallocngState.empty, PurePoolBudget.init]
  live_mmap_cnt := by simp [liveMmapCount, MallocngState.empty, PurePoolBudget.init]
  temp_dom := by intro _ hs; simp at hs
  temp_live_subset := by intro _ hm; simp [allUserAllocIds, MallocngState.empty] at hm
  temp_witness := ⟨[], List.nodup_nil, rfl, fun _ => by simp⟩
  paid_witness := ⟨List.replicate 48 0, by simp, by simp [PurePoolBudget.init],
    by rw [paidWeightSum_replicate_zero]; exact Nat.le_refl 0,
    fun _ _ => by simp [nonTempUserAllocSlotsAt, userAllocIdsAt, MallocngState.empty],
    fun _ _ => by simp [usageAtSc, MallocngState.empty]⟩

/-- Embeds `SlabPoolStateInv DEFAULT_SLAB_BOUNDS` into `SlabPoolStateInvAt DEFAULT_SLAB_PROFILE`. -/
theorem SlabPoolStateInv.toAt {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInv DEFAULT_SLAB_BOUNDS b tempTable st pa pe sa se) :
    SlabPoolStateInvAt DEFAULT_SLAB_PROFILE b tempTable st pa pe sa se where
  cfg_valid := DEFAULT_SLAB_PROFILE_valid
  budget_bounds := h.budget_bounds.toAt_default
  state_inv := h.state_inv
  pool_inv := h.pool_inv
  phys_conserved := h.phys_conserved
  slots_conserved := h.slots_conserved
  meta_areas_le := h.meta_areas_le
  root_valid := h.root_valid
  small_nested_valid := h.small_nested_valid
  med_nested_le := h.med_nested_le
  cold_root_le := h.cold_root_le
  cold_small_le := h.cold_small_le
  slotted_req_lt := h.slotted_req_lt
  mmap63_req_ge := h.mmap63_req_ge
  live_mmap_cap := h.live_mmap_cap
  live_mmap_cnt := h.live_mmap_cnt
  temp_dom := h.temp_dom
  temp_live_subset := h.temp_live_subset
  temp_witness := h.temp_witness
  paid_witness := h.paid_witness

theorem SlabPoolStateInvAt.shiftMono {cfg : SlabPoolProfile} (b : PurePoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) :
    ∀ (st : MallocngState) (pa1 pa2 pe sa1 sa2 se : Nat),
      pa2 ≤ pa1 → sa2 ≤ sa1 →
      SlabPoolStateInvAt cfg b tempTable st pa1 pe sa1 se →
      SlabPoolStateInvAt cfg b tempTable st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se) := by
  intro st pa1 pa2 pe sa1 sa2 se _ _ h
  exact { h with
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega }

theorem SlabPoolStateInvAt.of_budget_sum_le {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa1 pe1 sa1 se1 pa2 pe2 sa2 se2 : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa1 pe1 sa1 se1)
    (hpa : pa1 + pe1 ≤ pa2 + pe2) (hsa : sa1 + se1 ≤ sa2 + se2) :
    SlabPoolStateInvAt cfg b tempTable st pa2 pe2 sa2 se2 :=
  { h with
    phys_conserved := Nat.le_trans h.phys_conserved (by omega)
    slots_conserved := Nat.le_trans h.slots_conserved (by omega) }

theorem SlabPoolStateInvAt.rebudget_zero {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    SlabPoolStateInvAt cfg b tempTable st 0 (pa + pe) 0 (sa + se) :=
  h.of_budget_sum_le (by omega) (by omega)

theorem SlabPoolStateInvAt.tempTable_none_of_ge_nextAllocId {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se allocId : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se)
    (hge : st.nextAllocId ≤ allocId) :
    tempTable allocId = none := by
  cases ht : tempTable allocId with
  | none => rfl
  | some _ => have := h.temp_dom allocId (by simp [ht]); omega

theorem SlabPoolStateInvAt.liveTempCount_le {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    liveTempCount st tempTable ≤ b.tempUsed := by
  obtain ⟨tempIds, _, hlen_t, hiff_t⟩ := h.temp_witness
  rw [← hlen_t]
  refine nodup_len_le_of_sub
    (nodup_filter_of_nodup _ (inv_allUserAllocIds_nodup h.state_inv)) fun aid hm => ?_
  obtain ⟨hmem, hsome⟩ := List.mem_filter.mp hm
  exact (hiff_t aid).mp (h.temp_live_subset aid hmem hsome)

theorem SlabPoolStateInvAt.mmap63_bounds {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    mmap63PhysUsed st ≤ b.mmapPhysCapSum ∧
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ b.mmapCount := by
  obtain ⟨h1, h2⟩ := mmap63_phys_and_count_le_live h.state_inv h.pool_inv h.mmap63_req_ge
  exact ⟨Nat.le_trans h1 h.live_mmap_cap, h2 ▸ h.live_mmap_cnt⟩

theorem SlabPoolStateInvAt.slabBounds {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    slottedRootPhysUsed st ≤ cfg.bounds.maxSlottedPhys ∧
    slottedMappedGroupCount st ≤ cfg.bounds.maxSlottedMappedGroups ∧
    st.groups.length ≤ cfg.maxGroups := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabBounds_of_paidUserSlotsAt h.cfg_valid h.state_inv h.pool_inv h.root_valid
    h.small_nested_valid h.med_nested_le h.cold_root_le h.cold_small_le hu
    (by omega) (by omega) (by omega)

theorem SlabPoolStateInvAt.to_slabPoolInv {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    SlabPoolInv cfg.bounds st (pa + pe) (sa + se) := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabPoolInv_of_paidUserSlotsAt h.cfg_valid h.state_inv h.pool_inv h.phys_conserved
    h.slots_conserved h.meta_areas_le h.root_valid h.small_nested_valid h.med_nested_le
    h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

private theorem reallocCost_le_regime {req R cap : Nat}
    (hcap : R + 32768 ≤ cap) (hR : 209715200 ≤ R) (hreq : req ≤ R) :
    mallocPhysCost req ≤ reallocPhysCost req ∧
    mallocSlotsCost req ≤ reallocSlotsCost req ∧
    reallocPhysCost req ≤ cap ∧
    reallocSlotsCost req ≤ 64 := by
  unfold reallocPhysCost reallocSlotsCost mallocPhysCost mallocSlotsCost
    MMAP_THRESHOLD Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  by_cases hlt : req < 131052
  · simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
  · simp only [hlt, ↓reduceIte]; omega

/-- Pre-call `.gib2` request-size and open `(pa + pe, sa + se)` headroom across both whole-run
    regimes (`req ≤ 256 MiB` under `mmapPhysCapSum ≤ 280,000,000` and `mmapCount ≤ 240`, or
    `req ≤ 200 MiB` under `mmapPhysCapSum ≤ 570,000,000` and `mmapCount ≤ 240`), plus
    `metaAllocShift ≤ 17` whenever `st.availMetaAreas = 0`. -/
theorem SlabPoolStateInvAt.pre_call_headroom {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    (∀ req,
      ((req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
       (req ≤ SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) →
        req ≤ 2 ^ 30 ∧ req ≤ MAX_MALLOC_REQ ∧
        mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES ∧
        mallocPhysCost req ≤ reallocPhysCost req ∧
        mallocSlotsCost req ≤ reallocSlotsCost req ∧
        reallocPhysCost req ≤ pa + pe ∧ reallocSlotsCost req ≤ sa + se) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < GIB2_SLOT_BYTES) := by
  have hsinv := h.to_slabPoolInv
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv hsinv.state_inv
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := hs_part
  obtain ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have hpc := hsinv.phys_conserved
  have hsc := hsinv.slots_conserved
  have hma := hsinv.meta_areas_le
  have hsl := hsinv.slotted_phys_le
  have hcomb := hsinv.meta_plus_slotted_mapped_le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hreg1_phys, hreg2_phys, hreg_slots, hphys_lim, _⟩ := h.cfg_valid
  refine ⟨fun req hreg => ?_, fun hav0 => ?_⟩
  · have hreq_268 : req ≤ 268435456 := by
      rcases hreg with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
      · unfold SLAB_REGIME1_MAX_REQ at hr; omega
      · unfold SLAB_REGIME2_MAX_REQ at hr; omega
    have hmax : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hslot : mmapAllocPageBytes req 4080 ≤ GIB2_SLOT_BYTES := by
      unfold mmapAllocPageBytes GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
    rcases hreg with ⟨hr, hcap, hcnt⟩ | ⟨hr, hcap, hcnt⟩
    · obtain ⟨m1, m2, m3, m4⟩ := reallocCost_le_regime (R := SLAB_REGIME1_MAX_REQ) (cap := 268500000)
        (by unfold SLAB_REGIME1_MAX_REQ; omega) (by unfold SLAB_REGIME1_MAX_REQ; omega) hr
      exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩
    · obtain ⟨m1, m2, m3, m4⟩ := reallocCost_le_regime (R := SLAB_REGIME2_MAX_REQ) (cap := 209800000)
        (by unfold SLAB_REGIME2_MAX_REQ; omega) (by unfold SLAB_REGIME2_MAX_REQ; omega) hr
      exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩
  · exact metaAllocShift_le_17_of_avail0 hsinv.state_inv
      (by unfold DEFAULT_SLAB_PHYS_BUDGET at hphys_lim ⊢; omega) hav0

/-- Post-run / arbitrary-state `cfg.finalPhysMin` and `64` `.gib2` `vaSlots` headroom. -/
theorem SlabPoolStateInvAt_final_rebudget {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    cfg.finalPhysMin ≤ pa + pe ∧ 64 ≤ sa + se ∧
    ∃ pe2 se2, cfg.finalPhysMin + pe2 = pa + pe ∧ 64 + se2 = sa + se := by
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv h.state_inv
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == MMAP_SC)).length := hs_part
  have ⟨hsl_phys, hsl_map, _⟩ := h.slabBounds
  have ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have ⟨_, _, _, hb_cap, hb_cnt⟩ := h.budget_bounds
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  obtain ⟨_, _, _, _, _, _, _, _, hfin_phys, hfin_slots, _⟩ := h.cfg_valid
  exact ⟨by omega, by omega, pa + pe - cfg.finalPhysMin, sa + se - 64, by omega, by omega⟩

theorem SlabPoolStateInvAt.final_rebudget {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) :
    cfg.finalPhysMin ≤ pa + pe ∧ 64 ≤ sa + se ∧
    ∃ pe2 se2, cfg.finalPhysMin + pe2 = pa + pe ∧ 64 + se2 = sa + se :=
  SlabPoolStateInvAt_final_rebudget h

/-! ## 2. `tempTable` Step, Slotted Allocation, & Live Block `mmap` Bounds -/

theorem alloc_temp_step_at {cfg : SlabPoolProfile} (k : PureBlockKind) {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st stOut : MallocngState}
    {pa pe sa se aid req : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se)
    (haid_ge : st.nextAllocId ≤ aid)
    (hna_out : stOut.nextAllocId = aid + 1)
    (hall_sub : ∀ x ∈ allUserAllocIds stOut, x = aid ∨ x ∈ allUserAllocIds st) :
    tempTable aid = none ∧
    (∀ x, (tempTableAlloc tempTable k aid x).isSome = true → x < stOut.nextAllocId) ∧
    (∀ x ∈ allUserAllocIds stOut, (tempTableAlloc tempTable k aid x).isSome = true →
      tempTableAlloc tempTable k aid x = some [1#8]) ∧
    (∃ tempIds : List Nat,
      tempIds.Nodup ∧ tempIds.length = (b.recordAlloc k req).tempUsed ∧
      (∀ x, tempTableAlloc tempTable k aid x = some [1#8] ↔ x ∈ tempIds)) := by
  have hnone : tempTable aid = none := h.tempTable_none_of_ge_nextAllocId haid_ge
  refine ⟨hnone, fun x hs => ?_, fun x hm hs => ?_, ?_⟩
  · rw [hna_out]
    cases k with
    | perm | struct => have := h.temp_dom x hs; omega
    | temp =>
      simp only [tempTableAlloc_temp] at hs
      by_cases he : x = aid
      · omega
      · simp only [he, ↓reduceIte] at hs; have := h.temp_dom x hs; omega
  · cases k with
    | perm | struct =>
      rcases hall_sub x hm with rfl | hin
      · simp [hnone] at hs
      · exact h.temp_live_subset x hin hs
    | temp =>
      simp only [tempTableAlloc_temp] at hs ⊢
      by_cases he : x = aid
      · simp [he]
      · simp only [he, ↓reduceIte] at hs ⊢
        rcases hall_sub x hm with rfl | hin
        · exact absurd rfl he
        · exact h.temp_live_subset x hin hs
  · obtain ⟨tempIds, hnd_t, hlen_t, hiff_t⟩ := h.temp_witness
    cases k with
    | perm | struct => exact ⟨tempIds, hnd_t, hlen_t, hiff_t⟩
    | temp =>
      have hnot_in : aid ∉ tempIds := fun hm => by
        have := (hiff_t aid).mpr hm; rw [hnone] at this; cases this
      refine ⟨aid :: tempIds, List.nodup_cons.mpr ⟨hnot_in, hnd_t⟩,
        by simp [hlen_t, PurePoolBudget.recordTempAlloc], fun x => ?_⟩
      simp only [tempTableAlloc_temp, List.mem_cons]
      by_cases he : x = aid
      · subst he; simp
      · simp [he, hiff_t x]

/-- Pure slotted (`1 ≤ req < MMAP_THRESHOLD`, `sc < 48`) allocation transition for
    `SlabPoolStateInvAt cfg` (`.perm`, `.struct`, and `.temp` blocks). -/
theorem SlabPoolStateInvAt_alloc_slotted {cfg : SlabPoolProfile} (k : PureBlockKind)
    {b : PurePoolBudget} {tempTable : Nat → Option (List (BitVec 8))}
    {st stMid stOut : MallocngState}
    {req sc gPos off allocId pa pe sa se physRem slotsRem : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se)
    (hbOut : (b.recordAlloc k req).BudgetBoundsAt cfg)
    (hpos : 1 ≤ req) (hlt_thr : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hchoice : SlottedChoice req sc)
    (hinvOut : MallocngStateInv stOut)
    (haid_ge : st.nextAllocId ≤ allocId) (hna_out : stOut.nextAllocId = allocId + 1)
    (haid_mid : allocId = stMid.nextAllocId)
    (hgPos : gPos < stMid.groups.length)
    (hok : AllocSlotPostOk sc req stMid gPos)
    (hex : ∀ inf, PoolStructInvWithInFlight st inf → PoolStructInvExceptAt stMid gPos inf)
    (hot : AllocSlotOpenTrace sc req st stMid pa sa physRem slotsRem)
    (hstOut : stOut = commitUserAllocState stMid gPos
      { (stMid.groups[gPos]'hgPos) with
        availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
        slots := (stMid.groups[gPos]'hgPos).slots.set
          (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }) :
    SlabPoolStateInvAt cfg (b.recordAlloc k req) (tempTableAlloc tempTable k allocId) stOut
      physRem pe slotsRem se := by
  obtain ⟨hg_sc, hidx, hdr3, hfree⟩ := allocSlotPostOk_free_slot hgPos hok
  obtain ⟨hgPos_ok, _, hpoolOut0, _, _, _, _⟩ :=
    PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hex 0 (h.pool_inv.toInFlight 0))
  have hpoolOut : PoolStructInv stOut := by
    have : hgPos_ok = hgPos := Subsingleton.elim _ _; subst this; exact hstOut ▸ hpoolOut0
  obtain ⟨hphys_mid, hslots_mid, htr⟩ := hot
  obtain ⟨_, _, _, _, _, hma_step, hmed_step, _⟩ := htr.derived hsc48
  obtain ⟨hrv_mid, hpref_mid, hnew_mid, hcross_mid, hu_step, hcr_step, hcs_step⟩ :=
    AllocSlotStepTrace_slab_step_exact hsc48 htr
  let gOut : GroupDesc := { (stMid.groups[gPos]'hgPos) with
    availMask := popLowestBit32 (stMid.groups[gPos]'hgPos).availMask
    slots := (stMid.groups[gPos]'hgPos).slots.set
      (ctz32Pure (stMid.groups[gPos]'hgPos).availMask) (.userAlloc stMid.nextAllocId req off) }
  have hstOut_eq : stOut = commitUserAllocState stMid gPos gOut := hstOut
  obtain ⟨hpref_com, hu_com, hn_com, hcr_com, hcs_com, hps_com, hcg_com, hrv_com, hp_com, hs_com, _⟩ :=
    commitUserAlloc_slab_preserve hgPos hidx hfree (rfl : gOut = _)
  rw [← hstOut_eq] at hpref_com hu_com hn_com hcr_com hcs_com hps_com hcg_com hrv_com hp_com hs_com
  have hrv_out : ∀ g ∈ stOut.groups, RootGroupValid g := hrv_com (hrv_mid h.root_valid)
  have hsnc_out : ∀ g ∈ stOut.groups, SmallNestedChildValid stOut g := by
    refine SmallNestedChildValid_step_of_prefix
      (sc := sc) (inUse := (st.usageByClass.getD sc 0#64).toNat)
      h.state_inv hinvOut h.small_nested_valid
      (hpref_mid.trans hpref_com) (fun j hj hle => ?_) (fun T hT => ?_)
    · have hjM : j < stMid.groups.length := by simp [hstOut_eq, commitUserAllocState] at hj; exact hj
      obtain ⟨h1, h2⟩ := hnew_mid j hjM hle
      obtain ⟨_, e2, e3, e4, _, _, _⟩ := hpref_com.2 j hjM hj
      exact ⟨e2.symm ▸ h1, fun hm0 hs8 => h2 (e4 ▸ hm0) (e2 ▸ hs8) |>.imp (e2.trans ·) (e3 ▸ ·)⟩
    · rw [hps_com T, hcg_com T]; exact hcross_mid T hT
  have hmed_out : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc stOut c ≤ 159 := fun c h9 h19 => by
    rw [hn_com c]; exact hmed_step 0 (h.pool_inv.toInFlight 0) h.med_nested_le c h9 h19
  have hcr_out : ∀ c < 48, coldRootSlotsAt stOut c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0 := fun c hc => by
    rw [hcr_com c]
    rcases hcr_step c hc with heq | ⟨h9, h27, hlt128, _⟩
    · rw [heq]; exact h.cold_root_le c hc
    · have hus : (st.usageByClass.getD c 0#64).toNat = usageAtSc st c := h.pool_inv.usage_sum c hc
      rw [hus] at hlt128; simp only [show 9 ≤ c ∧ c ≤ 27 from ⟨h9, h27⟩, and_self, ↓reduceIte]; omega
  have hcs_out : ∀ c ≤ 8, coldSmallNestedSlotsAt stOut c ≤ if 1 ≤ c then 154 else 0 := fun c hc => by
    rw [hcs_com c]
    rcases (hcs_step c).2 hc with heq | ⟨h1, hlt124, _⟩
    · rw [heq]; exact h.cold_small_le c hc
    · have hus : (st.usageByClass.getD c 0#64).toNat = usageAtSc st c := h.pool_inv.usage_sum c (by omega)
      rw [hus] at hlt124; simp only [h1, ↓reduceIte]; omega
  obtain ⟨hreqs_mid, hm63_reqs_mid, _⟩ := AllocSlotStepTrace_reqs_preserve hsc48 htr
  have hgrps_out : stOut.groups = stMid.groups.set gPos gOut := by simp [hstOut_eq, commitUserAllocState]
  have hm63_reqs_out : (stOut.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs =
      (st.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs := by
    have hg_ne63 : ((stMid.groups[gPos]'hgPos).sc == MMAP_SC) = false :=
      beq_false_of_ne (by rw [hg_sc]; unfold MMAP_SC; omega)
    have hflt : (stMid.groups.set gPos gOut).filter (·.sc == MMAP_SC) =
        stMid.groups.filter (·.sc == MMAP_SC) :=
      filter_set_false (·.sc == MMAP_SC) stMid.groups hgPos gOut hg_ne63 hg_ne63
    rw [hgrps_out, hflt, hm63_reqs_mid]
  have hsl_req_out : ∀ g ∈ stOut.groups, g.sc < 48 → ∀ r ∈ groupUserAllocReqs g, r < MMAP_THRESHOLD := by
    intro g hg hlt48 r hr; rw [hgrps_out] at hg
    rcases List.mem_or_eq_of_mem_set hg with hmM | rfl
    · rcases hreqs_mid g hmM with he | ⟨g0, hg0, esc, er⟩
      · rw [he] at hr; cases hr
      · exact h.slotted_req_lt g0 hg0 (esc ▸ hlt48) r (er ▸ hr)
    · obtain ⟨pre, post, h0, h1⟩ := filterMap_set_split slotUserAllocReq _ hidx
        (.userAlloc stMid.nextAllocId req off)
      rw [hfree] at h0; dsimp only [slotUserAllocReq, Option.toList] at h0 h1
      rw [List.append_nil] at h0; rw [List.append_assoc, List.singleton_append] at h1
      unfold groupUserAllocReqs at hr; dsimp only [gOut] at hr
      rw [h1, List.mem_append, List.mem_cons] at hr
      rcases hr with hp | (rfl | hpo)
      · rcases hreqs_mid _ (List.getElem_mem hgPos) with he | ⟨g0, hg0, esc, er⟩
        · unfold groupUserAllocReqs at he; rw [h0] at he
          exact absurd (List.mem_append_left post hp) (by rw [he]; simp)
        · exact h.slotted_req_lt g0 hg0 (esc ▸ hg_sc ▸ hsc48) r
            (er ▸ by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_left post hp)
      · exact hlt_thr
      · rcases hreqs_mid _ (List.getElem_mem hgPos) with he | ⟨g0, hg0, esc, er⟩
        · unfold groupUserAllocReqs at he; rw [h0] at he
          exact absurd (List.mem_append_right pre hpo) (by rw [he]; simp)
        · exact h.slotted_req_lt g0 hg0 (esc ▸ hg_sc ▸ hsc48) r
            (er ▸ by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_right pre hpo)
  have hm63_req_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr
    have hm : groupUserAllocReqs g ∈ (stOut.groups.filter (·.sc == MMAP_SC)).map groupUserAllocReqs :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr h63⟩)
    rw [hm63_reqs_out] at hm; obtain ⟨g0, hg0_f, hreq_eq⟩ := List.mem_map.mp hm
    obtain ⟨hg0_m, hg0_63⟩ := List.mem_filter.mp hg0_f
    exact h.mmap63_req_ge g0 hg0_m (eq_of_beq hg0_63) r (hreq_eq ▸ hr)
  obtain ⟨_, _, hwt_le, hsc_cost, hmm_cap0, hmm_cnt0⟩ := slottedChoice_le_pureMax hpos hlt_thr hchoice
  have hlive_cap_out : liveMmapCapSum stOut ≤ (b.recordAlloc k req).mmapPhysCapSum := by
    have heq : liveMmapCapSum stOut = liveMmapCapSum st := by
      have hm := congrArg (List.map (fun rs => (rs.map pureMmapPhysCap).sum)) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases k <;> simp [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
      PurePoolBudget.recordStructAlloc, PurePoolBudget.recordTempAlloc, hmm_cap0, h.live_mmap_cap]
  have hlive_cnt_out : liveMmapCount stOut ≤ (b.recordAlloc k req).mmapCount := by
    have heq : liveMmapCount stOut = liveMmapCount st := by
      have hm := congrArg (List.map List.length) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases k <;> simp [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
      PurePoolBudget.recordStructAlloc, PurePoolBudget.recordTempAlloc, hmm_cnt0, h.live_mmap_cnt]
  obtain ⟨hall_tr, hc_tr⟩ := AllocSlotStepTrace_userAllocIds_eq htr
  have hnd_st : (allUserAllocIds st).Nodup := inv_allUserAllocIds_nodup h.state_inv
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  obtain ⟨hfresh_mid, hall_iff, hc_iff⟩ := commitUserAlloc_ids_iff hgPos hidx
    (allocId := allocId) (req := req) (off := off) hfree
    (by simp [gOut]) (by simp [gOut, haid_mid]) hgrps_out hnd_out
  rw [hg_sc] at hc_iff
  have hfresh_st : allocId ∉ allUserAllocIds st := hall_tr ▸ hfresh_mid
  obtain ⟨hnone_aid, htemp_dom_out, htemp_sub_out, htemp_wit_out⟩ :=
    alloc_temp_step_at k (req := req) h haid_ge hna_out
      (fun x hx => by rw [← hall_tr]; exact (hall_iff x).mp hx)
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hltc : liveTempCount st tempTable ≤ cfg.maxTempUsed :=
    Nat.le_trans h.liveTempCount_le h.budget_bounds.2.2.1
  have hslack06 : ∀ s ≤ 6, cfg.tempSlackAt s = cfg.smallSlack0_6 := fun s hs => by
    unfold SlabPoolProfile.tempSlackAt SlabPoolProfile.smallSlack0_6
    cases cfg.useBurst <;> simp [show s ≤ 17 by omega]
  have hts_ge : ∀ c < 48, cfg.maxTempUsed + exactMaxRootCnt c ≤ cfg.tempSlackAt c := fun c _ => by
    have h32 := exactMaxRootCnt_le_32 c
    unfold SlabPoolProfile.tempSlackAt SlabPoolProfile.tempSlack
    cases cfg.useBurst with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true =>
      simp only [↓reduceIte]
      by_cases h17 : c ≤ 17
      · simp only [h17, ↓reduceIte]; omega
      · by_cases h27 : c ≤ 27
        · simp only [h17, h27, ↓reduceIte]; omega
        · by_cases h36 : c ≤ 36
          · simp only [h17, h27, h36, ↓reduceIte]; omega
          · simp only [h17, h27, h36, ↓reduceIte]; omega
  have hnpc_le : ∀ r, nestedParentSlotsAt st r ≤ nestedParentCapAt cfg.smallSlack0_6 paid r :=
    (nestedParentSlotsAt_le_capAt (slack := cfg.smallSlack0_6) h.state_inv h.pool_inv h.root_valid
      h.med_nested_le h.small_nested_valid h.cold_small_le fun s hs => by
        have := hp_u s (by omega); rw [hslack06 s hs] at this
        unfold nestedParentCapAt nestedParentCapWith at this
        simpa [show ¬(14 ≤ s ∧ s ≤ 23) by omega] using this).1
  have hu_bound_paid : ∀ c < 48,
      usageAtSc stOut c ≤ paid.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paid c + cfg.tempSlackAt c := by
    intro c hc; rw [hu_com c]
    rcases hu_step c hc with heq | ⟨hfull, _⟩
    · rw [heq]; exact hp_u c hc
    · have := full_class_usage_eq h.state_inv hfull
      have := userAllocSlotsAt_le_nonTemp_add_temp tempTable c hnd_st
      have := hp_nt c hc; have := hnpc_le c
      have := hts_ge c hc
      omega
  have hpaid_out : ∃ paidOut : List Nat,
      paidOut.length = 48 ∧
      paidOut.sum ≤ (b.recordAlloc k req).permSlottedCount + (b.recordAlloc k req).structSlottedCount ∧
      paidWeightSum paidOut ≤ (b.recordAlloc k req).permSlottedWeight + (b.recordAlloc k req).structSlottedWeight ∧
      (∀ c < 48, nonTempUserAllocSlotsAt stOut (tempTableAlloc tempTable k allocId) c ≤ paidOut.getD c 0) ∧
      (∀ c < 48, usageAtSc stOut c ≤ paidOut.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paidOut c + cfg.tempSlackAt c) := by
    by_cases hkt : k = .temp
    · subst hkt
      refine ⟨paid, hp_len, hp_sum, hp_wt, fun c hc => ?_, hu_bound_paid⟩
      have hnt_eq : nonTempUserAllocSlotsAt stOut (tempTableAlloc tempTable .temp allocId) c =
          nonTempUserAllocSlotsAt st tempTable c :=
        nodup_filter_len_eq _ _ (userAllocIdsAt_nodup c hnd_out) (userAllocIdsAt_nodup c hnd_st) fun x => by
          rw [hc_iff c x, hc_tr c]
          by_cases hx : x = allocId
          · subst hx; simp [tempTableAlloc_temp]; exact fun h1 => absurd (userAllocIdsAt_mem_all h1) hfresh_st
          · simp [tempTableAlloc_temp, hx]
      rw [hnt_eq]; exact hp_nt c hc
    · have hk_ps : k = .perm ∨ k = .struct := by cases k <;> simp at hkt ⊢
      have htab_eq : tempTableAlloc tempTable k allocId = tempTable := by rcases hk_ps with rfl | rfl <;> rfl
      let paidOut := paid.set sc (paid.getD sc 0 + 1)
      refine ⟨paidOut, by simp [paidOut, hp_len], ?_, ?_, fun c hc => ?_, fun c hc => ?_⟩
      · rw [paid_set_incr_sum hp_len hsc48]
        rcases hk_ps with rfl | rfl <;>
          simp only [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
            PurePoolBudget.recordStructAlloc, hsc_cost] <;> omega
      · rw [paidWeightSum_set_incr hp_len hsc48]
        rcases hk_ps with rfl | rfl <;>
          simp only [PurePoolBudget.recordAlloc, PurePoolBudget.recordPerm,
            PurePoolBudget.recordStructAlloc] <;> omega
      · rw [htab_eq]
        by_cases hcs : c = sc
        · subst hcs
          have hins := nodup_filter_len_insert (fun aid => !(tempTable aid).isSome)
            (fun aid => !(tempTable aid).isSome) (userAllocIdsAt_nodup c hnd_st)
            (userAllocIdsAt_nodup c hnd_out) (fun hm => hfresh_st (userAllocIdsAt_mem_all hm))
            (fun x => by rw [hc_iff c x, hc_tr c]; simp) (fun _ _ => rfl)
          have hnt_c := hp_nt c hsc48
          have h1 : (if (!(tempTable allocId).isSome) = true then 1 else 0) = 1 := by rw [hnone_aid]; rfl
          unfold nonTempUserAllocSlotsAt at hnt_c ⊢
          change _ ≤ (paid.set c (paid.getD c 0 + 1)).getD c 0
          rw [hins, h1, paid_set_incr_getD hp_len hsc48 c]; simp only [↓reduceIte]; omega
        · have heq := nodup_filter_len_eq (fun aid => !(tempTable aid).isSome)
            (fun aid => !(tempTable aid).isSome) (userAllocIdsAt_nodup c hnd_out)
            (userAllocIdsAt_nodup c hnd_st) fun x => by rw [hc_iff c x, hc_tr c]; simp [hcs]
          have hnt_c := hp_nt c hc
          unfold nonTempUserAllocSlotsAt at hnt_c ⊢
          change _ ≤ (paid.set sc (paid.getD sc 0 + 1)).getD c 0
          rw [heq, paid_set_incr_getD hp_len hsc48 c]; omega
      · have hub := hu_bound_paid c hc
        have hge : paid.getD c 0 ≤ paidOut.getD c 0 := by
          dsimp only [paidOut]; rw [paid_set_incr_getD hp_len hsc48 c]; split <;> omega
        have hnpc := nestedParentCapAt_mono (slack := cfg.smallSlack0_6) (paid1 := paid) (paid2 := paidOut) (fun s _ => by
          change paid.getD s 0 ≤ (paid.set sc (paid.getD sc 0 + 1)).getD s 0
          rw [paid_set_incr_getD hp_len hsc48 s]; split <;> omega) c
        omega
  obtain ⟨paidOut, hpO_len, hpO_sum, hpO_wt, hpO_nt, hpO_u⟩ := hpaid_out
  have ⟨⟨hpB_c, _, hpB_w⟩, ⟨hsB_c, hsB_w⟩, _, _, hmB_c⟩ := hbOut
  have hm63_eq := (mmap63_phys_and_count_le_live hinvOut hpoolOut hm63_req_out).2
  obtain ⟨_, _, hgrps_len_out⟩ := slabBounds_of_paidUserSlotsAt h.cfg_valid hinvOut hpoolOut hrv_out hsnc_out
    hmed_out hcr_out hcs_out hpO_u (by omega) (by omega) (by omega)
  have hma_cfg := h.cfg_valid.2.2.2.2.2.1
  have hma_out : stOut.metaAreas.length ≤ cfg.invMaxMetaAreas := by
    have hma_eq : stOut.metaAreas.length = stMid.metaAreas.length := by simp [hstOut_eq, commitUserAllocState]
    have hgl_eq : stOut.groups.length = stMid.groups.length := by simp [hstOut_eq, commitUserAllocState]
    rw [hma_eq]
    rcases hma_step 0 (h.pool_inv.toInFlight 0) with heq | ⟨_, _⟩
    · rw [heq]; exact h.meta_areas_le
    · omega
  exact {
    cfg_valid := h.cfg_valid
    budget_bounds := hbOut, state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_com]; have := h.phys_conserved; omega
    slots_conserved := by rw [hs_com]; have := h.slots_conserved; omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    live_mmap_cap := hlive_cap_out, live_mmap_cnt := hlive_cnt_out
    temp_dom := htemp_dom_out, temp_live_subset := htemp_sub_out, temp_witness := htemp_wit_out
    paid_witness := ⟨paidOut, hpO_len, hpO_sum, hpO_wt, hpO_nt, hpO_u⟩ }

private theorem elem_le_list_sum : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | _ :: tl, x, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · simp
    · have := elem_le_list_sum htl; simp; omega

theorem SlabPoolStateInvAt_live_block_mmap_le {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {gPos idx allocId req off pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    pureMmapPhysCap req ≤ b.mmapPhysCapSum ∧
    pureMmapCountCost req ≤ b.mmapCount := by
  let g0 := st.groups[gPos]'hgPos
  have hreq_mem : req ∈ groupUserAllocReqs g0 := by
    unfold groupUserAllocReqs
    obtain ⟨pre, post, heq, _⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.free none)
    rw [hsl] at heq; dsimp only [slotUserAllocReq, Option.toList] at heq
    rw [heq]; simp
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  rcases hgw0.2.2.2.2.2.2.2.2.1 with hlt48 | h63
  · have hr_lt : req < MMAP_THRESHOLD := h.slotted_req_lt g0 (List.getElem_mem hgPos) hlt48 req hreq_mem
    unfold pureMmapPhysCap pureMmapCountCost
    simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
  · have hr_ge : MMAP_THRESHOLD ≤ req := h.mmap63_req_ge g0 (List.getElem_mem hgPos) h63 req hreq_mem
    have hg0_flt : g0 ∈ st.groups.filter (fun g => g.sc == MMAP_SC) :=
      List.mem_filter.mpr ⟨List.getElem_mem hgPos, beq_iff_eq.mpr h63⟩
    have hcap_le_g0 : pureMmapPhysCap req ≤ ((groupUserAllocReqs g0).map pureMmapPhysCap).sum :=
      elem_le_list_sum (List.mem_map_of_mem hreq_mem)
    have hg0_le_all : ((groupUserAllocReqs g0).map pureMmapPhysCap).sum ≤ liveMmapCapSum st :=
      elem_le_list_sum (List.mem_map_of_mem hg0_flt)
    have hcnt_pos : 1 ≤ (groupUserAllocReqs g0).length :=
      List.length_pos_of_mem hreq_mem
    have hg0_cnt_le : (groupUserAllocReqs g0).length ≤ liveMmapCount st :=
      elem_le_list_sum (List.mem_map_of_mem hg0_flt)
    have hn1 : pureMmapCountCost req = 1 := by unfold pureMmapCountCost; simp [hr_ge]
    have := h.live_mmap_cap; have := h.live_mmap_cnt; omega

end VerifiedLibraries.Mallocng.Pure

end
