/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileInv
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds

/-!
# Disjoint 3-Band Burst-Scope Pure Allocator Invariant Base (`BurstPureBase`)

Extends `SlabPoolStateInvAt` into a scoped burst invariant `SlabPoolStateInvBurst` tracking three
disjoint slotted size-class bands on the existing ghost `tempTable` (`some [2#8]` for `sc ≤ 17`,
`some [3#8]` for `18 ≤ sc ≤ 27`, `some [4#8]` for `28 ≤ sc ≤ 36`), plus large slotted `.temp`
(`some [1#8]`) and `sc = 63` `mmap` (`.struct`, no `tempTable` entry), with exact zero-loss
entry (`toBurst`) and exit (`toInvAt`) at `BurstCounts.zero` even when `mallocng` retains
deactivated empty groups and retired `some []` tombstones.

Provides:
1. `BurstTier`, `BurstCounts`, and `tempTableAllocTag` with band/count lemmas.
2. `SlabPoolStateInvBurst` and zero-loss entry/exit (`SlabPoolStateInvAt.toBurst`,
   `SlabPoolStateInvBurst.toInvAt`).
3. Monotonicity, bounds, headroom, and stride lemmas (`.shiftMono`, `.of_budget_sum_le`,
   `.rebudget_zero`, `.tempTable_none_of_ge_nextAllocId`, `.mmap63_bounds`, `.slabBounds`,
   `.to_slabPoolInv`, `.live_block_mmap_le`, `.userAllocSlotsAt_le_slack`,
   `groupStride_le_band_of_rootValid`).

Imports **only** `VerifiedLibraries.Mallocng.Proofs.Pure.*` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Disjoint Burst Tiers & Live Counts -/

/-- Disjoint slotted size-class burst bands below `sc = 37` (`req ≤ 18,700` B). -/
inductive BurstTier where
  | s   -- sc ∈ 0..17  (1..668 B)
  | m1  -- sc ∈ 18..27 (669..4,076 B)
  | m2  -- sc ∈ 28..36 (4,077..18,700 B)
  deriving DecidableEq, Repr

/-- Ghost `tempTable` tag byte distinguishing each burst tier from normal `.temp` (`[1#8]`)
    and retired tombstones (`[]`). -/
@[expose] def BurstTier.tag : BurstTier → List (BitVec 8)
  | .s  => [2#8]
  | .m1 => [3#8]
  | .m2 => [4#8]

/-- Size-class band predicate for each burst tier. -/
@[expose] def BurstTier.inBand : BurstTier → Nat → Prop
  | .s,  c => c ≤ 17
  | .m1, c => 18 ≤ c ∧ c ≤ 27
  | .m2, c => 28 ≤ c ∧ c ≤ 36

/-- Request-size band predicate for each burst tier. -/
@[expose] def BurstTier.reqInBand : BurstTier → Nat → Prop
  | .s,  req => 1 ≤ req ∧ req ≤ 668
  | .m1, req => 669 ≤ req ∧ req ≤ 4076
  | .m2, req => 4077 ≤ req ∧ req ≤ 18700

/-- Profile capacity ceiling for burst tier `t`. -/
@[expose] def BurstTier.maxAt (cfg : SlabPoolProfile) : BurstTier → Nat
  | .s  => cfg.smallTempMax
  | .m1 => cfg.med1TempMax
  | .m2 => cfg.med2TempMax

theorem BurstTier.tag_ne_one (t : BurstTier) : t.tag ≠ [1#8] := by
  cases t <;> decide

theorem BurstTier.tag_ne_nil (t : BurstTier) : t.tag ≠ [] := by
  cases t <;> decide

theorem BurstTier.tag_inj {t1 t2 : BurstTier} (h : t1.tag = t2.tag) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [BurstTier.tag] at h ⊢

theorem BurstTier.inBand_of_choice {t : BurstTier} {req sc : Nat}
    (hreq : t.reqInBand req) (hch : SlottedChoice req sc) : t.inBand sc := by
  have hm : MMAP_THRESHOLD = 131052 := rfl
  cases t with
  | s =>
    dsimp only [BurstTier.reqInBand] at hreq
    exact (SlottedChoice_band_bounds hreq.1 (by omega) hch).1 hreq.2
  | m1 =>
    dsimp only [BurstTier.reqInBand] at hreq
    exact (SlottedChoice_band_bounds (by omega) (by omega) hch).2.1 hreq.1 hreq.2
  | m2 =>
    dsimp only [BurstTier.reqInBand] at hreq
    exact (SlottedChoice_band_bounds (by omega) (by omega) hch).2.2.1 hreq.1 hreq.2

theorem BurstTier.req_lt_mmap {t : BurstTier} {req : Nat} (hreq : t.reqInBand req) :
    1 ≤ req ∧ req < MMAP_THRESHOLD := by
  have hm : MMAP_THRESHOLD = 131052 := rfl
  cases t <;> dsimp only [BurstTier.reqInBand] at hreq <;> omega

/-- Live burst allocation counters across the three disjoint slotted bands. -/
structure BurstCounts where
  s  : Nat := 0
  m1 : Nat := 0
  m2 : Nat := 0
  deriving DecidableEq, Repr

@[expose] def BurstCounts.zero : BurstCounts := ⟨0, 0, 0⟩

@[expose] def BurstCounts.get (bc : BurstCounts) : BurstTier → Nat
  | .s  => bc.s
  | .m1 => bc.m1
  | .m2 => bc.m2

@[expose] def BurstCounts.addTier (bc : BurstCounts) : BurstTier → BurstCounts
  | .s  => { bc with s := bc.s + 1 }
  | .m1 => { bc with m1 := bc.m1 + 1 }
  | .m2 => { bc with m2 := bc.m2 + 1 }

@[expose] def BurstCounts.subTier (bc : BurstCounts) : BurstTier → BurstCounts
  | .s  => { bc with s := bc.s - 1 }
  | .m1 => { bc with m1 := bc.m1 - 1 }
  | .m2 => { bc with m2 := bc.m2 - 1 }

@[expose] def BurstCounts.InBounds (cfg : SlabPoolProfile) (bc : BurstCounts) : Prop :=
  bc.s ≤ cfg.smallTempMax ∧ bc.m1 ≤ cfg.med1TempMax ∧ bc.m2 ≤ cfg.med2TempMax

theorem BurstCounts.zero_inBounds (cfg : SlabPoolProfile) : BurstCounts.zero.InBounds cfg :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem BurstCounts.get_addTier_self (bc : BurstCounts) (t : BurstTier) :
    (bc.addTier t).get t = bc.get t + 1 := by
  cases t <;> rfl

theorem BurstCounts.get_addTier_ne (bc : BurstCounts) {t1 t2 : BurstTier} (hne : t1 ≠ t2) :
    (bc.addTier t1).get t2 = bc.get t2 := by
  cases t1 <;> cases t2 <;> simp [BurstCounts.addTier, BurstCounts.get] at hne ⊢

theorem BurstCounts.get_subTier_self (bc : BurstCounts) (t : BurstTier) :
    (bc.subTier t).get t = bc.get t - 1 := by
  cases t <;> rfl

theorem BurstCounts.get_subTier_ne (bc : BurstCounts) {t1 t2 : BurstTier} (hne : t1 ≠ t2) :
    (bc.subTier t1).get t2 = bc.get t2 := by
  cases t1 <;> cases t2 <;> simp [BurstCounts.subTier, BurstCounts.get] at hne ⊢

theorem BurstCounts.inBounds_addTier {cfg : SlabPoolProfile} {bc : BurstCounts} {t : BurstTier}
    (hb : bc.InBounds cfg) (hadd : bc.get t + 1 ≤ t.maxAt cfg) :
    (bc.addTier t).InBounds cfg := by
  rcases hb with ⟨hs, hm1, hm2⟩
  cases t <;> dsimp only [BurstCounts.addTier, BurstCounts.InBounds, BurstCounts.get, BurstTier.maxAt] at hadd ⊢ <;>
    exact ⟨by omega, by omega, by omega⟩

theorem BurstCounts.inBounds_subTier {cfg : SlabPoolProfile} {bc : BurstCounts} {t : BurstTier}
    (hb : bc.InBounds cfg) : (bc.subTier t).InBounds cfg := by
  rcases hb with ⟨hs, hm1, hm2⟩
  cases t <;> dsimp only [BurstCounts.subTier, BurstCounts.InBounds] <;>
    exact ⟨by omega, by omega, by omega⟩

/-- Update `tempTable` by inserting `some tag` at fresh `allocId`. -/
@[expose] def tempTableAllocTag (tempTable : Nat → Option (List (BitVec 8)))
    (tag : List (BitVec 8)) (allocId : Nat) : Nat → Option (List (BitVec 8)) :=
  fun k' => if k' = allocId then some tag else tempTable k'

/-! ## 2. `SlabPoolStateInvBurst`, Entry/Exit, & Headroom -/

/-- Scoped burst-mode slab-pool invariant over `SlabPoolProfile` (`cfg.useBurst = true`),
    tracking live counts `bc : BurstCounts` across the three disjoint slotted tiers (`[2#8]`,
    `[3#8]`, `[4#8]`) alongside standard `.temp` (`[1#8]`) and `.perm`/`.struct` budgets. -/
structure SlabPoolStateInvBurst (cfg : SlabPoolProfile) (b : PurePoolBudget)
    (bc : BurstCounts) (tempTable : Nat → Option (List (BitVec 8))) (st : MallocngState)
    (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop where
  cfg_valid : cfg.Valid
  use_burst : cfg.useBurst = true
  budget_bounds : b.BudgetBoundsAt cfg
  burst_bounds : bc.InBounds cfg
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
  burst_live_subset : ∀ aid ∈ allUserAllocIds st, (tempTable aid).isSome = true →
    tempTable aid = some [1#8] ∨ tempTable aid = some [2#8] ∨
    tempTable aid = some [3#8] ∨ tempTable aid = some [4#8]
  temp_witness : ∃ tempIds : List Nat,
    tempIds.Nodup ∧ tempIds.length = b.tempUsed ∧
    (∀ aid, tempTable aid = some [1#8] ↔ aid ∈ tempIds)
  tier_witness : ∀ t : BurstTier, ∃ ids : List Nat,
    ids.Nodup ∧ ids.length = bc.get t ∧
    (∀ aid, (aid ∈ allUserAllocIds st ∧ tempTable aid = some t.tag) ↔ aid ∈ ids) ∧
    (∀ aid ∈ ids, ∀ c, aid ∈ userAllocIdsAt st c → t.inBand c)
  paid_witness : ∃ paid : List Nat,
    paid.length = 48 ∧
    paid.sum ≤ b.permSlottedCount + b.structSlottedCount ∧
    paidWeightSum paid ≤ b.permSlottedWeight + b.structSlottedWeight ∧
    (∀ c < 48, nonTempUserAllocSlotsAt st tempTable c ≤ paid.getD c 0) ∧
    (∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paid c + cfg.tempSlackAt c)

/-- Zero-loss entry from `SlabPoolStateInvAt` into `SlabPoolStateInvBurst` at `BurstCounts.zero`. -/
theorem SlabPoolStateInvAt.toBurst {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvAt cfg b tempTable st pa pe sa se) (hbu : cfg.useBurst = true) :
    SlabPoolStateInvBurst cfg b .zero tempTable st pa pe sa se where
  cfg_valid := h.cfg_valid
  use_burst := hbu
  budget_bounds := h.budget_bounds
  burst_bounds := BurstCounts.zero_inBounds cfg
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
  burst_live_subset := fun aid hm hs => Or.inl (h.temp_live_subset aid hm hs)
  temp_witness := h.temp_witness
  tier_witness := fun t => by
    refine ⟨[], List.nodup_nil, by cases t <;> rfl, fun aid => ?_, fun _ hm => by cases hm⟩
    constructor
    · intro ⟨hm, ht⟩
      have h1 := h.temp_live_subset aid hm (by simp [ht])
      rw [ht] at h1; injection h1 with htag
      exact False.elim (t.tag_ne_one htag)
    · intro hm; cases hm
  paid_witness := h.paid_witness

/-- Zero-loss exit from `SlabPoolStateInvBurst` at `BurstCounts.zero` back to `SlabPoolStateInvAt`,
    even when `mallocng` retains deactivated empty groups and retired `some []` tombstones. -/
theorem SlabPoolStateInvBurst.toInvAt {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState} {pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b .zero tempTable st pa pe sa se) :
    SlabPoolStateInvAt cfg b tempTable st pa pe sa se where
  cfg_valid := h.cfg_valid
  budget_bounds := h.budget_bounds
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
  temp_live_subset := fun aid hm hs => by
    rcases h.burst_live_subset aid hm hs with h1 | h2 | h3 | h4
    · exact h1
    · obtain ⟨ids, _, hlen, hiff, _⟩ := h.tier_witness .s
      have hmem := (hiff aid).mp ⟨hm, h2⟩
      cases ids with | nil => cases hmem | cons _ _ => simp [BurstCounts.zero, BurstCounts.get] at hlen
    · obtain ⟨ids, _, hlen, hiff, _⟩ := h.tier_witness .m1
      have hmem := (hiff aid).mp ⟨hm, h3⟩
      cases ids with | nil => cases hmem | cons _ _ => simp [BurstCounts.zero, BurstCounts.get] at hlen
    · obtain ⟨ids, _, hlen, hiff, _⟩ := h.tier_witness .m2
      have hmem := (hiff aid).mp ⟨hm, h4⟩
      cases ids with | nil => cases hmem | cons _ _ => simp [BurstCounts.zero, BurstCounts.get] at hlen
  temp_witness := h.temp_witness
  paid_witness := h.paid_witness

theorem SlabPoolStateInvBurst.shiftMono {cfg : SlabPoolProfile} (b : PurePoolBudget)
    (bc : BurstCounts) (tempTable : Nat → Option (List (BitVec 8))) :
    ∀ (st : MallocngState) (pa1 pa2 pe sa1 sa2 se : Nat),
      pa2 ≤ pa1 → sa2 ≤ sa1 →
      SlabPoolStateInvBurst cfg b bc tempTable st pa1 pe sa1 se →
      SlabPoolStateInvBurst cfg b bc tempTable st pa2 (pa1 - pa2 + pe) sa2 (sa1 - sa2 + se) := by
  intro st pa1 pa2 pe sa1 sa2 se _ _ h
  exact { h with
    phys_conserved := by have := h.phys_conserved; omega
    slots_conserved := by have := h.slots_conserved; omega }

theorem SlabPoolStateInvBurst.of_budget_sum_le {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa1 pe1 sa1 se1 pa2 pe2 sa2 se2 : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa1 pe1 sa1 se1)
    (hpa : pa1 + pe1 ≤ pa2 + pe2) (hsa : sa1 + se1 ≤ sa2 + se2) :
    SlabPoolStateInvBurst cfg b bc tempTable st pa2 pe2 sa2 se2 :=
  { h with
    phys_conserved := Nat.le_trans h.phys_conserved (by omega)
    slots_conserved := Nat.le_trans h.slots_conserved (by omega) }

theorem SlabPoolStateInvBurst.rebudget_zero {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se) :
    SlabPoolStateInvBurst cfg b bc tempTable st 0 (pa + pe) 0 (sa + se) :=
  h.of_budget_sum_le (by omega) (by omega)

theorem SlabPoolStateInvBurst.tempTable_none_of_ge_nextAllocId {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st : MallocngState} {pa pe sa se allocId : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hge : st.nextAllocId ≤ allocId) :
    tempTable allocId = none := by
  cases ht : tempTable allocId with
  | none => rfl
  | some _ => have := h.temp_dom allocId (by simp [ht]); omega

theorem SlabPoolStateInvBurst.mmap63_bounds {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se) :
    mmap63PhysUsed st ≤ b.mmapPhysCapSum ∧
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ b.mmapCount := by
  obtain ⟨h1, h2⟩ := mmap63_phys_and_count_le_live h.state_inv h.pool_inv h.mmap63_req_ge
  exact ⟨Nat.le_trans h1 h.live_mmap_cap, h2 ▸ h.live_mmap_cnt⟩

theorem SlabPoolStateInvBurst.slabBounds {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se) :
    slottedRootPhysUsed st ≤ cfg.bounds.maxSlottedPhys ∧
    slottedMappedGroupCount st ≤ cfg.bounds.maxSlottedMappedGroups ∧
    st.groups.length ≤ cfg.maxGroups := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabBounds_of_paidUserSlotsAt h.cfg_valid h.state_inv h.pool_inv h.root_valid
    h.small_nested_valid h.med_nested_le h.cold_root_le h.cold_small_le hu
    (by omega) (by omega) (by omega)

theorem SlabPoolStateInvBurst.to_slabPoolInv {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se) :
    SlabPoolInv cfg.bounds st (pa + pe) (sa + se) := by
  obtain ⟨paid, _, hp_sum, hp_wt, _, hu⟩ := h.paid_witness
  obtain ⟨⟨hp_c, _, hp_w⟩, ⟨hs_c, hs_w⟩, _, _, hm_c⟩ := h.budget_bounds
  obtain ⟨_, hm_len⟩ := h.mmap63_bounds
  exact slabPoolInv_of_paidUserSlotsAt h.cfg_valid h.state_inv h.pool_inv h.phys_conserved
    h.slots_conserved h.meta_areas_le h.root_valid h.small_nested_valid h.med_nested_le
    h.cold_root_le h.cold_small_le hu (by omega) (by omega) (by omega)

theorem SlabPoolStateInvBurst.live_block_mmap_le {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))} {st : MallocngState}
    {gPos idx allocId req off pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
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
    have hg0_f : g0 ∈ st.groups.filter (·.sc == MMAP_SC) :=
      List.mem_filter.mpr ⟨List.getElem_mem hgPos, beq_iff_eq.mpr h63⟩
    have hcap_g0 : pureMmapPhysCap req ≤ ((groupUserAllocReqs g0).map pureMmapPhysCap).sum := by
      obtain ⟨l1, l2, heq⟩ := List.append_of_mem (List.mem_map_of_mem (f := pureMmapPhysCap) hreq_mem)
      rw [heq, List.sum_append, List.sum_cons]; omega
    have hcap_st : ((groupUserAllocReqs g0).map pureMmapPhysCap).sum ≤ liveMmapCapSum st := by
      obtain ⟨l1, l2, heq⟩ := List.append_of_mem
        (List.mem_map_of_mem (f := fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum) hg0_f)
      unfold liveMmapCapSum; rw [heq, List.sum_append, List.sum_cons]; omega
    have hcnt_g0 : 1 ≤ (groupUserAllocReqs g0).length := by
      cases hr : groupUserAllocReqs g0 with
      | nil => rw [hr] at hreq_mem; cases hreq_mem
      | cons _ _ => simp
    have hcnt_st : (groupUserAllocReqs g0).length ≤ liveMmapCount st := by
      obtain ⟨l1, l2, heq⟩ := List.append_of_mem
        (List.mem_map_of_mem (f := fun g => (groupUserAllocReqs g).length) hg0_f)
      unfold liveMmapCount; rw [heq, List.sum_append, List.sum_cons]; omega
    have h1 : pureMmapCountCost req = 1 := by unfold pureMmapCountCost; simp [hr_ge]
    have := h.live_mmap_cap; have := h.live_mmap_cnt; omega

/-! ## 3. Per-Class Counting Bound & Group Stride Band Bounds -/

/-- Under `SlabPoolStateInvBurst`, live slots in class `c < 48` are bounded by
    `nonTempUserAllocSlotsAt + b.tempUsed + tier_count(c)`, fitting `cfg.tempSlackAt c`
    after adding one newly opened group (`≤ exactMaxRootCnt c`). -/
theorem SlabPoolStateInvBurst.userAllocSlotsAt_le_slack {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st : MallocngState} {pa pe sa se c : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se) (hc : c < 48) :
    userAllocSlotsAt st c + exactMaxRootCnt c ≤
      nonTempUserAllocSlotsAt st tempTable c + cfg.tempSlackAt c := by
  have hnd_all := inv_allUserAllocIds_nodup h.state_inv
  have hnd_c := userAllocIdsAt_nodup c hnd_all
  have hpart := filter_len_partition (fun aid => !(tempTable aid).isSome) (userAllocIdsAt st c)
  have hlen_u : (userAllocIdsAt st c).length = userAllocSlotsAt st c := userAllocIdsAt_length_eq st c
  have hnot_not : (fun aid => !(!(tempTable aid).isSome)) = (fun aid => (tempTable aid).isSome) :=
    funext fun aid => by cases (tempTable aid).isSome <;> rfl
  rw [hlen_u, hnot_not] at hpart
  have hnd_f : ((userAllocIdsAt st c).filter (fun aid => (tempTable aid).isSome)).Nodup :=
    nodup_filter_of_nodup _ hnd_c
  obtain ⟨tempIds, _, hlen_t, hiff_t⟩ := h.temp_witness
  obtain ⟨sIds, _, hlen_s, hiff_s, hband_s⟩ := h.tier_witness .s
  obtain ⟨m1Ids, _, hlen_m1, hiff_m1, hband_m1⟩ := h.tier_witness .m1
  obtain ⟨m2Ids, _, hlen_m2, hiff_m2, hband_m2⟩ := h.tier_witness .m2
  have hbt := h.budget_bounds.2.2.1
  obtain ⟨hbs, hbm1, hbm2⟩ := h.burst_bounds
  have h32 := exactMaxRootCnt_le_32 c
  have hsub_len : ∀ (extra : List Nat),
      (∀ aid ∈ (userAllocIdsAt st c).filter (fun aid => (tempTable aid).isSome),
        aid ∈ tempIds ++ extra) →
      ((userAllocIdsAt st c).filter (fun aid => (tempTable aid).isSome)).length ≤
        tempIds.length + extra.length := fun extra hsub => by
    have h1 := nodup_len_le_of_sub hnd_f hsub
    rw [List.length_append] at h1; exact h1
  unfold nonTempUserAllocSlotsAt SlabPoolProfile.tempSlackAt
  simp only [h.use_burst, ↓reduceIte]
  by_cases h17 : c ≤ 17
  · simp only [h17, ↓reduceIte]
    have hle := hsub_len sIds fun aid ha => by
      obtain ⟨hmc, hsome⟩ := List.mem_filter.mp ha
      have hma := userAllocIdsAt_mem_all hmc
      rcases h.burst_live_subset aid hma hsome with h1 | h2 | h3 | h4
      · exact List.mem_append_left _ ((hiff_t aid).mp h1)
      · exact List.mem_append_right _ ((hiff_s aid).mp ⟨hma, h2⟩)
      · have hb := hband_m1 aid ((hiff_m1 aid).mp ⟨hma, h3⟩) c hmc
        dsimp only [BurstTier.inBand] at hb; omega
      · have hb := hband_m2 aid ((hiff_m2 aid).mp ⟨hma, h4⟩) c hmc
        dsimp only [BurstTier.inBand] at hb; omega
    dsimp only [BurstCounts.get] at hlen_s; omega
  · by_cases h27 : c ≤ 27
    · simp only [h17, h27, ↓reduceIte]
      have hle := hsub_len m1Ids fun aid ha => by
        obtain ⟨hmc, hsome⟩ := List.mem_filter.mp ha
        have hma := userAllocIdsAt_mem_all hmc
        rcases h.burst_live_subset aid hma hsome with h1 | h2 | h3 | h4
        · exact List.mem_append_left _ ((hiff_t aid).mp h1)
        · have hb := hband_s aid ((hiff_s aid).mp ⟨hma, h2⟩) c hmc
          dsimp only [BurstTier.inBand] at hb; omega
        · exact List.mem_append_right _ ((hiff_m1 aid).mp ⟨hma, h3⟩)
        · have hb := hband_m2 aid ((hiff_m2 aid).mp ⟨hma, h4⟩) c hmc
          dsimp only [BurstTier.inBand] at hb; omega
      dsimp only [BurstCounts.get] at hlen_m1; omega
    · by_cases h36 : c ≤ 36
      · simp only [h17, h27, h36, ↓reduceIte]
        have hle := hsub_len m2Ids fun aid ha => by
          obtain ⟨hmc, hsome⟩ := List.mem_filter.mp ha
          have hma := userAllocIdsAt_mem_all hmc
          rcases h.burst_live_subset aid hma hsome with h1 | h2 | h3 | h4
          · exact List.mem_append_left _ ((hiff_t aid).mp h1)
          · have hb := hband_s aid ((hiff_s aid).mp ⟨hma, h2⟩) c hmc
            dsimp only [BurstTier.inBand] at hb; omega
          · have hb := hband_m1 aid ((hiff_m1 aid).mp ⟨hma, h3⟩) c hmc
            dsimp only [BurstTier.inBand] at hb; omega
          · exact List.mem_append_right _ ((hiff_m2 aid).mp ⟨hma, h4⟩)
        dsimp only [BurstCounts.get] at hlen_m2; omega
      · simp only [h17, h27, h36, ↓reduceIte]
        have hle := hsub_len [] fun aid ha => by
          obtain ⟨hmc, hsome⟩ := List.mem_filter.mp ha
          have hma := userAllocIdsAt_mem_all hmc
          rcases h.burst_live_subset aid hma hsome with h1 | h2 | h3 | h4
          · exact List.mem_append_left _ ((hiff_t aid).mp h1)
          · have hb := hband_s aid ((hiff_s aid).mp ⟨hma, h2⟩) c hmc
            dsimp only [BurstTier.inBand] at hb; omega
          · have hb := hband_m1 aid ((hiff_m1 aid).mp ⟨hma, h3⟩) c hmc
            dsimp only [BurstTier.inBand] at hb; omega
          · have hb := hband_m2 aid ((hiff_m2 aid).mp ⟨hma, h4⟩) c hmc
            dsimp only [BurstTier.inBand] at hb; omega
        simp only [List.length_nil, Nat.add_zero] at hle; omega

private theorem steadyRootSlotWeight_band_le :
    ∀ s : Fin 48,
      (s.val ≤ 17 → steadyRootSlotWeight s.val < 4096) ∧
      (s.val ≤ 27 → steadyRootSlotWeight s.val < 8192) := by
  decide

/-- Under `RootGroupValid`, a slotted group in Band `S` (`g.sc ≤ 17`) cannot be a single-slot
    `mmap` group, so `g.stride = sizeClassStride g.sc ≤ 672`; and a group in Band `M1`
    (`g.sc ≤ 27`) has at most `1` page if single-slot `mmap`, so `g.stride ≤ 4080`. -/
theorem groupStride_le_band_of_rootValid {g : GroupDesc} (hrv : RootGroupValid g) :
    (g.sc ≤ 17 → g.stride ≤ 672) ∧ (g.sc ≤ 27 → g.stride ≤ 4080) := by
  constructor
  · intro h17
    have h48 : g.sc < 48 := by omega
    have hstr := (sizeClassStride_band_le h48).1 h17
    by_cases hsingle : g.lastIdx = 0 ∧ 0 < g.mapPages
    · rcases hsingle with ⟨hl0, hmp⟩
      have hrv' := hrv h48 hmp
      have hw := (steadyRootSlotWeight_band_le ⟨g.sc, h48⟩).1 h17
      dsimp only [] at hw; rw [hl0] at hrv'; omega
    · have hor : g.lastIdx ≠ 0 ∨ g.mapPages = 0 := by omega
      have heq : g.stride = sizeClassStride g.sc := by
        unfold GroupDesc.stride; exact groupStride_multi_slot h48 hor
      omega
  · intro h27
    have h48 : g.sc < 48 := by omega
    have hstr := (sizeClassStride_band_le h48).2.1 h27
    by_cases hsingle : g.lastIdx = 0 ∧ 0 < g.mapPages
    · rcases hsingle with ⟨hl0, hmp⟩
      have hrv' := hrv h48 hmp
      have hw := (steadyRootSlotWeight_band_le ⟨g.sc, h48⟩).2 h27
      dsimp only [] at hw; rw [hl0] at hrv'
      have hpb : g.physBytes = g.mapPages * 4096 := rfl
      have hmp1 : g.mapPages ≤ 1 := by omega
      have hgs : g.stride = g.mapPages * 4096 - 16 := by
        unfold GroupDesc.stride groupStride
        simp only [h48, ↓reduceIte, hl0, beq_self_eq_true, Bool.true_and, show (0 < g.mapPages) by omega,
          decide_true]
      omega
    · have hor : g.lastIdx ≠ 0 ∨ g.mapPages = 0 := by omega
      have heq : g.stride = sizeClassStride g.sc := by
        unfold GroupDesc.stride; exact groupStride_multi_slot h48 hor
      omega

end VerifiedLibraries.Mallocng.Pure

end
