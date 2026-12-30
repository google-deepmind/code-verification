/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.BurstPureBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure

/-!
# Pure Transitions for the Disjoint 3-Band Burst Invariant (`BurstPure`)

Provides all pure allocator state transitions preserving `SlabPoolStateInvBurst`:
1. Slotted allocation (`SlabPoolStateInvBurst_alloc_slotted`, burst tier or `.temp`).
2. Individual-`mmap` `sc = 63` allocation (`SlabPoolStateInvBurst_alloc_mmap63`).
3. Deallocation (`SlabPoolStateInvBurst_free`, burst tier, `.temp`, or `sc = 63` `.struct`).
4. In-place slotted growth `realloc` (`SlabPoolStateInvBurst_realloc_in_place`).
5. `sc = 63` `mremap` growth `realloc` (`SlabPoolStateInvBurst_realloc_mremap`).
6. Burst-tier to `.temp` ghost-tag promotion (`SlabPoolStateInvBurst_retag_to_temp`).

Imports **only** `VerifiedLibraries.Mallocng.Proofs.Pure.*` (`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Slotted Allocation Transition -/

/-- Unified pure slotted (`1 ≤ req < MMAP_THRESHOLD`) allocation transition for `SlabPoolStateInvBurst`:
    `slotKind = some t` allocates a burst tier `t` block (`[2#8]`/`[3#8]`/`[4#8]`, `b` unchanged,
    `bc.addTier t`); `slotKind = none` allocates a standard `.temp` block (`[1#8]`, `b.recordTempAlloc req`,
    `bc` unchanged). -/
theorem SlabPoolStateInvBurst_alloc_slotted {cfg : SlabPoolProfile}
    (slotKind : Option BurstTier)
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st stMid stOut : MallocngState}
    {req sc gPos off allocId pa pe sa se physRem slotsRem : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hpos : 1 ≤ req) (hlt_thr : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hchoice : SlottedChoice req sc)
    (hkind_ok : match slotKind with
      | some t => t.reqInBand req ∧ bc.get t + 1 ≤ t.maxAt cfg
      | none   => (b.recordTempAlloc req).BudgetBoundsAt cfg)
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
    let tag := match slotKind with | some t => t.tag | none => [1#8]
    let bOut := match slotKind with | some _ => b | none => b.recordTempAlloc req
    let bcOut := match slotKind with | some t => bc.addTier t | none => bc
    SlabPoolStateInvBurst cfg bOut bcOut (tempTableAllocTag tempTable tag allocId) stOut
      physRem pe slotsRem se := by
  intro tag bOut bcOut
  obtain ⟨hg_sc, hidx, hdr3, hfree⟩ := allocSlotPostOk_free_slot hgPos hok
  obtain ⟨hgPos_ok, _, hpoolOut0, _, _, _, _⟩ :=
    PoolStructInv_commitUserAlloc_of_postOk (off := off) hsc48 hok (hex 0 (h.pool_inv.toInFlight 0))
  have hpoolOut : PoolStructInv stOut := by
    have : hgPos_ok = hgPos := Subsingleton.elim _ _; subst this; exact hstOut ▸ hpoolOut0
  obtain ⟨_, _, htr⟩ := hot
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
    rw [hgrps_out, filter_set_false (·.sc == MMAP_SC) stMid.groups hgPos gOut hg_ne63 hg_ne63, hm63_reqs_mid]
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
  obtain ⟨_, _, _, _, hmm_cap0, hmm_cnt0⟩ := slottedChoice_le_pureMax hpos hlt_thr hchoice
  have hlive_cap_out : liveMmapCapSum stOut ≤ bOut.mmapPhysCapSum := by
    have heq : liveMmapCapSum stOut = liveMmapCapSum st := by
      have hm := congrArg (List.map (fun rs => (rs.map pureMmapPhysCap).sum)) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases slotKind <;> dsimp only [bOut] <;>
      simp [PurePoolBudget.recordTempAlloc, hmm_cap0, h.live_mmap_cap]
  have hlive_cnt_out : liveMmapCount stOut ≤ bOut.mmapCount := by
    have heq : liveMmapCount stOut = liveMmapCount st := by
      have hm := congrArg (List.map List.length) hm63_reqs_out
      rw [List.map_map, List.map_map] at hm; exact congrArg List.sum hm
    rw [heq]; cases slotKind <;> dsimp only [bOut] <;>
      simp [PurePoolBudget.recordTempAlloc, hmm_cnt0, h.live_mmap_cnt]
  obtain ⟨hall_tr, hc_tr⟩ := AllocSlotStepTrace_userAllocIds_eq htr
  have hnd_st : (allUserAllocIds st).Nodup := inv_allUserAllocIds_nodup h.state_inv
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  obtain ⟨hfresh_mid, hall_iff, hc_iff⟩ := commitUserAlloc_ids_iff hgPos hidx
    (allocId := allocId) (req := req) (off := off) hfree
    (by simp [gOut]) (by simp [gOut, haid_mid]) hgrps_out hnd_out
  rw [hg_sc] at hc_iff
  have hfresh_st : allocId ∉ allUserAllocIds st := hall_tr ▸ hfresh_mid
  have hnone_aid : tempTable allocId = none := h.tempTable_none_of_ge_nextAllocId haid_ge
  have hbOut_bds : bOut.BudgetBoundsAt cfg := by
    cases slotKind <;> dsimp only [bOut]
    · exact hkind_ok
    · exact h.budget_bounds
  have hbcOut_bds : bcOut.InBounds cfg := by
    cases slotKind with
    | none => exact h.burst_bounds
    | some t => exact BurstCounts.inBounds_addTier h.burst_bounds hkind_ok.2
  have htemp_dom_out : ∀ aid, (tempTableAllocTag tempTable tag allocId aid).isSome = true →
      aid < stOut.nextAllocId := fun aid hs => by
    unfold tempTableAllocTag at hs
    by_cases he : aid = allocId
    · omega
    · simp only [he, ↓reduceIte] at hs; have := h.temp_dom aid hs; omega
  have hburst_sub_out : ∀ aid ∈ allUserAllocIds stOut,
      (tempTableAllocTag tempTable tag allocId aid).isSome = true →
      tempTableAllocTag tempTable tag allocId aid = some [1#8] ∨
      tempTableAllocTag tempTable tag allocId aid = some [2#8] ∨
      tempTableAllocTag tempTable tag allocId aid = some [3#8] ∨
      tempTableAllocTag tempTable tag allocId aid = some [4#8] := fun aid hm hs => by
    unfold tempTableAllocTag at hs ⊢
    by_cases he : aid = allocId
    · simp only [he, ↓reduceIte]
      cases slotKind with
      | none => left; rfl
      | some t => cases t <;> dsimp only [tag, BurstTier.tag] <;> simp
    · simp only [he, ↓reduceIte] at hs ⊢
      have hm_st : aid ∈ allUserAllocIds st := by
        rw [← hall_tr]; rcases (hall_iff aid).mp hm with rfl | hm0
        · exact absurd rfl he
        · exact hm0
      exact h.burst_live_subset aid hm_st hs
  have htemp_wit_out : ∃ tempIds : List Nat,
      tempIds.Nodup ∧ tempIds.length = bOut.tempUsed ∧
      (∀ aid, tempTableAllocTag tempTable tag allocId aid = some [1#8] ↔ aid ∈ tempIds) := by
    obtain ⟨tempIds, hnd_t, hlen_t, hiff_t⟩ := h.temp_witness
    have hna : allocId ∉ tempIds := fun hm => by rw [(hiff_t allocId).mpr hm] at hnone_aid; cases hnone_aid
    cases slotKind with
    | none =>
      refine ⟨allocId :: tempIds, List.nodup_cons.mpr ⟨hna, hnd_t⟩, ?_, fun aid => ?_⟩
      · dsimp only [bOut, PurePoolBudget.recordTempAlloc]; simp [hlen_t]
      · unfold tempTableAllocTag; by_cases he : aid = allocId <;> simp [he, tag, hiff_t aid]
    | some t =>
      refine ⟨tempIds, hnd_t, hlen_t, fun aid => ?_⟩
      unfold tempTableAllocTag; by_cases he : aid = allocId
      · subst he; simp [tag, t.tag_ne_one, hna]
      · simp [he, hiff_t aid]
  have htier_wit_out : ∀ t : BurstTier, ∃ ids : List Nat,
      ids.Nodup ∧ ids.length = bcOut.get t ∧
      (∀ aid, (aid ∈ allUserAllocIds stOut ∧ tempTableAllocTag tempTable tag allocId aid = some t.tag) ↔ aid ∈ ids) ∧
      (∀ aid ∈ ids, ∀ c, aid ∈ userAllocIdsAt stOut c → t.inBand c) := by
    intro t
    obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t
    have hna : allocId ∉ ids := fun hm => hfresh_st ((hiff_i allocId).mpr hm).1
    cases slotKind with
    | none =>
      refine ⟨ids, hnd_i, hlen_i, fun aid => ?_, fun aid hm c hmc => ?_⟩
      · unfold tempTableAllocTag
        by_cases he : aid = allocId
        · rcases he with rfl
          simp [tag, t.tag_ne_one.symm, hna]
        · simp only [he, ↓reduceIte]
          have hma : aid ∈ allUserAllocIds stOut ↔ aid ∈ allUserAllocIds st := by
            rw [hall_iff aid, hall_tr]; simp [he]
          rw [hma]; exact hiff_i aid
      · have hne : aid ≠ allocId := fun he => hna (he ▸ hm)
        have hmc_st : aid ∈ userAllocIdsAt st c := by
          rw [hc_iff c aid, hc_tr c] at hmc
          rcases hmc with ⟨_, rfl⟩ | h0
          · exact absurd rfl hne
          · exact h0
        exact hband_i aid hm c hmc_st
    | some t0 =>
      by_cases hteq : t = t0
      · subst hteq
        have hband_sc : t.inBand sc := BurstTier.inBand_of_choice hkind_ok.1 hchoice
        refine ⟨allocId :: ids, List.nodup_cons.mpr ⟨hna, hnd_i⟩,
          by dsimp only [bcOut]; rw [BurstCounts.get_addTier_self, List.length_cons, hlen_i],
          fun aid => ?_, fun aid hm c hmc => ?_⟩
        · unfold tempTableAllocTag
          by_cases he : aid = allocId
          · subst aid
            have hin_out : allocId ∈ allUserAllocIds stOut := (hall_iff allocId).mpr (Or.inl rfl)
            simp [tag, hin_out]
          · simp only [he, ↓reduceIte, List.mem_cons, false_or]
            have hma : aid ∈ allUserAllocIds stOut ↔ aid ∈ allUserAllocIds st := by
              rw [hall_iff aid, hall_tr]; simp [he]
            rw [hma]; exact hiff_i aid
        · rcases List.mem_cons.mp hm with heq | hmi
          · subst heq
            rw [hc_iff c aid, hc_tr c] at hmc
            rcases hmc with ⟨rfl, _⟩ | hbad
            · exact hband_sc
            · exact absurd (userAllocIdsAt_mem_all hbad) hfresh_st
          · have hne : aid ≠ allocId := fun he => hna (he ▸ hmi)
            rw [hc_iff c aid, hc_tr c] at hmc
            rcases hmc with ⟨_, rfl⟩ | h0
            · exact absurd rfl hne
            · exact hband_i aid hmi c h0
      · refine ⟨ids, hnd_i, by dsimp only [bcOut]; rw [BurstCounts.get_addTier_ne _ (Ne.symm hteq), hlen_i],
          fun aid => ?_, fun aid hm c hmc => ?_⟩
        · unfold tempTableAllocTag
          by_cases he : aid = allocId
          · rcases he with rfl
            have hne_tag : t0.tag ≠ t.tag := fun heq => hteq (BurstTier.tag_inj heq.symm)
            simp [tag, hne_tag, hna]
          · simp only [he, ↓reduceIte]
            have hma : aid ∈ allUserAllocIds stOut ↔ aid ∈ allUserAllocIds st := by
              rw [hall_iff aid, hall_tr]; simp [he]
            rw [hma]; exact hiff_i aid
        · have hne : aid ≠ allocId := fun he => hna (he ▸ hm)
          rw [hc_iff c aid, hc_tr c] at hmc
          rcases hmc with ⟨_, rfl⟩ | h0
          · exact absurd rfl hne
          · exact hband_i aid hm c h0
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hslack06 : ∀ s ≤ 6, cfg.tempSlackAt s = cfg.smallSlack0_6 := fun s hs => by
    unfold SlabPoolProfile.tempSlackAt SlabPoolProfile.smallSlack0_6
    simp [h.use_burst, show s ≤ 17 by omega]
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
      have := h.userAllocSlotsAt_le_slack hc
      have := hp_nt c hc; have := hnpc_le c
      omega
  have hp_nt_out : ∀ c < 48,
      nonTempUserAllocSlotsAt stOut (tempTableAllocTag tempTable tag allocId) c ≤ paid.getD c 0 := by
    intro c hc
    have hnt_eq : nonTempUserAllocSlotsAt stOut (tempTableAllocTag tempTable tag allocId) c =
        nonTempUserAllocSlotsAt st tempTable c :=
      nodup_filter_len_eq _ _ (userAllocIdsAt_nodup c hnd_out) (userAllocIdsAt_nodup c hnd_st) fun x => by
        rw [hc_iff c x, hc_tr c]
        by_cases hx : x = allocId
        · subst hx; simp [tempTableAllocTag]; exact fun h1 => absurd (userAllocIdsAt_mem_all h1) hfresh_st
        · simp [tempTableAllocTag, hx]
    rw [hnt_eq]; exact hp_nt c hc
  have hps_bOut : bOut.permSlottedCount + bOut.structSlottedCount =
      b.permSlottedCount + b.structSlottedCount ∧
      bOut.permSlottedWeight + bOut.structSlottedWeight =
      b.permSlottedWeight + b.structSlottedWeight := by
    cases slotKind <;> dsimp only [bOut] <;> simp [PurePoolBudget.recordTempAlloc]
  have ⟨⟨hpB_c, _, hpB_w⟩, ⟨hsB_c, hsB_w⟩, _, _, hmB_c⟩ := hbOut_bds
  have hm63_eq := (mmap63_phys_and_count_le_live hinvOut hpoolOut hm63_req_out).2
  obtain ⟨_, _, hgrps_len_out⟩ := slabBounds_of_paidUserSlotsAt h.cfg_valid hinvOut hpoolOut hrv_out hsnc_out
    hmed_out hcr_out hcs_out hu_bound_paid (by omega) (by omega) (by omega)
  have hma_cfg := h.cfg_valid.2.2.2.2.2.1
  have hma_out : stOut.metaAreas.length ≤ cfg.invMaxMetaAreas := by
    have hma_eq : stOut.metaAreas.length = stMid.metaAreas.length := by simp [hstOut_eq, commitUserAllocState]
    have hgl_eq : stOut.groups.length = stMid.groups.length := by simp [hstOut_eq, commitUserAllocState]
    rw [hma_eq]
    rcases hma_step 0 (h.pool_inv.toInFlight 0) with heq | ⟨_, _⟩
    · rw [heq]; exact h.meta_areas_le
    · omega
  exact {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := hbOut_bds, burst_bounds := hbcOut_bds
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_com]; have := h.phys_conserved; omega
    slots_conserved := by rw [hs_com]; have := h.slots_conserved; omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    live_mmap_cap := hlive_cap_out, live_mmap_cnt := hlive_cnt_out
    temp_dom := htemp_dom_out, burst_live_subset := hburst_sub_out
    temp_witness := htemp_wit_out, tier_witness := htier_wit_out
    paid_witness := ⟨paid, hp_len, by omega, by omega, hp_nt_out, hu_bound_paid⟩ }

/-! ## 2. Individual-`mmap` (`sc = 63`), `free`, `realloc`, & Ghost-Tag Promotion Transitions -/

/-- Pure individual-`mmap` (`MMAP_THRESHOLD ≤ req`, `sc = 63`, `.struct`, `tempTable` & `bc`
    unchanged) allocation transition for `SlabPoolStateInvBurst`. -/
theorem SlabPoolStateInvBurst_alloc_mmap63 {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st stOut : MallocngState} {newG : GroupDesc}
    {req off pa pe sa se physRem slotsRem : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hbOut : (b.recordStructAlloc req).BudgetBoundsAt cfg)
    (hge_thr : MMAP_THRESHOLD ≤ req)
    (hpa_ge : Arm64.Process.pageAlignUp (req + 20) + 4096 ≤ pa)
    (hsa_ge : 4 ≤ sa)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (hna_out : stOut.nextAllocId = st.nextAllocId + 1)
    (hsc63 : newG.sc = MMAP_SC) (hmp_pos : 0 < newG.mapPages)
    (hpb_eq : newG.physBytes = Arm64.Process.pageAlignUp (req + 20))
    (hsl : newG.slots = [.userAlloc st.nextAllocId req off])
    (hgrps : stOut.groups = st.groups ++ [newG])
    (hma_cases :
      (stOut.metaAreas.length = st.metaAreas.length ∧
        physRem = pa - Arm64.Process.pageAlignUp (req + 20) ∧ slotsRem = sa - 2) ∨
      (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
        stOut.metaAreas.length = st.metaAreas.length + 1 ∧
        pa - Arm64.Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ sa - 4 ≤ slotsRem)) :
    SlabPoolStateInvBurst cfg (b.recordStructAlloc req) bc tempTable stOut
      physRem pe slotsRem se := by
  have hne48 : ¬ newG.sc < 48 := by rw [hsc63]; unfold MMAP_SC; omega
  have hne_c : ∀ c < 48, (newG.sc == c) = false := fun c _ =>
    beq_false_of_ne (by rw [hsc63]; unfold MMAP_SC; omega)
  have hrv_out : ∀ g ∈ stOut.groups, RootGroupValid g := fun g hg => by
    rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (h.root_valid g) fun heq => fun hlt => absurd (heq ▸ hlt) hne48
  have hsnc_out : ∀ g ∈ stOut.groups, SmallNestedChildValid stOut g := by
    intro cg hcg hmp0 hle8
    rw [hgrps, List.mem_append, List.mem_singleton] at hcg
    rcases hcg with hold | heq_cg
    · obtain ⟨c1, c2, c3, c4⟩ := h.small_nested_valid cg hold hmp0 hle8
      refine ⟨c1, c2, c3, fun h6 hb0 pg hpg idx hps => ?_⟩
      rw [hgrps, List.mem_append, List.mem_singleton] at hpg
      rcases hpg with hp_old | heq_pg
      · exact c4 h6 hb0 pg hp_old idx hps
      · subst heq_pg
        obtain ⟨pg0, hpg0, hid0, _⟩ :=
          h.state_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 cg hold pg.groupId idx hps
        have hgid_nd := inv_group_nodup hinvOut
        rw [hgrps, List.map_append, List.nodup_append] at hgid_nd
        exact absurd hid0 (hgid_nd.2.2 pg0.groupId (List.mem_map_of_mem hpg0) pg.groupId (by simp))
    · subst heq_cg; omega
  have hmed_out : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc stOut c ≤ 159 := fun c h9 h19 => by
    have heq : nestedSlotsAtSc stOut c = nestedSlotsAtSc st c := by
      unfold nestedSlotsAtSc; rw [hgrps, List.filter_append, List.filter_cons, hne_c c (by omega)]; simp
    rw [heq]; exact h.med_nested_le c h9 h19
  have hcr_out : ∀ c < 48, coldRootSlotsAt stOut c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0 := fun c hc => by
    have heq : coldRootSlotsAt stOut c = coldRootSlotsAt st c := by
      unfold coldRootSlotsAt; rw [hgrps, List.filter_append, List.filter_cons, hne_c c hc]; simp
    rw [heq]; exact h.cold_root_le c hc
  have hcs_out : ∀ c ≤ 8, coldSmallNestedSlotsAt stOut c ≤ if 1 ≤ c then 154 else 0 := fun c hc => by
    have heq : coldSmallNestedSlotsAt stOut c = coldSmallNestedSlotsAt st c := by
      unfold coldSmallNestedSlotsAt; rw [hgrps, List.filter_append, List.filter_cons, hne_c c (by omega)]; simp
    rw [heq]; exact h.cold_small_le c hc
  have hsl_req_out : ∀ g ∈ stOut.groups, g.sc < 48 → ∀ r ∈ groupUserAllocReqs g, r < MMAP_THRESHOLD := by
    intro g hg hlt48; rw [hgrps, List.mem_append, List.mem_singleton] at hg
    exact hg.elim (fun hold => h.slotted_req_lt g hold hlt48) fun heq => absurd (heq ▸ hlt48) hne48
  have hm63_req_out : ∀ g ∈ stOut.groups, g.sc = MMAP_SC → ∀ r ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ r := by
    intro g hg h63 r hr; rw [hgrps, List.mem_append, List.mem_singleton] at hg
    rcases hg with hold | heq
    · exact h.mmap63_req_ge g hold h63 r hr
    · subst heq; unfold groupUserAllocReqs at hr; rw [hsl] at hr; simp [slotUserAllocReq] at hr; omega
  have hsc_cost0 : pureSlottedCountCost req = 0 := by unfold pureSlottedCountCost; simp [show ¬ req < MMAP_THRESHOLD by omega]
  have hwt_cost0 : pureMaxSlottedWeight req = 0 := by unfold pureMaxSlottedWeight; simp [hge_thr]
  have hmm_cnt : pureMmapCountCost req = 1 := by unfold pureMmapCountCost; simp [hge_thr]
  have hlive_cap_out : liveMmapCapSum stOut ≤ (b.recordStructAlloc req).mmapPhysCapSum := by
    have heq : liveMmapCapSum stOut = liveMmapCapSum st + pureMmapPhysCap req := by
      unfold liveMmapCapSum; rw [hgrps, List.filter_append, List.filter_cons]
      simp [hsc63, groupUserAllocReqs, hsl, slotUserAllocReq]
    rw [heq]; have := h.live_mmap_cap; simp only [PurePoolBudget.recordStructAlloc]; omega
  have hlive_cnt_out : liveMmapCount stOut ≤ (b.recordStructAlloc req).mmapCount := by
    have heq : liveMmapCount stOut = liveMmapCount st + 1 := by
      unfold liveMmapCount; rw [hgrps, List.filter_append, List.filter_cons]
      simp [hsc63, groupUserAllocReqs, hsl, slotUserAllocReq]
    rw [heq]; have := h.live_mmap_cnt; simp only [PurePoolBudget.recordStructAlloc, hmm_cnt]; omega
  have hnd_st : (allUserAllocIds st).Nodup := inv_allUserAllocIds_nodup h.state_inv
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  obtain ⟨_, hall_iff, hc_iff⟩ := insertMmap63_ids_iff hsc63 hsl hgrps hnd_out
  have hnone_na : tempTable st.nextAllocId = none := h.tempTable_none_of_ge_nextAllocId (Nat.le_refl _)
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hu_out : ∀ c < 48, usageAtSc stOut c = usageAtSc st c := fun c hc => by
    unfold usageAtSc; rw [hgrps, List.filter_append, List.filter_cons, hne_c c hc]; simp
  have hnt_out : ∀ c < 48, nonTempUserAllocSlotsAt stOut tempTable c =
      nonTempUserAllocSlotsAt st tempTable c := fun c hc => by
    have hc_ne : c ≠ MMAP_SC := by unfold MMAP_SC; omega
    refine nodup_filter_len_eq _ _ (userAllocIdsAt_nodup c hnd_out) (userAllocIdsAt_nodup c hnd_st) fun x => ?_
    rw [hc_iff c x]; simp [hc_ne]
  have hma_cfg := h.cfg_valid.2.2.2.2.2.1
  have hma_out : stOut.metaAreas.length ≤ cfg.invMaxMetaAreas := by
    rcases hma_cases with ⟨heq, _, _⟩ | ⟨hf0, ha0, hinc, _, _⟩
    · rw [heq]; exact h.meta_areas_le
    · have ⟨_, _, hgrps_st⟩ := h.slabBounds
      have hms := h.pool_inv.meta_supply; rw [hf0, ha0] at hms; simp only [List.length_nil] at hms; omega
  have hphys_sum : (stOut.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum + Arm64.Process.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hpb_eq]
  have hmc_out : mappedGroupCount stOut = mappedGroupCount st + 1 := by
    unfold mappedGroupCount; rw [hgrps, List.filter_append, List.filter_cons]; simp [hmp_pos]
  exact {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := hbOut, burst_bounds := h.burst_bounds
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by
      have hpc := h.phys_conserved; unfold heapPhysUsed at hpc ⊢; rw [hphys_sum]
      rcases hma_cases with ⟨hm, hp_rem, _⟩ | ⟨_, _, hm, hp_rem, _⟩ <;> omega
    slots_conserved := by
      have hsc := h.slots_conserved; unfold heapSlotsUsed at hsc ⊢; rw [hmc_out]
      rcases hma_cases with ⟨hm, _, hs_rem⟩ | ⟨_, _, hm, _, hs_rem⟩ <;> omega
    meta_areas_le := hma_out, root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := hmed_out, cold_root_le := hcr_out, cold_small_le := hcs_out
    slotted_req_lt := hsl_req_out, mmap63_req_ge := hm63_req_out
    live_mmap_cap := hlive_cap_out, live_mmap_cnt := hlive_cnt_out
    temp_dom := fun aid hs => by have := h.temp_dom aid hs; omega
    burst_live_subset := fun aid hm hs => by
      rcases (hall_iff aid).mp hm with rfl | hst
      · rw [hnone_na] at hs; cases hs
      · exact h.burst_live_subset aid hst hs
    temp_witness := h.temp_witness
    tier_witness := fun t => by
      obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t
      refine ⟨ids, hnd_i, hlen_i, fun aid => ?_, fun aid hm c hmc => ?_⟩
      · rw [hall_iff aid]
        constructor
        · intro ⟨hor, ht⟩
          rcases hor with rfl | hst
          · rw [hnone_na] at ht; cases ht
          · exact (hiff_i aid).mp ⟨hst, ht⟩
        · intro hm; obtain ⟨hst, ht⟩ := (hiff_i aid).mpr hm; exact ⟨Or.inr hst, ht⟩
      · rw [hc_iff c aid] at hmc
        rcases hmc with ⟨_, rfl⟩ | hst
        · have ht := ((hiff_i st.nextAllocId).mpr hm).2
          rw [hnone_na] at ht; cases ht
        · exact hband_i aid hm c hst
    paid_witness := ⟨paid, hp_len,
      by simp only [PurePoolBudget.recordStructAlloc, hsc_cost0]; omega,
      by simp only [PurePoolBudget.recordStructAlloc, hwt_cost0]; omega,
      fun c hc => by rw [hnt_out c hc]; exact hp_nt c hc,
      fun c hc => by rw [hu_out c hc]; exact hp_u c hc⟩ }

private theorem burst_nodup_erase_props {xs : List Nat} {a : Nat}
    (hnd : xs.Nodup) (hin : a ∈ xs) :
    (xs.erase a).Nodup ∧ (xs.erase a).length + 1 = xs.length ∧
    (∀ x, x ∈ xs.erase a ↔ x ∈ xs ∧ x ≠ a) := by
  refine ⟨hnd.erase a, ?_, fun x => ?_⟩
  · have hlen := List.length_erase_of_mem hin
    have hpos : 0 < xs.length := List.length_pos_of_mem hin
    omega
  · constructor
    · intro hm
      refine ⟨List.mem_of_mem_erase hm, fun he => ?_⟩
      subst he; exact List.Nodup.not_mem_erase hnd hm
    · intro ⟨hm, hne⟩
      exact (List.mem_erase_of_ne hne).mpr hm

/-- Unified pure `free` transition for `SlabPoolStateInvBurst`:
    - `freeKind = some (some t)`: burst tier `t` (`tempTable allocId = some t.tag`, retired to
      `some []`, `bc.subTier t`, `b` unchanged);
    - `freeKind = some none`: large slotted `.temp` (`tempTable allocId = some [1#8]`, retired
      to `some []`, `b.recordFree .temp req`, `bc` unchanged);
    - `freeKind = none`: `sc = 63` `.struct` (`tempTable` unchanged, `b.recordFree .struct req`,
      `bc` unchanged). -/
theorem SlabPoolStateInvBurst_free {cfg : SlabPoolProfile}
    (freeKind : Option (Option BurstTier))
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st stOut : MallocngState}
    {gPos idx allocId req off unmapPages pa pe sa se : Nat} {hdr3 : BitVec 8 × BitVec 16}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hfree_ok : match freeKind with
      | some (some t) => tempTable allocId = some t.tag ∧ req < MMAP_THRESHOLD
      | some none     => tempTable allocId = some [1#8]
      | none          => MMAP_THRESHOLD ≤ req)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hinvOut : MallocngStateInv stOut) (hpoolOut : PoolStructInv stOut)
    (htbl : stOut.allocTable = fun k' => if k' = allocId then some [] else st.allocTable k')
    (hma_eq : stOut.metaAreas.length = st.metaAreas.length)
    (hphys_sum : (stOut.groups.map GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map GroupDesc.physBytes).sum)
    (hmc_eq : (stOut.groups.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length)
    (href_le : freePhysRefund req ≤ unmapPages * 4096)
    (hsub_vac : PureGroupsSubPreserved stOut.groups (vacateSlotState st gPos idx hdr3).groups) :
    let bOut := match freeKind with
      | some (some _) => b
      | some none     => b.recordFree .temp req
      | none          => b.recordFree .struct req
    let bcOut := match freeKind with
      | some (some t) => bc.subTier t
      | some none     => bc
      | none          => bc
    let tempOut := match freeKind with
      | some _ => tempTableRetire tempTable allocId
      | none   => tempTable
    SlabPoolStateInvBurst cfg bOut bcOut tempOut stOut
      (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  intro bOut bcOut tempOut
  let stVac := vacateSlotState st gPos idx hdr3
  let g0 := st.groups[gPos]'hgPos
  let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
  have hvac_grps : stVac.groups = st.groups.set gPos g1 := by
    dsimp only [stVac, vacateSlotState, g0, g1]; rw [List.getElem?_eq_getElem hgPos]
  obtain ⟨preR, postR, hg0_reqs, hg1_reqs⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.free (some hdr3))
  rw [hsl] at hg0_reqs; dsimp only [slotUserAllocReq, Option.toList] at hg0_reqs hg1_reqs
  rw [List.append_assoc, List.singleton_append] at hg0_reqs; rw [List.append_nil] at hg1_reqs
  have hsub_orig : ∀ gOut ∈ stOut.groups, ∃ g ∈ st.groups,
      gOut.groupId = g.groupId ∧ gOut.sc = g.sc ∧ gOut.lastIdx = g.lastIdx ∧
      gOut.mapPages = g.mapPages ∧ gOut.stride = g.stride ∧ gOut.parentSlot = g.parentSlot ∧
      (∀ r ∈ groupUserAllocReqs gOut, r ∈ groupUserAllocReqs g) := by
    intro gOut hgOut
    obtain ⟨gv, hgv, e1, e2, e3, e4, e5, e6, e7⟩ := hsub_vac gOut hgOut
    rw [hvac_grps] at hgv
    rcases List.mem_or_eq_of_mem_set hgv with hm | rfl
    · exact ⟨gv, hm, e1, e2, e3, e4, e5, e6, fun r hr => e7 ▸ hr⟩
    · refine ⟨g0, List.getElem_mem hgPos, e1, e2, e3, e4, e5, e6, fun r hr => ?_⟩
      rw [e7] at hr; unfold groupUserAllocReqs at hr ⊢; dsimp only [g1] at hr
      rw [hg1_reqs, List.mem_append] at hr; rw [hg0_reqs]
      exact hr.elim (List.mem_append_left _) fun hp => List.mem_append_right _ (List.mem_cons_of_mem _ hp)
  have hgid_out := inv_group_nodup hinvOut
  have hgid_st := inv_group_nodup h.state_inv
  have hgid_vac : (stVac.groups.map GroupDesc.groupId).Nodup := by
    have heq : stVac.groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId := by
      rw [hvac_grps, List.map_set]
      have hid : g1.groupId = (st.groups.map GroupDesc.groupId)[gPos]'(by simp [hgPos]) := by simp [g1, g0]
      rw [hid, List.set_getElem_self]
    rw [heq]; exact hgid_st
  have hmon : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      (∀ gOut g, gOut.sc = g.sc → gOut.lastIdx = g.lastIdx → gOut.mapPages = g.mapPages →
        p gOut = p g ∧ f gOut = f g) →
      ((stOut.groups.filter p).map f).sum ≤ ((st.groups.filter p).map f).sum :=
    fun p f hpf => nodup_sub_filter_sum_le hgid_out hgid_st p f fun gOut hgOut => by
      obtain ⟨g, hm, eid, esc, eli, emp, _, _, _⟩ := hsub_orig gOut hgOut
      obtain ⟨hp_eq, hf_eq⟩ := hpf gOut g esc eli emp
      exact ⟨g, hm, eid, fun hp => ⟨hp_eq.symm.trans hp, Nat.le_of_eq hf_eq⟩⟩
  have hna_le : st.nextAllocId ≤ stOut.nextAllocId :=
    nextAllocId_le_of_allocTable_dom h.state_inv hinvOut fun k0 hs => by
      rw [htbl]; by_cases hk : k0 = allocId <;> simp [hk, hs]
  have hcap_vac : liveMmapCapSum stOut ≤ liveMmapCapSum stVac :=
    nodup_sub_filter_sum_le hgid_out hgid_vac _ _ fun gOut hgOut => by
      obtain ⟨gv, hgv, eid, esc, _, _, _, _, er⟩ := hsub_vac gOut hgOut
      exact ⟨gv, hgv, eid, fun hp => ⟨by rw [← esc]; exact hp, Nat.le_of_eq (by rw [er])⟩⟩
  have hcnt_vac : liveMmapCount stOut ≤ liveMmapCount stVac :=
    nodup_sub_filter_sum_le hgid_out hgid_vac _ _ fun gOut hgOut => by
      obtain ⟨gv, hgv, eid, esc, _, _, _, _, er⟩ := hsub_vac gOut hgOut
      exact ⟨gv, hgv, eid, fun hp => ⟨by rw [← esc]; exact hp, Nat.le_of_eq (by rw [er])⟩⟩
  have hreq_in_g0 : req ∈ groupUserAllocReqs g0 := by unfold groupUserAllocReqs; rw [hg0_reqs]; simp
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  have hmmap_delta : liveMmapCapSum stVac + pureMmapPhysCap req = liveMmapCapSum st ∧
      liveMmapCount stVac + pureMmapCountCost req = liveMmapCount st := by
    rcases hgw0.2.2.2.2.2.2.2.2.1 with hlt48 | h63
    · have hr_lt : req < MMAP_THRESHOLD := h.slotted_req_lt g0 (List.getElem_mem hgPos) hlt48 req hreq_in_g0
      have hc0 : pureMmapPhysCap req = 0 := by unfold pureMmapPhysCap; simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
      have hn0 : pureMmapCountCost req = 0 := by unfold pureMmapCountCost; simp [show ¬ MMAP_THRESHOLD ≤ req by omega]
      have hflt : stVac.groups.filter (·.sc == MMAP_SC) = st.groups.filter (·.sc == MMAP_SC) := by
        have hne0 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := beq_false_of_ne (by dsimp only [g0] at hlt48; unfold MMAP_SC; omega)
        rw [hvac_grps]; exact filter_set_false (·.sc == MMAP_SC) st.groups hgPos g1 hne0 hne0
      exact ⟨by unfold liveMmapCapSum; rw [hflt, hc0, Nat.add_zero],
        by unfold liveMmapCount; rw [hflt, hn0, Nat.add_zero]⟩
    · have hr_ge : MMAP_THRESHOLD ≤ req := h.mmap63_req_ge g0 (List.getElem_mem hgPos) h63 req hreq_in_g0
      have hn1 : pureMmapCountCost req = 1 := by unfold pureMmapCountCost; simp [hr_ge]
      have hb0 : (g0.sc == MMAP_SC) = true := beq_iff_eq.mpr h63
      have hs1 := filter_set_true_sum (·.sc == MMAP_SC)
        (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum) st.groups hgPos g1 hb0 hb0
      have hs2 := filter_set_true_sum (·.sc == MMAP_SC)
        (fun g => (groupUserAllocReqs g).length) st.groups hgPos g1 hb0 hb0
      rw [← hvac_grps] at hs1 hs2
      have hg1_cap : ((groupUserAllocReqs g1).map pureMmapPhysCap).sum + pureMmapPhysCap req =
          ((groupUserAllocReqs g0).map pureMmapPhysCap).sum := by
        unfold groupUserAllocReqs; dsimp only [g1, g0] at *; rw [hg1_reqs, hg0_reqs]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      have hg1_cnt : (groupUserAllocReqs g1).length + 1 = (groupUserAllocReqs g0).length := by
        unfold groupUserAllocReqs; dsimp only [g1, g0] at *; rw [hg1_reqs, hg0_reqs]
        simp only [List.length_append, List.length_cons]; omega
      dsimp only [g0] at hs1 hs2 hg1_cap hg1_cnt
      unfold liveMmapCapSum liveMmapCount; omega
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gOut hgOut => by
      obtain ⟨g, hm, eid, esc, eli, emp, _, eps, _⟩ := hsub_orig gOut hgOut
      exact ⟨g, hm, eid, esc, fun _ => ⟨eli, emp, eps⟩⟩
  obtain ⟨hall_iff, hc_iff⟩ := tombstone_ids_iff h.state_inv hinvOut htbl
  have hnd_out : (allUserAllocIds stOut).Nodup := inv_allUserAllocIds_nodup hinvOut
  have haid_in_st : allocId ∈ allUserAllocIds st := by
    unfold allUserAllocIds
    refine List.mem_flatMap.mpr ⟨g0, List.getElem_mem hgPos, ?_⟩
    unfold userAllocIds
    exact List.mem_filterMap.mpr ⟨.userAlloc allocId req off, hsl ▸ List.getElem_mem hidx, rfl⟩
  have htother : ∀ x, x ≠ allocId → tempOut x = tempTable x := fun x hne => by
    cases freeKind with
    | none => rfl
    | some _ => dsimp only [tempOut]; simp [tempTableRetire, hne]
  have htdom : ∀ aid, (tempOut aid).isSome = true → aid < st.nextAllocId := fun aid hs => by
    cases freeKind with
    | none => exact h.temp_dom aid hs
    | some fk =>
      dsimp only [tempOut] at hs; unfold tempTableRetire at hs
      by_cases he : aid = allocId
      · subst aid
        cases fk with
        | none => exact h.temp_dom allocId (by simp [hfree_ok])
        | some _ => exact h.temp_dom allocId (by simp [hfree_ok.1])
      · simp only [he, ↓reduceIte] at hs; exact h.temp_dom aid hs
  have hbOut_bds : bOut.BudgetBoundsAt cfg := by
    cases freeKind with
    | none => exact PurePoolBudget.BudgetBoundsAt_recordFree .struct req h.budget_bounds
    | some fk => cases fk with
      | none => exact PurePoolBudget.BudgetBoundsAt_recordFree .temp req h.budget_bounds
      | some _ => exact h.budget_bounds
  have hbcOut_bds : bcOut.InBounds cfg := by
    cases freeKind with
    | none => exact h.burst_bounds
    | some fk => cases fk with
      | none => exact h.burst_bounds
      | some _ => exact BurstCounts.inBounds_subTier h.burst_bounds
  have hlive_cap_out : liveMmapCapSum stOut ≤ bOut.mmapPhysCapSum := by
    cases freeKind with
    | none =>
      dsimp only [bOut]; unfold PurePoolBudget.recordFree; dsimp only []
      have := h.live_mmap_cap; omega
    | some fk => cases fk with
      | none =>
        dsimp only [bOut]; unfold PurePoolBudget.recordFree; dsimp only []
        have := h.live_mmap_cap; omega
      | some _ =>
        dsimp only [bOut]; have := h.live_mmap_cap; omega
  have hlive_cnt_out : liveMmapCount stOut ≤ bOut.mmapCount := by
    cases freeKind with
    | none =>
      dsimp only [bOut]; unfold PurePoolBudget.recordFree; dsimp only []
      have := h.live_mmap_cnt; omega
    | some fk => cases fk with
      | none =>
        dsimp only [bOut]; unfold PurePoolBudget.recordFree; dsimp only []
        have := h.live_mmap_cnt; omega
      | some _ =>
        dsimp only [bOut]; have := h.live_mmap_cnt; omega
  have htemp_wit_out : ∃ tempIds : List Nat,
      tempIds.Nodup ∧ tempIds.length = bOut.tempUsed ∧
      (∀ aid, tempOut aid = some [1#8] ↔ aid ∈ tempIds) := by
    obtain ⟨tempIds, hnd_t, hlen_t, hiff_t⟩ := h.temp_witness
    cases freeKind with
    | none => exact ⟨tempIds, hnd_t, hlen_t, hiff_t⟩
    | some fk => cases fk with
      | none =>
        obtain ⟨hnd_er, hlen_er, hmem_er⟩ := burst_nodup_erase_props hnd_t ((hiff_t allocId).mp hfree_ok)
        refine ⟨tempIds.erase allocId, hnd_er,
          by dsimp only [bOut]; unfold PurePoolBudget.recordFree; simp; omega,
          fun aid => ?_⟩
        rw [hmem_er aid]; dsimp only [tempOut]; unfold tempTableRetire
        by_cases he : aid = allocId <;> simp [he, hiff_t aid]
      | some t =>
        refine ⟨tempIds, hnd_t, hlen_t, fun aid => ?_⟩
        dsimp only [tempOut]; unfold tempTableRetire
        by_cases he : aid = allocId
        · subst aid
          have hna : allocId ∉ tempIds := fun hm => by
            have h1 := (hiff_t allocId).mpr hm
            rw [hfree_ok.1] at h1; injection h1 with ht; exact t.tag_ne_one ht
          simp [hna]
        · simp [he, hiff_t aid]
  have htier_wit_out : ∀ t : BurstTier, ∃ ids : List Nat,
      ids.Nodup ∧ ids.length = bcOut.get t ∧
      (∀ aid, (aid ∈ allUserAllocIds stOut ∧ tempOut aid = some t.tag) ↔ aid ∈ ids) ∧
      (∀ aid ∈ ids, ∀ c, aid ∈ userAllocIdsAt stOut c → t.inBand c) := by
    intro t
    obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t
    have hmc_sub : ∀ aid c, aid ∈ userAllocIdsAt stOut c → aid ∈ userAllocIdsAt st c := fun aid c hmc => by
      have hc_le : c ≤ MMAP_SC := by
        obtain ⟨gOut, hgOut_f, _⟩ := List.mem_flatMap.mp hmc
        obtain ⟨hgOut_m, hgOut_sc⟩ := List.mem_filter.mp hgOut_f
        have hsc_eq := eq_of_beq hgOut_sc
        rcases (inv_group_wf hinvOut gOut hgOut_m).2.2.2.2.2.2.2.2.1 with h48 | h63 <;>
          (unfold MMAP_SC at *; omega)
      obtain ⟨bs, ht_out, hlen56, hdsc⟩ := ((allocTable_live_iff hinvOut aid).2 c hc_le).mp hmc
      have hne : aid ≠ allocId := fun he => by
        rcases he with rfl; rw [htbl] at ht_out; simp at ht_out; subst ht_out; nomatch hlen56
      rw [htbl] at ht_out; simp only [hne, ↓reduceIte] at ht_out
      exact ((allocTable_live_iff h.state_inv aid).2 c hc_le).mpr ⟨bs, ht_out, hlen56, hdsc⟩
    cases freeKind with
    | none =>
      have hg0_63 : g0.sc = MMAP_SC := by
        rcases hgw0.2.2.2.2.2.2.2.2.1 with hlt48 | h63
        · have := h.slotted_req_lt g0 (List.getElem_mem hgPos) hlt48 req hreq_in_g0; omega
        · exact h63
      have haid_63 : allocId ∈ userAllocIdsAt st MMAP_SC := by
        unfold userAllocIdsAt
        refine List.mem_flatMap.mpr ⟨g0, List.mem_filter.mpr ⟨List.getElem_mem hgPos, beq_iff_eq.mpr hg0_63⟩, ?_⟩
        unfold userAllocIds
        exact List.mem_filterMap.mpr ⟨.userAlloc allocId req off, hsl ▸ List.getElem_mem hidx, rfl⟩
      have hna : allocId ∉ ids := fun hm => by
        have hbad := hband_i allocId hm MMAP_SC haid_63
        cases t <;> unfold BurstTier.inBand MMAP_SC at hbad <;> omega
      refine ⟨ids, hnd_i, hlen_i, fun aid => ?_, fun aid hm c hmc => ?_⟩
      · rw [hall_iff aid]
        by_cases he : aid = allocId
        · rcases he with rfl; simp [hna]
        · simp [he, htother aid he, hiff_i aid]
      · exact hband_i aid hm c (hmc_sub aid c hmc)
    | some fk => cases fk with
      | none =>
        have hna : allocId ∉ ids := fun hm => by
          have ht := ((hiff_i allocId).mpr hm).2
          rw [hfree_ok] at ht; injection ht with he; exact t.tag_ne_one he.symm
        refine ⟨ids, hnd_i, hlen_i, fun aid => ?_, fun aid hm c hmc => ?_⟩
        · rw [hall_iff aid]
          by_cases he : aid = allocId
          · rcases he with rfl; simp [hna]
          · simp [he, htother aid he, hiff_i aid]
        · exact hband_i aid hm c (hmc_sub aid c hmc)
      | some t0 =>
        by_cases hteq : t = t0
        · subst hteq
          have hin : allocId ∈ ids := (hiff_i allocId).mp ⟨haid_in_st, hfree_ok.1⟩
          obtain ⟨hnd_er, hlen_er, hmem_er⟩ := burst_nodup_erase_props hnd_i hin
          refine ⟨ids.erase allocId, hnd_er,
            by dsimp only [bcOut]; rw [BurstCounts.get_subTier_self]; omega,
            fun aid => ?_, fun aid hm c hmc => ?_⟩
          · rw [hmem_er aid, hall_iff aid]
            by_cases he : aid = allocId
            · rcases he with rfl; simp
            · simp [he, htother aid he, hiff_i aid]
          · exact hband_i aid ((hmem_er aid).mp hm).1 c (hmc_sub aid c hmc)
        · have hna : allocId ∉ ids := fun hm => by
            have ht := ((hiff_i allocId).mpr hm).2
            rw [hfree_ok.1] at ht; injection ht with he
            exact hteq (BurstTier.tag_inj he.symm)
          refine ⟨ids, hnd_i,
            by dsimp only [bcOut]; rw [BurstCounts.get_subTier_ne _ (Ne.symm hteq), hlen_i],
            fun aid => ?_, fun aid hm c hmc => ?_⟩
          · rw [hall_iff aid]
            by_cases he : aid = allocId
            · rcases he with rfl; simp [hna]
            · simp [he, htother aid he, hiff_i aid]
          · exact hband_i aid hm c (hmc_sub aid c hmc)
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  have hps_bOut : bOut.permSlottedCount + bOut.structSlottedCount =
      b.permSlottedCount + b.structSlottedCount ∧
      bOut.permSlottedWeight + bOut.structSlottedWeight =
      b.permSlottedWeight + b.structSlottedWeight := by
    cases freeKind with
    | none => simp [bOut, PurePoolBudget.recordFree]
    | some fk => cases fk <;> simp [bOut, PurePoolBudget.recordFree]
  exact {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := hbOut_bds, burst_bounds := hbcOut_bds
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by have hpc := h.phys_conserved; unfold heapPhysUsed at hpc ⊢; omega
    slots_conserved := by
      have hsc := h.slots_conserved; unfold heapSlotsUsed mappedGroupCount at hsc ⊢
      by_cases hup : 0 < unmapPages <;> simp only [hup, ↓reduceIte] at hmc_eq ⊢ <;> omega
    meta_areas_le := hma_eq ▸ h.meta_areas_le
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by rw [e1, e3], by rw [e2]⟩) (h.med_nested_le c h9 h19)
    cold_root_le := fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by unfold isColdRootGroup; rw [e1, e2, e3], by rw [e2]⟩) (h.cold_root_le c hc)
    cold_small_le := fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 e3 => ⟨by unfold isColdSmallNested; rw [e1, e2, e3], by rw [e2]⟩) (h.cold_small_le c hc)
    slotted_req_lt := fun gOut hgOut h48 r hr => by
      obtain ⟨g, hm, _, esc, _, _, _, _, hsr⟩ := hsub_orig gOut hgOut
      exact h.slotted_req_lt g hm (esc ▸ h48) r (hsr r hr)
    mmap63_req_ge := fun gOut hgOut h63 r hr => by
      obtain ⟨g, hm, _, esc, _, _, _, _, hsr⟩ := hsub_orig gOut hgOut
      exact h.mmap63_req_ge g hm (esc ▸ h63) r (hsr r hr)
    live_mmap_cap := hlive_cap_out, live_mmap_cnt := hlive_cnt_out
    temp_dom := fun aid hs => Nat.lt_of_lt_of_le (htdom aid hs) hna_le
    burst_live_subset := fun aid hm hs => by
      obtain ⟨hm_st, hne⟩ := (hall_iff aid).mp hm
      rw [htother aid hne] at hs ⊢; exact h.burst_live_subset aid hm_st hs
    temp_witness := htemp_wit_out, tier_witness := htier_wit_out
    paid_witness := ⟨paid, hp_len, by omega, by omega,
      fun c hc => Nat.le_trans
        (nodup_len_le_of_sub (nodup_filter_of_nodup _ (userAllocIdsAt_nodup c hnd_out)) fun x hx => by
          obtain ⟨hxm, hxp⟩ := List.mem_filter.mp hx
          obtain ⟨hxm_st, hne⟩ := (hc_iff c (by unfold MMAP_SC; omega) x).mp hxm
          rw [htother x hne] at hxp; exact List.mem_filter.mpr ⟨hxm_st, hxp⟩)
        (hp_nt c hc),
      fun c hc => Nat.le_trans (hmon _ _ fun _ _ e1 e2 _ => ⟨by rw [e1], by rw [e2]⟩) (hp_u c hc)⟩ }

/-- Pure slotted in-place `realloc` growth (`g.sc < 48`, `oldReq ≤ newReq < MMAP_THRESHOLD`) for
    `SlabPoolStateInvBurst`: preserves `b`, `bc`, and `tempTable` identically across all 4 bands. -/
theorem SlabPoolStateInvBurst_realloc_in_place {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st : MallocngState} {gPos idx allocId oldReq newReq off pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hle : oldReq ≤ newReq)
    (hfit : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_lt : newReq < MMAP_THRESHOLD) :
    let stOut := inPlaceResizeState st gPos idx allocId newReq off
    let paOut := pa - reallocPhysCost newReq + freePhysRefund oldReq
    let peOut := pa - paOut + pe
    let saOut := sa - reallocSlotsCost newReq
    let seOut := sa - saOut + se
    SlabPoolStateInvBurst cfg b bc tempTable stOut paOut peOut saOut seOut := by
  intro stOut paOut peOut saOut seOut
  let g0 := st.groups[gPos]'hgPos
  let gOut : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
  have hstOut_grps : stOut.groups = st.groups.set gPos gOut := by
    simp [stOut, inPlaceResizeState, hgPos, g0, gOut]
  have hsf := reallocSlotFacts_of_userAlloc (inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)) hidx hsl
  have hfit_new : 16 * off + newReq + 4 ≤ (st.groups[gPos]'hgPos).stride := by
    have := hsf.fit_stride; dsimp only [g0] at *; omega
  have hinvOut : MallocngStateInv stOut :=
    (inPlaceResize_inv h.state_inv hgPos hidx hsl hsc48 hnew_lt hfit_new).1
  have hpoolOut : PoolStructInv stOut := (PoolStructInv_inPlaceResize h.pool_inv hgPos hidx hsl).1
  obtain ⟨hall_eq, hc_eq⟩ := inPlaceResize_ids_eq hgPos hidx hsl (newReq := newReq)
  obtain ⟨hp_eq, hs_eq⟩ := heapUsed_inPlaceResize (allocId := allocId) (newReq := newReq) (off := off) hgPos
  have hsum_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      p gOut = p g0 → f gOut = f g0 →
      ((stOut.groups.filter p).map f).sum = ((st.groups.filter p).map f).sum :=
    fun p f hp hf => by rw [hstOut_grps]; exact filter_set_map_sum_eq st.groups hgPos gOut p f hp hf
  have hm63_flt : stOut.groups.filter (·.sc == MMAP_SC) = st.groups.filter (·.sc == MMAP_SC) := by
    have hne0 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; omega)
    rw [hstOut_grps]; exact filter_set_false (·.sc == MMAP_SC) st.groups hgPos gOut hne0 hne0
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gx hgx => by
      rw [hstOut_grps] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact ⟨gx, hm, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨g0, List.getElem_mem hgPos, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  exact {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := h.budget_bounds, burst_bounds := h.burst_bounds
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by rw [hp_eq]; have := h.phys_conserved; dsimp only [paOut, peOut]; omega
    slots_conserved := by rw [hs_eq]; have := h.slots_conserved; dsimp only [saOut, seOut]; omega
    meta_areas_le := by simp [stOut, inPlaceResizeState, hgPos, h.meta_areas_le]
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => by unfold nestedSlotsAtSc; rw [hsum_eq _ _ rfl rfl]; exact h.med_nested_le c h9 h19
    cold_root_le := fun c hc => by unfold coldRootSlotsAt; rw [hsum_eq _ _ rfl rfl]; exact h.cold_root_le c hc
    cold_small_le := fun c hc => by unfold coldSmallNestedSlotsAt; rw [hsum_eq _ _ rfl rfl]; exact h.cold_small_le c hc
    slotted_req_lt := fun g hg h48 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.slotted_req_lt g hm h48 r hr
      · obtain ⟨pre, post, h0, h1⟩ := filterMap_set_split slotUserAllocReq g0.slots hidx (.userAlloc allocId newReq off)
        rw [hsl] at h0; dsimp only [slotUserAllocReq, Option.toList] at h0 h1
        rw [List.append_assoc, List.singleton_append] at h0; rw [List.append_assoc, List.singleton_append] at h1
        unfold groupUserAllocReqs at hr; dsimp only [gOut] at hr; rw [h1, List.mem_append, List.mem_cons] at hr
        rcases hr with hp | (rfl | hpo)
        · exact h.slotted_req_lt g0 (List.getElem_mem hgPos) hsc48 r
            (by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_left _ hp)
        · exact hnew_lt
        · exact h.slotted_req_lt g0 (List.getElem_mem hgPos) hsc48 r
            (by unfold groupUserAllocReqs; rw [h0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpo))
    mmap63_req_ge := fun g hg h63 r hr => by
      have hm : g ∈ stOut.groups.filter (·.sc == MMAP_SC) := List.mem_filter.mpr ⟨hg, beq_iff_eq.mpr h63⟩
      rw [hm63_flt] at hm; exact h.mmap63_req_ge g (List.mem_filter.mp hm).1 h63 r hr
    live_mmap_cap := by unfold liveMmapCapSum; rw [hm63_flt]; exact h.live_mmap_cap
    live_mmap_cnt := by unfold liveMmapCount; rw [hm63_flt]; exact h.live_mmap_cnt
    temp_dom := fun aid hs => by simp [stOut, inPlaceResizeState, hgPos, h.temp_dom aid hs]
    burst_live_subset := fun aid hm hs => h.burst_live_subset aid (hall_eq ▸ hm) hs
    temp_witness := h.temp_witness
    tier_witness := fun t => by
      obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t
      exact ⟨ids, hnd_i, hlen_i, fun aid => by rw [hall_eq]; exact hiff_i aid,
        fun aid hm c hmc => hband_i aid hm c (hc_eq c ▸ hmc)⟩
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt,
      fun c hc => by unfold nonTempUserAllocSlotsAt; rw [hc_eq c]; exact hp_nt c hc,
      fun c hc => by unfold usageAtSc; rw [hsum_eq _ _ rfl rfl]; exact hp_u c hc⟩ }

/-- Pure `sc = 63` `mremap` growth (`MMAP_THRESHOLD ≤ newReq`, `.struct`) for `SlabPoolStateInvBurst`. -/
theorem SlabPoolStateInvBurst_realloc_mremap {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st : MallocngState} {newBase : BitVec 64}
    {gPos allocId oldReq newReq off newPages pa pe sa se : Nat}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hbOut : (b.recordStructRealloc oldReq newReq).BudgetBoundsAt cfg)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe ≤
      MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hnp_eq : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (hthr : MMAP_THRESHOLD ≤ newReq)
    (hpa_ge : reallocPhysCost newReq ≤ pa)
    (hmin : PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (hal : newBase.toNat % 4096 = 0)
    (hva : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT) :
    let stOut := mremapResizeState st gPos newBase newPages allocId newReq off
    let paOut := pa - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096)
    SlabPoolStateInvBurst cfg (b.recordStructRealloc oldReq newReq) bc tempTable stOut
      paOut pe sa se := by
  intro stOut paOut
  let g0 := st.groups[gPos]'hgPos
  let gOut := mremapResizeGroup g0 newBase newPages allocId newReq off
  have hstOut_grps : stOut.groups = st.groups.set gPos gOut := by
    simp [stOut, mremapResizeState, hgPos, g0, gOut]
  have hgw0 := inv_group_wf h.state_inv g0 (List.getElem_mem hgPos)
  have hsf := reallocSlotFacts_of_userAlloc hgw0 hidx0 hsl0
  have hlast0 : g0.lastIdx = 0 := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).1
  have hmp0_pos : 0 < g0.mapPages := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hlen1 : g0.slots.length = 1 := by rw [hsf.slots_len, hlast0]
  have hnp_pos : 0 < newPages := Nat.lt_of_lt_of_le hmp0_pos hmp_le
  have hnp_le_pa : newPages * 4096 ≤ pa := by
    rw [hnp_eq]
    have h1 : mmapAllocPageBytes newReq (16 * off) ≤ reallocPhysCost newReq := by
      have hoff := hsf.off_ok.1 hsc63
      have hnot : ¬ newReq < MMAP_THRESHOLD := by omega
      unfold reallocPhysCost mallocPhysCost; simp only [hnot, ↓reduceIte]
      unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    exact Nat.le_trans h1 hpa_ge
  have hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
    have := Nat.mul_le_mul_right 4096 hmp_le; omega
  have hinvOut : MallocngStateInv stOut :=
    (mremapResize_inv h.state_inv hgPos hidx0 hsl0 hsc63 hnp_eq hmin hal hva hcap_new).1
  have hpoolOut : PoolStructInv stOut :=
    (PoolStructInv_mremapResize h.state_inv h.pool_inv hgPos hsc63 hidx0 hsl0 hnp_pos).1
  obtain ⟨hall_eq, hc_eq⟩ := mremapResize_ids_eq hgPos hlen1 hidx0 hsl0
    (newReq := newReq) (newGroupAddr := newBase) (newPages := newPages)
  obtain ⟨hp_delta, hs_eq⟩ := heapUsed_mremapResize newBase hgPos hmp0_pos hnp_pos
    (allocId := allocId) (newReq := newReq) (off := off)
  have hg0_slots : g0.slots = [.userAlloc allocId oldReq off] := by
    cases hs : g0.slots with
    | nil => rw [hs] at hlen1; nomatch hlen1
    | cons s0 tl =>
      have htl : tl = [] := by rw [hs] at hlen1; simpa using hlen1
      subst htl; have hs0 : s0 = .userAlloc allocId oldReq off := by have h0 := hsl0; dsimp only [g0] at hs; simpa [hs] using h0
      subst hs0; rfl
  have hg0_reqs : groupUserAllocReqs g0 = [oldReq] := by unfold groupUserAllocReqs; rw [hg0_slots]; rfl
  have hgOut_reqs : groupUserAllocReqs gOut = [newReq] := rfl
  have hold_thr : MMAP_THRESHOLD ≤ oldReq :=
    h.mmap63_req_ge g0 (List.getElem_mem hgPos) hsc63 oldReq (by rw [hg0_reqs]; simp)
  have hsum48_eq : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat),
      (∀ x, p x = true → x.sc < 48) →
      ((stOut.groups.filter p).map f).sum = ((st.groups.filter p).map f).sum := by
    intro p f hp48; rw [hstOut_grps]
    have hp0 : p g0 = false := Bool.eq_false_iff.mpr fun ht => by
      have := hp48 g0 ht; dsimp only [g0] at this; rw [hsc63] at this; unfold MMAP_SC at this; omega
    have hp' : p gOut = false := Bool.eq_false_iff.mpr fun ht => by
      have := hp48 gOut ht; dsimp only [gOut, mremapResizeGroup, g0] at this; rw [hsc63] at this; unfold MMAP_SC at this; omega
    rw [filter_set_false p st.groups hgPos gOut hp0 hp']
  obtain ⟨hrv_out, hsnc_out⟩ := root_and_small_nested_of_sub h.root_valid h.small_nested_valid
    fun gx hgx => by
      rw [hstOut_grps] at hgx
      rcases List.mem_or_eq_of_mem_set hgx with hm | rfl
      · exact ⟨gx, hm, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨g0, List.getElem_mem hgPos, rfl, rfl, fun hbad => ?_⟩
        dsimp only [gOut, mremapResizeGroup, g0] at hbad; rw [hsc63] at hbad; unfold MMAP_SC at hbad; omega
  have hb0 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = true := beq_iff_eq.mpr hsc63
  have hs1 := filter_set_true_sum (·.sc == MMAP_SC)
    (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum) st.groups hgPos gOut hb0 hb0
  have hs2 := filter_set_true_sum (·.sc == MMAP_SC)
    (fun g => (groupUserAllocReqs g).length) st.groups hgPos gOut hb0 hb0
  rw [← hstOut_grps] at hs1 hs2
  have hm_g0 : st.groups[gPos]'hgPos ∈ st.groups.filter (·.sc == MMAP_SC) :=
    List.mem_filter.mpr ⟨List.getElem_mem hgPos, hb0⟩
  have hcap_old_le : pureMmapPhysCap oldReq ≤ liveMmapCapSum st := by
    obtain ⟨l1, l2, heq⟩ := List.append_of_mem
      (List.mem_map_of_mem (f := fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum) hm_g0)
    unfold liveMmapCapSum; rw [heq, List.sum_append, List.sum_cons]
    dsimp only [g0] at hg0_reqs; rw [hg0_reqs]; simp; omega
  have hmc_old : pureMmapCountCost oldReq = 1 := by unfold pureMmapCountCost; simp [hold_thr]
  have hmc_new : pureMmapCountCost newReq = 1 := by unfold pureMmapCountCost; simp [hthr]
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  exact {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := hbOut, burst_bounds := h.burst_bounds
    state_inv := hinvOut, pool_inv := hpoolOut
    phys_conserved := by
      have hhd : heapPhysUsed stOut + (st.groups[gPos]'hgPos).mapPages * 4096 =
          heapPhysUsed st + newPages * 4096 := hp_delta
      have hpc := h.phys_conserved; have := Nat.mul_le_mul_right 4096 hmp_le
      dsimp only [paOut]; omega
    slots_conserved := by rw [hs_eq]; exact h.slots_conserved
    meta_areas_le := by simp [stOut, mremapResizeState, hgPos, h.meta_areas_le]
    root_valid := hrv_out, small_nested_valid := hsnc_out
    med_nested_le := fun c h9 h19 => by
      unfold nestedSlotsAtSc; rw [hsum48_eq _ _ fun x hx => by simp at hx; omega]; exact h.med_nested_le c h9 h19
    cold_root_le := fun c hc => by
      unfold coldRootSlotsAt; rw [hsum48_eq _ _ fun x hx => by simp at hx; omega]; exact h.cold_root_le c hc
    cold_small_le := fun c hc => by
      unfold coldSmallNestedSlotsAt; rw [hsum48_eq _ _ fun x hx => by simp at hx; omega]; exact h.cold_small_le c hc
    slotted_req_lt := fun g hg h48 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.slotted_req_lt g hm h48 r hr
      · dsimp only [gOut, mremapResizeGroup, g0] at h48; rw [hsc63] at h48; unfold MMAP_SC at h48; omega
    mmap63_req_ge := fun g hg h63 r hr => by
      rw [hstOut_grps] at hg
      rcases List.mem_or_eq_of_mem_set hg with hm | rfl
      · exact h.mmap63_req_ge g hm h63 r hr
      · rw [hgOut_reqs] at hr; simp at hr; omega
    live_mmap_cap := by
      dsimp only [g0] at hg0_reqs; rw [hg0_reqs, hgOut_reqs] at hs1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs1
      have := h.live_mmap_cap; unfold liveMmapCapSum at hcap_old_le this ⊢
      unfold PurePoolBudget.recordStructRealloc; dsimp only []; omega
    live_mmap_cnt := by
      dsimp only [g0] at hg0_reqs; rw [hg0_reqs, hgOut_reqs] at hs2
      simp only [List.length_cons, List.length_nil] at hs2
      have := h.live_mmap_cnt; unfold liveMmapCount at this ⊢
      unfold PurePoolBudget.recordStructRealloc; dsimp only []; rw [hmc_old, hmc_new]; omega
    temp_dom := fun aid hs => by simp [stOut, mremapResizeState, hgPos, h.temp_dom aid hs]
    burst_live_subset := fun aid hm hs => h.burst_live_subset aid (hall_eq ▸ hm) hs
    temp_witness := h.temp_witness
    tier_witness := fun t => by
      obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t
      exact ⟨ids, hnd_i, hlen_i, fun aid => by rw [hall_eq]; exact hiff_i aid,
        fun aid hm c hmc => hband_i aid hm c (hc_eq c ▸ hmc)⟩
    paid_witness := ⟨paid, hp_len,
      by unfold PurePoolBudget.recordStructRealloc; dsimp only []; omega,
      by unfold PurePoolBudget.recordStructRealloc; dsimp only []; omega,
      fun c hc => by unfold nonTempUserAllocSlotsAt; rw [hc_eq c]; exact hp_nt c hc,
      fun c hc => by
        unfold usageAtSc; rw [hsum48_eq _ _ fun x hx => by simp at hx; omega]; exact hp_u c hc⟩ }

/-- Ghost-tag promotion inside `SlabPoolStateInvBurst`: promotes a live burst-tier block
    (`tempTable allocId = some t.tag`) to normal `.temp` (`some [1#8]`), decrementing `bc.get t`
    and incrementing `b.tempUsed` (used if an in-place `realloc` in a single-slot `sc = 36`
    group grows from Band `M2` `≤ 18700` into Band `L` `≥ 18701`). -/
theorem SlabPoolStateInvBurst_retag_to_temp {cfg : SlabPoolProfile}
    {b : PurePoolBudget} {bc : BurstCounts} {tempTable : Nat → Option (List (BitVec 8))}
    {st : MallocngState} {allocId pa pe sa se : Nat} {t : BurstTier}
    (h : SlabPoolStateInvBurst cfg b bc tempTable st pa pe sa se)
    (hlive : allocId ∈ allUserAllocIds st)
    (htag : tempTable allocId = some t.tag)
    (htemp_le : b.tempUsed + 1 ≤ cfg.maxTempUsed) :
    SlabPoolStateInvBurst cfg { b with tempUsed := b.tempUsed + 1 } (bc.subTier t)
      (tempTableAllocTag tempTable [1#8] allocId) st pa pe sa se := by
  have htt_self : tempTableAllocTag tempTable [1#8] allocId allocId = some [1#8] := by
    unfold tempTableAllocTag; simp
  have htt_ne : ∀ aid, aid ≠ allocId → tempTableAllocTag tempTable [1#8] allocId aid = tempTable aid :=
    fun aid hne => by unfold tempTableAllocTag; simp [hne]
  have haid_lt : allocId < st.nextAllocId := h.temp_dom allocId (by simp [htag])
  have hnt_eq : ∀ c, nonTempUserAllocSlotsAt st (tempTableAllocTag tempTable [1#8] allocId) c =
      nonTempUserAllocSlotsAt st tempTable c := by
    intro c
    unfold nonTempUserAllocSlotsAt
    congr 1
    refine List.filter_congr fun aid _ => ?_
    by_cases heq : aid = allocId
    · subst aid; simp [htt_self, htag]
    · rw [htt_ne aid heq]
  obtain ⟨tempIds, hnd_t, hlen_t, hiff_t⟩ := h.temp_witness
  have hnot_in_t : allocId ∉ tempIds := fun hm => by
    have h1 := (hiff_t allocId).mpr hm
    rw [htag] at h1; injection h1 with h1'
    exact t.tag_ne_one h1'
  obtain ⟨paid, hp_len, hp_sum, hp_wt, hp_nt, hp_u⟩ := h.paid_witness
  refine {
    cfg_valid := h.cfg_valid, use_burst := h.use_burst
    budget_bounds := ⟨h.budget_bounds.1, h.budget_bounds.2.1, htemp_le,
      h.budget_bounds.2.2.2.1, h.budget_bounds.2.2.2.2⟩
    burst_bounds := bc.inBounds_subTier h.burst_bounds
    state_inv := h.state_inv, pool_inv := h.pool_inv
    phys_conserved := h.phys_conserved, slots_conserved := h.slots_conserved
    meta_areas_le := h.meta_areas_le, root_valid := h.root_valid
    small_nested_valid := h.small_nested_valid, med_nested_le := h.med_nested_le
    cold_root_le := h.cold_root_le, cold_small_le := h.cold_small_le
    slotted_req_lt := h.slotted_req_lt, mmap63_req_ge := h.mmap63_req_ge
    live_mmap_cap := h.live_mmap_cap, live_mmap_cnt := h.live_mmap_cnt
    temp_dom := fun aid hs => by
      by_cases heq : aid = allocId
      · subst aid; exact haid_lt
      · rw [htt_ne aid heq] at hs; exact h.temp_dom aid hs
    burst_live_subset := fun aid hm hs => by
      by_cases heq : aid = allocId
      · subst aid; exact Or.inl htt_self
      · rw [htt_ne aid heq] at hs ⊢; exact h.burst_live_subset aid hm hs
    temp_witness := ⟨allocId :: tempIds, List.nodup_cons.mpr ⟨hnot_in_t, hnd_t⟩,
      by simp [hlen_t], fun aid => by
        by_cases heq : aid = allocId
        · subst aid; simp [htt_self]
        · rw [htt_ne aid heq, List.mem_cons]; simp [heq, hiff_t aid]⟩
    tier_witness := fun t' => by
      obtain ⟨ids, hnd_i, hlen_i, hiff_i, hband_i⟩ := h.tier_witness t'
      by_cases ht_eq : t' = t
      · subst t'
        have hin : allocId ∈ ids := (hiff_i allocId).mp ⟨hlive, htag⟩
        obtain ⟨hnd_e, hlen_e, hmem_e⟩ := burst_nodup_erase_props hnd_i hin
        refine ⟨ids.erase allocId, hnd_e, by rw [bc.get_subTier_self t]; omega, fun aid => ?_,
          fun aid hm c hmc => hband_i aid ((hmem_e aid).mp hm).1 c hmc⟩
        rw [hmem_e aid, ← hiff_i aid]
        by_cases heq : aid = allocId
        · subst aid; constructor
          · intro ⟨_, h1⟩; rw [htt_self] at h1; injection h1 with h1'; exact False.elim (t.tag_ne_one h1'.symm)
          · intro ⟨_, hne⟩; exact False.elim (hne rfl)
        · rw [htt_ne aid heq]; exact ⟨fun h1 => ⟨h1, heq⟩, fun h1 => h1.1⟩
      · refine ⟨ids, hnd_i, by rw [bc.get_subTier_ne (Ne.symm ht_eq), hlen_i], fun aid => ?_, hband_i⟩
        by_cases heq : aid = allocId
        · subst aid; constructor
          · intro ⟨_, h1⟩; rw [htt_self] at h1; injection h1 with h1'; exact False.elim (t'.tag_ne_one h1'.symm)
          · intro hm
            have h1 := ((hiff_i allocId).mpr hm).2
            rw [htag] at h1; injection h1 with h1'
            exact False.elim (ht_eq (BurstTier.tag_inj h1'.symm))
        · rw [htt_ne aid heq]; exact hiff_i aid
    paid_witness := ⟨paid, hp_len, hp_sum, hp_wt,
      fun c hc => by rw [hnt_eq c]; exact hp_nt c hc, hp_u⟩ }

end VerifiedLibraries.Mallocng.Pure

end
