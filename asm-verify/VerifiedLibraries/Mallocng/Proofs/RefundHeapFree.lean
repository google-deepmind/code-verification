/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.RefundHeapAlloc
public import VerifiedLibraries.Mallocng.Proofs.FreeFast

import VerifiedLibraries.Mallocng.Proofs.FreeBase
import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapHeadroom

/-!
# Config-Parameterized `.gib2` Full-Refund `mallocng` Free Steps (`RefundHeapFree`)

Proves preservation of `RefundPred cfg` across `FreeBlockOpenPost`:
- `RefundPred_free_step`: standard `free` refunding `Pure.freePhysRefund req` to `pa`,
- `RefundPred_free_general_refund_step`: full-refund `free` for all block sizes `req`
  (both slotted `< Pure.MMAP_THRESHOLD` and `mmap63` `≥ Pure.MMAP_THRESHOLD`), refunding
  `(Pure.refundFreePhys req, Pure.refundFreeSlots req)` back to `(pa, sa)`,
- `RefundPred_free_refund_step`: slotted specialization of `RefundPred_free_general_refund_step`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep

private theorem inv_group_nodup {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    (st.groups.map Pure.GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_group_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ g ∈ st.groups, Pure.GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem slottedLivePhysCost_sub_preserved {st2 stVac : Pure.MallocngState}
    (hnd2 : (st2.groups.map Pure.GroupDesc.groupId).Nodup)
    (hndV : (stVac.groups.map Pure.GroupDesc.groupId).Nodup)
    (hsub : GroupsSubPreserved st2.groups stVac.groups) :
    Pure.slottedLivePhysCost st2 ≤ Pure.slottedLivePhysCost stVac := by
  unfold Pure.slottedLivePhysCost
  exact nodup_sub_filter_sum_le hnd2 hndV
    (fun g => decide (g.sc < 48))
    (fun g => ((Pure.groupUserAllocReqs g).map Pure.mallocPhysCost).sum) (by
      intro g' hg'
      rcases hsub g' hg' with ⟨g, hg, hid, hsc, _, _, _, hreqs, _⟩
      have hreq_eq : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs g := hreqs
      exact ⟨g, hg, hid, fun h => ⟨by simpa [hsc] using h, by simp [hreq_eq]⟩⟩)

private theorem mmap63LivePhysCost_sub_preserved {st2 stVac : Pure.MallocngState}
    (hnd2 : (st2.groups.map Pure.GroupDesc.groupId).Nodup)
    (hndV : (stVac.groups.map Pure.GroupDesc.groupId).Nodup)
    (hsub : GroupsSubPreserved st2.groups stVac.groups) :
    Pure.mmap63LivePhysCost st2 ≤ Pure.mmap63LivePhysCost stVac := by
  unfold Pure.mmap63LivePhysCost
  exact nodup_sub_filter_sum_le hnd2 hndV
    (fun g => g.sc == Pure.MMAP_SC)
    (fun g => ((Pure.groupUserAllocReqs g).map Pure.mallocPhysCost).sum) (by
      intro g' hg'
      rcases hsub g' hg' with ⟨g, hg, hid, hsc, _, _, _, hreqs, _⟩
      have hreq_eq : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs g := hreqs
      exact ⟨g, hg, hid, fun h => ⟨by simpa [hsc] using h, by simp [hreq_eq]⟩⟩)

private theorem mmap63LiveSlotsCost_sub_preserved {st2 stVac : Pure.MallocngState}
    (hnd2 : (st2.groups.map Pure.GroupDesc.groupId).Nodup)
    (hndV : (stVac.groups.map Pure.GroupDesc.groupId).Nodup)
    (hsub : GroupsSubPreserved st2.groups stVac.groups) :
    Pure.mmap63LiveSlotsCost st2 ≤ Pure.mmap63LiveSlotsCost stVac := by
  unfold Pure.mmap63LiveSlotsCost
  exact nodup_sub_filter_sum_le hnd2 hndV
    (fun g => g.sc == Pure.MMAP_SC)
    (fun g => ((Pure.groupUserAllocReqs g).map Pure.mallocSlotsCost).sum) (by
      intro g' hg'
      rcases hsub g' hg' with ⟨g, hg, hid, hsc, _, _, _, hreqs, _⟩
      have hreq_eq : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs g := hreqs
      exact ⟨g, hg, hid, fun h => ⟨by simpa [hsc] using h, by simp [hreq_eq]⟩⟩)

private theorem free_step_structural {cfg : Pure.RefundHeapConfig}
    {st st2 : Pure.MallocngState} {gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hpool : Pure.PoolStructInv st)
    (hma : st.metaAreas.length ≤ cfg.metaAreasCap)
    (hphys48 : ∀ g ∈ st.groups, g.sc < 48 →
      g.physBytes ≤ Pure.maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ Pure.groupUserAllocReqs g, g.physBytes ≤ Pure.mallocPhysCost r0))
    (hmmap_ge : ∀ g ∈ st.groups, g.sc = Pure.MMAP_SC →
      ∀ r0 ∈ Pure.groupUserAllocReqs g, 1 ≤ r0)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    Pure.PoolStructInv st2 ∧
    st2.metaAreas.length ≤ cfg.metaAreasCap ∧
    (∀ g' ∈ st2.groups, g'.sc < 48 →
      g'.physBytes ≤ Pure.maxRootPhysForSc g'.sc ∧
      (24 ≤ g'.sc → ∀ r0 ∈ Pure.groupUserAllocReqs g', g'.physBytes ≤ Pure.mallocPhysCost r0)) ∧
    (∀ g' ∈ st2.groups, g'.sc = Pure.MMAP_SC →
      ∀ r0 ∈ Pure.groupUserAllocReqs g', 1 ≤ r0) := by
  have hpool2 : Pure.PoolStructInv st2 := hpost.pool_inv hpool
  have hma2 : st2.metaAreas.length ≤ cfg.metaAreasCap := by have := hpost.meta_next.1; omega
  let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  have hsub_vac : GroupsSubPreserved st2.groups stVac.groups := hpost.vac_counts_sub.2
  have hgrp_vac : stVac.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some (vacatedHdr3 off))) } := by
    unfold stVac Pure.vacateSlotState; simp [hgPos]
  have hphys48_2 : ∀ g' ∈ st2.groups, g'.sc < 48 →
      g'.physBytes ≤ Pure.maxRootPhysForSc g'.sc ∧
      (24 ≤ g'.sc → ∀ r0 ∈ Pure.groupUserAllocReqs g', g'.physBytes ≤ Pure.mallocPhysCost r0) := by
    intro g' hg' h48
    rcases hsub_vac g' hg' with ⟨gv, hgv, _, hscv, _, hmpv, _, hreqsv, _⟩
    have hreqsv' : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs gv := hreqsv
    rw [hgrp_vac] at hgv
    rcases List.getElem_of_mem hgv with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at hscv hmpv hreqsv'
      have hpb : g'.physBytes = (st.groups[gPos]'hgPos).physBytes := by
        simp [Pure.GroupDesc.physBytes, hmpv]
      have horig := hphys48 (st.groups[gPos]'hgPos) (List.getElem_mem hgPos) (by omega)
      refine ⟨by rw [hpb, hscv]; exact horig.1, fun h24 r0 hr0 => ?_⟩
      rw [hpb]
      exact horig.2 (by omega) r0 (Pure.groupUserAllocReqs_vacate_sub hidx _ (hreqsv' ▸ hr0))
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at hscv hmpv hreqsv'
      have hpb : g'.physBytes = (st.groups[i]'hi').physBytes := by
        simp [Pure.GroupDesc.physBytes, hmpv]
      have horig := hphys48 (st.groups[i]'hi') (List.getElem_mem hi') (by omega)
      refine ⟨by rw [hpb, hscv]; exact horig.1, fun h24 r0 hr0 => ?_⟩
      rw [hpb]
      exact horig.2 (by omega) r0 (hreqsv' ▸ hr0)
  have hmmap_ge_2 : ∀ g' ∈ st2.groups, g'.sc = Pure.MMAP_SC →
      ∀ r0 ∈ Pure.groupUserAllocReqs g', 1 ≤ r0 := by
    intro g' hg' h63 r0 hr0
    rcases hsub_vac g' hg' with ⟨gv, hgv, _, hscv, _, _, _, hreqsv, _⟩
    have hreqsv' : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs gv := hreqsv
    rw [hgrp_vac] at hgv
    rcases List.getElem_of_mem hgv with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at hscv hreqsv'
      exact hmmap_ge (st.groups[gPos]'hgPos) (List.getElem_mem hgPos) (by omega) r0
        (Pure.groupUserAllocReqs_vacate_sub hidx _ (hreqsv' ▸ hr0))
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at hscv hreqsv'
      exact hmmap_ge (st.groups[i]'hi') (List.getElem_mem hi') (by omega) r0 (hreqsv' ▸ hr0)
  exact ⟨hpool2, hma2, hphys48_2, hmmap_ge_2⟩

/-- Preservation of `RefundPred cfg` across standard `free` (`FreeBlockOpenPost`). -/
theorem RefundPred_free_step (cfg : Pure.RefundHeapConfig)
    {st st2 : Pure.MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    RefundPred cfg st2 (pa + Pure.freePhysRefund req)
      (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  have ⟨hpool2, hma2, hphys48_2, hmmap_ge_2⟩ :=
    free_step_structural hgPos hidx hpool hma hphys48 hmmap_ge hpost
  have hcons := hpost.openPoolConservation hinv hidx hsl
  rcases hcons with ⟨hhp_eq, _, hhs_eq, _, _, _, _, _, _, hmmap_case, hslot_case⟩
  let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  have hndV : (stVac.groups.map Pure.GroupDesc.groupId).Nodup := by
    have hmap : stVac.groups.map Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId := by
      unfold stVac Pure.vacateSlotState
      simp only [hgPos, getElem?_pos]
      exact Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos _ rfl
    rw [hmap]
    exact inv_group_nodup hinv
  have hlive_sub : Pure.slottedLivePhysCost st2 ≤ Pure.slottedLivePhysCost stVac :=
    slottedLivePhysCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  have hmmap_sub : Pure.mmap63LivePhysCost st2 ≤ Pure.mmap63LivePhysCost stVac :=
    mmap63LivePhysCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  have hmmap_slots_sub : Pure.mmap63LiveSlotsCost st2 ≤ Pure.mmap63LiveSlotsCost stVac :=
    mmap63LiveSlotsCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  dsimp only [stVac] at hlive_sub hmmap_sub hmmap_slots_sub
  have hvac_live := Pure.slottedLivePhysCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  have hvac_mmap := Pure.mmap63LivePhysCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  have hvac_mmap_slots := Pure.mmap63LiveSlotsCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  have hgw0 := inv_group_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
  rcases hgw0.2.2.2.2.2.2.2.2.1 with h48 | h63
  · rcases hslot_case hpool h48 with ⟨hU2, hM2, _, _, hmm2, _⟩
    have hreq_lt : req < Pure.MMAP_THRESHOLD := by
      have hsl_wf := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hsl_wf
      by_cases h : req < Pure.MMAP_THRESHOLD
      · exact h
      · exfalso
        have h63' := hsl_wf.2.2.2.2.1 (by omega)
        simp [Pure.MMAP_SC] at h63'
        omega
    have href0 : Pure.freePhysRefund req = 0 := by simp [Pure.freePhysRefund, hreq_lt]
    have hlv := hvac_live.1 h48
    have hmv := hvac_mmap.1 h48
    have hmvs := hvac_mmap_slots.1 h48
    rw [href0]
    refine ⟨hpool2, hma2, hphys48_2, hmmap_ge_2, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · by_cases hu : 0 < unmapPages <;> simp only [hu, ↓reduceIte] at hhs_eq ⊢ <;> omega
  · rcases hmmap_case h63 with ⟨_, _, hmm2, _, _, _⟩
    have hlv := hvac_live.2 h63
    have hmv := hvac_mmap.2 h63
    have hmvs := hvac_mmap_slots.2 h63
    have href_le_mc : Pure.freePhysRefund req ≤ Pure.mallocPhysCost req :=
      Pure.freePhysRefund_le_mallocPhysCost_self req
    have hU2 : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st := by
      have hcommon : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount stVac :=
        hpost.vac_counts_sub.1.1
      have hvac_u : Pure.slottedUserAllocCount stVac = Pure.slottedUserAllocCount st := by
        unfold Pure.slottedUserAllocCount
        have hgrp_vac : stVac.groups = st.groups.set gPos
            { st.groups[gPos]'hgPos with
              slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some (vacatedHdr3 off))) } := by
          unfold stVac Pure.vacateSlotState; simp [hgPos]
        rw [hgrp_vac]
        have hnot48 : decide ((st.groups[gPos]'hgPos).sc < 48) = false := by
          simp [h63, Pure.MMAP_SC]
        exact Pure.filter_map_set_eq_of_false (fun x : Pure.GroupDesc => decide (x.sc < 48))
          Pure.GroupDesc.userAllocCount st.groups gPos hgPos _ hnot48 hnot48
      omega
    refine ⟨hpool2, hma2, hphys48_2, hmmap_ge_2, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · by_cases hu : 0 < unmapPages <;> simp only [hu, ↓reduceIte] at hhs_eq ⊢ <;> omega

/-- Unified full-refund preservation of `RefundPred cfg` across `FreeBlockOpenPost`
    for all block sizes `req` (both slotted `< Pure.MMAP_THRESHOLD` and `mmap63`
    `≥ Pure.MMAP_THRESHOLD`): refunds full `(Pure.mallocPhysCost req, Pure.mallocSlotsCost req)`
    back to `(pa, sa)`. -/
theorem RefundPred_free_general_refund_step (cfg : Pure.RefundHeapConfig)
    {st st2 : Pure.MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    Pure.refundFreePhys req ≤ pe + unmapPages * 4096 ∧
    Pure.refundFreeSlots req ≤ se + (if 0 < unmapPages then 2 else 0) ∧
    RefundPred cfg st2 (pa + Pure.refundFreePhys req)
      (pe + unmapPages * 4096 - Pure.refundFreePhys req)
      (sa + Pure.refundFreeSlots req)
      (se + (if 0 < unmapPages then 2 else 0) - Pure.refundFreeSlots req) := by
  simp only [Pure.refundFreePhys_eq, Pure.refundFreeSlots_eq]
  have hhead := RefundPred_headroom cfg hinv hP
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  have hgw0 := inv_group_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have ⟨hpool2, hma2, hphys48_2, hmmap_ge_2⟩ :=
    free_step_structural hgPos hidx hpool hma hphys48 hmmap_ge hpost
  have hcons := hpost.openPoolConservation hinv hidx hsl
  rcases hcons with ⟨hhp_eq, _, hhs_eq, _, _, _, _, _, _, hmmap_case, hslot_case⟩
  let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3 off)
  have hndV : (stVac.groups.map Pure.GroupDesc.groupId).Nodup := by
    have hmap : stVac.groups.map Pure.GroupDesc.groupId = st.groups.map Pure.GroupDesc.groupId := by
      unfold stVac Pure.vacateSlotState
      simp only [hgPos, getElem?_pos]
      exact Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st.groups gPos hgPos _ rfl
    rw [hmap]
    exact inv_group_nodup hinv
  have hlive_sub : Pure.slottedLivePhysCost st2 ≤ Pure.slottedLivePhysCost stVac :=
    slottedLivePhysCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  have hmmap_sub : Pure.mmap63LivePhysCost st2 ≤ Pure.mmap63LivePhysCost stVac :=
    mmap63LivePhysCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  have hmmap_slots_sub : Pure.mmap63LiveSlotsCost st2 ≤ Pure.mmap63LiveSlotsCost stVac :=
    mmap63LiveSlotsCost_sub_preserved (inv_group_nodup hpost.inv) hndV hpost.vac_counts_sub.2
  dsimp only [stVac] at hlive_sub hmmap_sub hmmap_slots_sub
  have hvac_live := Pure.slottedLivePhysCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  have hvac_mmap := Pure.mmap63LivePhysCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  have hvac_mmap_slots := Pure.mmap63LiveSlotsCost_vacate hgPos hidx hsl (vacatedHdr3 off)
  rcases hgw0.2.2.2.2.2.2.2.2.1 with h48 | h63
  · have hreq_lt : req < Pure.MMAP_THRESHOLD := by
      have hsl_wf := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hsl_wf
      by_cases h : req < Pure.MMAP_THRESHOLD
      · exact h
      · exfalso
        have h63' := hsl_wf.2.2.2.2.1 (by omega)
        simp [Pure.MMAP_SC] at h63'
        omega
    have hpc_le : Pure.mallocPhysCost req ≤ 1081344 := by
      unfold Pure.mallocPhysCost
      simp only [hreq_lt, ↓reduceIte]
      exact Nat.min_le_left _ _
    have hsc_eq : Pure.mallocSlotsCost req = 32 := by simp [Pure.mallocSlotsCost, hreq_lt]
    have hpe_ge : Pure.mallocPhysCost req ≤ pe + unmapPages * 4096 := by
      have hpe := hhead.1
      simp only [Nat.max_def] at hpe
      split at hpe <;> omega
    have hse_ge : Pure.mallocSlotsCost req ≤ se + (if 0 < unmapPages then 2 else 0) := by
      have := hhead.2.1; omega
    rcases hslot_case hpool h48 with ⟨hU2, hM2, _, _, _, _⟩
    have hlv := hvac_live.1 h48
    have hmv := hvac_mmap.1 h48
    have hmvs := hvac_mmap_slots.1 h48
    refine ⟨hpe_ge, hse_ge, hpool2, hma2, hphys48_2, hmmap_ge_2, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · by_cases hu : 0 < unmapPages <;> simp only [hu, ↓reduceIte] at hhs_eq hse_ge ⊢ <;> omega
  · have hpe_ge : Pure.mallocPhysCost req ≤ pe + unmapPages * 4096 := by
      have hpe := hhead.1
      simp only [Nat.max_def] at hpe
      by_cases hreq_lt : req < Pure.MMAP_THRESHOLD
      · have hpc_le : Pure.mallocPhysCost req ≤ 1081344 := by
          unfold Pure.mallocPhysCost
          simp only [hreq_lt, ↓reduceIte]
          exact Nat.min_le_left _ _
        split at hpe <;> omega
      · have hpc_eq : Pure.mallocPhysCost req = Pure.freePhysRefund req + 16384 := by
          simp [Pure.mallocPhysCost, Pure.freePhysRefund, hreq_lt]
        have href_le : Pure.freePhysRefund req ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
        split at hpe <;> omega
    have hse_ge : Pure.mallocSlotsCost req ≤ se + (if 0 < unmapPages then 2 else 0) := by
      have hsc_le : Pure.mallocSlotsCost req ≤ 32 := by
        unfold Pure.mallocSlotsCost; split <;> omega
      have := hhead.2.1; omega
    have hlv := hvac_live.2 h63
    have hmv := hvac_mmap.2 h63
    have hmvs := hvac_mmap_slots.2 h63
    have hU2 : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount st := by
      have hcommon : Pure.slottedUserAllocCount st2 = Pure.slottedUserAllocCount stVac :=
        hpost.vac_counts_sub.1.1
      have hvac_u : Pure.slottedUserAllocCount stVac = Pure.slottedUserAllocCount st := by
        unfold Pure.slottedUserAllocCount
        have hgrp_vac : stVac.groups = st.groups.set gPos
            { st.groups[gPos]'hgPos with
              slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some (vacatedHdr3 off))) } := by
          unfold stVac Pure.vacateSlotState; simp [hgPos]
        rw [hgrp_vac]
        have hnot48 : decide ((st.groups[gPos]'hgPos).sc < 48) = false := by
          simp [h63, Pure.MMAP_SC]
        exact Pure.filter_map_set_eq_of_false (fun x : Pure.GroupDesc => decide (x.sc < 48))
          Pure.GroupDesc.userAllocCount st.groups gPos hgPos _ hnot48 hnot48
      omega
    refine ⟨hpe_ge, hse_ge, hpool2, hma2, hphys48_2, hmmap_ge_2, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · by_cases hu : 0 < unmapPages <;> simp only [hu, ↓reduceIte] at hhs_eq hse_ge ⊢ <;> omega

/-- Exact slotted-refund specialization of `RefundPred_free_general_refund_step`. -/
theorem RefundPred_free_refund_step (cfg : Pure.RefundHeapConfig)
    {st st2 : Pure.MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (_hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    Pure.mallocPhysCost req ≤ pe + unmapPages * 4096 ∧
    Pure.mallocSlotsCost req ≤ se + (if 0 < unmapPages then 2 else 0) ∧
    RefundPred cfg st2 (pa + Pure.mallocPhysCost req)
      (pe + unmapPages * 4096 - Pure.mallocPhysCost req)
      (sa + Pure.mallocSlotsCost req)
      (se + (if 0 < unmapPages then 2 else 0) - Pure.mallocSlotsCost req) :=
  RefundPred_free_general_refund_step cfg hgPos hidx hinv hP hsl hpost

end VerifiedLibraries.Mallocng

end
