/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.MallocImplSlottedCore
public import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
public import VerifiedLibraries.Mallocng.Proofs.Realloc
public import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapBase

import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask
import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapSurjection
import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapHeadroom

/-!
# Config-Parameterized `.gib2` Full-Refund `mallocng` Allocation Steps (`RefundHeapAlloc`)

Wraps the pure invariant `Pure.RefundStateInv cfg` as a `HeapStatePred` (`RefundPred cfg`),
establishes `HeapStatePred.ShiftMono` and quantitative headroom (`RefundPred_headroom`), and proves
preservation across:
- slotted allocation (`RefundPred_slotted_step` over `SlottedOpenStepAt .gib2 false`),
- individual-`mmap` (`sc = 63`) allocation (`RefundPred_mmap63_step` over `Mmap63OpenStepAt .gib2 false`),
- slotted in-place `realloc` growth (`RefundPred_realloc_inplace_step` over `ReallocInplaceStepAt .gib2`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep

/-- Config-parameterized `.gib2` heap state predicate conserving
    `(Pure.slottedLivePhysCost + Pure.mmap63LivePhysCost + pa)` and
    `(32 * Pure.slottedUserAllocCount + Pure.mmap63LiveSlotsCost + sa)` so `free` and `realloc`
    refund the full `(Pure.mallocPhysCost req, Pure.mallocSlotsCost req)` back to `(pa, sa)` for
    every block size. -/
@[expose] def RefundPred (cfg : Pure.RefundHeapConfig) : HeapStatePred :=
  fun st pa pe sa se => Pure.RefundStateInv cfg st pa pe sa se

theorem RefundPred_shiftMono (cfg : Pure.RefundHeapConfig) :
    HeapStatePred.ShiftMono (RefundPred cfg) := by
  apply HeapStatePred.ShiftMono.mk
  intro st p1 p2 pe s1 s2 se hp hs h
  exact Pure.RefundStateInv_shiftMono cfg hp hs h

/-- Quantitative headroom entailed by `RefundPred cfg`:
    `pe ≥ max (4096 + cfg.maxSlottedRootPhys) 1081344`, `se ≥ 32`,
    `st.groups.length ≤ cfg.maxGroups`, `pa ≤ VaGranularity.gib2.slotBytes`, and
    `Pure.slottedRootPhysUsed st ≤ 33_554_432 + Pure.slottedLivePhysCost st`. -/
theorem RefundPred_headroom (cfg : Pure.RefundHeapConfig) {st : Pure.MallocngState}
    {pa pe sa se : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se) :
    Nat.max (4096 + cfg.maxSlottedRootPhys) 1081344 ≤ pe ∧
    32 ≤ se ∧
    st.groups.length ≤ cfg.maxGroups ∧
    pa ≤ VaGranularity.gib2.slotBytes ∧
    Pure.slottedRootPhysUsed st ≤ 33554432 + Pure.slottedLivePhysCost st :=
  Pure.RefundStateInv_headroom cfg hinv hP

private theorem inv_group_nodup {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    (st.groups.map Pure.GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_group_wf {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    ∀ g ∈ st.groups, Pure.GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem list_map_sublist {α β : Type} (f : α → β) {xs ys : List α}
    (h : List.Sublist xs ys) : List.Sublist (xs.map f) (ys.map f) :=
  List.Sublist.map f h

/-- Pointwise dominance of filtered sums over duplicate-free group lists. -/
theorem nodup_sub_filter_sum_le {xs ys : List Pure.GroupDesc}
    (hndX : (xs.map Pure.GroupDesc.groupId).Nodup)
    (hndY : (ys.map Pure.GroupDesc.groupId).Nodup)
    (p : Pure.GroupDesc → Bool) (f : Pure.GroupDesc → Nat)
    (hsub : ∀ x ∈ xs, ∃ y ∈ ys, x.groupId = y.groupId ∧
      (p x = true → p y = true ∧ f x ≤ f y)) :
    ((xs.filter p).map f).sum ≤ ((ys.filter p).map f).sum := by
  let xf := xs.filter p
  let yf := ys.filter p
  let pick (x : Pure.GroupDesc) : Option Pure.GroupDesc :=
    yf.find? (fun y => y.groupId == x.groupId)
  have hnd_xf : (xf.map Pure.GroupDesc.groupId).Nodup :=
    hndX.sublist (list_map_sublist _ List.filter_sublist)
  have hnd_yf : (yf.map Pure.GroupDesc.groupId).Nodup :=
    hndY.sublist (list_map_sublist _ List.filter_sublist)
  have hpick_mem : ∀ x ∈ xf, ∃ y ∈ yf, pick x = some y ∧ x.groupId = y.groupId ∧ f x ≤ f y := by
    intro x hx
    have ⟨hx_in, hpx⟩ := List.mem_filter.mp hx
    rcases hsub x hx_in with ⟨y, hy_in, hid, hpf⟩
    have ⟨hpy, hfle⟩ := hpf hpx
    have hy_yf : y ∈ yf := List.mem_filter.mpr ⟨hy_in, hpy⟩
    have hfind := Pure.find_beq_of_nodup_gid hnd_yf hy_yf
    refine ⟨y, hy_yf, ?_, hid, hfle⟩
    unfold pick
    rwa [hid]
  have hnd_pick : (xf.map pick).Nodup := by
    have hrec : ∀ (zs : List Pure.GroupDesc),
        (∀ x ∈ zs, x ∈ xf) → (zs.map Pure.GroupDesc.groupId).Nodup → (zs.map pick).Nodup := by
      intro zs hz hnd
      induction zs with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
          refine ⟨?_, ih (fun b hb => hz b (List.mem_cons_of_mem a hb)) hnd.2⟩
          rintro ⟨b, hb, heq⟩
          rcases hpick_mem a (hz a List.mem_cons_self) with ⟨ya, _, hpa, hida, _⟩
          rcases hpick_mem b (hz b (List.mem_cons_of_mem a hb)) with ⟨yb, _, hpb, hidb, _⟩
          rw [hpb, hpa] at heq
          have hy_eq : yb = ya := Option.some.inj heq
          subst hy_eq
          exact hnd.1 ⟨b, hb, by omega⟩
    exact hrec xf (fun _ h => h) hnd_xf
  have hsum := Pure.sum_le_of_inj_witness f (Option.elim · 0 f) pick hnd_pick (by
    intro x hx
    rcases hpick_mem x hx with ⟨y, hy, hpx, _, hfle⟩
    refine ⟨by rw [hpx]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    rw [hpx]; exact hfle)
  have hmap_eq : ((yf.map some).map (Option.elim · 0 f)).sum = (yf.map f).sum := by
    simp [List.map_map, Function.comp_def, Option.elim]
  rw [hmap_eq] at hsum
  exact hsum

private theorem allocSlotPostOk_free_slot {sc req gPos : Nat} {stMid : Pure.MallocngState}
    (hgPos : gPos < stMid.groups.length) (hok : Pure.AllocSlotPostOk sc req stMid gPos) :
    let g := stMid.groups[gPos]'hgPos
    g.sc = sc ∧
    ∃ (hidx : Pure.ctz32Pure g.availMask < g.slots.length) (hdr3 : Option (BitVec 8 × BitVec 16)),
      g.slots[Pure.ctz32Pure g.availMask]'hidx = .free hdr3 := by
  rcases hok with ⟨hinvM, _, hsc_eq, hmask_ne, _⟩ | ⟨st1, m, ga, mp, hdr3, _, rfl, rfl⟩
  · refine ⟨hsc_eq, ?_⟩
    let g := stMid.groups[gPos]'hgPos
    obtain ⟨_, _, _, _, _, w6, w7, _, _, _, _, _, _, _, _, _, w17, w18, w19, _, _, _, _, w24⟩ :=
      inv_group_wf hinvM g (List.getElem_mem hgPos)
    have hp_bits := Pure.popLowestBit32_props hmask_ne w7 w6 w19 w18
    have hidx : Pure.ctz32Pure g.availMask < g.slots.length := by
      rw [w17]; exact Nat.lt_succ_of_le hp_bits.2.1
    have hw_idx := w24 (Pure.ctz32Pure g.availMask) hidx
    have hbt : (((g.availMask ||| g.freedMask).getLsbD (Pure.ctz32Pure g.availMask)) ||
        decide (g.activeIdx < Pure.ctz32Pure g.availMask)) = true := by
      rw [BitVec.getLsbD_or, hp_bits.2.2.2.1]; rfl
    refine ⟨hidx, ?_⟩; dsimp only [] at hw_idx
    cases hsl : g.slots[Pure.ctz32Pure g.availMask]'hidx with
    | free hdr3 => exact ⟨hdr3, rfl⟩
    | userAlloc _ _ _ | nestedGroup _ _ _ =>
        rw [hsl, hbt] at hw_idx; exact absurd hw_idx.1 Bool.noConfusion
  · have hget : (Pure.insertRootMmapGroupState st1 sc
        (Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr3)).groups[st1.groups.length]'hgPos =
        Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr3 := by simp [Pure.insertRootMmapGroupState]
    have hnp := Pure.newGroupMask_props (activeIdx := 0) (lastIdx := 0) (Nat.le_refl 0) (by decide)
    have hidx0 : Pure.ctz32Pure (Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).availMask <
        (Pure.mkRootMmapGroup st1 m ga sc 0 0 mp hdr3).slots.length := by
      change Pure.ctz32Pure (Pure.fullSlotMask32 0) < 1; rw [hnp.2.2.1]; decide
    refine ⟨by rw [hget]; rfl, by rw [hget]; exact hidx0, hdr3, ?_⟩
    simp only [hget]
    change ([Pure.SlotStatus.free hdr3] : List Pure.SlotStatus)[Pure.ctz32Pure (Pure.fullSlotMask32 0)]'hidx0 = .free hdr3
    simp [hnp.2.2.1]

private theorem filteredLiveCost_of_allocSlotGroupsRel (pSc : Nat → Bool) (cost : Nat → Nat)
    {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    ((st'.groups.filter (fun g => pSc g.sc)).map
      (fun g => ((Pure.groupUserAllocReqs g).map cost).sum)).sum =
    ((st.groups.filter (fun g => pSc g.sc)).map
      (fun g => ((Pure.groupUserAllocReqs g).map cost).sum)).sum := by
  have hnd : (st.groups.map Pure.GroupDesc.groupId).Nodup := inv_group_nodup hinv
  let w : Pure.GroupDesc → Nat := fun g => ((Pure.groupUserAllocReqs g).map cost).sum
  have hle1 : ((st'.groups.filter (fun g => pSc g.sc)).map w).sum ≤
      ((st.groups.filter (fun g => pSc g.sc)).map w).sum := by
    have hsplit := Pure.list_map_sum_filter_add_not
      (st'.groups.filter (fun g => pSc g.sc))
      (fun g => decide (g.groupId < st.nextGroupId)) w
    have hfresh_zero : (((st'.groups.filter (fun g => pSc g.sc)).filter
        (fun g => !decide (g.groupId < st.nextGroupId))).map w).sum = 0 := by
      apply Pure.list_sum_eq_zero_of_all
      intro x hx
      rcases List.mem_map.mp hx with ⟨g', hg', rfl⟩
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hg'
      rcases hrel.1 g' hg'.1.1 with ⟨g0, hg0, hid, _⟩ | ⟨_, hreqs⟩
      · exfalso
        have hlt := (inv_group_wf hinv g0 hg0).1
        omega
      · have hreq0 : Pure.groupUserAllocReqs g' = [] := hreqs
        simp [w, hreq0]
    have hold_le : (((st'.groups.filter (fun g => pSc g.sc)).filter
        (fun g => decide (g.groupId < st.nextGroupId))).map w).sum ≤
        ((st.groups.filter (fun g => pSc g.sc)).map w).sum := by
      have hnd_sub : (((st'.groups.filter (fun g => pSc g.sc)).filter
          (fun g => decide (g.groupId < st.nextGroupId))).map Pure.GroupDesc.groupId).Nodup :=
        hnd'.sublist (list_map_sublist _ (List.filter_sublist.trans List.filter_sublist))
      have hfilt_eq : (((st'.groups.filter (fun g => pSc g.sc)).filter
          (fun g => decide (g.groupId < st.nextGroupId))).map w).sum =
          ((((st'.groups.filter (fun g => pSc g.sc)).filter
            (fun g => decide (g.groupId < st.nextGroupId))).filter
              (fun g => pSc g.sc)).map w).sum := by
        congr 2
        symm
        apply List.filter_eq_self.mpr
        intro g hg
        simp only [List.mem_filter] at hg
        exact hg.1.2
      rw [hfilt_eq]
      exact nodup_sub_filter_sum_le hnd_sub hnd (fun g => pSc g.sc) w (by
        intro g' hg'
        simp only [List.mem_filter, decide_eq_true_eq] at hg'
        rcases hrel.1 g' hg'.1.1 with ⟨g0, hg0, hid, hsc, _, _, _, hreqs⟩ | ⟨hge, _⟩
        · have hreq_eq : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs g0 := hreqs
          refine ⟨g0, hg0, hid, fun h => ⟨by simpa [hsc] using h, ?_⟩⟩
          simp [w, hreq_eq]
        · omega)
    omega
  have hle2 : ((st.groups.filter (fun g => pSc g.sc)).map w).sum ≤
      ((st'.groups.filter (fun g => pSc g.sc)).map w).sum := by
    exact nodup_sub_filter_sum_le hnd hnd' (fun g => pSc g.sc) w (by
      intro g0 hg0
      rcases hrel.2 g0 hg0 with ⟨g', hg', hid, hsc, _⟩
      rcases hrel.1 g' hg' with ⟨g0', hg0', hid', _, _, _, _, hreqs⟩ | ⟨hge, _⟩
      · have heq0 : g0' = g0 := by
          have hf1 := Pure.find_beq_of_nodup_gid hnd hg0'
          have hf2 := Pure.find_beq_of_nodup_gid hnd hg0
          rw [← hid', hid] at hf1
          rw [hf2] at hf1
          exact (Option.some.inj hf1).symm
        subst heq0
        have hreq_eq : Pure.groupUserAllocReqs g' = Pure.groupUserAllocReqs g0' := hreqs
        refine ⟨g', hg', hid.symm, fun h => ⟨by simpa [← hsc] using h, ?_⟩⟩
        simp [w, hreq_eq]
      · exfalso
        have hlt := (inv_group_wf hinv g0 hg0).1
        omega)
  exact Nat.le_antisymm hle1 hle2

private theorem slottedLivePhysCost_of_allocSlotGroupsRel {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    Pure.slottedLivePhysCost st' = Pure.slottedLivePhysCost st :=
  filteredLiveCost_of_allocSlotGroupsRel (fun sc => decide (sc < 48)) Pure.mallocPhysCost hinv hnd' hrel

private theorem mmap63LivePhysCost_of_allocSlotGroupsRel {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    Pure.mmap63LivePhysCost st' = Pure.mmap63LivePhysCost st :=
  filteredLiveCost_of_allocSlotGroupsRel (fun sc => sc == Pure.MMAP_SC) Pure.mallocPhysCost hinv hnd' hrel

private theorem mmap63LiveSlotsCost_of_allocSlotGroupsRel {st st' : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st)
    (hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup)
    (hrel : AllocSlotGroupsRel st st') :
    Pure.mmap63LiveSlotsCost st' = Pure.mmap63LiveSlotsCost st :=
  filteredLiveCost_of_allocSlotGroupsRel (fun sc => sc == Pure.MMAP_SC) Pure.mallocSlotsCost hinv hnd' hrel

/-- Preservation of `RefundPred cfg` across `SlottedOpenStepAt .gib2 false`. -/
theorem RefundPred_slotted_step (cfg : Pure.RefundHeapConfig)
    {st st'' : Pure.MallocngState} {pa pe sa se req physRem slotsRem : Nat}
    (hreq1 : 1 ≤ req) (hreq_lt : req < Pure.MMAP_THRESHOLD)
    (hpa_req : Pure.mallocPhysCost req ≤ pa) (hsa_req : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    RefundPred cfg st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  have hhead := RefundPred_headroom cfg hinv hP
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  have hder := hstep.openPoolDerived hpool
  rcases hder with
    ⟨hpool'', hU'', hM'', hphys_eq, hslots_le, hmmPhys'', _, _,
      sc, hsc48, _, hslots_used_le, _, _, hma_case, hroot_case⟩
  have hinv'' : Pure.MallocngStateInv st'' := hstep.1
  have hsc_cost : Pure.mallocSlotsCost req = 32 := by simp [Pure.mallocSlotsCost, hreq_lt]
  have h12M := Pure.twelve_mul_mmap63UserAllocCount_le_liveSlotsCost st
  have hU''_le : Pure.slottedUserAllocCount st'' ≤ cfg.slotsCap / 32 := by omega
  have hM''_le : Pure.mmap63UserAllocCount st'' ≤ cfg.slotsCap / 12 := by omega
  have htot'' := Pure.total_groups_length_le hinv'' hpool''
  have hma'' : st''.metaAreas.length ≤ cfg.metaAreasCap := by
    unfold Pure.RefundHeapConfig.metaAreasCap Pure.RefundHeapConfig.maxGroups at hma ⊢
    rcases hma_case with hma_eq | ⟨hma_succ, h101⟩ <;> omega
  rcases hstep.2.2.2.2 with ⟨sc0, gPos, st', hgPos, off, hsc0_48, hchoice0, hpostOk, hextra, _, _, hst''_eq⟩
  have hrel : AllocSlotGroupsRel st st' := hextra.2.2.2.2.2.1
  have htr : Pure.AllocSlotStepTrace sc0 req st st' := hextra.2.2.2.2.2.2.2.2.2.2.2
  let g := st'.groups[gPos]'hgPos
  let idx := Pure.ctz32Pure g.availMask
  let g' : Pure.GroupDesc := { g with
    availMask := Pure.popLowestBit32 g.availMask
    slots := g.slots.set idx (.userAlloc st'.nextAllocId req off) }
  have hgroups'' : st''.groups = st'.groups.set gPos g' := by
    rw [hst''_eq]; rfl
  have hnd' : (st'.groups.map Pure.GroupDesc.groupId).Nodup := by
    have hmap : st''.groups.map Pure.GroupDesc.groupId = st'.groups.map Pure.GroupDesc.groupId := by
      rw [hgroups'']
      exact Pure.map_set_eq_of_eq Pure.GroupDesc.groupId st'.groups gPos hgPos g' rfl
    rw [← hmap]
    exact inv_group_nodup hinv''
  have hlive_st' : Pure.slottedLivePhysCost st' = Pure.slottedLivePhysCost st :=
    slottedLivePhysCost_of_allocSlotGroupsRel hinv hnd' hrel
  have hmmapLive_st' : Pure.mmap63LivePhysCost st' = Pure.mmap63LivePhysCost st :=
    mmap63LivePhysCost_of_allocSlotGroupsRel hinv hnd' hrel
  have hmmapSlots_st' : Pure.mmap63LiveSlotsCost st' = Pure.mmap63LiveSlotsCost st :=
    mmap63LiveSlotsCost_of_allocSlotGroupsRel hinv hnd' hrel
  have ⟨hg_sc, hidx_lt, hdr3, hslot_eq⟩ := allocSlotPostOk_free_slot hgPos hpostOk
  have hg_sc48 : g.sc < 48 := hg_sc ▸ hsc0_48
  have hmmapLive'' : Pure.mmap63LivePhysCost st'' = Pure.mmap63LivePhysCost st := by
    rw [← hmmapLive_st']
    unfold Pure.mmap63LivePhysCost
    rw [hgroups'']
    have hnot63 : (g.sc == Pure.MMAP_SC) = false := by simp [Pure.MMAP_SC]; omega
    exact Pure.filter_map_set_eq_of_false (fun x : Pure.GroupDesc => x.sc == Pure.MMAP_SC)
      (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)
      st'.groups gPos hgPos g' hnot63 hnot63
  have hmmapSlots'' : Pure.mmap63LiveSlotsCost st'' = Pure.mmap63LiveSlotsCost st := by
    rw [← hmmapSlots_st']
    unfold Pure.mmap63LiveSlotsCost
    rw [hgroups'']
    have hnot63 : (g.sc == Pure.MMAP_SC) = false := by simp [Pure.MMAP_SC]; omega
    exact Pure.filter_map_set_eq_of_false (fun x : Pure.GroupDesc => x.sc == Pure.MMAP_SC)
      (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocSlotsCost).sum)
      st'.groups gPos hgPos g' hnot63 hnot63
  have hslots'' : 32 * Pure.slottedUserAllocCount st'' + Pure.mmap63LiveSlotsCost st'' +
      (sa - Pure.mallocSlotsCost req) ≤ cfg.slotsCap := by omega
  have hslot_free : match g.slots[idx]'hidx_lt with | .free _ => True | _ => False := by
    rw [hslot_eq]; trivial
  have hlive'' : Pure.slottedLivePhysCost st'' = Pure.slottedLivePhysCost st + Pure.mallocPhysCost req := by
    rw [← hlive_st']
    unfold Pure.slottedLivePhysCost
    rw [hgroups'']
    have hadd := Pure.filter_map_set_add (fun x : Pure.GroupDesc => decide (x.sc < 48))
      (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)
      st'.groups gPos hgPos g' (decide_eq_true hg_sc48) (decide_eq_true hg_sc48)
    have hreqs_g' : ((Pure.groupUserAllocReqs g').map Pure.mallocPhysCost).sum =
        ((Pure.groupUserAllocReqs g).map Pure.mallocPhysCost).sum + Pure.mallocPhysCost req :=
      Pure.group_reqs_cost_set Pure.mallocPhysCost hidx_lt (.userAlloc st'.nextAllocId req off)
        hslot_free st'.nextAllocId req off rfl
    have hadd' : ((st'.groups.set gPos g' |>.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)).sum +
        ((Pure.groupUserAllocReqs g).map Pure.mallocPhysCost).sum =
        ((st'.groups.filter (fun x => decide (x.sc < 48))).map
          (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)).sum +
        ((Pure.groupUserAllocReqs g').map Pure.mallocPhysCost).sum := hadd
    change ((st'.groups.set gPos g' |>.filter (fun x => decide (x.sc < 48))).map
      (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)).sum =
      ((st'.groups.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((Pure.groupUserAllocReqs x).map Pure.mallocPhysCost).sum)).sum +
        Pure.mallocPhysCost req
    omega
  have hmax_st' : ∀ g1 ∈ st'.groups, g1.sc < 48 → g1.physBytes ≤ Pure.maxRootPhysForSc g1.sc :=
    Pure.allocSlotStepTrace_maxRootPhys htr (fun g0 hg0 h48 => (hphys48 g0 hg0 h48).1)
  have hphys48'' : ∀ g1 ∈ st''.groups, g1.sc < 48 →
      g1.physBytes ≤ Pure.maxRootPhysForSc g1.sc ∧
      (24 ≤ g1.sc → ∀ r0 ∈ Pure.groupUserAllocReqs g1, g1.physBytes ≤ Pure.mallocPhysCost r0) := by
    intro g1 hg1 hsc1
    rw [hgroups''] at hg1
    rcases List.getElem_of_mem hg1 with ⟨i, hi, rfl⟩
    have hi' : i < st'.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at hsc1 ⊢
      have hg_pb_max : g'.physBytes ≤ Pure.maxRootPhysForSc g'.sc :=
        hmax_st' g (List.getElem_mem hgPos) hg_sc48
      refine ⟨hg_pb_max, fun h24 r0 hr0 => ?_⟩
      rw [Pure.groupUserAllocReqs_eq_filterMap] at hr0
      rcases List.mem_filterMap.mp hr0 with ⟨sl, hsl_mem, hsl_some⟩
      rcases List.getElem_of_mem hsl_mem with ⟨j, hj, rfl⟩
      have hj' : j < g.slots.length := by simpa [g'] using hj
      by_cases hjEq : j = idx
      · simp only [g', hjEq, List.getElem_set_self, Option.some.injEq] at hsl_some
        subst hsl_some
        have hcost := Pure.maxRootPhysForSc_le_mallocPhysCost_of_ge24 hreq1 hreq_lt
          (hg_sc ▸ h24) hsc0_48 hchoice0.to_or
        have hpb_eq : g'.physBytes ≤ Pure.maxRootPhysForSc sc0 := hg_sc ▸ hg_pb_max
        omega
      · simp only [g', List.getElem_set_ne (Ne.symm hjEq)] at hsl_some
        have hr0_g : r0 ∈ Pure.groupUserAllocReqs g :=
          List.mem_filterMap.mpr ⟨g.slots[j]'hj', List.getElem_mem hj', hsl_some⟩
        rcases hrel.1 g (List.getElem_mem hgPos) with
          ⟨g0, hg0, _, hsc0', _, hmp0, _, hreqs⟩ | ⟨_, hreqs⟩
        · have hreq_eq : Pure.groupUserAllocReqs g = Pure.groupUserAllocReqs g0 := hreqs
          rw [hreq_eq] at hr0_g
          have hpb : g'.physBytes = g0.physBytes := by simp [Pure.GroupDesc.physBytes, g', hmp0]
          rw [hpb]
          have h48_g0 : g0.sc < 48 := hsc0' ▸ hg_sc48
          have h24_g0 : 24 ≤ g0.sc := by change 24 ≤ g.sc at h24; omega
          exact (hphys48 g0 hg0 h48_g0).2 h24_g0 r0 hr0_g
        · have hreq0 : Pure.groupUserAllocReqs g = [] := hreqs
          rw [hreq0] at hr0_g
          cases hr0_g
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at hsc1 ⊢
      have hmax1 := hmax_st' (st'.groups[i]'hi') (List.getElem_mem hi') hsc1
      refine ⟨hmax1, fun h24 r0 hr0 => ?_⟩
      rcases hrel.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
        ⟨g0, hg0, _, hsc0', _, hmp0, _, hreqs⟩ | ⟨_, hreqs⟩
      · have hreq_eq : Pure.groupUserAllocReqs (st'.groups[i]'hi') = Pure.groupUserAllocReqs g0 := hreqs
        rw [hreq_eq] at hr0
        have hpb : (st'.groups[i]'hi').physBytes = g0.physBytes := by
          simp [Pure.GroupDesc.physBytes, hmp0]
        rw [hpb]
        exact (hphys48 g0 hg0 (by omega)).2 (by omega) r0 hr0
      · have hreq0 : Pure.groupUserAllocReqs (st'.groups[i]'hi') = [] := hreqs
        rw [hreq0] at hr0
        cases hr0
  have hmmap_ge'' : ∀ g1 ∈ st''.groups, g1.sc = Pure.MMAP_SC →
      ∀ r0 ∈ Pure.groupUserAllocReqs g1, 1 ≤ r0 := by
    intro g1 hg1 h63 r0 hr0
    rw [hgroups''] at hg1
    rcases List.getElem_of_mem hg1 with ⟨i, hi, rfl⟩
    have hi' : i < st'.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at h63
      have : g'.sc < 48 := hg_sc48
      simp [Pure.MMAP_SC] at h63
      omega
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at h63 hr0
      rcases hrel.1 (st'.groups[i]'hi') (List.getElem_mem hi') with
        ⟨g0, hg0, _, hsc0', _, _, _, hreqs⟩ | ⟨_, hreqs⟩
      · have hreq_eq : Pure.groupUserAllocReqs (st'.groups[i]'hi') = Pure.groupUserAllocReqs g0 := hreqs
        rw [hreq_eq] at hr0
        exact hmmap_ge g0 hg0 (by omega) r0 hr0
      · have hreq0 : Pure.groupUserAllocReqs (st'.groups[i]'hi') = [] := hreqs
        rw [hreq0] at hr0
        cases hr0
  have hroot_diff : Pure.slottedRootPhysUsed st'' ≤
      Pure.slottedRootPhysUsed st + cfg.maxSlottedRootPhys := by
    rcases hroot_case with ⟨_, hsr_eq⟩ |
        ⟨rSc, cnt', pgLen, _, _, hr48, _, _, hcnt32, _, hsr_add, _, _, hpg_br⟩
    · omega
    · have hpg_1m : pgLen ≤ 1048576 := by
        rcases hpg_br with ⟨hguard, hpg1⟩ | ⟨_, _, _, hpg2, _⟩
        · rw [hpg1]
          have h1 := Pure.guarded_pgLen_le_maxRootPhys hr48 hcnt32 hguard
          have h2 := Pure.maxRootPhysForSc_le_1m rSc
          omega
        · rw [hpg2]
          unfold Pure.MMAP_THRESHOLD Arm64.Process.pageAlignUp Arm64.Obj.pageSize at *
          omega
      have hroot_ge := cfg.hroot_ge_1m
      omega
  have hhp_diff : Pure.heapPhysUsed st'' ≤ Pure.heapPhysUsed st + 4096 + cfg.maxSlottedRootPhys := by
    have hps := Pure.groups_phys_split hinv
    have hps'' := Pure.groups_phys_split hinv''
    have hma_le_succ : st''.metaAreas.length ≤ st.metaAreas.length + 1 := by
      rcases hma_case with h1 | ⟨h1, _⟩ <;> omega
    unfold Pure.heapPhysUsed
    omega
  have hpa_le_rem : pa - Pure.mallocPhysCost req ≤ physRem := by
    have hpe := hhead.1
    simp only [Nat.max_def] at hpe
    split at hpe <;> omega
  have hsn_le : Pure.allocSlotSlotsNeed sc ≤ 32 := by
    have := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hreq_lt
    omega
  have hsa_le_rem : sa - Pure.mallocSlotsCost req ≤ slotsRem := by omega
  refine ⟨hpool'', hma'', hphys48'', hmmap_ge'', ?_, hslots'', ?_, ?_⟩ <;> omega

-- `Mmap63OpenStepAt` unfolds a large 15-field conjunction; raise `maxRecDepth` for `rcases`.
set_option maxRecDepth 200000 in
/-- Preservation of `RefundPred cfg` across `Mmap63OpenStepAt .gib2 false`. -/
theorem RefundPred_mmap63_step (cfg : Pure.RefundHeapConfig)
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc} {pa pe sa se req physRem slotsRem : Nat}
    (hreq_ge : Pure.MMAP_THRESHOLD ≤ req)
    (hpa_req : Pure.mallocPhysCost req ≤ pa) (hsa_req : Pure.mallocSlotsCost req ≤ sa)
    (hinv : Pure.MallocngStateInv st)
    (hP : RefundPred cfg st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    RefundPred cfg st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  have hhead := RefundPred_headroom cfg hinv hP
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  have hps := hstep.poolStructInv hpool
  rcases hps with ⟨_, hpool', hU', hM', _, hgrp_phys'⟩
  rcases hstep with ⟨hinv', _, _, _, _, _, hnew_sc, _, _, hnew_pb, hnew_slots_ex,
    hgrp_eq, _, _, hmeta_case⟩
  have hreq_not_lt : ¬ (req < Pure.MMAP_THRESHOLD) := by omega
  have hpc_eq : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
    simp [Pure.mallocPhysCost, hreq_not_lt]
  have hsc_eq : Pure.mallocSlotsCost req = 12 := by
    simp [Pure.mallocSlotsCost, hreq_not_lt]
  have hpg_eq : Arm64.pageAlignUp (req + 20) = Arm64.Process.pageAlignUp (req + 20) := rfl
  rw [hpg_eq] at hgrp_phys' hnew_pb
  have hma' : st'.metaAreas.length ≤ cfg.metaAreasCap := by
    unfold Pure.RefundHeapConfig.metaAreasCap Pure.RefundHeapConfig.maxGroups at hma ⊢
    rcases hmeta_case with ⟨_, hma_eq, _⟩ | ⟨_, hf0, ha0, hma_succ, _⟩
    · omega
    · have hsup := hpool.meta_supply
      have hf_len : st.freeMetaRing.length = 0 := by simp [hf0]
      have htot := hhead.2.2.1
      unfold Pure.RefundHeapConfig.maxGroups at htot
      omega
  have hphys48' : ∀ g ∈ st'.groups, g.sc < 48 →
      g.physBytes ≤ Pure.maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ Pure.groupUserAllocReqs g, g.physBytes ≤ Pure.mallocPhysCost r0) := by
    intro g hg h48
    rw [hgrp_eq] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hphys48 g h1 h48
    · simp only [List.mem_singleton] at h2
      subst h2
      simp [Pure.MMAP_SC] at hnew_sc
      omega
  have hmmap_ge' : ∀ g ∈ st'.groups, g.sc = Pure.MMAP_SC →
      ∀ r0 ∈ Pure.groupUserAllocReqs g, 1 ≤ r0 := by
    intro g hg h63 r0 hr0
    rw [hgrp_eq] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hmmap_ge g h1 h63 r0 hr0
    · simp only [List.mem_singleton] at h2
      subst h2
      rcases hnew_slots_ex with ⟨off, hnew_slots⟩
      rw [Pure.groupUserAllocReqs_eq_filterMap] at hr0
      simp only [hnew_slots, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hr0
      unfold Pure.MMAP_THRESHOLD at hreq_ge
      omega
  have hlive' : Pure.slottedLivePhysCost st' = Pure.slottedLivePhysCost st := by
    unfold Pure.slottedLivePhysCost
    rw [hgrp_eq, List.filter_append]
    have hnot48 : decide (newG.sc < 48) = false := by simp [hnew_sc, Pure.MMAP_SC]
    simp [hnot48]
  have hmmPhys' : Pure.mmap63PhysUsed st' =
      Pure.mmap63PhysUsed st + Arm64.Process.pageAlignUp (req + 20) := by
    unfold Pure.mmap63PhysUsed
    rw [hgrp_eq, List.filter_append]
    simp [hnew_sc, hnew_pb]
  have hmmLive' : Pure.mmap63LivePhysCost st' = Pure.mmap63LivePhysCost st + Pure.mallocPhysCost req := by
    unfold Pure.mmap63LivePhysCost
    rw [hgrp_eq, List.filter_append]
    rcases hnew_slots_ex with ⟨off, hnew_slots⟩
    simp [hnew_sc, Pure.groupUserAllocReqs_eq_filterMap, hnew_slots]
  have hmmSlots' : Pure.mmap63LiveSlotsCost st' = Pure.mmap63LiveSlotsCost st + Pure.mallocSlotsCost req := by
    unfold Pure.mmap63LiveSlotsCost
    rw [hgrp_eq, List.filter_append]
    rcases hnew_slots_ex with ⟨off, hnew_slots⟩
    simp [hnew_sc, Pure.groupUserAllocReqs_eq_filterMap, hnew_slots]
  have hnew_mp_pos : 0 < newG.mapPages := by
    have hgw := inv_group_wf hinv' newG (by rw [hgrp_eq]; simp)
    exact (hgw.2.2.2.2.2.2.2.2.2.1 hnew_sc).2.1
  have hmc' : Pure.mappedGroupCount st' = Pure.mappedGroupCount st + 1 := by
    unfold Pure.mappedGroupCount
    rw [hgrp_eq, List.filter_append]
    simp [hnew_mp_pos]
  have hphys_cons : cfg.physInitMin ≤ Pure.heapPhysUsed st' +
      (pa - Pure.mallocPhysCost req) + (physRem - (pa - Pure.mallocPhysCost req)) := by
    unfold Pure.heapPhysUsed at hphysMin ⊢
    rcases hmeta_case with ⟨_, hma_eq, _, hpr, _⟩ | ⟨_, _, _, hma_succ, _, _, hpr_lo, _, _, _⟩
    · rw [hpg_eq] at hpr; omega
    · rw [hpg_eq] at hpr_lo; omega
  have hslots_cons : cfg.slotsInitMin ≤ Pure.heapSlotsUsed st' +
      (sa - Pure.mallocSlotsCost req) + (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
    unfold Pure.heapSlotsUsed at hslotsMin ⊢
    rcases hmeta_case with ⟨_, hma_eq, _, _, hsr⟩ | ⟨_, _, _, hma_succ, _, _, _, _, hsr_lo, _⟩ <;> omega
  refine ⟨hpool', hma', hphys48', hmmap_ge', ?_, ?_, hphys_cons, hslots_cons⟩ <;> omega

/-- Preservation of `RefundPred cfg` across `ReallocInplaceStepAt .gib2`. -/
theorem RefundPred_realloc_inplace_step (cfg : Pure.RefundHeapConfig) (oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 (RefundPred cfg) (RefundPred cfg) oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos hidx _hinv _ hP hsl hsc48 hold_le _ hnew_le hpa_r hsa_r
  have hcore := Pure.RefundStateInv_realloc_inplace_core cfg hgPos hidx hP hsl hsc48 hold_le hnew_le
  rcases hP with ⟨_, _, _, _, hlive, hslots, hphysMin, hslotsMin⟩
  rcases hcore with ⟨hpool', hma', hphys48', hmmap_ge', hlive', hmmPhys', hmmSlots', hU', hM', hhp', hhs'⟩
  have hold_lt : oldReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
  have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
  have hrc_eq : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
  refine ⟨hpool', hma', hphys48', hmmap_ge', ?_, ?_, ?_, ?_⟩ <;> omega

end VerifiedLibraries.Mallocng

end
