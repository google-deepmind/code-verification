/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapBase
import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapSurjection

/-!
# Config-Parametric Headroom & Pure Realloc Cores (`VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapHeadroom`)

Combines the root-group surjection bounds with `sc = 63` (`MMAP_SC`) accounting to establish:
1. Slotted / `mmap63` resource splits (`groups_phys_split`, `mappedGroupCount_le_split`,
   `mmap63_groups_len_le`, `twelve_mul_mmap63UserAllocCount_le_liveSlotsCost`,
   `mmap63_group_physBytes_bounds`, `mmap63PhysUsed_le_mmap63LivePhysCost`).
2. Quantitative headroom theorem `RefundStateInv_headroom`.
3. Pure slot/group live-cost update lemmas (`group_reqs_cost_set`, `group_reqs_cost_vacate`,
   `group_reqs_cost_replace`, `filter_map_set_add`, `filter_map_set_eq_of_false`,
   `slottedLivePhysCost_vacate`, `mmap63LivePhysCost_vacate`, `mmap63LiveSlotsCost_vacate`,
   `groupUserAllocReqs_vacate_sub`).
4. Pure `realloc` transition cores (`RefundStateInv_realloc_inplace_core` and
   `RefundStateInv_realloc_mremap_core`).

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

private theorem inv_group_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ## 1. Slotted / `mmap63` Splits & `RefundStateInv_headroom` -/

theorem groups_phys_split {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.map GroupDesc.physBytes).sum =
      slottedRootPhysUsed st + mmap63PhysUsed st := by
  unfold slottedRootPhysUsed mmap63PhysUsed
  have hsc : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC :=
    fun g hg => (inv_group_wf hinv g hg).2.2.2.2.2.2.2.2.1
  have hrec : ∀ (xs : List GroupDesc),
      (∀ g ∈ xs, g.sc < 48 ∨ g.sc = MMAP_SC) →
      (xs.map GroupDesc.physBytes).sum =
        ((xs.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum +
        ((xs.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        have ih' := ih (fun g hg => hxs g (List.mem_cons_of_mem x hg))
        rcases hxs x List.mem_cons_self with h48 | h63
        · have hne : (x.sc == MMAP_SC) = false := by simp [MMAP_SC]; omega
          simp [h48, hne]; omega
        · have hlt : ¬ (x.sc < 48) := by simp [h63, MMAP_SC]
          have heq : (x.sc == MMAP_SC) = true := by simp [h63]
          simp [hlt, heq]; omega
  exact hrec st.groups hsc

theorem mappedGroupCount_le_split {st : MallocngState}
    (hinv : MallocngStateInv st) :
    mappedGroupCount st ≤
      slottedMappedGroupCount st +
      (st.groups.filter (fun g => g.sc == MMAP_SC)).length := by
  unfold mappedGroupCount slottedMappedGroupCount
  have hsc : ∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC :=
    fun g hg => (inv_group_wf hinv g hg).2.2.2.2.2.2.2.2.1
  have hrec : ∀ (xs : List GroupDesc),
      (∀ g ∈ xs, g.sc < 48 ∨ g.sc = MMAP_SC) →
      (xs.filter (fun g => decide (0 < g.mapPages))).length ≤
        (xs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length +
        (xs.filter (fun g => g.sc == MMAP_SC)).length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        have ih' := ih (fun g hg => hxs g (List.mem_cons_of_mem x hg))
        rcases hxs x List.mem_cons_self with h48 | h63
        · have hne : (x.sc == MMAP_SC) = false := by simp [MMAP_SC]; omega
          by_cases hmp : 0 < x.mapPages
          · simp [h48, hmp, hne]; omega
          · simp [h48, hmp, hne]; omega
        · have hlt : ¬ (x.sc < 48) := by simp [h63, MMAP_SC]
          have heq : (x.sc == MMAP_SC) = true := by simp [h63]
          by_cases hmp : 0 < x.mapPages
          · simp [hlt, hmp, heq]; omega
          · simp [hlt, hmp, heq]; omega
  exact hrec st.groups hsc

theorem mmap63_groups_len_le {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    (st.groups.filter (fun g => g.sc == MMAP_SC)).length ≤ mmap63UserAllocCount st := by
  have hnf := nonAllFree_mmap63_groups_length_le hinv
  have hEq : st.groups.filter (fun g => g.sc == MMAP_SC) =
      st.groups.filter (fun g => !g.isAllFree && (g.sc == MMAP_SC)) := by
    apply List.filter_congr
    intro g hg
    by_cases h63 : g.sc = MMAP_SC
    · have hnot : g.isAllFree = false := by
        cases haf : g.isAllFree
        · rfl
        · exfalso
          have hring := hp.all_free_ring g hg haf
          have hlt39 : g.sc < 39 := hring.2.2.2.1
          simp [MMAP_SC] at h63
          omega
      simp [h63, hnot]
    · have h63b : (g.sc == MMAP_SC) = false := beq_false_of_ne h63
      simp [h63b]
  rw [hEq]
  exact hnf

/-- Every `sc = MMAP_SC` user-alloc slot contributes at least `12` to `mmap63LiveSlotsCost`
    (`32` when `< MMAP_THRESHOLD`, `12` otherwise), preserving `mmap63UserAllocCount ≤ slotsCap / 12`. -/
theorem twelve_mul_mmap63UserAllocCount_le_liveSlotsCost (st : MallocngState) :
    12 * mmap63UserAllocCount st ≤ mmap63LiveSlotsCost st := by
  unfold mmap63UserAllocCount mmap63LiveSlotsCost
  have hslot : ∀ (slots : List SlotStatus),
      12 * (slots.map slotUserAllocCount).sum ≤
        ((slots.filterMap slotUserAllocReq).map mallocSlotsCost).sum := by
    intro slots
    induction slots with
    | nil => simp
    | cons sl rest ih =>
        cases sl with
        | free _ =>
            simp only [List.map_cons, slotUserAllocCount, List.sum_cons,
              Nat.zero_add, List.filterMap_cons, slotUserAllocReq]
            exact ih
        | nestedGroup _ _ _ =>
            simp only [List.map_cons, slotUserAllocCount, List.sum_cons,
              Nat.zero_add, List.filterMap_cons, slotUserAllocReq]
            exact ih
        | userAlloc _ r _ =>
            have h12 : 12 ≤ mallocSlotsCost r := by
              unfold mallocSlotsCost; split <;> omega
            simp only [List.map_cons, slotUserAllocCount, List.sum_cons,
              List.filterMap_cons, slotUserAllocReq]
            omega
  have hrec : ∀ (gs : List GroupDesc),
      12 * (gs.map GroupDesc.userAllocCount).sum ≤
        (gs.map (fun g => ((groupUserAllocReqs g).map mallocSlotsCost).sum)).sum := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
        have hg : 12 * g.userAllocCount ≤ ((groupUserAllocReqs g).map mallocSlotsCost).sum :=
          hslot g.slots
        simp only [List.map_cons, List.sum_cons]
        omega
  exact hrec (st.groups.filter (fun g => g.sc == MMAP_SC))

theorem mmap63_group_physBytes_bounds {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hmmap_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0)
    {g : GroupDesc} (hg : g ∈ st.groups) (h63 : g.sc = MMAP_SC) :
    ∃ aid r0 off, g.slots = [.userAlloc aid r0 off] ∧
      1 ≤ r0 ∧
      Arm64.Process.pageAlignUp (r0 + 20) ≤ g.physBytes ∧
      g.physBytes ≤ mallocPhysCost r0 := by
  have hgw := inv_group_wf hinv g hg
  have hlast : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 h63).1
  have hlen : g.slots.length = 1 := by
    have := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  cases hsls : g.slots with
  | nil => simp [hsls] at hlen
  | cons sl rest =>
      cases rest with
      | cons _ _ => simp [hsls] at hlen
      | nil =>
          have h0 : 0 < g.slots.length := by omega
          have hsl_wf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 h0
          have hget0 : g.slots[0]'h0 = sl := by simp [hsls]
          rw [hget0] at hsl_wf
          cases sl with
          | free hdr =>
              exfalso
              have haf : g.isAllFree = true :=
                (GroupDesc.isAllFree_eq_true_iff hgw).mpr (by
                  intro s hs; rw [hsls, List.mem_singleton] at hs; subst hs; trivial)
              have hring := hp.all_free_ring g hg haf
              have hlt39 : g.sc < 39 := hring.2.2.2.1
              simp [MMAP_SC] at h63
              omega
          | nestedGroup _ _ _ =>
              exfalso
              have h48 : g.sc < 48 := hsl_wf.2.1
              simp [MMAP_SC] at h63
              omega
          | userAlloc aid r0 off =>
              have hr0_mem : r0 ∈ groupUserAllocReqs g := by
                simp [groupUserAllocReqs, slotUserAllocReq, hsls]
              have hr0_ge : 1 ≤ r0 := hmmap_ge g hg h63 r0 hr0_mem
              have hoff_le : off ≤ 255 := hsl_wf.2.2.1.1 h63
              have hstride_le : 16 * off + r0 + 4 ≤ g.stride := hsl_wf.2.2.2.1
              have hgap : g.mapPages * 4096 - (16 + 16 * off + r0 + 4) < 4096 :=
                hsl_wf.2.2.2.2.2 h63
              have hstr_eq : g.stride = g.mapPages * 4096 - 16 := by
                unfold GroupDesc.stride; rw [h63]; exact groupStride_mmap
              have hmp_pos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 h63).2.1
              have hpb_eq : g.physBytes = g.mapPages * 4096 := rfl
              have halign_le : Arm64.Process.pageAlignUp (r0 + 20) ≤ g.mapPages * 4096 := by
                unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
                omega
              have hpb_le : g.mapPages * 4096 ≤ mallocPhysCost r0 := by
                by_cases hlt : r0 < MMAP_THRESHOLD
                · unfold mallocPhysCost
                  simp only [hlt, ↓reduceIte, Nat.min_def]
                  unfold MMAP_THRESHOLD at hlt
                  split <;> omega
                · unfold mallocPhysCost
                  simp only [hlt, ↓reduceIte]
                  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
                  omega
              exact ⟨aid, r0, off, rfl, hr0_ge, hpb_eq ▸ halign_le, hpb_eq ▸ hpb_le⟩

theorem mmap63PhysUsed_le_mmap63LivePhysCost {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hmmap_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0) :
    mmap63PhysUsed st ≤ mmap63LivePhysCost st := by
  unfold mmap63PhysUsed mmap63LivePhysCost
  have hrec : ∀ (xs : List GroupDesc),
      (∀ g ∈ xs, g.sc = MMAP_SC →
        g.physBytes ≤ ((groupUserAllocReqs g).map mallocPhysCost).sum) →
      ((xs.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum ≤
        ((xs.filter (fun g => g.sc == MMAP_SC)).map
          (fun g => ((groupUserAllocReqs g).map mallocPhysCost).sum)).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        have ih' := ih (fun g hg => hxs g (List.mem_cons_of_mem x hg))
        by_cases h63 : x.sc = MMAP_SC
        · have hx := hxs x List.mem_cons_self h63
          simp only [List.filter_cons, h63, beq_self_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons]
          omega
        · have hne : (x.sc == MMAP_SC) = false := beq_false_of_ne h63
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
          exact ih'
  apply hrec
  intro g hg h63
  rcases mmap63_group_physBytes_bounds hinv hp hmmap_ge hg h63 with ⟨aid, r0, off, hsls, _, _, hle⟩
  simpa [groupUserAllocReqs, slotUserAllocReq, hsls] using hle

/-- Quantitative headroom entailed by `RefundStateInv cfg`:
    `pe ≥ max (4096 + cfg.maxSlottedRootPhys) 1081344`, `se ≥ 32`,
    `st.groups.length ≤ cfg.maxGroups`, `pa ≤ GIB2_SLOT_BYTES`, and
    `slottedRootPhysUsed st ≤ 33_554_432 + slottedLivePhysCost st`. -/
theorem RefundStateInv_headroom (cfg : RefundHeapConfig) {st : MallocngState} {pa pe sa se : Nat}
    (hinv : MallocngStateInv st)
    (hP : RefundStateInv cfg st pa pe sa se) :
    Nat.max (4096 + cfg.maxSlottedRootPhys) 1081344 ≤ pe ∧
    32 ≤ se ∧
    st.groups.length ≤ cfg.maxGroups ∧
    pa ≤ GIB2_SLOT_BYTES ∧
    slottedRootPhysUsed st ≤ 33554432 + slottedLivePhysCost st := by
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  have h12M := twelve_mul_mmap63UserAllocCount_le_liveSlotsCost st
  have hU : slottedUserAllocCount st ≤ cfg.slotsCap / 32 := by omega
  have hM : mmap63UserAllocCount st ≤ cfg.slotsCap / 12 := by omega
  have htot := total_groups_length_le hinv hpool
  have hsm := slottedMappedGroupCount_le_32_add_userAllocCount hinv hpool
  have hsr := slottedRootPhysUsed_le_allFree_add_live hinv hpool hphys48
  have hmm_live := mmap63PhysUsed_le_mmap63LivePhysCost hinv hpool hmmap_ge
  have hps := groups_phys_split hinv
  have hmm := mmap63_groups_len_le hinv hpool
  have hmc := mappedGroupCount_le_split hinv
  have hhp : heapPhysUsed st = 4096 * st.metaAreas.length +
      (st.groups.map GroupDesc.physBytes).sum := rfl
  have hhs : heapSlotsUsed st = 2 * st.metaAreas.length + 2 * mappedGroupCount st := rfl
  have hphys_hd := cfg.hphys_headroom
  have hslots_hd := cfg.hslots_headroom
  have hphys_g2 := cfg.hphys_le_gib2
  unfold RefundHeapConfig.metaAreasCap RefundHeapConfig.maxGroups at hma
  unfold RefundHeapConfig.maxGroups
  omega

/-! ## 2. Pure Slot-Cost & Live-Cost Transition Lemmas -/

theorem group_reqs_cost_set (cost : Nat → Nat) {xs : List SlotStatus} {i : Nat}
    (hi : i < xs.length) (v : SlotStatus)
    (hfree : match xs[i]'hi with | .free _ => True | _ => False)
    (aid req off : Nat) (hv : v = .userAlloc aid req off) :
    (((xs.set i v).filterMap slotUserAllocReq).map cost).sum =
    ((xs.filterMap slotUserAllocReq).map cost).sum + cost req := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero =>
          cases x with
          | free _ =>
              simp only [hv, List.set_cons_zero, List.filterMap_cons, slotUserAllocReq,
                List.map_cons, List.sum_cons]
              omega
          | userAlloc _ _ _ => cases hfree
          | nestedGroup _ _ _ => cases hfree
      | succ i' =>
          have ih' := ih (Nat.lt_of_succ_lt_succ hi) hfree
          cases x with
          | free _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | nestedGroup _ _ _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | userAlloc _ r0 _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq,
                List.map_cons, List.sum_cons, ih']
              omega

theorem group_reqs_cost_vacate (cost : Nat → Nat) {xs : List SlotStatus} {i : Nat}
    (hi : i < xs.length) {aid req off : Nat}
    (hsl : xs[i]'hi = .userAlloc aid req off) (hdr3 : Option (BitVec 8 × BitVec 16)) :
    (((xs.set i (.free hdr3)).filterMap slotUserAllocReq).map cost).sum + cost req =
    ((xs.filterMap slotUserAllocReq).map cost).sum := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hsl
          subst hsl
          simp only [List.set_cons_zero, List.filterMap_cons, slotUserAllocReq,
            List.map_cons, List.sum_cons]
          omega
      | succ i' =>
          simp only [List.getElem_cons_succ] at hsl
          have ih' := ih (Nat.lt_of_succ_lt_succ hi) hsl
          cases x with
          | free _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | nestedGroup _ _ _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | userAlloc _ r0 _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq,
                List.map_cons, List.sum_cons]
              omega

theorem group_reqs_cost_replace (cost : Nat → Nat) {xs : List SlotStatus} {i : Nat}
    (hi : i < xs.length) {aid oldReq newReq off : Nat}
    (hsl : xs[i]'hi = .userAlloc aid oldReq off) :
    (((xs.set i (.userAlloc aid newReq off)).filterMap slotUserAllocReq).map cost).sum + cost oldReq =
    ((xs.filterMap slotUserAllocReq).map cost).sum + cost newReq := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero] at hsl
          subst hsl
          simp only [List.set_cons_zero, List.filterMap_cons, slotUserAllocReq,
            List.map_cons, List.sum_cons]
          omega
      | succ i' =>
          simp only [List.getElem_cons_succ] at hsl
          have ih' := ih (Nat.lt_of_succ_lt_succ hi) hsl
          cases x with
          | free _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | nestedGroup _ _ _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq]
              exact ih'
          | userAlloc _ r0 _ =>
              simp only [List.set_cons_succ, List.filterMap_cons, slotUserAllocReq,
                List.map_cons, List.sum_cons]
              omega

theorem filter_map_set_add {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length) (v : α),
      p v = true → p (xs[i]'hi) = true →
      ((xs.set i v).filter p |>.map f).sum + f (xs[i]'hi) =
        ((xs.filter p).map f).sum + f v
  | [], _, hi, _, _, _ => by cases hi
  | x :: rest, 0, _, v, hpv, hpx => by
      simp only [List.getElem_cons_zero] at hpx ⊢
      simp [hpv, hpx]; omega
  | x :: rest, i + 1, hi, v, hpv, hpx => by
      have ih := filter_map_set_add p f rest i (Nat.lt_of_succ_lt_succ hi) v hpv hpx
      cases hx : p x
      · simp only [List.set_cons_succ, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
          List.getElem_cons_succ]
        exact ih
      · simp only [List.set_cons_succ, List.filter_cons, hx, ↓reduceIte,
          List.map_cons, List.sum_cons, List.getElem_cons_succ]
        omega

theorem filter_map_set_eq_of_false {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length) (v : α),
      p v = false → p (xs[i]'hi) = false →
      ((xs.set i v).filter p |>.map f).sum = ((xs.filter p).map f).sum
  | [], _, hi, _, _, _ => by cases hi
  | x :: rest, 0, _, v, hpv, hpx => by
      simp only [List.getElem_cons_zero] at hpx
      simp [hpv, hpx]
  | x :: rest, i + 1, hi, v, hpv, hpx => by
      have ih := filter_map_set_eq_of_false p f rest i (Nat.lt_of_succ_lt_succ hi) v hpv hpx
      cases hx : p x
      · simp only [List.set_cons_succ, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [List.set_cons_succ, List.filter_cons, hx, ↓reduceIte,
          List.map_cons, List.sum_cons, ih]

theorem slottedLivePhysCost_vacate {st : MallocngState}
    {gPos idx allocId req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hdr3 : BitVec 8 × BitVec 16) :
    let stVac := vacateSlotState st gPos idx hdr3
    ((st.groups[gPos]'hgPos).sc < 48 →
      slottedLivePhysCost stVac + mallocPhysCost req = slottedLivePhysCost st) ∧
    ((st.groups[gPos]'hgPos).sc = MMAP_SC →
      slottedLivePhysCost stVac = slottedLivePhysCost st) := by
  intro stVac
  have hgrp_vac : stVac.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some hdr3)) } := by
    unfold stVac vacateSlotState
    simp [hgPos]
  constructor
  · intro h48
    unfold slottedLivePhysCost
    rw [hgrp_vac]
    let g0 := st.groups[gPos]'hgPos
    let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
    have hadd := filter_map_set_add (fun x : GroupDesc => decide (x.sc < 48))
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos g1 (decide_eq_true h48) (decide_eq_true h48)
    have hvac := group_reqs_cost_vacate mallocPhysCost hidx hsl (some hdr3)
    have hvac' : ((groupUserAllocReqs g1).map mallocPhysCost).sum + mallocPhysCost req =
        ((groupUserAllocReqs g0).map mallocPhysCost).sum := hvac
    have hadd' : ((st.groups.set gPos g1 |>.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g0).map mallocPhysCost).sum =
        ((st.groups.filter (fun x => decide (x.sc < 48))).map
          (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g1).map mallocPhysCost).sum := hadd
    change ((st.groups.set gPos g1 |>.filter (fun x => decide (x.sc < 48))).map
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum + mallocPhysCost req =
      ((st.groups.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum
    omega
  · intro h63
    unfold slottedLivePhysCost
    rw [hgrp_vac]
    have hnot48 : decide ((st.groups[gPos]'hgPos).sc < 48) = false := by
      simp [h63, MMAP_SC]
    exact filter_map_set_eq_of_false (fun x : GroupDesc => decide (x.sc < 48))
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos _ hnot48 hnot48

theorem mmap63LivePhysCost_vacate {st : MallocngState}
    {gPos idx allocId req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hdr3 : BitVec 8 × BitVec 16) :
    let stVac := vacateSlotState st gPos idx hdr3
    ((st.groups[gPos]'hgPos).sc < 48 →
      mmap63LivePhysCost stVac = mmap63LivePhysCost st) ∧
    ((st.groups[gPos]'hgPos).sc = MMAP_SC →
      mmap63LivePhysCost stVac + mallocPhysCost req = mmap63LivePhysCost st) := by
  intro stVac
  have hgrp_vac : stVac.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some hdr3)) } := by
    unfold stVac vacateSlotState
    simp [hgPos]
  constructor
  · intro h48
    unfold mmap63LivePhysCost
    rw [hgrp_vac]
    have hnot63 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := by
      simp [MMAP_SC]; omega
    exact filter_map_set_eq_of_false (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos _ hnot63 hnot63
  · intro h63
    unfold mmap63LivePhysCost
    rw [hgrp_vac]
    let g0 := st.groups[gPos]'hgPos
    let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
    have h63b : (g0.sc == MMAP_SC) = true := by simp [g0, h63]
    have hadd := filter_map_set_add (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos g1 h63b h63b
    have hvac := group_reqs_cost_vacate mallocPhysCost hidx hsl (some hdr3)
    have hvac' : ((groupUserAllocReqs g1).map mallocPhysCost).sum + mallocPhysCost req =
        ((groupUserAllocReqs g0).map mallocPhysCost).sum := hvac
    have hadd' : ((st.groups.set gPos g1 |>.filter (fun x => x.sc == MMAP_SC)).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g0).map mallocPhysCost).sum =
        ((st.groups.filter (fun x => x.sc == MMAP_SC)).map
          (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g1).map mallocPhysCost).sum := hadd
    change ((st.groups.set gPos g1 |>.filter (fun x => x.sc == MMAP_SC)).map
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum + mallocPhysCost req =
      ((st.groups.filter (fun x => x.sc == MMAP_SC)).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum
    omega

theorem mmap63LiveSlotsCost_vacate {st : MallocngState}
    {gPos idx allocId req off : Nat}
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hdr3 : BitVec 8 × BitVec 16) :
    let stVac := vacateSlotState st gPos idx hdr3
    ((st.groups[gPos]'hgPos).sc < 48 →
      mmap63LiveSlotsCost stVac = mmap63LiveSlotsCost st) ∧
    ((st.groups[gPos]'hgPos).sc = MMAP_SC →
      mmap63LiveSlotsCost stVac + mallocSlotsCost req = mmap63LiveSlotsCost st) := by
  intro stVac
  have hgrp_vac : stVac.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.free (some hdr3)) } := by
    unfold stVac vacateSlotState
    simp [hgPos]
  constructor
  · intro h48
    unfold mmap63LiveSlotsCost
    rw [hgrp_vac]
    have hnot63 : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := by
      simp [MMAP_SC]; omega
    exact filter_map_set_eq_of_false (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)
      st.groups gPos hgPos _ hnot63 hnot63
  · intro h63
    unfold mmap63LiveSlotsCost
    rw [hgrp_vac]
    let g0 := st.groups[gPos]'hgPos
    let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.free (some hdr3)) }
    have h63b : (g0.sc == MMAP_SC) = true := by simp [g0, h63]
    have hadd := filter_map_set_add (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)
      st.groups gPos hgPos g1 h63b h63b
    have hvac := group_reqs_cost_vacate mallocSlotsCost hidx hsl (some hdr3)
    have hvac' : ((groupUserAllocReqs g1).map mallocSlotsCost).sum + mallocSlotsCost req =
        ((groupUserAllocReqs g0).map mallocSlotsCost).sum := hvac
    have hadd' : ((st.groups.set gPos g1 |>.filter (fun x => x.sc == MMAP_SC)).map
        (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)).sum +
        ((groupUserAllocReqs g0).map mallocSlotsCost).sum =
        ((st.groups.filter (fun x => x.sc == MMAP_SC)).map
          (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)).sum +
        ((groupUserAllocReqs g1).map mallocSlotsCost).sum := hadd
    change ((st.groups.set gPos g1 |>.filter (fun x => x.sc == MMAP_SC)).map
      (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)).sum + mallocSlotsCost req =
      ((st.groups.filter (fun x => x.sc == MMAP_SC)).map
        (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum)).sum
    omega

theorem groupUserAllocReqs_vacate_sub {g : GroupDesc} {idx : Nat}
    (_hidx : idx < g.slots.length) (hdr3 : Option (BitVec 8 × BitVec 16)) {r0 : Nat}
    (hr0 : r0 ∈ groupUserAllocReqs { g with slots := g.slots.set idx (.free hdr3) }) :
    r0 ∈ groupUserAllocReqs g := by
  unfold groupUserAllocReqs at hr0 ⊢
  rcases List.mem_filterMap.mp hr0 with ⟨sl, hsl_mem, hsl_some⟩
  rcases List.getElem_of_mem hsl_mem with ⟨j, hj, rfl⟩
  have hj' : j < g.slots.length := by simpa using hj
  by_cases hjEq : j = idx
  · simp [hjEq, slotUserAllocReq] at hsl_some
  · simp only [List.getElem_set_ne (Ne.symm hjEq)] at hsl_some
    exact List.mem_filterMap.mpr ⟨g.slots[j]'hj', List.getElem_mem hj', hsl_some⟩

/-! ## 3. Pure `realloc` Transition Cores -/

/-- Pure structural and cost transition core for slotted in-place `realloc` growth. -/
theorem RefundStateInv_realloc_inplace_core (cfg : RefundHeapConfig)
    {st : MallocngState} {pa pe sa se allocId oldReq newReq gPos idx off : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hP : RefundStateInv cfg st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hold_le : oldReq ≤ newReq) (hnew_le : newReq ≤ 131051) :
    let st' := inPlaceResizeState st gPos idx allocId newReq off
    PoolStructInv st' ∧
    st'.metaAreas.length ≤ cfg.metaAreasCap ∧
    (∀ g ∈ st'.groups, g.sc < 48 →
      g.physBytes ≤ maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0)) ∧
    (∀ g ∈ st'.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0) ∧
    slottedLivePhysCost st' + mallocPhysCost oldReq =
      slottedLivePhysCost st + mallocPhysCost newReq ∧
    mmap63LivePhysCost st' = mmap63LivePhysCost st ∧
    mmap63LiveSlotsCost st' = mmap63LiveSlotsCost st ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    heapPhysUsed st' = heapPhysUsed st ∧
    heapSlotsUsed st' = heapSlotsUsed st := by
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, _, _, _, _⟩
  have hnew_lt : newReq < MMAP_THRESHOLD := by unfold MMAP_THRESHOLD; omega
  let st' := inPlaceResizeState st gPos idx allocId newReq off
  have hgrp' : st'.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) } := by
    unfold st' inPlaceResizeState; simp [hgPos]
  have hpool_all := PoolStructInv_inPlaceResize (newReq := newReq) (off := off) hpool hgPos hidx hsl
  have hpool' : PoolStructInv st' := hpool_all.1
  have hU' : slottedUserAllocCount st' = slottedUserAllocCount st := hpool_all.2.1
  have hM' : mmap63UserAllocCount st' = mmap63UserAllocCount st := hpool_all.2.2.1
  have hphys_sum' : (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum :=
    congrArg List.sum hpool_all.2.2.2.2
  have hma' : st'.metaAreas.length = st.metaAreas.length := by
    unfold st' inPlaceResizeState; simp [hgPos]
  have hphys48' : ∀ g ∈ st'.groups, g.sc < 48 →
      g.physBytes ≤ maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0) := by
    intro g hg h48
    rw [hgrp'] at hg
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at h48 ⊢
      have horig := hphys48 (st.groups[gPos]'hgPos) (List.getElem_mem hgPos) hsc48
      refine ⟨horig.1, fun h24 r0 hr0 => ?_⟩
      unfold groupUserAllocReqs at hr0
      rcases List.mem_filterMap.mp hr0 with ⟨sl, hsl_mem, hsl_some⟩
      rcases List.getElem_of_mem hsl_mem with ⟨j, hj, rfl⟩
      have hj' : j < (st.groups[gPos]'hgPos).slots.length := by simpa using hj
      by_cases hjEq : j = idx
      · simp only [hjEq, List.getElem_set_self, slotUserAllocReq, Option.some.injEq] at hsl_some
        subst hsl_some
        have hold_in : oldReq ∈ groupUserAllocReqs (st.groups[gPos]'hgPos) :=
          mem_groupUserAllocReqs_of_slot (hsl ▸ List.getElem_mem hidx)
        have h1 := horig.2 h24 oldReq hold_in
        have h2 := mallocPhysCost_mono_slotted hold_le hnew_lt
        change (st.groups[gPos]'hgPos).physBytes ≤ mallocPhysCost newReq
        omega
      · simp only [List.getElem_set_ne (Ne.symm hjEq)] at hsl_some
        have hr0_orig : r0 ∈ groupUserAllocReqs (st.groups[gPos]'hgPos) :=
          List.mem_filterMap.mpr ⟨(st.groups[gPos]'hgPos).slots[j]'hj', List.getElem_mem hj', hsl_some⟩
        exact horig.2 h24 r0 hr0_orig
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at h48 ⊢
      exact hphys48 (st.groups[i]'hi') (List.getElem_mem hi') h48
  have hmmap_ge' : ∀ g ∈ st'.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0 := by
    intro g hg h63 r0 hr0
    rw [hgrp'] at hg
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at h63
      simp [MMAP_SC] at h63
      omega
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at h63 hr0
      exact hmmap_ge (st.groups[i]'hi') (List.getElem_mem hi') h63 r0 hr0
  have hlive' : slottedLivePhysCost st' + mallocPhysCost oldReq =
      slottedLivePhysCost st + mallocPhysCost newReq := by
    unfold slottedLivePhysCost
    rw [hgrp']
    let g0 := st.groups[gPos]'hgPos
    let g1 : GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc allocId newReq off) }
    have hadd := filter_map_set_add (fun x : GroupDesc => decide (x.sc < 48))
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos g1 (decide_eq_true hsc48) (decide_eq_true hsc48)
    have hrep := group_reqs_cost_replace mallocPhysCost (newReq := newReq) hidx hsl
    have hrep' : ((groupUserAllocReqs g1).map mallocPhysCost).sum + mallocPhysCost oldReq =
        ((groupUserAllocReqs g0).map mallocPhysCost).sum + mallocPhysCost newReq := hrep
    have hadd' : ((st.groups.set gPos g1 |>.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g0).map mallocPhysCost).sum =
        ((st.groups.filter (fun x => decide (x.sc < 48))).map
          (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum +
        ((groupUserAllocReqs g1).map mallocPhysCost).sum := hadd
    change ((st.groups.set gPos g1 |>.filter (fun x => decide (x.sc < 48))).map
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum + mallocPhysCost oldReq =
      ((st.groups.filter (fun x => decide (x.sc < 48))).map
        (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)).sum + mallocPhysCost newReq
    omega
  have hmmLive' : mmap63LivePhysCost st' = mmap63LivePhysCost st := by
    unfold mmap63LivePhysCost
    rw [hgrp']
    have hne : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := by
      simp [MMAP_SC]; omega
    exact filter_map_set_eq_of_false (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum) st.groups gPos hgPos _ hne hne
  have hmmSlots' : mmap63LiveSlotsCost st' = mmap63LiveSlotsCost st := by
    unfold mmap63LiveSlotsCost
    rw [hgrp']
    have hne : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = false := by
      simp [MMAP_SC]; omega
    exact filter_map_set_eq_of_false (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum) st.groups gPos hgPos _ hne hne
  have hhp' : heapPhysUsed st' = heapPhysUsed st := by
    unfold heapPhysUsed
    omega
  have hhs' : heapSlotsUsed st' = heapSlotsUsed st := by
    unfold heapSlotsUsed mappedGroupCount
    rw [hma', hgrp']
    have hrec : ∀ (xs : List GroupDesc) (j : Nat) (hj : j < xs.length) (v : GroupDesc),
        v.mapPages = (xs[j]'hj).mapPages →
        ((xs.set j v).filter (fun g => decide (0 < g.mapPages))).length =
          (xs.filter (fun g => decide (0 < g.mapPages))).length := by
      intro xs j hj v hmp
      induction xs generalizing j with
      | nil => cases hj
      | cons x rest ih =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero] at hmp
              simp only [List.set_cons_zero, List.filter_cons, hmp]
              by_cases h0 : 0 < x.mapPages <;> simp [h0]
          | succ j' =>
              simp only [List.getElem_cons_succ] at hmp
              have ih' := ih j' (Nat.lt_of_succ_lt_succ hj) hmp
              by_cases h0 : 0 < x.mapPages <;> simp [h0, ih']
    have hlen := hrec st.groups gPos hgPos
      { st.groups[gPos]'hgPos with
        slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) } rfl
    omega
  exact ⟨hpool', hma'.symm ▸ hma, hphys48', hmmap_ge', hlive', hmmLive', hmmSlots', hU', hM', hhp', hhs'⟩

private theorem align4096_le_of_le_mul {r off mp : Nat}
    (h : 16 * off + r + 4 ≤ mp * 4096 - 16) :
    (r + 20 + (4096 - 1)) / 4096 * 4096 ≤ mp * 4096 := by
  omega

/-- Pure structural and cost transition core for `mremap`-based `realloc` growth on `sc = 63`. -/
theorem RefundStateInv_realloc_mremap_core (cfg : RefundHeapConfig)
    {st : MallocngState} {pa pe sa se allocId oldReq newReq gPos off newPages : Nat}
    {newBase : BitVec 64}
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : RefundStateInv cfg st pa pe sa se)
    (hsl0 : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hmp_le : (st.groups[gPos]'hgPos).mapPages ≤ newPages)
    (hnew_pb : newPages * 4096 = mmapAllocPageBytes newReq (16 * off))
    (hnew_ge : MMAP_THRESHOLD ≤ newReq) :
    let st' := mremapResizeState st gPos newBase newPages allocId newReq off
    PoolStructInv st' ∧
    st'.metaAreas.length ≤ cfg.metaAreasCap ∧
    (∀ g ∈ st'.groups, g.sc < 48 →
      g.physBytes ≤ maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0)) ∧
    (∀ g ∈ st'.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0) ∧
    slottedLivePhysCost st' = slottedLivePhysCost st ∧
    mmap63LivePhysCost st' + mallocPhysCost oldReq =
      mmap63LivePhysCost st + mallocPhysCost newReq ∧
    mmap63LiveSlotsCost st' + mallocSlotsCost oldReq =
      mmap63LiveSlotsCost st + mallocSlotsCost newReq ∧
    slottedUserAllocCount st' = slottedUserAllocCount st ∧
    mmap63UserAllocCount st' = mmap63UserAllocCount st ∧
    heapPhysUsed st' + (st.groups[gPos]'hgPos).mapPages * 4096 =
      heapPhysUsed st + newPages * 4096 ∧
    heapSlotsUsed st' = heapSlotsUsed st ∧
    newPages * 4096 ≤ reallocPhysCost newReq ∧
    freePhysRefund oldReq ≤ (st.groups[gPos]'hgPos).mapPages * 4096 ∧
    1 ≤ oldReq := by
  rcases hP with ⟨hpool, hma, hphys48, hmmap_ge, _, _, _, _⟩
  have hgw0 := inv_group_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hmp_pos0 : 0 < (st.groups[gPos]'hgPos).mapPages := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
  have hmp_pos : 0 < newPages := by omega
  have hold_ge : 1 ≤ oldReq := by
    have hmem : oldReq ∈ groupUserAllocReqs (st.groups[gPos]'hgPos) :=
      mem_groupUserAllocReqs_of_slot (hsl0 ▸ List.getElem_mem hidx0)
    exact hmmap_ge (st.groups[gPos]'hgPos) (List.getElem_mem hgPos) hsc63 oldReq hmem
  let st' := mremapResizeState st gPos newBase newPages allocId newReq off
  have hgrp' : st'.groups = st.groups.set gPos
      { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } := by
    unfold st' mremapResizeState mremapResizeGroup; simp [hgPos]
  have hma' : st'.metaAreas.length = st.metaAreas.length := by
    unfold st' mremapResizeState; simp [hgPos]
  have hpool_all := PoolStructInv_mremapResize (newGroupAddr := newBase) (newReq := newReq)
    (off := off) hinv hpool hgPos hsc63 hidx0 hsl0 hmp_pos
  have hpool' : PoolStructInv st' := hpool_all.1
  have hU' : slottedUserAllocCount st' = slottedUserAllocCount st := hpool_all.2.1
  have hM' : mmap63UserAllocCount st' = mmap63UserAllocCount st := hpool_all.2.2.1
  have hphys48' : ∀ g ∈ st'.groups, g.sc < 48 →
      g.physBytes ≤ maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0) := by
    intro g hg h48
    rw [hgrp'] at hg
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self] at h48
      simp [MMAP_SC] at hsc63; omega
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at h48 ⊢
      exact hphys48 (st.groups[i]'hi') (List.getElem_mem hi') h48
  have hmmap_ge' : ∀ g ∈ st'.groups, g.sc = MMAP_SC →
      ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0 := by
    intro g hg h63 r0 hr0
    rw [hgrp'] at hg
    rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
    have hi' : i < st.groups.length := by simpa using hi
    by_cases hEq : i = gPos
    · simp only [hEq, List.getElem_set_self, groupUserAllocReqs, slotUserAllocReq,
        List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hr0
      unfold MMAP_THRESHOLD at hnew_ge
      omega
    · simp only [List.getElem_set_ne (Ne.symm hEq)] at h63 hr0
      exact hmmap_ge (st.groups[i]'hi') (List.getElem_mem hi') h63 r0 hr0
  have hlive' : slottedLivePhysCost st' = slottedLivePhysCost st := by
    unfold slottedLivePhysCost
    rw [hgrp']
    have hnot48 : decide ((st.groups[gPos]'hgPos).sc < 48) = false := by
      simp [hsc63, MMAP_SC]
    exact filter_map_set_eq_of_false (fun x : GroupDesc => decide (x.sc < 48))
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum)
      st.groups gPos hgPos _ hnot48 hnot48
  have hmmLive' : mmap63LivePhysCost st' + mallocPhysCost oldReq =
      mmap63LivePhysCost st + mallocPhysCost newReq := by
    unfold mmap63LivePhysCost
    rw [hgrp']
    have h63b : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = true := by simp [hsc63]
    have hadd := filter_map_set_add (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocPhysCost).sum) st.groups gPos hgPos
      { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } h63b h63b
    have hlast0 : (st.groups[gPos]'hgPos).lastIdx = 0 := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).1
    have hlen1 : (st.groups[gPos]'hgPos).slots.length = 1 := by
      have := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have hsls0 : (st.groups[gPos]'hgPos).slots = [.userAlloc allocId oldReq off] := by
      cases hsl : (st.groups[gPos]'hgPos).slots with
      | nil => simp [hsl] at hlen1
      | cons s r =>
          cases r with
          | cons _ _ => simp [hsl] at hlen1
          | nil =>
              have hget : (st.groups[gPos]'hgPos).slots[0]'hidx0 = s := by simp [hsl]
              rw [hsl0] at hget; subst hget; rfl
    have h0sum : ((groupUserAllocReqs (st.groups[gPos]'hgPos)).map mallocPhysCost).sum =
        mallocPhysCost oldReq := by
      simp [groupUserAllocReqs, slotUserAllocReq, hsls0]
    have h1sum : ((groupUserAllocReqs { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] }).map mallocPhysCost).sum =
        mallocPhysCost newReq := by
      simp [groupUserAllocReqs, slotUserAllocReq]
    omega
  have hmmSlots' : mmap63LiveSlotsCost st' + mallocSlotsCost oldReq =
      mmap63LiveSlotsCost st + mallocSlotsCost newReq := by
    unfold mmap63LiveSlotsCost
    rw [hgrp']
    have h63b : ((st.groups[gPos]'hgPos).sc == MMAP_SC) = true := by simp [hsc63]
    have hadd := filter_map_set_add (fun x : GroupDesc => x.sc == MMAP_SC)
      (fun x => ((groupUserAllocReqs x).map mallocSlotsCost).sum) st.groups gPos hgPos
      { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } h63b h63b
    have hlast0 : (st.groups[gPos]'hgPos).lastIdx = 0 := (hgw0.2.2.2.2.2.2.2.2.2.1 hsc63).1
    have hlen1 : (st.groups[gPos]'hgPos).slots.length = 1 := by
      have := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
    have hsls0 : (st.groups[gPos]'hgPos).slots = [.userAlloc allocId oldReq off] := by
      cases hsl : (st.groups[gPos]'hgPos).slots with
      | nil => simp [hsl] at hlen1
      | cons s r =>
          cases r with
          | cons _ _ => simp [hsl] at hlen1
          | nil =>
              have hget : (st.groups[gPos]'hgPos).slots[0]'hidx0 = s := by simp [hsl]
              rw [hsl0] at hget; subst hget; rfl
    have h0sum : ((groupUserAllocReqs (st.groups[gPos]'hgPos)).map mallocSlotsCost).sum =
        mallocSlotsCost oldReq := by
      simp [groupUserAllocReqs, slotUserAllocReq, hsls0]
    have h1sum : ((groupUserAllocReqs { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] }).map mallocSlotsCost).sum =
        mallocSlotsCost newReq := by
      simp [groupUserAllocReqs, slotUserAllocReq]
    omega
  have hhp' : heapPhysUsed st' + (st.groups[gPos]'hgPos).mapPages * 4096 =
      heapPhysUsed st + newPages * 4096 := by
    unfold heapPhysUsed
    rw [hma', hgrp']
    have hadd := filter_map_set_add (fun _ : GroupDesc => true)
      GroupDesc.physBytes st.groups gPos hgPos
      { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } rfl rfl
    have hfs : ∀ xs : List GroupDesc, xs.filter (fun _ => true) = xs :=
      fun xs => List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [hfs, hfs] at hadd
    have hpb0 : (st.groups[gPos]'hgPos).physBytes = (st.groups[gPos]'hgPos).mapPages * 4096 := rfl
    have hpb1 : ({ st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } :
        GroupDesc).physBytes = newPages * 4096 := rfl
    omega
  have hhs' : heapSlotsUsed st' = heapSlotsUsed st := by
    unfold heapSlotsUsed mappedGroupCount
    rw [hma', hgrp']
    have hrec : ∀ (xs : List GroupDesc) (j : Nat) (hj : j < xs.length) (v : GroupDesc),
        decide (0 < v.mapPages) = decide (0 < (xs[j]'hj).mapPages) →
        ((xs.set j v).filter (fun g => decide (0 < g.mapPages))).length =
          (xs.filter (fun g => decide (0 < g.mapPages))).length := by
      intro xs j hj v hmp
      induction xs generalizing j with
      | nil => cases hj
      | cons x rest ih =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero] at hmp
              simp only [List.set_cons_zero, List.filter_cons, hmp]
              by_cases h0 : 0 < x.mapPages <;> simp [h0]
          | succ j' =>
              simp only [List.getElem_cons_succ] at hmp
              have ih' := ih j' (Nat.lt_of_succ_lt_succ hj) hmp
              by_cases h0 : 0 < x.mapPages <;> simp [h0, ih']
    have hdec : decide (0 < newPages) = decide (0 < (st.groups[gPos]'hgPos).mapPages) := by
      simp [hmp_pos, hmp_pos0]
    have hlen := hrec st.groups gPos hgPos
      { st.groups[gPos]'hgPos with
        groupAddr := newBase
        mapPages := newPages
        slots := [.userAlloc allocId newReq off] } hdec
    omega
  have hoff_le : off ≤ 255 := by
    have hsl_wf := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx0
    rw [hsl0] at hsl_wf
    exact hsl_wf.2.2.1.1 hsc63
  have hnew_le_rc : newPages * 4096 ≤ reallocPhysCost newReq := by
    rw [hnew_pb]
    have hnot_lt : ¬ (newReq < MMAP_THRESHOLD) := by omega
    unfold reallocPhysCost mallocPhysCost mmapAllocPageBytes
      Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    simp only [hnot_lt, ↓reduceIte]
    omega
  have hold_ref_le : freePhysRefund oldReq ≤ (st.groups[gPos]'hgPos).mapPages * 4096 := by
    by_cases hold_lt : oldReq < MMAP_THRESHOLD
    · simp [freePhysRefund, hold_lt]
    · have hsl_wf := hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 hidx0
      rw [hsl0] at hsl_wf
      have hstr_le : 16 * off + oldReq + 4 ≤ (st.groups[gPos]'hgPos).stride := hsl_wf.2.2.2.1
      have hstr_eq : (st.groups[gPos]'hgPos).stride = (st.groups[gPos]'hgPos).mapPages * 4096 - 16 := by
        unfold GroupDesc.stride; rw [hsc63]; exact groupStride_mmap
      rw [hstr_eq] at hstr_le
      unfold freePhysRefund Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      simp only [hold_lt, ↓reduceIte]
      exact align4096_le_of_le_mul hstr_le
  exact ⟨hpool', hma'.symm ▸ hma, hphys48', hmmap_ge', hlive', hmmLive', hmmSlots', hU', hM', hhp', hhs',
    hnew_le_rc, hold_ref_le, hold_ge⟩

end VerifiedLibraries.Mallocng.Pure

end
