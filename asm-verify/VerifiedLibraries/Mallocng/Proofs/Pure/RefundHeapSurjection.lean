/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapBase

/-!
# Root-Group Surjection & Slotted Root Physical Bounds (`VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapSurjection`)

Establishes the pure root-ancestor surjection from live slotted (`.userAlloc`) groups onto
non-all-free slotted root-`mmap` groups under `MallocngStateInv` and `PoolStructInv`:
1. List/nodup injection helpers (`list_sum_eq_zero_of_all`, `list_length_filter_add_not`,
   `list_map_sum_filter_add_not`, `list_nodup_sub_len_le`, `sum_le_of_inj_witness`,
   `find_beq_of_nodup_gid`).
2. Fuel-bounded root-ancestor lookup `rootGidOf`, fuel irrelevance (`rootGidOf_fuel_irrel`),
   nested-parent size-class bound (`rootGidOf_nested_root_sc_le23`), and live-descendant
   existence (`exists_live_descendant_with_root`).
3. Tight slotted root-count and root-physical bounds:
   - `slottedMappedGroupCount_le_32_add_userAllocCount`
   - `slottedRootPhysUsed_le_allFree_add_live`
4. Per-class root physical preservation across `AllocSlotStepTrace`:
   - `guarded_pgLen_le_maxRootPhys`
   - `allocSlotStepTrace_maxRootPhys`
   - `maxRootPhysForSc_le_mallocPhysCost_of_ge24`

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. State-Invariant Projections & List / Nodup Injection Helpers -/

private theorem inv_group_nodup {st : MallocngState} (hinv : MallocngStateInv st) :
    (st.groups.map GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_group_wf {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, GroupWf st g :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem inv_parent_slot {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
      ∃ pg ∈ st.groups, pg.groupId = pid ∧
        ∃ (h : pidx < pg.slots.length) (preq off : Nat),
          pg.slots[pidx]'h = .nestedGroup g.groupId preq off :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem list_sum_eq_zero_of_all {xs : List Nat} (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.sum_cons]
      have ha : a = 0 := h a List.mem_cons_self
      have hr : rest.sum = 0 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      omega

theorem list_length_filter_add_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      cases hp : p a <;> simp [hp] <;> omega

theorem list_map_sum_filter_add_not {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    (xs.map w).sum = ((xs.filter p).map w).sum + ((xs.filter (fun x => !p x)).map w).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      cases hp : p a <;> simp [hp] <;> omega

private theorem list_map_sublist {α β : Type} (f : α → β) {xs ys : List α}
    (h : List.Sublist xs ys) : List.Sublist (xs.map f) (ys.map f) :=
  List.Sublist.map f h

private theorem nodup_map_some {α : Type} :
    ∀ {xs : List α}, xs.Nodup → (xs.map some).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, hnd => by
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      refine ⟨?_, nodup_map_some hnd.2⟩
      rintro ⟨y, hy, heq⟩
      exact hnd.1 (Option.some.inj heq ▸ hy)

theorem list_nodup_sub_len_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnd, hsub => by
      simp only [List.nodup_cons] at hnd
      have hx : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ a ∈ rest, a ∈ ys.erase x := by
        intro a ha
        have hne : a ≠ x := fun h => hnd.1 (h ▸ ha)
        exact List.mem_erase_of_ne hne |>.mpr (hsub a (List.mem_cons_of_mem x ha))
      have ih := list_nodup_sub_len_le hnd.2 hsub'
      have her := List.length_erase_of_mem hx
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

theorem sum_le_of_inj_witness {α β : Type}
    {xs : List α} {ys : List β} (wX : α → Nat) (wY : β → Nat)
    (f : α → β)
    (hinj : (xs.map f).Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys ∧ wX x ≤ wY (f x)) :
    (xs.map wX).sum ≤ (ys.map wY).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hinj
      have ⟨hfx_in, hwx_le⟩ := hmem x List.mem_cons_self
      rcases List.append_of_mem hfx_in with ⟨l1, l2, hsplit⟩
      have hys_sum : (ys.map wY).sum = ((l1 ++ l2).map wY).sum + wY (f x) := by
        rw [hsplit]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      have hrest : ∀ a ∈ rest, f a ∈ l1 ++ l2 ∧ wX a ≤ wY (f a) := by
        intro a ha
        have ⟨hfa_in, hwa_le⟩ := hmem a (List.mem_cons_of_mem x ha)
        have hne : f a ≠ f x := fun heq => hinj.1 ⟨a, ha, heq⟩
        rw [hsplit] at hfa_in
        have hfa_rem : f a ∈ l1 ++ l2 := by
          rcases List.mem_append.mp hfa_in with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with heq | h2'
            · exact absurd heq hne
            · exact List.mem_append_right _ h2'
        exact ⟨hfa_rem, hwa_le⟩
      have ih' := ih hinj.2 hrest
      simp only [List.map_cons, List.sum_cons]
      omega

theorem find_beq_of_nodup_gid {gs : List GroupDesc} {x : GroupDesc}
    (hnd : (gs.map GroupDesc.groupId).Nodup) (hx : x ∈ gs) :
    gs.find? (fun y => y.groupId == x.groupId) = some x := by
  induction gs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp
      · cases hne : (a.groupId == x.groupId)
        · exact ih hnd.2 hmem
        · exfalso
          exact hnd.1 ⟨x, hmem, (beq_iff_eq.mp hne).symm⟩

private theorem mem_sum_le {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := ih hm; omega

/-! ## 2. Root-Ancestor Lookup & Live-Descendant Surjection -/

/-- Walks `parentSlot` links up to `fuel` steps to find the root (`0 < mapPages`) ancestor
    `groupId` of `g` in `st.groups`. -/
def rootGidOf (st : MallocngState) : Nat → GroupDesc → Option Nat
  | 0, g => if 0 < g.mapPages then some g.groupId else none
  | fuel + 1, g =>
      if 0 < g.mapPages then some g.groupId
      else match g.parentSlot with
        | none => none
        | some (pid, _) =>
            match st.groups.find? (fun x => x.groupId == pid) with
            | none => none
            | some pg => rootGidOf st fuel pg

theorem rootGidOf_fuel_irrel {st : MallocngState}
    (hinv : MallocngStateInv st) :
    ∀ (d : Nat) {g : GroupDesc}, g ∈ st.groups → g.sc < 48 → 48 - g.sc ≤ d →
      ∀ {f1 f2 : Nat}, 48 - g.sc ≤ f1 → 48 - g.sc ≤ f2 →
        rootGidOf st f1 g = rootGidOf st f2 g := by
  intro d
  induction d with
  | zero =>
      intro g _ hsc hd
      omega
  | succ d ih =>
      intro g hg hsc hd f1 f2 hf1 hf2
      cases f1 with
      | zero => omega
      | succ f1' =>
          cases f2 with
          | zero => omega
          | succ f2' =>
              simp only [rootGidOf]
              split
              · rfl
              · next hmp =>
                have hgw := inv_group_wf hinv g hg
                cases hpar : g.parentSlot with
                | none =>
                    have : 0 < g.mapPages := hgw.2.2.2.2.2.2.2.2.2.2.1.mp hpar
                    omega
                | some p =>
                    rcases p with ⟨pid, pidx⟩
                    cases hfind : st.groups.find? (fun x => x.groupId == pid) with
                    | none => simp only [hfind]
                    | some pg =>
                        simp only [hfind]
                        rcases inv_parent_slot hinv g hg pid pidx hpar with
                          ⟨pg', hpg'_mem, hpg'_id, hpg'_idx, preq, poff, hsl_eq⟩
                        have hpg_eq : pg' = pg := by
                          have hf' := find_beq_of_nodup_gid (inv_group_nodup hinv) hpg'_mem
                          rw [hpg'_id] at hf'
                          rw [hf'] at hfind
                          exact Option.some.inj hfind
                        subst hpg_eq
                        have hpgw := inv_group_wf hinv pg' hpg'_mem
                        have hsl := hpgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpg'_idx
                        rw [hsl_eq] at hsl
                        rcases hsl with ⟨_, hpg_sc48, _, _, cg, hcg_mem, hcg_id, hcg_lt, _⟩
                        have hcg_eq : cg = g := by
                          have hf1' := find_beq_of_nodup_gid (inv_group_nodup hinv) hcg_mem
                          have hf2' := find_beq_of_nodup_gid (inv_group_nodup hinv) hg
                          rw [hcg_id, hf2'] at hf1'
                          exact (Option.some.inj hf1').symm
                        subst hcg_eq
                        exact ih hpg'_mem hpg_sc48 (by omega) (by omega) (by omega)

/-- Any nested group (`u.mapPages = 0`) whose root ancestor is `g` forces `g.sc ≤ 23`
    (because every nested-child link lands in a parent of size class `≤ 23`). -/
theorem rootGidOf_nested_root_sc_le23 {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    ∀ (fuel : Nat) {u g : GroupDesc}, u ∈ st.groups → g ∈ st.groups →
      u.mapPages = 0 → rootGidOf st fuel u = some g.groupId → g.sc ≤ 23 := by
  intro fuel
  induction fuel with
  | zero =>
      intro u g _ _ hmp hroot
      simp [rootGidOf, hmp] at hroot
  | succ fuel ih =>
      intro u g hu hg hmp hroot
      simp only [rootGidOf, hmp, Nat.lt_irrefl, ↓reduceIte] at hroot
      cases hpar : u.parentSlot with
      | none => simp [hpar] at hroot
      | some p =>
          rcases p with ⟨pid, pidx⟩
          simp only [hpar] at hroot
          cases hfind : st.groups.find? (fun x => x.groupId == pid) with
          | none => simp [hfind] at hroot
          | some pg =>
              simp only [hfind] at hroot
              rcases inv_parent_slot hinv u hu pid pidx hpar with
                ⟨pg', hpg'_mem, hpg'_id, _, _, _, _⟩
              have hpg_eq : pg' = pg := by
                have hf' := find_beq_of_nodup_gid (inv_group_nodup hinv) hpg'_mem
                rw [hpg'_id] at hf'
                rw [hf'] at hfind
                exact Option.some.inj hfind
              subst hpg_eq
              by_cases hpg_mp : 0 < pg'.mapPages
              · have hpg_root : rootGidOf st fuel pg' = some pg'.groupId := by
                  cases fuel <;> simp [rootGidOf, hpg_mp]
                rw [hpg_root] at hroot
                have hgid : pg'.groupId = g.groupId := Option.some.inj hroot
                have heq : pg' = g := by
                  have hf1 := find_beq_of_nodup_gid (inv_group_nodup hinv) hpg'_mem
                  have hf2 := find_beq_of_nodup_gid (inv_group_nodup hinv) hg
                  rw [hgid, hf2] at hf1
                  exact (Option.some.inj hf1).symm
                subst heq
                exact (hp.nested_gid_lt u hu pg' hg pidx (hpg'_id ▸ hpar)).2
              · exact ih hpg'_mem hg (by omega) hroot

private theorem exists_nested_slot_of_pos {slots : List SlotStatus}
    (hpos : 1 ≤ (slots.map slotNestedCount).sum) :
    ∃ (idx : Nat) (hidx : idx < slots.length) (cgid preq off : Nat),
      slots[idx]'hidx = .nestedGroup cgid preq off := by
  induction slots with
  | nil => simp at hpos
  | cons sl rest ih =>
      cases sl with
      | nestedGroup cgid preq off =>
          exact ⟨0, Nat.zero_lt_succ _, cgid, preq, off, rfl⟩
      | free _ =>
          simp only [List.map_cons, slotNestedCount, List.sum_cons, Nat.zero_add] at hpos
          rcases ih hpos with ⟨idx, hidx, cgid, preq, off, heq⟩
          exact ⟨idx + 1, Nat.succ_lt_succ hidx, cgid, preq, off, heq⟩
      | userAlloc _ _ _ =>
          simp only [List.map_cons, slotNestedCount, List.sum_cons, Nat.zero_add] at hpos
          rcases ih hpos with ⟨idx, hidx, cgid, preq, off, heq⟩
          exact ⟨idx + 1, Nat.succ_lt_succ hidx, cgid, preq, off, heq⟩

theorem exists_live_descendant_with_root {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    ∀ (k : Nat) {g : GroupDesc}, g ∈ st.groups → g.sc < 48 → g.sc ≤ k →
      g.isAllFree = false →
      ∃ u ∈ st.groups, u.sc < 48 ∧ 1 ≤ u.userAllocCount ∧
        rootGidOf st 48 u = rootGidOf st 48 g := by
  intro k
  induction k with
  | zero =>
      intro g hg hsc hle hnot
      have hgw := inv_group_wf hinv g hg
      have hnf : 1 ≤ g.nonFreeCount := nonFreeCount_pos_of_not_allFree hgw hnot
      have hadd := GroupDesc.nonFreeCount_eq_add g
      by_cases hu : 1 ≤ g.userAllocCount
      · exact ⟨g, hg, hsc, hu, rfl⟩
      · exfalso
        have hnst : 1 ≤ g.nestedSlotCount := by omega
        rcases exists_nested_slot_of_pos hnst with ⟨idx, hidx, cgid, preq, off, hsl_eq⟩
        have hsl := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        rw [hsl_eq] at hsl
        rcases hsl with ⟨_, _, _, _, cg, _, _, hcg_lt, _⟩
        omega
  | succ k ih =>
      intro g hg hsc hle hnot
      have hgw := inv_group_wf hinv g hg
      have hnf : 1 ≤ g.nonFreeCount := nonFreeCount_pos_of_not_allFree hgw hnot
      have hadd := GroupDesc.nonFreeCount_eq_add g
      by_cases hu : 1 ≤ g.userAllocCount
      · exact ⟨g, hg, hsc, hu, rfl⟩
      · have hnst : 1 ≤ g.nestedSlotCount := by omega
        rcases exists_nested_slot_of_pos hnst with ⟨idx, hidx, cgid, preq, off, hsl_eq⟩
        have hsl := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
        rw [hsl_eq] at hsl
        rcases hsl with ⟨_, _, _, _, cg, hcg_mem, hcg_id, hcg_lt, hcg_mp0, hcg_par, _⟩
        have hcg_not : cg.isAllFree = false := nested_group_not_allFree hp hcg_mem hcg_mp0
        rcases ih hcg_mem (by omega) (by omega) hcg_not with ⟨u, hu_mem, hu_sc, hu_pos, hu_root⟩
        refine ⟨u, hu_mem, hu_sc, hu_pos, ?_⟩
        rw [hu_root]
        have hfind := find_beq_of_nodup_gid (inv_group_nodup hinv) hg
        have hcg_step : rootGidOf st 48 cg = rootGidOf st 47 g := by
          conv => lhs; unfold rootGidOf
          simp only [hcg_mp0, Nat.lt_irrefl, ↓reduceIte, hcg_par, hfind]
        rw [hcg_step]
        exact rootGidOf_fuel_irrel hinv (48 - g.sc) hg hsc (Nat.le_refl _) (by omega) (by omega)

/-! ## 3. Tight Slotted Root-Count & Root-Physical Bounds -/

theorem slottedMappedGroupCount_le_32_add_userAllocCount {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st) :
    slottedMappedGroupCount st ≤ 32 + slottedUserAllocCount st := by
  unfold slottedMappedGroupCount
  let gs := st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))
  have hsplit := list_length_filter_add_not gs GroupDesc.isAllFree
  have hall_le : (gs.filter GroupDesc.isAllFree).length ≤ 32 := by
    have hnd1 : ((gs.filter GroupDesc.isAllFree).map GroupDesc.groupId).Nodup :=
      (inv_group_nodup hinv).sublist
        (list_map_sublist _ (List.filter_sublist.trans List.filter_sublist))
    have hsub_len := list_nodup_sub_len_le hnd1 (ys := (st.groups.filter GroupDesc.isAllFree).map
        GroupDesc.groupId) (by
      intro gid hgid
      rcases List.mem_map.mp hgid with ⟨g, hg, rfl⟩
      simp only [List.mem_filter, gs, Bool.and_eq_true] at hg
      exact List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg.1.1, hg.2⟩, rfl⟩)
    simp only [List.length_map] at hsub_len
    have h32 := allFree_groups_length_le_32 hinv hp
    omega
  let nonFreeRoots := gs.filter (fun g => !g.isAllFree)
  let liveSlotted := st.groups.filter (fun u => decide (u.sc < 48) && decide (1 ≤ u.userAllocCount))
  have hnf_le : nonFreeRoots.length ≤ liveSlotted.length := by
    let lhs := nonFreeRoots.map (fun g => some g.groupId)
    let rhs := liveSlotted.map (fun u => rootGidOf st 48 u)
    have hnd_gid : (nonFreeRoots.map GroupDesc.groupId).Nodup :=
      (inv_group_nodup hinv).sublist
        (list_map_sublist _ (List.filter_sublist.trans List.filter_sublist))
    have hnd_lhs : lhs.Nodup := by
      have hcomp : lhs = (nonFreeRoots.map GroupDesc.groupId).map some := by
        simp [lhs, List.map_map]
      rw [hcomp]
      exact nodup_map_some hnd_gid
    have hsub : ∀ x ∈ lhs, x ∈ rhs := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
      simp only [nonFreeRoots, gs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hg
      rcases hg with ⟨⟨hg_mem, hsc48, hmp_pos⟩, hnot⟩
      rcases exists_live_descendant_with_root hinv hp 48 hg_mem hsc48 (by omega) hnot with
        ⟨u, hu_mem, hu_sc, hu_pos, hu_root⟩
      have hrg : rootGidOf st 48 g = some g.groupId := by
        simp [rootGidOf, hmp_pos]
      rw [hrg] at hu_root
      refine List.mem_map.mpr ⟨u, ?_, hu_root⟩
      simp [liveSlotted, hu_mem, hu_sc, hu_pos]
    have hlen := list_nodup_sub_len_le hnd_lhs hsub
    simpa [lhs, rhs] using hlen
  have hlive_le : liveSlotted.length ≤ slottedUserAllocCount st := by
    unfold slottedUserAllocCount
    have hrec : ∀ (xs : List GroupDesc),
        (xs.filter (fun u => decide (u.sc < 48) && decide (1 ≤ u.userAllocCount))).length ≤
        ((xs.filter (fun u => decide (u.sc < 48))).map GroupDesc.userAllocCount).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          by_cases hsc : x.sc < 48
          · by_cases hu : 1 ≤ x.userAllocCount
            · simp [hsc, hu]; omega
            · simp [hsc, hu]; omega
          · simp [hsc]; exact ih
    exact hrec st.groups
  have hnf_eq : nonFreeRoots.length = (gs.filter (fun g => !g.isAllFree)).length := rfl
  change gs.length ≤ 32 + slottedUserAllocCount st
  omega

private theorem exists_req_of_userAllocCount_pos {g : GroupDesc}
    (hpos : 1 ≤ g.userAllocCount) :
    ∃ r0 ∈ groupUserAllocReqs g, True := by
  unfold GroupDesc.userAllocCount at hpos
  unfold groupUserAllocReqs
  have hrec : ∀ (slots : List SlotStatus),
      1 ≤ (slots.map slotUserAllocCount).sum →
      ∃ r0 ∈ slots.filterMap slotUserAllocReq, True := by
    intro slots hs
    induction slots with
    | nil => simp at hs
    | cons sl rest ih =>
        cases sl with
        | userAlloc _ r _ =>
            exact ⟨r, by simp [slotUserAllocReq], trivial⟩
        | free _ =>
            simp only [List.map_cons, slotUserAllocCount, List.sum_cons, Nat.zero_add] at hs
            rcases ih hs with ⟨r, hr, _⟩
            exact ⟨r, by simp only [List.filterMap_cons, slotUserAllocReq]; exact hr, trivial⟩
        | nestedGroup _ _ _ =>
            simp only [List.map_cons, slotUserAllocCount, List.sum_cons, Nat.zero_add] at hs
            rcases ih hs with ⟨r, hr, _⟩
            exact ⟨r, by simp only [List.filterMap_cons, slotUserAllocReq]; exact hr, trivial⟩
  exact hrec g.slots hpos

theorem slottedRootPhysUsed_le_allFree_add_live {st : MallocngState}
    (hinv : MallocngStateInv st) (hp : PoolStructInv st)
    (hphys48 : ∀ g ∈ st.groups, g.sc < 48 →
      g.physBytes ≤ maxRootPhysForSc g.sc ∧
      (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0)) :
    slottedRootPhysUsed st ≤ 33554432 + slottedLivePhysCost st := by
  let gs := st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))
  have hsr_eq : slottedRootPhysUsed st = (gs.map GroupDesc.physBytes).sum := by
    unfold slottedRootPhysUsed
    have hrec : ∀ (xs : List GroupDesc),
        ((xs.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum =
        ((xs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).map
          GroupDesc.physBytes).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          by_cases hsc : x.sc < 48
          · by_cases hmp : 0 < x.mapPages
            · simp [hsc, hmp, ih]
            · have hmp0 : x.mapPages = 0 := by omega
              have hpb0 : x.physBytes = 0 := by simp [GroupDesc.physBytes, hmp0]
              simp [hsc, hmp, hpb0, ih]
          · simp [hsc, ih]
    exact hrec st.groups
  rw [hsr_eq, list_map_sum_filter_add_not gs GroupDesc.isAllFree GroupDesc.physBytes]
  have hall_sum : ((gs.filter GroupDesc.isAllFree).map GroupDesc.physBytes).sum ≤ 33554432 := by
    have hall_le : (gs.filter GroupDesc.isAllFree).length ≤ 32 := by
      have hnd1 : ((gs.filter GroupDesc.isAllFree).map GroupDesc.groupId).Nodup :=
        (inv_group_nodup hinv).sublist
          (list_map_sublist _ (List.filter_sublist.trans List.filter_sublist))
      have hsub_len := list_nodup_sub_len_le hnd1 (ys := (st.groups.filter GroupDesc.isAllFree).map
          GroupDesc.groupId) (by
        intro gid hgid
        rcases List.mem_map.mp hgid with ⟨g, hg, rfl⟩
        simp only [List.mem_filter, gs, Bool.and_eq_true] at hg
        exact List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg.1.1, hg.2⟩, rfl⟩)
      simp only [List.length_map] at hsub_len
      have h32 := allFree_groups_length_le_32 hinv hp
      omega
    have hrec : ∀ (xs : List GroupDesc),
        (∀ g ∈ xs, g.physBytes ≤ 1048576) →
        (xs.map GroupDesc.physBytes).sum ≤ 1048576 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          have hx := hxs x List.mem_cons_self
          have hr := ih (fun g hg => hxs g (List.mem_cons_of_mem x hg))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Nat.mul_succ]
          omega
    have hbound := hrec (gs.filter GroupDesc.isAllFree) (by
      intro g hg
      simp only [List.mem_filter, gs, Bool.and_eq_true, decide_eq_true_eq] at hg
      have h1 := (hphys48 g hg.1.1 hg.1.2.1).1
      have h2 := maxRootPhysForSc_le_1m g.sc
      omega)
    omega
  let nonFreeRoots := gs.filter (fun g => !g.isAllFree)
  let slottedGroups := st.groups.filter (fun u => decide (u.sc < 48))
  let wY : GroupDesc → Nat := fun u => ((groupUserAllocReqs u).map mallocPhysCost).sum
  let pick (g : GroupDesc) : Option GroupDesc :=
    slottedGroups.find? (fun u => decide (1 ≤ u.userAllocCount) && (rootGidOf st 48 u == some g.groupId))
  have hpick_some : ∀ g ∈ nonFreeRoots,
      ∃ u ∈ slottedGroups, pick g = some u ∧ 1 ≤ u.userAllocCount ∧
        rootGidOf st 48 u = some g.groupId := by
    intro g hg
    simp only [nonFreeRoots, gs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hg
    rcases hg with ⟨⟨hg_mem, hsc48, hmp_pos⟩, hnot⟩
    rcases exists_live_descendant_with_root hinv hp 48 hg_mem hsc48 (by omega) hnot with
      ⟨u0, hu0_mem, hu0_sc, hu0_pos, hu0_root⟩
    have hrg : rootGidOf st 48 g = some g.groupId := by simp [rootGidOf, hmp_pos]
    rw [hrg] at hu0_root
    have hu0_in : u0 ∈ slottedGroups := List.mem_filter.mpr ⟨hu0_mem, decide_eq_true hu0_sc⟩
    have hex : ∃ u ∈ slottedGroups,
        (decide (1 ≤ u.userAllocCount) && (rootGidOf st 48 u == some g.groupId)) = true :=
      ⟨u0, hu0_in, by simp [hu0_pos, hu0_root]⟩
    cases hfind : pick g with
    | none =>
        exfalso
        rcases hex with ⟨u0', hu0'_in, hp0⟩
        have hfalse := List.find?_eq_none.mp hfind u0' hu0'_in
        simp [hp0] at hfalse
    | some u =>
        have hu_in : u ∈ slottedGroups := List.mem_of_find?_eq_some hfind
        have hp_u := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_u
        exact ⟨u, hu_in, rfl, hp_u.1, hp_u.2⟩
  have hnd_gid : (nonFreeRoots.map GroupDesc.groupId).Nodup :=
    (inv_group_nodup hinv).sublist
      (list_map_sublist _ (List.filter_sublist.trans List.filter_sublist))
  have hnd_pick : (nonFreeRoots.map pick).Nodup := by
    have hrec : ∀ (xs : List GroupDesc),
        (∀ g ∈ xs, g ∈ nonFreeRoots) →
        (xs.map GroupDesc.groupId).Nodup →
        (xs.map pick).Nodup := by
      intro xs hsub hnd
      induction xs with
      | nil => exact List.nodup_nil
      | cons g rest ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
          refine ⟨?_, ih (fun a ha => hsub a (List.mem_cons_of_mem g ha)) hnd.2⟩
          rintro ⟨g2, hg2_mem, heq⟩
          rcases hpick_some g (hsub g List.mem_cons_self) with ⟨u1, _, hp1, _, hr1⟩
          rcases hpick_some g2 (hsub g2 (List.mem_cons_of_mem g hg2_mem)) with ⟨u2, _, hp2, _, hr2⟩
          rw [hp2, hp1] at heq
          have hu_eq : u2 = u1 := Option.some.inj heq
          subst hu_eq
          rw [hr1] at hr2
          have hgid : g.groupId = g2.groupId := Option.some.inj hr2
          exact hnd.1 ⟨g2, hg2_mem, hgid.symm⟩
    exact hrec nonFreeRoots (fun _ h => h) hnd_gid
  have hnf_sum : (nonFreeRoots.map GroupDesc.physBytes).sum ≤
      ((slottedGroups.map some).map (Option.elim · 0 wY)).sum := by
    refine sum_le_of_inj_witness GroupDesc.physBytes (Option.elim · 0 wY) pick hnd_pick ?_
    intro g hg
    rcases hpick_some g hg with ⟨u, hu_in, hpick_eq, hu_pos, hu_root⟩
    refine ⟨by rw [hpick_eq]; exact List.mem_map.mpr ⟨u, hu_in, rfl⟩, ?_⟩
    rw [hpick_eq]
    dsimp only [Option.elim]
    simp only [nonFreeRoots, gs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hg
    rcases hg with ⟨⟨hg_mem, hsc48, _hmp_pos⟩, _⟩
    have hu_mem : u ∈ st.groups := (List.mem_filter.mp hu_in).1
    have hu_sc48 : u.sc < 48 := decide_eq_true_eq.mp (List.mem_filter.mp hu_in).2
    rcases exists_req_of_userAllocCount_pos hu_pos with ⟨r0, hr0_mem, _⟩
    have hr0_le_wY : mallocPhysCost r0 ≤ wY u :=
      mem_sum_le (List.mem_map.mpr ⟨r0, hr0_mem, rfl⟩)
    by_cases hg24 : 24 ≤ g.sc
    · have hu_mp_pos : 0 < u.mapPages := by
        cases hmp0 : u.mapPages with
        | zero =>
            have h23 := rootGidOf_nested_root_sc_le23 hinv hp 48 hu_mem hg_mem hmp0 hu_root
            omega
        | succ _ => exact Nat.succ_pos _
      have hu_rg : rootGidOf st 48 u = some u.groupId := by simp [rootGidOf, hu_mp_pos]
      rw [hu_rg] at hu_root
      have hgid_eq : u.groupId = g.groupId := Option.some.inj hu_root
      have hu_eq : u = g := by
        have hf1 := find_beq_of_nodup_gid (inv_group_nodup hinv) hu_mem
        have hf2 := find_beq_of_nodup_gid (inv_group_nodup hinv) hg_mem
        rw [hgid_eq, hf2] at hf1
        exact (Option.some.inj hf1).symm
      subst hu_eq
      have hle_cost := (hphys48 u hu_mem hsc48).2 hg24 r0 hr0_mem
      omega
    · have hg_pb_le : g.physBytes ≤ 131072 := by
        have h1 := (hphys48 g hg_mem hsc48).1
        have h2 := maxRootPhysForSc_le23 (sc := g.sc) (by omega)
        omega
      have hr0_lt : r0 < MMAP_THRESHOLD := by
        unfold groupUserAllocReqs at hr0_mem
        rcases List.mem_filterMap.mp hr0_mem with ⟨sl, hsl_mem, hsl_some⟩
        rcases List.getElem_of_mem hsl_mem with ⟨j, hj, rfl⟩
        cases hsl_eq : u.slots[j]'hj with
        | free _ => simp [hsl_eq, slotUserAllocReq] at hsl_some
        | nestedGroup _ _ _ => simp [hsl_eq, slotUserAllocReq] at hsl_some
        | userAlloc aid req off =>
            simp only [hsl_eq, slotUserAllocReq, Option.some.injEq] at hsl_some
            subst hsl_some
            have huw := inv_group_wf hinv u hu_mem
            have hsl_wf := huw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
            rw [hsl_eq] at hsl_wf
            by_cases hlt : req < MMAP_THRESHOLD
            · exact hlt
            · exfalso
              have h63 := hsl_wf.2.2.2.2.1 (by omega)
              simp [MMAP_SC] at h63
              omega
      have hcost_ge := mallocPhysCost_ge_131072_of_lt hr0_lt
      omega
  have hmap_elim : ((slottedGroups.map some).map (Option.elim · 0 wY)).sum =
      slottedLivePhysCost st := by
    unfold slottedLivePhysCost
    simp [slottedGroups, List.map_map, Function.comp_def, Option.elim, wY]
  rw [hmap_elim] at hnf_sum
  change ((gs.filter GroupDesc.isAllFree).map GroupDesc.physBytes).sum +
      (nonFreeRoots.map GroupDesc.physBytes).sum ≤ 33554432 + slottedLivePhysCost st
  omega

/-! ## 4. Per-Class Root Physical Preservation Across `AllocSlotStepTrace` -/

private theorem med_root_pgLen_le_1m_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let c0 := (medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let base := medHalve2Pure (sizeClassStride s.val) 5 (iterEvenHalve k.val c0)
    let cnt := if base == 1 && decide (sizeClassStride s.val + 16 ≤ 2048) then 2 else base
    Arm64.Process.pageAlignUp (cnt * sizeClassStride s.val + 16) ≤ 1048576 := by
  revert s k; decide

private theorem override_pgLen_le_1m_fin (s : Fin 48) :
    (s.val % 4 = 1 → Arm64.Process.pageAlignUp (2 * sizeClassStride s.val + 16) ≤ 1048576) ∧
    (s.val % 4 = 2 → Arm64.Process.pageAlignUp (3 * sizeClassStride s.val + 16) ≤ 1048576) ∧
    (s.val % 4 = 0 → Arm64.Process.pageAlignUp (3 * sizeClassStride s.val + 16) ≤ 1048576) ∧
    (s.val % 4 = 0 → Arm64.Process.pageAlignUp (5 * sizeClassStride s.val + 16) ≤ 1048576) := by
  revert s; decide

private theorem small_pgLen_le_1m_fin (s : Fin 9) :
    Arm64.Process.pageAlignUp (32 * sizeClassStride s.val + 16) ≤ 1048576 := by
  revert s; decide

theorem guarded_pgLen_le_maxRootPhys {sc inUse cnt' : Nat}
    (hsc48 : sc < 48) (hcnt32 : cnt' ≤ 32)
    (hguard : isGuardedCntOverride sc (exactAllocSlotCnt sc inUse) cnt' = true) :
    Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) ≤ maxRootPhysForSc sc := by
  unfold maxRootPhysForSc
  have hle32 : Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) ≤
      Arm64.Process.pageAlignUp (32 * sizeClassStride sc + 16) := by
    have hmul : cnt' * sizeClassStride sc ≤ 32 * sizeClassStride sc :=
      Nat.mul_le_mul_right _ hcnt32
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega
  refine Nat.le_min.mpr ⟨?_, hle32⟩
  by_cases hsc8 : sc ≤ 8
  · have hsm : Arm64.Process.pageAlignUp (32 * sizeClassStride sc + 16) ≤ 1048576 :=
      small_pgLen_le_1m_fin ⟨sc, by omega⟩
    omega
  · unfold isGuardedCntOverride at hguard
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hguard
    have hov := override_pgLen_le_1m_fin ⟨sc, hsc48⟩
    rcases hguard with (((rfl | ⟨⟨hmod, _⟩, rfl⟩) | ⟨⟨hmod, _⟩, rfl⟩) | ⟨⟨hmod, _⟩, rfl⟩) | ⟨⟨hmod, _⟩, rfl⟩
    · rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 (by omega)]
      unfold allocSlotCnt allocSlotBaseCnt
      have hn8 : ¬ sc ≤ 8 := by omega
      simp only [hn8, ↓reduceIte]
      rcases medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat with
        ⟨k, hk, heq⟩
      rw [heq]
      have h9 : 9 ≤ sc := by omega
      have hk6 : k < 6 := by omega
      exact med_root_pgLen_le_1m_fin ⟨sc, hsc48⟩ ⟨k, hk6⟩ h9
    · exact hov.1 hmod
    · exact hov.2.1 hmod
    · exact hov.2.2.1 hmod
    · exact hov.2.2.2 hmod

theorem allocSlotStepTrace_maxRootPhys {sc req : Nat} {st st' : MallocngState}
    (htr : AllocSlotStepTrace sc req st st')
    (hpre : ∀ g ∈ st.groups, g.sc < 48 → g.physBytes ≤ maxRootPhysForSc g.sc) :
    ∀ g ∈ st'.groups, g.sc < 48 → g.physBytes ≤ maxRootPhysForSc g.sc := by
  induction htr with
  | @reuse sc0 req0 st0 st1 hgrps _ _ =>
      intro g' hg' h48
      rcases List.getElem_of_mem hg' with ⟨i, hi, rfl⟩
      have hi0 : i < st0.groups.length := hgrps.1 ▸ hi
      have hrel := hgrps.2 i hi hi0
      have hpb : (st1.groups[i]'hi).physBytes = (st0.groups[i]'hi0).physBytes := by
        simp [GroupDesc.physBytes, hrel.2.2.2.1]
      rw [hpb, hrel.2.1]
      exact hpre _ (List.getElem_mem hi0) (hrel.2.1 ▸ h48)
  | @rootMmap sc0 req0 cnt' pgLen st0 st1 prevGroups newG hsc hreq_sc hcnt' hmp hng hprev hgrps' _ _ _ hchoice =>
      intro g hg h48
      rw [hgrps'] at hg
      rcases List.mem_append.mp hg with hp | hnew
      · rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
        have hi0 : i < st0.groups.length := hprev.1 ▸ hi
        have hrel := hprev.2 i hi hi0
        have hpb : (prevGroups[i]'hi).physBytes = (st0.groups[i]'hi0).physBytes := by
          simp [GroupDesc.physBytes, hrel.2.2.2.1]
        rw [hpb, hrel.2.1]
        exact hpre _ (List.getElem_mem hi0) (hrel.2.1 ▸ h48)
      · simp only [List.mem_singleton] at hnew
        subst hnew
        rw [hmp.2, hng.1]
        rcases hchoice with ⟨hguard, hpg⟩ | ⟨_, hpg, _⟩
        · rw [hpg]
          exact guarded_pgLen_le_maxRootPhys hsc.2 hcnt'.2 hguard
        · rw [hpg]
          unfold maxRootPhysForSc
          have hstr := (sizeClassStride_bounds hsc.2).2
          refine Nat.le_min.mpr ⟨?_, ?_⟩ <;>
            · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  | @nested sc0 req0 cnt pSc preq pPos pIdx st0 st2 st3 st1 pHdr3 pg' childG
      _ _ _ _ _ _ hrel2 _ _ _ hcommit ih =>
      have hpre2 : ∀ g ∈ st2.groups, g.sc < 48 → g.physBytes ≤ maxRootPhysForSc g.sc := by
        intro g hg h48
        rcases List.getElem_of_mem hg with ⟨i, hi, rfl⟩
        have hi0 : i < st0.groups.length := hrel2.1.1 ▸ hi
        have hrel := hrel2.1.2 i hi hi0
        have hpb : (st2.groups[i]'hi).physBytes = (st0.groups[i]'hi0).physBytes := by
          simp [GroupDesc.physBytes, hrel.2.2.2.1]
        rw [hpb, hrel.2.1]
        exact hpre _ (List.getElem_mem hi0) (hrel.2.1 ▸ h48)
      have hpre3 := ih hpre2
      rcases hcommit with ⟨hpPos, _, _, _, _, hpg_sc, _, hpg_mp, _, _, _, hch_mp, _, _, hgrps1, _, _⟩
      intro g hg h48
      rw [hgrps1] at hg
      rcases List.mem_append.mp hg with hset | hch
      · rcases List.getElem_of_mem hset with ⟨i, hi, rfl⟩
        have hi3 : i < st3.groups.length := by simpa using hi
        by_cases hEq : i = pPos
        · simp only [hEq, List.getElem_set_self] at h48 ⊢
          have hpb : pg'.physBytes = (st3.groups[pPos]'hpPos).physBytes := by
            simp [GroupDesc.physBytes, hpg_mp]
          rw [hpb, hpg_sc]
          exact hpre3 _ (List.getElem_mem hpPos) (hpg_sc ▸ h48)
        · simp only [List.getElem_set_ne (Ne.symm hEq)] at h48 ⊢
          exact hpre3 _ (List.getElem_mem hi3) h48
      · simp only [List.mem_singleton] at hch
        subst hch
        simp [GroupDesc.physBytes, hch_mp]

theorem maxRootPhysForSc_le_mallocPhysCost_of_ge24 {sc req : Nat}
    (hreq1 : 1 ≤ req) (hreq_lt : req < MMAP_THRESHOLD)
    (hsc24 : 24 ≤ sc) (hsc48 : sc < 48)
    (hchoice : sc = sizeToClass req ∨ sc = sizeToClass req + 1) :
    maxRootPhysForSc sc ≤ mallocPhysCost req := by
  have hneed := allocSlotPhysNeed_le_mallocPhysCost hreq1 hreq_lt hsc48 hchoice
  have h1m : maxRootPhysForSc sc ≤ 1048576 := Nat.min_le_left _ _
  have h24 : sc ≤ 24 → maxRootPhysForSc sc ≤ 77824 := by
    intro hle
    have hEq : sc = 24 := by omega
    subst hEq
    decide
  have hhi : 24 < sc →
      maxRootPhysForSc sc ≤
        Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)) := by
    intro _
    have h1 : maxRootPhysForSc sc ≤ Arm64.Process.pageAlignUp (32 * sizeClassStride sc + 16) :=
      Nat.min_le_right _ _
    have h2 : Arm64.Process.pageAlignUp (32 * sizeClassStride sc + 16) ≤
        Arm64.Process.pageAlignUp (Nat.max (req + 20) (32 * sizeClassStride sc + 16)) := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      have hmax := Nat.le_max_right (req + 20) (32 * sizeClassStride sc + 16)
      exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (Nat.add_le_add_right hmax _))
    omega
  have hmmap := allocSlotPhysNeed_mmap h1m h24 hhi
  omega

end VerifiedLibraries.Mallocng.Pure

end
