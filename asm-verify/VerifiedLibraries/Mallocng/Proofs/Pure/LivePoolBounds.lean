/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv

/-!
# Pure Parametric Live-Occupancy Recycling Pool Bounds (`VerifiedLibraries.Mallocng.Proofs.Pure.LivePoolBounds`)

Defines the `LivePoolBounds` configuration and proves pure forest-counting and
physical/VA-slot resource bounds depending **solely on simultaneously live
allocations `(liveBytes, liveBlocks)`** (zero monotonic allocation counters).
Transition closure (`LivePoolStateInv` and its 5 allocator steps) lives in
`VerifiedLibraries.Mallocng.Proofs.Pure.LivePoolTransitions`.

Key mathematical results:
- **Exact nested-edge bijection**: every nested group (`mapPages = 0`) is non-empty
  (`PoolStructInv.all_free_ring`) and corresponds bijectively to a `.nestedGroup` slot in a
  parent group with strictly larger stride (`2 * cg.stride + 16 ≤ pg.stride`), yielding
  `nonEmptyRootSlottedCount st ≤ slottedUserAllocCount st` by 1-line cancellation and
  `nestedGroupCount st ≤ 6 * slottedUserAllocCount st` via the 6 discrete `Nat.log2`
  stride levels `{4, 5, 6, 7, 8, 9}`.
- **Dual tight physical-memory bound**: combining `sc ≤ 23` root caps (`≤ 64 KiB`),
  `24 ≤ sc < 48` root caps (`≤ min(1,052,672, 50 * minSlottedReq sc)`), at most `32`
  retained all-free root groups (`7 ≤ sc < 39`, `≤ 16,904,192` B total), and `sc = 63`
  individual-`mmap` bounds (`≤ req + 8,212` B) gives
  `slottedRootPhysUsed st + mmap63PhysUsed st ≤ LIVE_ALL_FREE_MAX_PHYS + livePoolBodyPhysBound lk lb`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Parametric `LivePoolBounds` Configuration & Capacity Formulas -/

/-- Maximum number of simultaneously retained all-free root groups (`7 ≤ sc < 39`). -/
@[expose] def LIVE_ALL_FREE_MAX_GROUPS : Nat := 32

/-- Maximum total physical bytes across all retained all-free root groups
    (`17` classes in `7..23` at `≤ 65,536` B + `15` classes in `24..38` at `≤ 1,052,672` B). -/
@[expose] def LIVE_ALL_FREE_MAX_PHYS : Nat := 17 * 65536 + 15 * 1052672

/-- Maximum total `st.groups.length` (`mapped + nested`) for at most `liveBlocks` live allocations. -/
@[expose] def livePoolMaxGroups (liveBlocks : Nat) : Nat :=
  7 * liveBlocks + LIVE_ALL_FREE_MAX_GROUPS

/-- Minimum `maxMetaAreas` cap sufficient to survive `+1` transient block during `realloc`
    fallback (`101` `struct meta` slots per `meta_area` page). -/
@[expose] def livePoolMinMetaAreas (maxLiveBlocks : Nat) : Nat :=
  livePoolMaxGroups (maxLiveBlocks + 1) / 101 + 1

/-- Dual upper bound on `slottedRootPhysUsed st + mmap63PhysUsed st` (excluding retained all-free
    groups) from simultaneous live counts `(liveBlocks, liveBytes)`:
    - `1,052,672 * liveBlocks + liveBytes` (tight for multi-GiB `mmap` workloads with moderate
      block counts), and
    - `65,536 * liveBlocks + 50 * liveBytes` (tight for hundreds of thousands of small blocks). -/
@[expose] def livePoolBodyPhysBound (liveBlocks liveBytes : Nat) : Nat :=
  Nat.min (1052672 * liveBlocks + liveBytes) (65536 * liveBlocks + 50 * liveBytes)

/-- Minimum initial physical-memory supply needed to maintain `(maxLiveBlocks, maxLiveBytes)`
    simultaneously live allocations plus full `malloc`/`realloc` headroom for requests up to
    `maxSingleReq` (taking `max(1,081,344, reallocPhysCost maxSingleReq)` so both slotted and
    `mmap63` calls are covered). -/
@[expose] def livePoolPhysNeed (maxLiveBlocks maxLiveBytes maxSingleReq : Nat) : Nat :=
  4096 * livePoolMinMetaAreas maxLiveBlocks +
  LIVE_ALL_FREE_MAX_PHYS +
  livePoolBodyPhysBound maxLiveBlocks maxLiveBytes +
  Nat.max 1081344 (reallocPhysCost maxSingleReq)

/-- Minimum initial `2`-slot-per-VMA `vaSlots` supply needed to maintain `maxLiveBlocks`
    simultaneously live allocations plus full `realloc` VA-slot headroom (`36` slots). -/
@[expose] def livePoolSlotsNeed (maxLiveBlocks : Nat) : Nat :=
  2 * livePoolMinMetaAreas maxLiveBlocks +
  2 * LIVE_ALL_FREE_MAX_GROUPS +
  2 * maxLiveBlocks +
  36

/-- Pure parametric configuration for a 100%-live-recycled `mallocng` pool. -/
structure LivePoolBounds where
  physInit      : Nat
  slotsInit     : Nat
  maxLiveBytes  : Nat
  maxLiveBlocks : Nat
  maxSingleReq  : Nat
  maxMetaAreas  : Nat
  deriving DecidableEq, Repr

/-- Arithmetic validity predicate ensuring `cfg` provides enough `physInit`, `slotsInit`, and
    `maxMetaAreas` for arbitrary (including infinite) allocation/deallocation sequences within
    `(cfg.maxLiveBytes, cfg.maxLiveBlocks)` and per-request ceiling `cfg.maxSingleReq`. -/
@[expose] def LivePoolBounds.Valid (cfg : LivePoolBounds) : Prop :=
  cfg.maxSingleReq ≤ MAX_MALLOC_REQ ∧
  cfg.physInit ≤ MAX_HEAP_PHYS_INIT ∧
  livePoolMinMetaAreas cfg.maxLiveBlocks ≤ cfg.maxMetaAreas ∧
  4096 * cfg.maxMetaAreas + LIVE_ALL_FREE_MAX_PHYS +
    livePoolBodyPhysBound cfg.maxLiveBlocks cfg.maxLiveBytes +
    Nat.max 1081344 (reallocPhysCost cfg.maxSingleReq) ≤ cfg.physInit ∧
  2 * cfg.maxMetaAreas + 2 * LIVE_ALL_FREE_MAX_GROUPS +
    2 * cfg.maxLiveBlocks + 36 ≤ cfg.slotsInit

theorem reallocPhysCost_le_max_headroom {req maxSingleReq : Nat} (hle : req ≤ maxSingleReq) :
    reallocPhysCost req ≤ Nat.max 1081344 (reallocPhysCost maxSingleReq) := by
  unfold reallocPhysCost mallocPhysCost
  by_cases h1 : req < MMAP_THRESHOLD
  · simp only [h1, ↓reduceIte]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · have h2 : ¬ maxSingleReq < MMAP_THRESHOLD := by omega
    simp only [h1, h2, ↓reduceIte]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    have hdiv : (req + 20 + (4096 - 1)) / 4096 ≤ (maxSingleReq + 20 + (4096 - 1)) / 4096 :=
      Nat.div_le_div_right (by omega)
    exact Nat.add_le_add_right (Nat.mul_le_mul_right 4096 hdiv) 16384

theorem mallocPhysCost_le_reallocPhysCost (req : Nat) :
    mallocPhysCost req ≤ reallocPhysCost req := Nat.le_refl _

theorem mallocSlotsCost_le_reallocSlotsCost (req : Nat) :
    mallocSlotsCost req ≤ reallocSlotsCost req := by
  unfold reallocSlotsCost; omega

theorem reallocSlotsCost_le_36 (req : Nat) :
    reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost
  split <;> omega

theorem livePoolBodyPhysBound_mono {k1 k2 b1 b2 : Nat} (hk : k1 ≤ k2) (hb : b1 ≤ b2) :
    livePoolBodyPhysBound k1 b1 ≤ livePoolBodyPhysBound k2 b2 := by
  unfold livePoolBodyPhysBound
  have h1 : 1052672 * k1 + b1 ≤ 1052672 * k2 + b2 := by
    have := Nat.mul_le_mul_left 1052672 hk; omega
  have h2 : 65536 * k1 + 50 * b1 ≤ 65536 * k2 + 50 * b2 := by
    have := Nat.mul_le_mul_left 65536 hk
    have := Nat.mul_le_mul_left 50 hb; omega
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) h1, Nat.le_trans (Nat.min_le_right _ _) h2⟩

/-! ## 2. Per-Group Physical & Request Lower-Bound Predicates -/

/-- Exact physical-size upper bound on every root `mmap` slotted group (`g.sc < 48 ∧ 0 < g.mapPages`):
    - `≤ 65,536` B (`64 KiB`) for `g.sc ≤ 23`,
    - `≤ 1,052,672` B (`1 MiB + 4 KiB`) and `≤ 50 * minSlottedReq g.sc` for `24 ≤ g.sc < 48`. -/
@[expose] def RootGroupPhysBounded (g : GroupDesc) : Prop :=
  g.sc < 48 → 0 < g.mapPages →
    (g.sc ≤ 23 → g.physBytes ≤ 65536) ∧
    (24 ≤ g.sc → g.physBytes ≤ 1052672 ∧ g.physBytes ≤ 50 * minSlottedReq g.sc)

/-- Every live user allocation inside a slotted group (`g.sc < 48`) satisfies
    `minSlottedReq g.sc ≤ req < MMAP_THRESHOLD`. -/
@[expose] def SlottedMinReqOk (g : GroupDesc) : Prop :=
  g.sc < 48 → ∀ req ∈ groupUserAllocReqs g, minSlottedReq g.sc ≤ req ∧ req < MMAP_THRESHOLD

private theorem root_sc_max_phys_props :
    ∀ s : Fin 48,
      (s.val ≤ 23 → Arm64.Process.pageAlignUp (32 * sizeClassStride s.val + 16) ≤ 65536) ∧
      (24 ≤ s.val →
        Arm64.Process.pageAlignUp (Nat.min 0xfffff (32 * sizeClassStride s.val) + 16) ≤ 1052672 ∧
        Arm64.Process.pageAlignUp (Nat.min 0xfffff (32 * sizeClassStride s.val) + 16) ≤
          50 * minSlottedReq s.val) ∧
      Arm64.Process.pageAlignUp (sizeClassStride s.val + 16) ≤
        Arm64.Process.pageAlignUp (Nat.min 0xfffff (32 * sizeClassStride s.val) + 16) := by
  decide

private theorem pageAlignUp_mono {a b : Nat} (h : a ≤ b) :
    Arm64.Process.pageAlignUp a ≤ Arm64.Process.pageAlignUp b := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

theorem rootGroupPhysBounded_of_step {sc req cnt' pgLen : Nat} {g : GroupDesc}
    (hsc : sc < 48) (_hreq_sc : req + 4 ≤ sizeClassStride sc)
    (hcnt' : 1 ≤ cnt' ∧ cnt' ≤ 32)
    (hng_sc : g.sc = sc) (hng_pb : g.physBytes = pgLen)
    (hfit_or : cnt' * sizeClassStride sc ≤ 0xfffff ∨ cnt' = 1)
    (hpg_le : pgLen ≤ Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)) :
    RootGroupPhysBounded g := by
  intro _ _
  rw [hng_sc, hng_pb]
  obtain ⟨h23, h24, _⟩ := root_sc_max_phys_props ⟨sc, hsc⟩
  dsimp only [] at h23 h24
  have hmul32 : cnt' * sizeClassStride sc ≤ 32 * sizeClassStride sc :=
    Nat.mul_le_mul_right _ hcnt'.2
  have hbound_min : cnt' * sizeClassStride sc ≤ Nat.min 0xfffff (32 * sizeClassStride sc) := by
    refine Nat.le_min.mpr ⟨?_, hmul32⟩
    rcases hfit_or with hfit | rfl
    · exact hfit
    · have hstr_le := (sizeClassStride_bounds hsc).2; omega
  have hpg_cap : pgLen ≤ Arm64.Process.pageAlignUp (Nat.min 0xfffff (32 * sizeClassStride sc) + 16) :=
    Nat.le_trans hpg_le (pageAlignUp_mono (Nat.add_le_add_right hbound_min 16))
  refine ⟨fun hle23 => ?_, fun hge24 => ?_⟩
  · exact Nat.le_trans hpg_le (Nat.le_trans (pageAlignUp_mono (Nat.add_le_add_right hmul32 16)) (h23 hle23))
  · obtain ⟨ha, hb⟩ := h24 hge24
    exact ⟨Nat.le_trans hpg_cap ha, Nat.le_trans hpg_cap hb⟩

/-! ## 3. Exact Forest-Counting & Live-Occupancy Bounds from `MallocngStateInv` + `PoolStructInv` -/

private theorem list_filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: tl => by
    have ih := list_filter_length_add_not p tl
    cases h : p x <;> simp [h] <;> omega

private theorem list_filter_map_sum_add_not {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α), ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum = (xs.map f).sum
  | [] => rfl
  | x :: tl => by
    have ih := list_filter_map_sum_add_not p f tl
    cases h : p x <;> simp [h] <;> omega

private theorem list_filter_length_le_sum {α : Type} (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, 1 ≤ f x) → xs.length ≤ (xs.map f).sum
  | [], _ => Nat.le_refl 0
  | x :: tl, h => by
    have hx := h x (List.mem_cons_self)
    have ih := list_filter_length_le_sum f tl (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem list_map_sum_le_of_forall {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: tl, h => by
    have hx := h x List.mem_cons_self
    have ih := list_map_sum_le_of_forall f g tl (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem list_map_const_sum {α : Type} (k : Nat) :
    ∀ (xs : List α), (xs.map (fun _ => k)).sum = k * xs.length
  | [] => by simp
  | _ :: tl => by
    rw [List.map_cons, List.sum_cons, List.length_cons, list_map_const_sum k tl, Nat.mul_succ]
    omega

private theorem list_map_mul_left_sum {α : Type} (k : Nat) (f : α → Nat) :
    ∀ (xs : List α), (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum
  | [] => by simp
  | x :: tl => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      list_map_mul_left_sum k f tl, Nat.mul_add]

private theorem list_map_add_sum {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp
  | x :: tl => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      list_map_add_sum f g tl]
    omega

private theorem bool_eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private theorem list_filter_sub_len_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: tl, h => by
    have ih := list_filter_sub_len_le p q tl (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases hq : q x <;> simp <;> omega
    | true =>
      have hq := h x List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega

private theorem list_filter_sub_sum_le {α : Type} (p q : α → Bool) (f : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) →
      ((xs.filter p).map f).sum ≤ ((xs.filter q).map f).sum
  | [], _ => Nat.le_refl 0
  | x :: tl, h => by
    have ih := list_filter_sub_sum_le p q f tl (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      cases hq : q x <;> simp <;> omega
    | true =>
      have hq := h x List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

private theorem nodup_map_unique {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x y : α}, x ∈ xs → y ∈ xs → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: tl, hnd, x, y, hx, hy, hfeq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · rfl
      · exact False.elim (hnd.1 (hfeq ▸ List.mem_map_of_mem hyt))
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact False.elim (hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hxt))
      · exact nodup_map_unique hnd.2 hxt hyt hfeq

private theorem list_filter_true {α : Type} : ∀ (xs : List α), xs.filter (fun _ => true) = xs
  | [] => rfl
  | _ :: tl => by simp [list_filter_true tl]

private theorem list_filter_disj2_sum {α : Type} (p p1 p2 : α → Bool) (f : α → Nat) :
    ∀ (xs : List α),
      (∀ x ∈ xs, (p x = true ↔ p1 x = true ∨ p2 x = true) ∧ ¬ (p1 x = true ∧ p2 x = true)) →
      ((xs.filter p).map f).sum = ((xs.filter p1).map f).sum + ((xs.filter p2).map f).sum
  | [], _ => rfl
  | x :: tl, h => by
    have hx := h x List.mem_cons_self
    have ih := list_filter_disj2_sum p p1 p2 f tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hp1 : p1 x <;> cases hp2 : p2 x <;> simp_all <;> omega

private theorem list_filter_disj2_len {α : Type} (p p1 p2 : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, (p x = true ↔ p1 x = true ∨ p2 x = true) ∧ ¬ (p1 x = true ∧ p2 x = true)) :
    (xs.filter p).length = (xs.filter p1).length + (xs.filter p2).length := by
  have hsum := list_filter_disj2_sum p p1 p2 (fun _ => 1) xs h
  simpa only [list_map_const_sum, Nat.one_mul] using hsum

private theorem list_filter_disj3_sum {α : Type} (p p1 p2 p3 : α → Bool) (f : α → Nat)
    (xs : List α)
    (h : ∀ x ∈ xs, (p x = true ↔ p1 x = true ∨ p2 x = true ∨ p3 x = true) ∧
      ¬ (p1 x = true ∧ p2 x = true) ∧ ¬ (p1 x = true ∧ p3 x = true) ∧ ¬ (p2 x = true ∧ p3 x = true)) :
    ((xs.filter p).map f).sum =
      ((xs.filter p1).map f).sum + ((xs.filter p2).map f).sum + ((xs.filter p3).map f).sum := by
  have h1 := list_filter_disj2_sum p (fun x => p1 x || p2 x) p3 f xs fun x hx => by
    obtain ⟨hiff, _, h13, h23⟩ := h x hx
    cases hp : p x <;> cases h1 : p1 x <;> cases h2 : p2 x <;> cases h3 : p3 x <;> simp_all
  have h2 := list_filter_disj2_sum (fun x => p1 x || p2 x) p1 p2 f xs fun x hx => by
    obtain ⟨_, h12, _, _⟩ := h x hx
    cases h1 : p1 x <;> cases h2 : p2 x <;> simp_all
  omega

private theorem list_filter_disj3_len {α : Type} (p p1 p2 p3 : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, (p x = true ↔ p1 x = true ∨ p2 x = true ∨ p3 x = true) ∧
      ¬ (p1 x = true ∧ p2 x = true) ∧ ¬ (p1 x = true ∧ p3 x = true) ∧ ¬ (p2 x = true ∧ p3 x = true)) :
    (xs.filter p).length = (xs.filter p1).length + (xs.filter p2).length + (xs.filter p3).length := by
  have hsum := list_filter_disj3_sum p p1 p2 p3 (fun _ => 1) xs h
  simpa only [list_map_const_sum, Nat.one_mul] using hsum

private theorem nodup_flatMap_nested_le_filter {st : MallocngState}
    (hinv : MallocngStateInv st)
    (parentPred childPred : GroupDesc → Bool)
    (hlink : ∀ g ∈ st.groups, parentPred g = true →
      ∀ cgid ∈ groupNestedChildIds g,
        ∃ cg ∈ st.groups, cg.groupId = cgid ∧ childPred cg = true) :
    ((st.groups.filter parentPred).map GroupDesc.nestedSlotCount).sum ≤
      (st.groups.filter childPred).length := by
  have hnd_gid : (st.groups.map GroupDesc.groupId).Nodup := inv_group_nodup hinv
  have hgw : ∀ g ∈ st.groups, GroupWf st g := inv_group_wf hinv
  have hsum_eq : ((st.groups.filter parentPred).map GroupDesc.nestedSlotCount).sum =
      ((st.groups.filter parentPred).flatMap groupNestedChildIds).length := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun g _ => (groupNestedChildIds_length g).symm
  rw [hsum_eq]
  have hnd_all : (st.groups.flatMap groupNestedChildIds).Nodup := by
    have hnd_pair : ∀ (gs : List GroupDesc), (gs.map GroupDesc.groupId).Nodup →
        (∀ g ∈ gs, GroupWf st g) → (gs.flatMap groupNestedChildIds).Nodup := by
      intro gs hnd_gs hgw_gs
      induction gs with
      | nil => simp
      | cons g tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hnd_gs
        simp only [List.flatMap_cons, List.nodup_append]
        have hg_wf := hgw_gs g List.mem_cons_self
        have htl_wf : ∀ g' ∈ tl, GroupWf st g' := fun g' hg' => hgw_gs g' (List.mem_cons_of_mem _ hg')
        refine ⟨?_, ih hnd_gs.2 htl_wf, ?_⟩
        · -- Within one group `g`, distinct slot indices have distinct `cgid` via `cg.parentSlot = some (g.groupId, idx)`.
          have hslot_inj : ∀ (i j : Nat) (hi : i < g.slots.length) (hj : j < g.slots.length)
              (cgid preq1 off1 preq2 off2 : Nat),
              g.slots[i]'hi = .nestedGroup cgid preq1 off1 →
              g.slots[j]'hj = .nestedGroup cgid preq2 off2 → i = j := by
            intro i j hi hj cgid preq1 off1 preq2 off2 h1 h2
            have hw1 := groupWf_slot hg_wf i hi
            have hw2 := groupWf_slot hg_wf j hj
            rw [h1] at hw1; rw [h2] at hw2
            obtain ⟨_, _, _, _, cg1, hcg1_mem, hcg1_id, _, _, hcg1_par, _, _, _⟩ := hw1
            obtain ⟨_, _, _, _, cg2, hcg2_mem, hcg2_id, _, _, hcg2_par, _, _, _⟩ := hw2
            have hcg_eq : cg1 = cg2 :=
              nodup_map_unique hnd_gid hcg1_mem hcg2_mem (hcg1_id.trans hcg2_id.symm)
            rw [hcg_eq] at hcg1_par
            have hpair := Option.some.inj (hcg1_par.symm.trans hcg2_par)
            exact (Prod.mk.inj hpair).2
          unfold groupNestedChildIds
          have haux : ∀ (n : Nat) (sl : List SlotStatus),
              (∀ (i j : Nat) (hi : i < sl.length) (hj : j < sl.length)
                (cgid p1 o1 p2 o2 : Nat),
                sl[i]'hi = .nestedGroup cgid p1 o1 →
                sl[j]'hj = .nestedGroup cgid p2 o2 → i = j) →
              (sl.filterMap fun s => match s with | .nestedGroup cgid _ _ => some cgid | _ => none).Nodup := by
            intro _ sl hinj
            induction sl with
            | nil => simp
            | cons s rest ihs =>
              have hinj_rest : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length)
                  (cgid p1 o1 p2 o2 : Nat),
                  rest[i]'hi = .nestedGroup cgid p1 o1 →
                  rest[j]'hj = .nestedGroup cgid p2 o2 → i = j := fun i j hi hj cgid p1 o1 p2 o2 h1 h2 => by
                have := hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) cgid p1 o1 p2 o2 h1 h2
                omega
              cases s with
              | free _ | userAlloc _ _ _ => exact ihs hinj_rest
              | nestedGroup cgid preq off =>
                simp only [List.filterMap_cons, List.nodup_cons]
                refine ⟨?_, ihs hinj_rest⟩
                intro hmem
                rw [List.mem_filterMap] at hmem
                obtain ⟨s2, hs2_mem, hs2_eq⟩ := hmem
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs2_mem
                cases hmatch : rest[j]'hj with
                | free _ => rw [hmatch] at hs2_eq; cases hs2_eq
                | userAlloc _ _ _ => rw [hmatch] at hs2_eq; cases hs2_eq
                | nestedGroup cgid2 p2 o2 =>
                  rw [hmatch] at hs2_eq
                  have hce := Option.some.inj hs2_eq
                  subst hce
                  have h0 := hinj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
                    cgid2 preq off p2 o2 rfl hmatch
                  omega
          exact haux 0 g.slots hslot_inj
        · -- Disjointness across distinct groups `g` and `g2 ∈ tl` via `cg.parentSlot = some (g.groupId, _)`.
          intro cgid h1 cgid2 h2 heq
          subst heq
          rw [List.mem_flatMap] at h2
          obtain ⟨g2, hg2_mem, hg2_in⟩ := h2
          unfold groupNestedChildIds at h1 hg2_in
          rw [List.mem_filterMap] at h1 hg2_in
          obtain ⟨s1, hs1_mem, hs1_eq⟩ := h1
          obtain ⟨s2, hs2_mem, hs2_eq⟩ := hg2_in
          obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hs1_mem
          obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hs2_mem
          cases hm1 : g.slots[i1]'hi1 with
          | free _ => rw [hm1] at hs1_eq; cases hs1_eq
          | userAlloc _ _ _ => rw [hm1] at hs1_eq; cases hs1_eq
          | nestedGroup c1 p1 o1 =>
            rw [hm1] at hs1_eq; cases Option.some.inj hs1_eq
            cases hm2 : g2.slots[i2]'hi2 with
            | free _ => rw [hm2] at hs2_eq; cases hs2_eq
            | userAlloc _ _ _ => rw [hm2] at hs2_eq; cases hs2_eq
            | nestedGroup c2 p2 o2 =>
              rw [hm2] at hs2_eq; cases Option.some.inj hs2_eq
              have hw1 := groupWf_slot hg_wf i1 hi1
              have hw2 := groupWf_slot (htl_wf g2 hg2_mem) i2 hi2
              rw [hm1] at hw1; rw [hm2] at hw2
              obtain ⟨_, _, _, _, cg1, hcg1_mem, hcg1_id, _, _, hcg1_par, _, _, _⟩ := hw1
              obtain ⟨_, _, _, _, cg2, hcg2_mem, hcg2_id, _, _, hcg2_par, _, _, _⟩ := hw2
              have hcg_eq : cg1 = cg2 :=
                nodup_map_unique hnd_gid hcg1_mem hcg2_mem (hcg1_id.trans hcg2_id.symm)
              rw [hcg_eq] at hcg1_par
              have hgid_eq : g.groupId = g2.groupId :=
                (Prod.mk.inj (Option.some.inj (hcg1_par.symm.trans hcg2_par))).1
              exact hnd_gs.1 (hgid_eq ▸ List.mem_map_of_mem hg2_mem)
    exact hnd_pair st.groups hnd_gid hgw
  have hnd_sub : ((st.groups.filter parentPred).flatMap groupNestedChildIds).Nodup :=
    hnd_all.sublist (flatMap_filter_sublist parentPred groupNestedChildIds st.groups)
  have hsub_mem : ∀ cgid ∈ (st.groups.filter parentPred).flatMap groupNestedChildIds,
      cgid ∈ (st.groups.filter childPred).map GroupDesc.groupId := by
    intro cgid hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨g, hg_filt, hcg_in⟩ := hmem
    rw [List.mem_filter] at hg_filt
    obtain ⟨cg, hcg_mem, hcg_id, hcg_p⟩ := hlink g hg_filt.1 hg_filt.2 cgid hcg_in
    rw [← hcg_id]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hcg_mem, hcg_p⟩)
  have hlen_le := nodup_len_le_of_sub hnd_sub hsub_mem
  simpa only [List.length_map] using hlen_le

private theorem nested_child_of_mem_groupNestedChildIds {st : MallocngState}
    (hinv : MallocngStateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {cgid : Nat} (hmem : cgid ∈ groupNestedChildIds g) :
    ∃ (cg : GroupDesc) (idx off : Nat),
      cg ∈ st.groups ∧ cg.groupId = cgid ∧ cg.sc < g.sc ∧ cg.mapPages = 0 ∧
      cg.parentSlot = some (g.groupId, idx) ∧
      12 + (cg.lastIdx + 1) * cg.stride ≤ cg.nestedBytes ∧
      16 * off + cg.nestedBytes + 4 ≤ g.stride ∧
      g.sc < 48 := by
  have hgw := inv_group_wf hinv g hg
  unfold groupNestedChildIds at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨sl, hsl_mem, hsl_eq⟩ := hmem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
  cases hm : g.slots[idx]'hidx with
  | free _ => rw [hm] at hsl_eq; cases hsl_eq
  | userAlloc _ _ _ => rw [hm] at hsl_eq; cases hsl_eq
  | nestedGroup c preq off =>
    rw [hm] at hsl_eq; cases Option.some.inj hsl_eq
    have hw := groupWf_slot hgw idx hidx
    rw [hm] at hw
    obtain ⟨_, hsc48, _, hfit, cg, hcg_mem, hcg_id, hcg_sc, hcg_mp, hcg_par, _, _, hpreq⟩ := hw
    have hcg_wf := inv_group_wf hinv cg hcg_mem
    have hcg_nb := (hcg_wf.2.2.2.2.2.2.2.2.2.2.2.2.1 hcg_mp).2.1
    exact ⟨cg, idx, off, hcg_mem, hcg_id, hcg_sc, hcg_mp, hcg_par, hcg_nb, hpreq ▸ hfit, hsc48⟩

private theorem nat_log2_lt_of_two_mul_le {a b : Nat} (ha : 0 < a) (h : 2 * a ≤ b) :
    Nat.log2 a < Nat.log2 b := by
  have h2 : 2 ^ (Nat.log2 a + 1) ≤ b := by
    have hpow : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
    rw [Nat.pow_succ]
    omega
  have hle : Nat.log2 a + 1 ≤ Nat.log2 b := (Nat.le_log2 (by omega)).mpr h2
  omega

private theorem nested_stride_log2_bounds {sc : Nat} (hsc : sc ≤ 19) :
    16 ≤ sizeClassStride sc ∧ 4 ≤ Nat.log2 (sizeClassStride sc) ∧
    Nat.log2 (sizeClassStride sc) ≤ 9 := by
  have hfin : ∀ s : Fin 20,
      16 ≤ sizeClassStride s.val ∧ 4 ≤ Nat.log2 (sizeClassStride s.val) ∧
      Nat.log2 (sizeClassStride s.val) ≤ 9 := by
    decide
  exact hfin ⟨sc, by omega⟩

/-- Every non-empty `sc ≤ 23` root group (`0 < g.mapPages ∧ !g.isAllFree`) is paid for 1-for-1 by
    a live user allocation in `sc ≤ 23`, by cancelling `nestedGroupCount` across both sides. -/
theorem nonEmptyRootLe23_le_userAllocs {st : MallocngState}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st) :
    (st.groups.filter (fun g => decide (g.sc ≤ 23) && decide (0 < g.mapPages) && !g.isAllFree)).length ≤
      ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum := by
  let pAll : GroupDesc → Bool := fun g => decide (g.sc ≤ 23) && !g.isAllFree
  let pRoot : GroupDesc → Bool := fun g => decide (g.sc ≤ 23) && decide (0 < g.mapPages) && !g.isAllFree
  let pNest : GroupDesc → Bool := fun g => g.mapPages == 0
  have hsplit : (st.groups.filter pAll).length =
      (st.groups.filter pRoot).length + (st.groups.filter pNest).length :=
    list_filter_disj2_len pAll pRoot pNest st.groups fun g hg => by
      by_cases hmp : g.mapPages = 0
      · have hsc := (hpool.nested_sc_bound g hg hmp).1
        have haf : g.isAllFree = false := by
          cases h : g.isAllFree
          · rfl
          · have := (hpool.all_free_ring g hg h).1; omega
        simp [pAll, pRoot, pNest, hmp, haf, show g.sc ≤ 23 by omega]
      · simp [pAll, pRoot, pNest, beq_false_of_ne hmp, show 0 < g.mapPages by omega]
  have hle_nonfree : (st.groups.filter pAll).length ≤
      ((st.groups.filter pAll).map GroupDesc.userAllocCount).sum +
      ((st.groups.filter pAll).map GroupDesc.nestedSlotCount).sum := by
    rw [← list_map_add_sum]
    refine list_filter_length_le_sum _ _ fun g hg => ?_
    rw [List.mem_filter] at hg
    have haf := bool_eq_false_of_not_eq_true ((Bool.and_eq_true _ _).mp hg.2).2
    rw [← GroupDesc.nonFreeCount_eq_add]
    exact nonFreeCount_pos_of_not_allFree (inv_group_wf hinv g hg.1) haf
  have hnest_le : ((st.groups.filter pAll).map GroupDesc.nestedSlotCount).sum ≤
      (st.groups.filter pNest).length := by
    refine nodup_flatMap_nested_le_filter hinv pAll pNest fun g hg _ cgid hmem => ?_
    obtain ⟨cg, _, _, hcg_mem, hcg_id, _, hcg_mp, _, _, _, _⟩ :=
      nested_child_of_mem_groupNestedChildIds hinv hg hmem
    exact ⟨cg, hcg_mem, hcg_id, by simp [pNest, hcg_mp]⟩
  have hu_le : ((st.groups.filter pAll).map GroupDesc.userAllocCount).sum ≤
      ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum :=
    list_filter_sub_sum_le _ _ _ st.groups fun g _ h => ((Bool.and_eq_true _ _).mp h).1
  change (st.groups.filter pRoot).length ≤ _
  omega

/-- Every nested group (`g.mapPages = 0`) sits at one of 6 `Nat.log2 g.stride` levels `{4..9}`,
    and each level has at most `slottedUserAllocCount` groups, giving `N_nested ≤ 6 * K_le23`. -/
theorem nestedGroups_le_six_mul_userAllocs {st : MallocngState}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st) :
    (st.groups.filter (fun g => g.mapPages == 0)).length ≤
      6 * ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum := by
  have hlevel : ∀ k : Nat,
      (st.groups.filter (fun g => g.mapPages == 0 && (Nat.log2 g.stride == k))).length ≤
        ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum := by
    intro k
    let pLe : GroupDesc → Bool := fun g => g.mapPages == 0 && decide (Nat.log2 g.stride ≤ k)
    let pLt : GroupDesc → Bool := fun g => g.mapPages == 0 && decide (Nat.log2 g.stride < k)
    let pEq : GroupDesc → Bool := fun g => g.mapPages == 0 && (Nat.log2 g.stride == k)
    have hsplit : (st.groups.filter pLe).length =
        (st.groups.filter pEq).length + (st.groups.filter pLt).length :=
      list_filter_disj2_len pLe pEq pLt st.groups fun g _ => by
        simp only [pLe, pEq, pLt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor <;> omega
    have hle_nf : (st.groups.filter pLe).length ≤
        ((st.groups.filter pLe).map GroupDesc.userAllocCount).sum +
        ((st.groups.filter pLe).map GroupDesc.nestedSlotCount).sum := by
      rw [← list_map_add_sum]
      refine list_filter_length_le_sum _ _ fun g hg => ?_
      rw [List.mem_filter] at hg
      have hmp : g.mapPages = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hg.2).1
      have haf : g.isAllFree = false := by
        cases h : g.isAllFree
        · rfl
        · have := (hpool.all_free_ring g hg.1 h).1; omega
      rw [← GroupDesc.nonFreeCount_eq_add]
      exact nonFreeCount_pos_of_not_allFree (inv_group_wf hinv g hg.1) haf
    have hnest_lt : ((st.groups.filter pLe).map GroupDesc.nestedSlotCount).sum ≤
        (st.groups.filter pLt).length := by
      refine nodup_flatMap_nested_le_filter hinv pLe pLt fun g hg hpg cgid hmem => ?_
      obtain ⟨cg, _, _, hcg_mem, hcg_id, _, hcg_mp, _, hcg_nb, hcg_fit, _⟩ :=
        nested_child_of_mem_groupNestedChildIds hinv hg hmem
      have hcg_bds := hpool.nested_sc_bound cg hcg_mem hcg_mp
      have hcg_str_eq : cg.stride = sizeClassStride cg.sc :=
        groupStride_multi_slot (by omega) (Or.inr hcg_mp)
      have hcg_str_pos : 0 < cg.stride := by
        rw [hcg_str_eq]; have := (nested_stride_log2_bounds hcg_bds.1).1; omega
      have h2mul : 2 * cg.stride ≤ g.stride := by
        have hmul : 2 * cg.stride ≤ (cg.lastIdx + 1) * cg.stride := Nat.mul_le_mul_right _ (by omega)
        omega
      have hlog_lt := nat_log2_lt_of_two_mul_le hcg_str_pos h2mul
      have hg_log_le : Nat.log2 g.stride ≤ k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hpg).2
      exact ⟨cg, hcg_mem, hcg_id, by simp [pLt, hcg_mp, show Nat.log2 cg.stride < k by omega]⟩
    have hu_le : ((st.groups.filter pLe).map GroupDesc.userAllocCount).sum ≤
        ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum :=
      list_filter_sub_sum_le _ _ _ st.groups fun g hg hp => by
        have hsc19 := (hpool.nested_sc_bound g hg (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hp).1)).1
        exact decide_eq_true (by omega)
    change (st.groups.filter pEq).length ≤ _
    omega
  have hrange : ∀ (lo len : Nat),
      (st.groups.filter (fun g => g.mapPages == 0 && decide (lo ≤ Nat.log2 g.stride ∧ Nat.log2 g.stride < lo + len))).length ≤
      len * ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum := by
    intro lo len
    induction len with
    | zero =>
      have : st.groups.filter (fun g => g.mapPages == 0 && decide (lo ≤ Nat.log2 g.stride ∧ Nat.log2 g.stride < lo + 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro g _ h; simp at h; omega
      rw [this]; exact Nat.zero_le _
    | succ n ih =>
      have hsp := list_filter_disj2_len
        (fun g => g.mapPages == 0 && decide (lo ≤ Nat.log2 g.stride ∧ Nat.log2 g.stride < lo + (n + 1)))
        (fun g => g.mapPages == 0 && decide (lo ≤ Nat.log2 g.stride ∧ Nat.log2 g.stride < lo + n))
        (fun g => g.mapPages == 0 && (Nat.log2 g.stride == lo + n))
        st.groups fun g _ => by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor <;> omega
      have h1 := hlevel (lo + n)
      rw [hsp, Nat.succ_mul]; omega
  have hsub : (st.groups.filter (fun g => g.mapPages == 0)).length ≤
      (st.groups.filter (fun g => g.mapPages == 0 && decide (4 ≤ Nat.log2 g.stride ∧ Nat.log2 g.stride < 4 + 6))).length :=
    list_filter_sub_len_le _ _ st.groups fun g hg hp => by
      have hmp : g.mapPages = 0 := beq_iff_eq.mp hp
      have hsc19 := (hpool.nested_sc_bound g hg hmp).1
      have hstr : g.stride = sizeClassStride g.sc := groupStride_multi_slot (by omega) (Or.inr hmp)
      have ⟨_, hlo, hhi⟩ := nested_stride_log2_bounds hsc19
      simp [hmp, hstr, hlo, show Nat.log2 (sizeClassStride g.sc) < 4 + 6 by omega]
  exact Nat.le_trans hsub (hrange 4 6)

/-- Retained all-free root groups (`g.isAllFree = true`) are unique per size class in `7 ≤ sc < 39`,
    so at most `32` exist (`17` in `7..23` + `15` in `24..38`), with total physical memory at most
    `LIVE_ALL_FREE_MAX_PHYS` (`16,904,192` B). -/
theorem allFreeSlotted_bounds {st : MallocngState}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hroot : ∀ g ∈ st.groups, RootGroupPhysBounded g) :
    (st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && g.isAllFree)).length ≤
      LIVE_ALL_FREE_MAX_GROUPS ∧
    ((st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && g.isAllFree)).map
      GroupDesc.physBytes).sum ≤ LIVE_ALL_FREE_MAX_PHYS := by
  have hnd_gid : (st.groups.map GroupDesc.groupId).Nodup := inv_group_nodup hinv
  have huniq_sc : ∀ sc : Nat,
      (st.groups.filter (fun g => g.isAllFree && (g.sc == sc))).length ≤ 1 := by
    intro sc
    have hnd_f : ((st.groups.filter (fun g => g.isAllFree && (g.sc == sc))).map GroupDesc.groupId).Nodup :=
      hnd_gid.sublist (List.Sublist.map _ List.filter_sublist)
    cases hf : st.groups.filter (fun g => g.isAllFree && (g.sc == sc)) with
    | nil => simp
    | cons g1 rest =>
      cases rest with
      | nil => simp
      | cons g2 tl =>
        rw [hf] at hnd_f
        simp only [List.map_cons, List.nodup_cons] at hnd_f
        have hm1 : g1 ∈ st.groups.filter (fun g => g.isAllFree && (g.sc == sc)) := by rw [hf]; simp
        have hm2 : g2 ∈ st.groups.filter (fun g => g.isAllFree && (g.sc == sc)) := by rw [hf]; simp
        rw [List.mem_filter] at hm1 hm2
        have h1a := (Bool.and_eq_true _ _).mp hm1.2
        have h2a := (Bool.and_eq_true _ _).mp hm2.2
        have hid := (hpool.all_free_ring g1 hm1.1 h1a.1).2.2.2.2.2 g2 hm2.1 h2a.1
          ((beq_iff_eq.mp h2a.2).trans (beq_iff_eq.mp h1a.2).symm)
        exact absurd (hid ▸ List.mem_cons_self) hnd_f.1
  have hcount_range : ∀ (lo len : Nat),
      (st.groups.filter (fun g => g.isAllFree && decide (lo ≤ g.sc ∧ g.sc < lo + len))).length ≤ len := by
    intro lo len
    induction len with
    | zero =>
      have : st.groups.filter (fun g => g.isAllFree && decide (lo ≤ g.sc ∧ g.sc < lo + 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g _ h; simp at h; omega
      rw [this]; exact Nat.le_refl 0
    | succ n ih =>
      have hsplit := list_filter_disj2_len
        (fun g => g.isAllFree && decide (lo ≤ g.sc ∧ g.sc < lo + (n + 1)))
        (fun g => g.isAllFree && decide (lo ≤ g.sc ∧ g.sc < lo + n))
        (fun g => g.isAllFree && (g.sc == lo + n))
        st.groups fun g _ => by
          cases g.isAllFree <;> simp <;> constructor <;> omega
      rw [hsplit]
      have h1 := huniq_sc (lo + n)
      omega
  have h17 := hcount_range 7 17
  have h15 := hcount_range 24 15
  let pAF : GroupDesc → Bool := fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && g.isAllFree
  let pAF17 : GroupDesc → Bool := fun g => pAF g && decide (g.sc ≤ 23)
  let pAF15 : GroupDesc → Bool := fun g => pAF g && !decide (g.sc ≤ 23)
  have hdisj : ∀ g ∈ st.groups,
      (pAF g = true ↔ pAF17 g = true ∨ pAF15 g = true) ∧ ¬ (pAF17 g = true ∧ pAF15 g = true) :=
    fun g _ => by
      dsimp only [pAF17, pAF15]
      cases pAF g <;> cases decide (g.sc ≤ 23) <;> simp
  have hlen_split := list_filter_disj2_len pAF pAF17 pAF15 st.groups hdisj
  have hsum_split := list_filter_disj2_sum pAF pAF17 pAF15 GroupDesc.physBytes st.groups hdisj
  have hsub_17 : (st.groups.filter pAF17).length ≤ 17 := by
    refine Nat.le_trans (list_filter_sub_len_le _ _ st.groups fun g hg h => ?_) h17
    simp only [pAF17, pAF, Bool.and_eq_true, decide_eq_true_eq] at h
    have h7 := (hpool.all_free_ring g hg h.1.2).2.2.1
    simp [h.1.2, h7, show g.sc < 7 + 17 by omega]
  have hsub_15 : (st.groups.filter pAF15).length ≤ 15 := by
    refine Nat.le_trans (list_filter_sub_len_le _ _ st.groups fun g hg h => ?_) h15
    simp only [pAF15, pAF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    have h39 := (hpool.all_free_ring g hg h.1.2).2.2.2.1
    simp [h.1.2, show 24 ≤ g.sc by omega, show g.sc < 24 + 15 by omega]
  have hp17 : ((st.groups.filter pAF17).map GroupDesc.physBytes).sum ≤ 17 * 65536 := by
    have hle := list_map_sum_le_of_forall GroupDesc.physBytes (fun _ => 65536) (st.groups.filter pAF17)
      fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pAF17, pAF, Bool.and_eq_true, decide_eq_true_eq] at hg
        exact (hroot g hg.1 hg.2.1.1.1 hg.2.1.1.2).1 hg.2.2
    rw [list_map_const_sum] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 65536 hsub_17)
  have hp15 : ((st.groups.filter pAF15).map GroupDesc.physBytes).sum ≤ 15 * 1052672 := by
    have hle := list_map_sum_le_of_forall GroupDesc.physBytes (fun _ => 1052672) (st.groups.filter pAF15)
      fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pAF15, pAF, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not] at hg
        exact ((hroot g hg.1 hg.2.1.1.1 hg.2.1.1.2).2 (by omega)).1
    rw [list_map_const_sum] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 1052672 hsub_15)
  change (st.groups.filter pAF).length ≤ LIVE_ALL_FREE_MAX_GROUPS ∧
    ((st.groups.filter pAF).map GroupDesc.physBytes).sum ≤ LIVE_ALL_FREE_MAX_PHYS
  unfold LIVE_ALL_FREE_MAX_GROUPS LIVE_ALL_FREE_MAX_PHYS
  omega

private theorem req_sum_ge_min_of_pos {minReq : Nat} :
    ∀ (rs : List Nat), 1 ≤ rs.length → (∀ r ∈ rs, minReq ≤ r) → minReq ≤ rs.sum
  | [], hlen, _ => by simp at hlen
  | r :: _, _, h => by
    have hr := h r List.mem_cons_self
    simp only [List.sum_cons]; omega

/-- Master live-occupancy resource theorem: from `MallocngStateInv`, `PoolStructInv`,
    `RootGroupPhysBounded`, `SlottedMinReqOk`, and `mmap63_req_ge`, bounds `mappedGroupCount`,
    `st.groups.length`, `slottedRootPhysUsed + mmap63PhysUsed`, `heapPhysUsed`, and
    `heapSlotsUsed` purely in terms of `(allUserAllocIds st).length`, `liveUserAllocByteSum st`,
    and `st.metaAreas.length`! -/
theorem live_groups_resource_bounds {st : MallocngState}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hroot : ∀ g ∈ st.groups, RootGroupPhysBounded g)
    (hsl_req : ∀ g ∈ st.groups, SlottedMinReqOk g)
    (hmmap_ge : ∀ g ∈ st.groups, g.sc = MMAP_SC → ∀ req ∈ groupUserAllocReqs g, MMAP_THRESHOLD ≤ req) :
    let K := (allUserAllocIds st).length
    let B := liveUserAllocByteSum st
    mappedGroupCount st ≤ K + LIVE_ALL_FREE_MAX_GROUPS ∧
    (st.groups.filter (fun g => g.mapPages == 0)).length ≤ 6 * K ∧
    st.groups.length ≤ livePoolMaxGroups K ∧
    slottedRootPhysUsed st + mmap63PhysUsed st ≤
      LIVE_ALL_FREE_MAX_PHYS + livePoolBodyPhysBound K B ∧
    heapPhysUsed st ≤ 4096 * st.metaAreas.length +
      LIVE_ALL_FREE_MAX_PHYS + livePoolBodyPhysBound K B ∧
    heapSlotsUsed st ≤ 2 * st.metaAreas.length + 2 * K + 2 * LIVE_ALL_FREE_MAX_GROUPS := by
  dsimp only []
  let K_le23 := ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map GroupDesc.userAllocCount).sum
  let K_ge24 := ((st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))).map GroupDesc.userAllocCount).sum
  let K_mm   := ((st.groups.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.userAllocCount).sum
  let B_le23 := ((st.groups.filter (fun g => decide (g.sc ≤ 23))).map (fun g => (groupUserAllocReqs g).sum)).sum
  let B_ge24 := ((st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))).map (fun g => (groupUserAllocReqs g).sum)).sum
  let B_mm   := ((st.groups.filter (fun g => g.sc == MMAP_SC)).map (fun g => (groupUserAllocReqs g).sum)).sum
  have hgw := inv_group_wf hinv
  -- Partition `K` and `B` across the three disjoint size-class regimes (`≤ 23`, `24..47`, `MMAP_SC`).
  have hpart_sc : ∀ g ∈ st.groups,
      ((fun _ : GroupDesc => true) g = true ↔
        decide (g.sc ≤ 23) = true ∨ decide (24 ≤ g.sc ∧ g.sc < 48) = true ∨ (g.sc == MMAP_SC) = true) ∧
      ¬ (decide (g.sc ≤ 23) = true ∧ decide (24 ≤ g.sc ∧ g.sc < 48) = true) ∧
      ¬ (decide (g.sc ≤ 23) = true ∧ (g.sc == MMAP_SC) = true) ∧
      ¬ (decide (24 ≤ g.sc ∧ g.sc < 48) = true ∧ (g.sc == MMAP_SC) = true) := by
    intro g hg
    have hor := (hgw g hg).2.2.2.2.2.2.2.2.1
    simp only [decide_eq_true_eq, beq_iff_eq, true_iff]
    unfold MMAP_SC at *; omega
  have hK_eq : K_le23 + K_ge24 + K_mm = (allUserAllocIds st).length := by
    have hall_uac : (allUserAllocIds st).length = (st.groups.map GroupDesc.userAllocCount).sum := by
      unfold allUserAllocIds; rw [List.length_flatMap]
      congr 1; exact List.map_congr_left fun g _ => userAllocIds_length_eq_count g
    have hsp := list_filter_disj3_sum (fun _ => true)
      (fun g => decide (g.sc ≤ 23)) (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))
      (fun g => g.sc == MMAP_SC) GroupDesc.userAllocCount st.groups hpart_sc
    rw [list_filter_true] at hsp
    rw [hall_uac]; exact hsp.symm
  have hB_eq : B_le23 + B_ge24 + B_mm = liveUserAllocByteSum st := by
    unfold liveUserAllocByteSum
    have hsp := list_filter_disj3_sum (fun _ => true)
      (fun g => decide (g.sc ≤ 23)) (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))
      (fun g => g.sc == MMAP_SC) (fun g => (groupUserAllocReqs g).sum) st.groups hpart_sc
    rw [list_filter_true] at hsp
    exact hsp.symm
  -- Non-empty root counts & phys for `sc ≤ 23` and `24 ≤ sc < 48`.
  have hroot23_cnt := nonEmptyRootLe23_le_userAllocs hinv hpool
  have hnest_cnt := nestedGroups_le_six_mul_userAllocs hinv hpool
  obtain ⟨haf_cnt, haf_phys⟩ := allFreeSlotted_bounds hinv hpool hroot
  -- Every `24 ≤ g.sc < 48` group has `nestedSlotCount = 0`.
  have hno_nest_24 : ∀ g ∈ st.groups, 24 ≤ g.sc → g.sc < 48 → g.nestedSlotCount = 0 := by
    intro g hg h24 _
    rw [← groupNestedChildIds_length]
    cases h : groupNestedChildIds g with
    | nil => rfl
    | cons cgid _ =>
      have hmem : cgid ∈ groupNestedChildIds g := by rw [h]; exact List.mem_cons_self
      obtain ⟨cg, idx, _, hcg_mem, _, _, _, hcg_par, _, _, _⟩ :=
        nested_child_of_mem_groupNestedChildIds hinv hg hmem
      have hle23 := (hpool.nested_gid_lt cg hcg_mem g hg idx hcg_par).2
      omega
  -- Hence every non-empty `24 ≤ g.sc < 48` root group has `1 ≤ g.userAllocCount`.
  have hne24_uac : ∀ g ∈ st.groups, 24 ≤ g.sc → g.sc < 48 → g.isAllFree = false →
      1 ≤ g.userAllocCount := by
    intro g hg h24 h48 haf
    have hnf := nonFreeCount_pos_of_not_allFree (hgw g hg) haf
    rw [GroupDesc.nonFreeCount_eq_add, hno_nest_24 g hg h24 h48] at hnf
    omega
  let pR23 : GroupDesc → Bool := fun g => decide (g.sc ≤ 23) && decide (0 < g.mapPages) && !g.isAllFree
  let pR24 : GroupDesc → Bool := fun g => decide (24 ≤ g.sc ∧ g.sc < 48) && decide (0 < g.mapPages) && !g.isAllFree
  let pAF  : GroupDesc → Bool := fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && g.isAllFree
  have hroot24_cnt : (st.groups.filter pR24).length ≤ K_ge24 := by
    have hle1 : (st.groups.filter pR24).length ≤
        ((st.groups.filter pR24).map GroupDesc.userAllocCount).sum :=
      list_filter_length_le_sum _ _ fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pR24, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
        exact hne24_uac g hg.1 hg.2.1.1.1 hg.2.1.1.2 hg.2.2
    have hle2 := list_filter_sub_sum_le pR24 (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))
      GroupDesc.userAllocCount st.groups fun g _ h => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
    exact Nat.le_trans hle1 hle2
  -- Physical bounds on `pR23` and `pR24`.
  have hpR23 : ((st.groups.filter pR23).map GroupDesc.physBytes).sum ≤ 65536 * K_le23 := by
    have hle := list_map_sum_le_of_forall GroupDesc.physBytes (fun _ => 65536) (st.groups.filter pR23)
      fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pR23, Bool.and_eq_true, decide_eq_true_eq] at hg
        exact (hroot g hg.1 (by omega) hg.2.1.2).1 hg.2.1.1
    rw [list_map_const_sum] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 65536 hroot23_cnt)
  have hpR24_k : ((st.groups.filter pR24).map GroupDesc.physBytes).sum ≤ 1052672 * K_ge24 := by
    have hle := list_map_sum_le_of_forall GroupDesc.physBytes (fun _ => 1052672) (st.groups.filter pR24)
      fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pR24, Bool.and_eq_true, decide_eq_true_eq] at hg
        exact ((hroot g hg.1 hg.2.1.1.2 hg.2.1.2).2 hg.2.1.1.1).1
    rw [list_map_const_sum] at hle
    exact Nat.le_trans hle (Nat.mul_le_mul_left 1052672 hroot24_cnt)
  have hpR24_b : ((st.groups.filter pR24).map GroupDesc.physBytes).sum ≤ 50 * B_ge24 := by
    have hle := list_map_sum_le_of_forall GroupDesc.physBytes
      (fun g => 50 * (groupUserAllocReqs g).sum) (st.groups.filter pR24) fun g hg => by
        rw [List.mem_filter] at hg
        simp only [pR24, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg
        have hu1 := hne24_uac g hg.1 hg.2.1.1.1 hg.2.1.1.2 hg.2.2
        rw [userAllocCount_eq_reqs_length] at hu1
        have hmin_le : minSlottedReq g.sc ≤ (groupUserAllocReqs g).sum :=
          req_sum_ge_min_of_pos _ hu1 fun r hr => (hsl_req g hg.1 hg.2.1.1.2 r hr).1
        exact Nat.le_trans ((hroot g hg.1 hg.2.1.1.2 hg.2.1.2).2 hg.2.1.1.1).2
          (Nat.mul_le_mul_left 50 hmin_le)
    rw [list_map_mul_left_sum] at hle
    have hsub := list_filter_sub_sum_le pR24 (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))
      (fun g => (groupUserAllocReqs g).sum) st.groups fun g _ h =>
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
    exact Nat.le_trans hle (Nat.mul_le_mul_left 50 hsub)
  -- Partition `slottedMappedGroupCount` and `slottedRootPhysUsed` into `pAF`, `pR23`, `pR24`.
  have hpart_sl : ∀ g ∈ st.groups,
      ((decide (g.sc < 48) && decide (0 < g.mapPages)) = true ↔
        pAF g = true ∨ pR23 g = true ∨ pR24 g = true) ∧
      ¬ (pAF g = true ∧ pR23 g = true) ∧
      ¬ (pAF g = true ∧ pR24 g = true) ∧
      ¬ (pR23 g = true ∧ pR24 g = true) := by
    intro g _
    simp only [pAF, pR23, pR24, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    cases g.isAllFree <;> simp <;> omega
  have hsl_map_eq : slottedMappedGroupCount st =
      (st.groups.filter pAF).length + (st.groups.filter pR23).length + (st.groups.filter pR24).length := by
    unfold slottedMappedGroupCount
    exact list_filter_disj3_len _ pAF pR23 pR24 st.groups hpart_sl
  have hsl_phys_eq : slottedRootPhysUsed st =
      ((st.groups.filter pAF).map GroupDesc.physBytes).sum +
      ((st.groups.filter pR23).map GroupDesc.physBytes).sum +
      ((st.groups.filter pR24).map GroupDesc.physBytes).sum := by
    have hsl_phys_root : slottedRootPhysUsed st =
        ((st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).map GroupDesc.physBytes).sum := by
      unfold slottedRootPhysUsed
      have hsp := list_filter_disj2_sum (fun g => decide (g.sc < 48))
        (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))
        (fun g => decide (g.sc < 48) && (g.mapPages == 0)) GroupDesc.physBytes st.groups fun g _ => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; constructor <;> omega
      have hz : ((st.groups.filter (fun g => decide (g.sc < 48) && (g.mapPages == 0))).map GroupDesc.physBytes).sum = 0 := by
        have hle := list_map_sum_le_of_forall GroupDesc.physBytes (fun _ => 0)
          (st.groups.filter (fun g => decide (g.sc < 48) && (g.mapPages == 0))) fun g hg => by
            rw [List.mem_filter] at hg
            have hmp : g.mapPages = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hg.2).2
            simp [GroupDesc.physBytes, hmp]
        rw [list_map_const_sum] at hle; omega
      omega
    rw [hsl_phys_root]
    exact list_filter_disj3_sum _ pAF pR23 pR24 GroupDesc.physBytes st.groups hpart_sl
  -- `sc = 63` (`MMAP_SC`) count and physical memory.
  have hm63_cnt_eq : (st.groups.filter (fun g => g.sc == MMAP_SC)).length = K_mm := by
    obtain ⟨_, hcnt⟩ := mmap63_phys_and_count_le_live hinv hpool hmmap_ge
    rw [hcnt, ← mmap63UserAllocCount_eq_liveMmapCount]
    unfold mmap63UserAllocCount; rfl
  have hm63_phys_le : mmap63PhysUsed st ≤ B_mm + 8212 * K_mm := by
    obtain ⟨h1, _⟩ := mmap63_phys_and_count_le_live hinv hpool hmmap_ge
    have h2 : liveMmapCapSum st ≤ B_mm + 8212 * K_mm := by
      unfold liveMmapCapSum
      have hsub : ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
          (fun g => ((groupUserAllocReqs g).map pureMmapPhysCap).sum)).sum ≤
          ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
            (fun g => (groupUserAllocReqs g).sum + 8212 * g.userAllocCount)).sum := by
        refine list_map_sum_le_of_forall _ _ _ fun g _ => ?_
        rw [userAllocCount_eq_reqs_length]
        have hlin : ∀ rs : List Nat, (rs.map pureMmapPhysCap).sum ≤ rs.sum + 8212 * rs.length := by
          intro rs; induction rs with
          | nil => simp
          | cons r tl ihr =>
            have hr := pureMmapPhysCap_le_linear r
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
        exact hlin (groupUserAllocReqs g)
      rw [list_map_add_sum, list_map_mul_left_sum] at hsub
      exact hsub
    exact Nat.le_trans h1 h2
  -- Combine `mappedGroupCount`, `st.groups.length`, `heapPhysUsed`, `heapSlotsUsed`.
  obtain ⟨hp_part, hs_part⟩ := heapUsed_partition_of_inv hinv
  have hmp_eq : mappedGroupCount st =
      slottedMappedGroupCount st + (st.groups.filter (fun g => g.sc == MMAP_SC)).length := by
    unfold mappedGroupCount slottedMappedGroupCount
    exact list_filter_disj2_len (fun g => decide (0 < g.mapPages))
      (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))
      (fun g => g.sc == MMAP_SC) st.groups fun g hg => by
        have hor := (hgw g hg).2.2.2.2.2.2.2.2.1
        have hm63 : g.sc = MMAP_SC → 0 < g.mapPages := fun h63 => ((hgw g hg).2.2.2.2.2.2.2.2.2.1 h63).2.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        unfold MMAP_SC at *; constructor <;> omega
  have hglen_eq : st.groups.length =
      mappedGroupCount st + (st.groups.filter (fun g => g.mapPages == 0)).length := by
    unfold mappedGroupCount
    have hsp := list_filter_disj2_len (fun _ => true)
      (fun g => decide (0 < g.mapPages)) (fun g => g.mapPages == 0) st.groups fun g _ => by
        simp only [decide_eq_true_eq, beq_iff_eq, true_iff]
        constructor <;> omega
    rw [list_filter_true] at hsp
    exact hsp
  change ((st.groups.filter pAF).map GroupDesc.physBytes).sum ≤ LIVE_ALL_FREE_MAX_PHYS at haf_phys
  have hbody1 : slottedRootPhysUsed st + mmap63PhysUsed st ≤
      LIVE_ALL_FREE_MAX_PHYS + (1052672 * (allUserAllocIds st).length + liveUserAllocByteSum st) := by
    omega
  have hbody2 : slottedRootPhysUsed st + mmap63PhysUsed st ≤
      LIVE_ALL_FREE_MAX_PHYS + (65536 * (allUserAllocIds st).length + 50 * liveUserAllocByteSum st) := by
    omega
  have hbody : slottedRootPhysUsed st + mmap63PhysUsed st ≤
      LIVE_ALL_FREE_MAX_PHYS + livePoolBodyPhysBound (allUserAllocIds st).length (liveUserAllocByteSum st) := by
    unfold livePoolBodyPhysBound
    have hmin : slottedRootPhysUsed st + mmap63PhysUsed st - LIVE_ALL_FREE_MAX_PHYS ≤
        Nat.min (1052672 * (allUserAllocIds st).length + liveUserAllocByteSum st)
          (65536 * (allUserAllocIds st).length + 50 * liveUserAllocByteSum st) :=
      Nat.le_min.mpr ⟨by omega, by omega⟩
    omega
  have hs_part' : heapSlotsUsed st = 2 * st.metaAreas.length + 2 * mappedGroupCount st := by
    unfold slottedMappedGroupCount at hmp_eq
    omega
  change (st.groups.filter pAF).length ≤ LIVE_ALL_FREE_MAX_GROUPS at haf_cnt
  change (st.groups.filter pR23).length ≤ K_le23 at hroot23_cnt
  unfold livePoolMaxGroups
  refine ⟨by omega, by omega, by omega, hbody, by omega, by omega⟩

end VerifiedLibraries.Mallocng.Pure
