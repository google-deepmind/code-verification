/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure

/-!
# Pure B-Tree Insertion, Removal, Rebalancing, & Post-Order Destruction (`VerifiedLibraries.RustStd.Proofs.Pure.BTreeRemovePure`)

Completes the ISA-free pure algebra for Rust's `alloc::collections::btree` (`B = 6`):
1. `StrictOrder.bv16` (unsigned `BitVec 16` strict total order) and trichotomy helpers.
2. Sorted-list algebra (`IsStrictSorted` split/append/take/drop, `insertListSorted`,
   `removeListKey`) with exact `lookupList`, length, key-list, and sortedness theorems.
3. Complete invariant proofs (`HeightWf`, `LenWf`, `BTreeSorted`, `BTreeInv`, `size`) for
   `splitNodeAt`, `ascendInsert`, `stealFromRight`, `stealFromLeft`, `mergeNodes`, and
   `mergeTrackingChildEdge`.
4. Zipper unplugging (`BTreeZipFrame.unplugChild`, `BTreeZipper.plug_step`, `unplug_plug`,
   `sorted_plug`, `inv_plug`) and full pure `btreeInsert`, `btreeRebalanceStep`,
   `btreeRebalanceUp`, and `btreeRemoveLeafKv` with `_toList`, `_inv`, and `_size`.
5. Node-count accounting (`BTreeNode.nodeCount`, `BTreeRoot.nodeCount`, `BTreeZipper.nodeCount`)
   and post-order destruction state (`BTreeDyingState`, `dyingNext`) modeling
   `IntoIter::dying_next` and `drop_glue<BTreeSet<K>>` termination and deallocation.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.BTree

/-! ## 1. `StrictOrder.bv16` & Order Helpers -/

namespace StrictOrder

/-- Standard unsigned strict order on `BitVec 16`. -/
def bv16 : StrictOrder (BitVec 16) where
  cmp a b := compare a.toNat b.toNat
  cmp_refl := fun a => by simp [compare, compareOfLessAndEq]
  cmp_eq_iff := fun a b => by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [compare, compareOfLessAndEq] at h
      split at h
      · cases h
      · split at h
        · assumption
        · cases h
    · intro h; subst h; simp [compare, compareOfLessAndEq]
  cmp_antisymm := fun a b => by
    simp only [compare, compareOfLessAndEq]
    split <;> split <;> (try split) <;> (try split) <;> simp <;> omega
  cmp_trans_lt := fun a b c hab hbc => by
    simp only [compare, compareOfLessAndEq] at hab hbc ⊢
    split at hab
    · split at hbc
      · have hac : a.toNat < c.toNat := by omega
        simp [hac]
      · split at hbc <;> cases hbc
    · split at hab <;> cases hab

@[simp] theorem bv16_cmp (a b : BitVec 16) :
    StrictOrder.bv16.cmp a b = compare a.toNat b.toNat := by
  simp [bv16]

theorem bv16_lt_iff (a b : BitVec 16) :
    StrictOrder.bv16.lt a b ↔ a.toNat < b.toNat := by
  simp only [StrictOrder.lt, bv16_cmp, compare, compareOfLessAndEq]
  split
  · rename_i h; simp [h]
  · split <;> simp_all

theorem lt_or_eq_or_gt {K : Type} (ord : StrictOrder K) (a b : K) :
    ord.lt a b ∨ a = b ∨ ord.lt b a := by
  cases h : ord.cmp a b with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl ((ord.cmp_eq_iff a b).mp h))
  | gt => exact Or.inr (Or.inr ((ord.gt_iff_lt a b).mp h))

end StrictOrder

/-! ## 2. Strictly Sorted List Algebra, `insertListSorted`, & `removeListKey` -/

theorem isStrictSorted_nil {K : Type} (ord : StrictOrder K) :
    IsStrictSorted ord ([] : List K) :=
  List.Pairwise.nil

theorem isStrictSorted_singleton {K : Type} (ord : StrictOrder K) (k : K) :
    IsStrictSorted ord [k] :=
  List.pairwise_singleton _ _

theorem isStrictSorted_cons_iff {K : Type} (ord : StrictOrder K) (k : K) (ks : List K) :
    IsStrictSorted ord (k :: ks) ↔ (∀ x ∈ ks, ord.lt k x) ∧ IsStrictSorted ord ks :=
  List.pairwise_cons

theorem listStrictSorted_split {K : Type} (ord : StrictOrder K) (xs ys : List K) :
    IsStrictSorted ord (xs ++ ys) ↔
      IsStrictSorted ord xs ∧ IsStrictSorted ord ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, ord.lt x y :=
  List.pairwise_append

theorem listStrictSorted_append_cons {K : Type} (ord : StrictOrder K)
    (xs : List K) (k : K) (ys : List K) :
    IsStrictSorted ord (xs ++ k :: ys) ↔
      IsStrictSorted ord xs ∧ IsStrictSorted ord ys ∧
        (∀ x ∈ xs, ord.lt x k) ∧ (∀ y ∈ ys, ord.lt k y) := by
  rw [listStrictSorted_split, isStrictSorted_cons_iff]
  constructor
  · rintro ⟨hxs, ⟨hky, hys⟩, hxy⟩
    exact ⟨hxs, hys, fun x hx => hxy x hx k (List.mem_cons_self ..), hky⟩
  · rintro ⟨hxs, hys, hxk, hky⟩
    refine ⟨hxs, ⟨hky, hys⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxk x hx
    · exact ord.lt_trans (hxk x hx) (hky y hy')

theorem listStrictSorted_take {K : Type} (ord : StrictOrder K) {ks : List K}
    (h : IsStrictSorted ord ks) (n : Nat) :
    IsStrictSorted ord (ks.take n) :=
  h.sublist (List.take_sublist n ks)

theorem listStrictSorted_drop {K : Type} (ord : StrictOrder K) {ks : List K}
    (h : IsStrictSorted ord ks) (n : Nat) :
    IsStrictSorted ord (ks.drop n) :=
  h.sublist (List.drop_sublist n ks)

theorem listStrictSorted_replace_mid {K : Type} (ord : StrictOrder K)
    {ls mid mid' rs : List K}
    (h : IsStrictSorted ord (ls ++ mid ++ rs))
    (hmid' : IsStrictSorted ord mid')
    (hlt : ∀ x ∈ ls, ∀ y ∈ mid', ord.lt x y)
    (hgt : ∀ x ∈ mid', ∀ y ∈ rs, ord.lt x y) :
    IsStrictSorted ord (ls ++ mid' ++ rs) := by
  rw [listStrictSorted_split] at h ⊢
  rcases h with ⟨h1, hrs, h1r⟩
  rw [listStrictSorted_split] at h1 ⊢
  rcases h1 with ⟨hls, _, _⟩
  refine ⟨⟨hls, hmid', hlt⟩, hrs, ?_⟩
  intro x hx y hy
  rcases List.mem_append.mp hx with hxl | hxm
  · exact h1r x (List.mem_append_left _ hxl) y hy
  · exact hgt x hxm y hy

/-- Insert `(k, v)` into a strictly sorted association list, replacing an existing value for `k`. -/
@[expose] def insertListSorted {K V : Type} (ord : StrictOrder K) :
    List (K × V) → K → V → List (K × V)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      match ord.cmp k k' with
      | .lt => (k, v) :: (k', v') :: rest
      | .eq => (k, v) :: rest
      | .gt => (k', v') :: insertListSorted ord rest k v

theorem insertListSorted_mem_fst {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) (v : V) (x : K) :
    x ∈ (insertListSorted ord xs k v).map Prod.fst ↔ x = k ∨ x ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [insertListSorted]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [insertListSorted]
      cases hcmp : ord.cmp k k' with
      | lt => simp [List.mem_cons]
      | eq =>
          have hkk : k = k' := (ord.cmp_eq_iff k k').mp hcmp
          subst hkk; simp [List.mem_cons]
      | gt =>
          simp only [List.map_cons, List.mem_cons, ih]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

theorem insertListSorted_sorted {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst)) (k : K) (v : V) :
    IsStrictSorted ord ((insertListSorted ord xs k v).map Prod.fst) := by
  induction xs with
  | nil => exact isStrictSorted_singleton ord k
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rw [List.map_cons, isStrictSorted_cons_iff] at hsort
      rcases hsort with ⟨hk'tl, htl⟩
      simp only [insertListSorted]
      cases hcmp : ord.cmp k k' with
      | lt =>
          rw [List.map_cons, List.map_cons, isStrictSorted_cons_iff, isStrictSorted_cons_iff]
          refine ⟨?_, hk'tl, htl⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hcmp
          · exact ord.lt_trans hcmp (hk'tl x hx')
      | eq =>
          have hkk : k = k' := (ord.cmp_eq_iff k k').mp hcmp
          subst hkk
          rw [List.map_cons, isStrictSorted_cons_iff]
          exact ⟨hk'tl, htl⟩
      | gt =>
          have hgt : ord.lt k' k := (ord.gt_iff_lt k k').mp hcmp
          rw [List.map_cons, isStrictSorted_cons_iff]
          refine ⟨?_, ih htl⟩
          intro x hx
          rcases (insertListSorted_mem_fst ord tl k v x).mp hx with rfl | hx'
          · exact hgt
          · exact hk'tl x hx'

theorem lookupList_insertListSorted_self {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) (v : V) :
    lookupList ord (insertListSorted ord xs k v) k = some v := by
  induction xs with
  | nil => simp [insertListSorted, lookupList, ord.cmp_refl]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [insertListSorted]
      cases hcmp : ord.cmp k k' with
      | lt => simp [lookupList, ord.cmp_refl]
      | eq => simp [lookupList, ord.cmp_refl]
      | gt => simp [lookupList, hcmp, ih]

theorem lookupList_insertListSorted_ne {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) {k k2 : K} (v : V) (hne : k2 ≠ k) :
    lookupList ord (insertListSorted ord xs k v) k2 = lookupList ord xs k2 := by
  have hcmp2 : ord.cmp k2 k ≠ .eq := fun h => hne ((ord.cmp_eq_iff k2 k).mp h)
  induction xs with
  | nil => simp [insertListSorted, lookupList, hcmp2]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [insertListSorted]
      cases hcmp : ord.cmp k k' with
      | lt => simp [lookupList, hcmp2]
      | eq =>
          have hkk : k = k' := (ord.cmp_eq_iff k k').mp hcmp
          subst hkk; simp [lookupList, hcmp2]
      | gt =>
          simp only [lookupList]
          split
          · rfl
          · exact ih

theorem insertListSorted_length {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst)) (k : K) (v : V) :
    (insertListSorted ord xs k v).length =
      if (lookupList ord xs k).isSome then xs.length else xs.length + 1 := by
  induction xs with
  | nil => simp [insertListSorted, lookupList]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rw [List.map_cons, isStrictSorted_cons_iff] at hsort
      rcases hsort with ⟨hk'tl, htl⟩
      cases hcmp : ord.cmp k k' with
      | lt =>
          have hnone : lookupList ord tl k = none :=
            lookupList_none_of_all_gt ord (fun p hp =>
              ord.lt_trans hcmp (hk'tl p.1 (List.mem_map_of_mem hp)))
          simp [insertListSorted, lookupList, hcmp, hnone]
      | eq => simp [insertListSorted, lookupList, hcmp]
      | gt =>
          simp only [insertListSorted, lookupList, hcmp, reduceCtorEq, ↓reduceIte, List.length_cons]
          rw [ih htl]
          split <;> rfl

theorem insertListSorted_map_fst_of_some {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst))
    {k : K} {vOld : V} (v : V) (hget : lookupList ord xs k = some vOld) :
    (insertListSorted ord xs k v).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => cases hget
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rw [List.map_cons, isStrictSorted_cons_iff] at hsort
      rcases hsort with ⟨hk'tl, htl⟩
      simp only [lookupList] at hget
      cases hcmp : ord.cmp k k' with
      | lt =>
          simp only [hcmp, reduceCtorEq, ↓reduceIte] at hget
          have hnone : lookupList ord tl k = none :=
            lookupList_none_of_all_gt ord (fun p hp =>
              ord.lt_trans hcmp (hk'tl p.1 (List.mem_map_of_mem hp)))
          rw [hnone] at hget; cases hget
      | eq =>
          have hkk : k = k' := (ord.cmp_eq_iff k k').mp hcmp
          subst hkk; simp [insertListSorted, hcmp]
      | gt =>
          simp only [hcmp, reduceCtorEq, ↓reduceIte] at hget
          simp [insertListSorted, hcmp, ih htl hget]

theorem insertListSorted_map_fst {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) (v1 v2 : V) :
    (insertListSorted ord xs k v1).map Prod.fst = (insertListSorted ord xs k v2).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [insertListSorted]
      cases ord.cmp k k' <;> simp [ih]

theorem insertListSorted_eq_append_of_lt {K V : Type} (ord : StrictOrder K)
    {xs ys : List (K × V)} {k : K} (v : V) (hlt : ∀ p ∈ xs, ord.lt p.1 k) :
    insertListSorted ord (xs ++ ys) k v = xs ++ insertListSorted ord ys k v := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      have hk' : ord.lt k' k := hlt (k', v') (List.mem_cons_self ..)
      have hgt : ord.cmp k k' = .gt := (ord.gt_iff_lt k k').mpr hk'
      simp only [List.cons_append, insertListSorted, hgt]
      rw [ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp))]

theorem insertListSorted_eq_cons_of_gt {K V : Type} (ord : StrictOrder K)
    {ys : List (K × V)} {k : K} (v : V) (hgt : ∀ p ∈ ys, ord.lt k p.1) :
    insertListSorted ord ys k v = (k, v) :: ys := by
  cases ys with
  | nil => rfl
  | cons hd tl =>
      rcases hd with ⟨k', v'⟩
      have hlt : ord.lt k k' := hgt (k', v') (List.mem_cons_self ..)
      simp only [insertListSorted, StrictOrder.lt] at hlt ⊢
      rw [hlt]

/-- Remove the entry with key `k` from an association list (if present). -/
@[expose] def removeListKey {K V : Type} (ord : StrictOrder K) :
    List (K × V) → K → List (K × V)
  | [], _ => []
  | (k', v') :: rest, k =>
      if ord.cmp k k' = .eq then rest else (k', v') :: removeListKey ord rest k

theorem removeListKey_sublist {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) :
    List.Sublist (removeListKey ord xs k) xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [removeListKey]
      split
      · exact List.sublist_cons_self _ _
      · exact List.Sublist.cons_cons _ ih

theorem removeListKey_sorted {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst)) (k : K) :
    IsStrictSorted ord ((removeListKey ord xs k).map Prod.fst) :=
  hsort.sublist ((removeListKey_sublist ord xs k).map Prod.fst)

theorem removeListKey_length {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) (k : K) :
    (removeListKey ord xs k).length =
      if (lookupList ord xs k).isSome then xs.length - 1 else xs.length := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [removeListKey, lookupList]
      split
      · simp
      · simp only [List.length_cons]
        rw [ih]
        cases h : lookupList ord tl k with
        | none => simp
        | some v =>
            have hpos : 0 < tl.length := by
              cases tl with
              | nil => cases h
              | cons _ _ => simp
            simp; omega

theorem lookupList_removeListKey_self {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst)) (k : K) :
    lookupList ord (removeListKey ord xs k) k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      rw [List.map_cons, isStrictSorted_cons_iff] at hsort
      rcases hsort with ⟨hk'tl, htl⟩
      simp only [removeListKey]
      split
      · rename_i heq
        have hkk : k = k' := (ord.cmp_eq_iff k k').mp heq
        subst hkk
        exact lookupList_none_of_all_gt ord (fun p hp => hk'tl p.1 (List.mem_map_of_mem hp))
      · rename_i hne
        simp only [lookupList, hne, ↓reduceIte]
        exact ih htl

theorem lookupList_removeListKey_ne {K V : Type} (ord : StrictOrder K)
    (xs : List (K × V)) {k k2 : K} (hne : k2 ≠ k) :
    lookupList ord (removeListKey ord xs k) k2 = lookupList ord xs k2 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [removeListKey]
      split
      · rename_i heq
        have hkk : k = k' := (ord.cmp_eq_iff k k').mp heq
        subst hkk
        have hcmp : ord.cmp k2 k ≠ .eq := fun h => hne ((ord.cmp_eq_iff k2 k).mp h)
        simp [lookupList, hcmp]
      · simp only [lookupList]
        split
        · rfl
        · exact ih

theorem removeListKey_eq_self_of_none {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} {k : K} (hnone : lookupList ord xs k = none) :
    removeListKey ord xs k = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [lookupList] at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        simp only [removeListKey, hne, ↓reduceIte]
        rw [ih hnone]

theorem removeListKey_append_of_none_left {K V : Type} (ord : StrictOrder K)
    {xs ys : List (K × V)} {k : K} (hnone : lookupList ord xs k = none) :
    removeListKey ord (xs ++ ys) k = xs ++ removeListKey ord ys k := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [lookupList] at hnone
      split at hnone
      · cases hnone
      · rename_i hne
        simp only [List.cons_append, removeListKey, hne, ↓reduceIte]
        rw [ih hnone]

theorem removeListKey_append_of_some_left {K V : Type} (ord : StrictOrder K)
    {xs ys : List (K × V)} {k : K} {v : V} (hsome : lookupList ord xs k = some v) :
    removeListKey ord (xs ++ ys) k = removeListKey ord xs k ++ ys := by
  induction xs with
  | nil => cases hsome
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [lookupList] at hsome
      split at hsome
      · rename_i heq
        simp [removeListKey, heq]
      · rename_i hne
        simp only [List.cons_append, removeListKey, hne, ↓reduceIte]
        rw [ih hsome]

private theorem eraseIdx_eq_take_append_drop_succ {α : Type} :
    ∀ (xs : List α) (idx : Nat), xs.eraseIdx idx = xs.take idx ++ xs.drop (idx + 1)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | x :: xs, idx + 1 => by
      simp [List.eraseIdx_cons_succ, eraseIdx_eq_take_append_drop_succ xs idx]

theorem removeListKey_eraseIdx {K V : Type} (ord : StrictOrder K)
    {xs : List (K × V)} (hsort : IsStrictSorted ord (xs.map Prod.fst))
    {idx : Nat} {k : K} {v : V} (hget : xs[idx]? = some (k, v)) :
    removeListKey ord xs k = xs.eraseIdx idx := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, heq⟩
  have hsplit : xs = xs.take idx ++ (k, v) :: xs.drop (idx + 1) := by
    have h1 := List.take_append_drop idx xs
    rw [List.drop_eq_getElem_cons hlt, heq] at h1
    exact h1.symm
  rw [eraseIdx_eq_take_append_drop_succ]
  have hsort' := hsort
  rw [hsplit, List.map_append, List.map_cons, listStrictSorted_append_cons] at hsort'
  have hnone : lookupList ord (xs.take idx) k = none :=
    lookupList_none_of_all_lt ord (fun p hp => hsort'.2.2.1 p.1 (List.mem_map_of_mem hp))
  calc removeListKey ord xs k
      = removeListKey ord (xs.take idx ++ (k, v) :: xs.drop (idx + 1)) k := by rw [← hsplit]
    _ = xs.take idx ++ removeListKey ord ((k, v) :: xs.drop (idx + 1)) k :=
        removeListKey_append_of_none_left ord hnone
    _ = xs.take idx ++ xs.drop (idx + 1) := by simp [removeListKey, ord.cmp_refl]

/-! ## 3. Complete Invariants for `splitNodeAt`, `ascendInsert`, `stealFromRight`, `stealFromLeft`, `mergeNodes`, & `mergeTrackingChildEdge` -/

/-- Children structural occupancy predicate (without restricting the node's own entry count),
    used for underfull or temporarily overfull nodes during rebalancing and splits. -/
def BTreeChildrenLenWf {K V : Type} : BTreeNode K V → Prop
  | .leaf _ => True
  | .internal es cs => cs.length = es.length + 1 ∧ ∀ c ∈ cs, BTreeLenWf false c

@[simp] theorem btreeChildrenLenWf_leaf {K V : Type} (es : List (K × V)) :
    BTreeChildrenLenWf (.leaf es) = True := by
  simp [BTreeChildrenLenWf]

@[simp] theorem btreeChildrenLenWf_internal {K V : Type} (es : List (K × V))
    (cs : List (BTreeNode K V)) :
    BTreeChildrenLenWf (.internal es cs) =
      (cs.length = es.length + 1 ∧ ∀ c ∈ cs, BTreeLenWf false c) := by
  simp [BTreeChildrenLenWf]

theorem btreeChildrenLenWf_of_lenWf {K V : Type} {isRoot : Bool} {t : BTreeNode K V}
    (hwf : BTreeLenWf isRoot t) : BTreeChildrenLenWf t := by
  cases t with
  | leaf _ => simp
  | internal es cs =>
      rw [btreeLenWf_internal_iff] at hwf
      rw [btreeChildrenLenWf_internal]
      exact ⟨hwf.2.2.1, hwf.2.2.2⟩

theorem btreeChildrenLenWf_cs_len {K V : Type} {t : BTreeNode K V} :
    BTreeChildrenLenWf t →
    match t with | .leaf _ => True | .internal es cs => cs.length = es.length + 1 := by
  cases t with
  | leaf _ => intro _; trivial
  | internal _ _ => intro hwf; rw [btreeChildrenLenWf_internal] at hwf; exact hwf.1

/-- Any leaf has height `0` under `BTreeHeightWf` (derived purely from `BTreePure`'s public API). -/
theorem btreeHeightWf_leaf {K V : Type} :
    ∀ (es : List (K × V)), BTreeHeightWf 0 (.leaf es)
  | [] => BTreeHeightWf_init
  | e :: rest =>
      mergeNodes_heightWf (left := .leaf []) (sep := e) (right := .leaf rest) rfl
        BTreeHeightWf_init (btreeHeightWf_leaf rest)

/-- `BTreeHeightWf h (.leaf es)` is independent of the leaf's entry list. -/
theorem btreeHeightWf_leaf_of_leaf {K V : Type} {h : Nat} {es1 : List (K × V)}
    (hh : BTreeHeightWf h (.leaf es1)) : ∀ es2 : List (K × V), BTreeHeightWf h (.leaf es2) := by
  have hNil : BTreeHeightWf h (.leaf ([] : List (K × V))) := by
    cases es1 with
    | nil => exact hh
    | cons e rest =>
        exact (splitNodeAt_heightWf (mid := 0) (t := .leaf (e :: rest))
          (left := .leaf []) (sep := e) (right := .leaf rest) rfl hh).1
  intro es2
  induction es2 with
  | nil => exact hNil
  | cons e rest ih =>
      exact mergeNodes_heightWf (left := .leaf []) (sep := e) (right := .leaf rest) rfl hNil ih

/-- Transparent uniform-height predicate matching `BTreeHeightWf`, exposing leaf/zero inversion. -/
def BTreeExactHeight {K V : Type} : Nat → BTreeNode K V → Prop
  | 0, .leaf _ => True
  | 0, .internal _ _ => False
  | _ + 1, .leaf _ => False
  | h + 1, .internal _ cs => ∀ c ∈ cs, BTreeExactHeight h c

theorem BTreeExactHeight.toBTreeHeightWf {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V}, BTreeExactHeight h t → BTreeHeightWf h t
  | 0, .leaf es, _ => btreeHeightWf_leaf es
  | 0, .internal _ _, hh => by simp [BTreeExactHeight] at hh
  | _ + 1, .leaf _, hh => by simp [BTreeExactHeight] at hh
  | h + 1, .internal es cs, hh => by
      simp only [BTreeExactHeight] at hh
      exact (btreeHeightWf_internal_iff h es cs).mpr (fun c hc => (hh c hc).toBTreeHeightWf)

/-- Transparent exact-height predicate on a `BTreeZipFrame`. -/
def BTreeZipFrame.ExactHeight {K V : Type} (childH : Nat) (f : BTreeZipFrame K V) : Prop :=
  (∀ c ∈ f.leftChildren, BTreeExactHeight childH c) ∧
  (∀ c ∈ f.rightChildren, BTreeExactHeight childH c)

theorem BTreeZipFrame.ExactHeight.toHeightWf {K V : Type} {childH : Nat} {f : BTreeZipFrame K V}
    (hf : f.ExactHeight childH) : f.HeightWf childH :=
  ⟨fun c hc => (hf.1 c hc).toBTreeHeightWf, fun c hc => (hf.2 c hc).toBTreeHeightWf⟩

/-- Transparent exact-height predicate on a `BTreeZipper`. -/
def BTreeZipper.ExactHeight {K V : Type} : Nat → BTreeZipper K V → Prop
  | _, [] => True
  | childH, f :: rest => f.ExactHeight childH ∧ BTreeZipper.ExactHeight (childH + 1) rest

theorem BTreeZipper.ExactHeight.toHeightWf {K V : Type} :
    ∀ {childH : Nat} {z : BTreeZipper K V}, z.ExactHeight childH → z.HeightWf childH
  | _, [], _ => trivial
  | _, _ :: _, ⟨hf, hr⟩ => ⟨hf.toHeightWf, hr.toHeightWf⟩

/-- Transparent exact-height predicate on a `BTreeRoot`. -/
def BTreeRootExactHeight {K V : Type} : BTreeRoot K V → Prop
  | .empty => True
  | .root h t => BTreeExactHeight h t

/-- `splitNodeAt` preserves strict sortedness and separates left/right keys around `sep`. -/
theorem splitNodeAt_sorted {K V : Type} (ord : StrictOrder K) {mid : Nat}
    {t left right : BTreeNode K V} {sep : K × V}
    (hsplit : splitNodeAt mid t = some (left, sep, right))
    (hcs : match t with | .leaf _ => True | .internal es cs => cs.length = es.length + 1)
    (hsort : BTreeSorted ord t) :
    BTreeSorted ord left ∧ BTreeSorted ord right ∧
      (∀ p ∈ left.toList, ord.lt p.1 sep.1) ∧ (∀ p ∈ right.toList, ord.lt sep.1 p.1) := by
  have htl := splitNodeAt_toList hsplit hcs
  unfold BTreeSorted at hsort ⊢
  rw [← htl, List.map_append, List.map_cons, listStrictSorted_append_cons] at hsort
  refine ⟨hsort.1, hsort.2.1, fun p hp => hsort.2.2.1 p.1 (List.mem_map_of_mem hp),
    fun p hp => hsort.2.2.2 p.1 (List.mem_map_of_mem hp)⟩

theorem splitNodeAt_size {K V : Type} {mid : Nat} {t left right : BTreeNode K V} {sep : K × V}
    (hsplit : splitNodeAt mid t = some (left, sep, right))
    (hcs : match t with | .leaf _ => True | .internal es cs => cs.length = es.length + 1) :
    left.size + 1 + right.size = t.size := by
  have htl := splitNodeAt_toList hsplit hcs
  have hlen := congrArg List.length htl
  simp only [BTreeNode.size, List.length_append, List.length_cons] at hlen ⊢
  omega

/-- Splitting a full (`BTREE_CAPACITY = 11`) node at `BTREE_MIN_LEN = 5` preserves `BTreeInv`. -/
theorem splitNodeAt_inv {K V : Type} (ord : StrictOrder K) {isRoot : Bool} {h : Nat}
    {t left right : BTreeNode K V} {sep : K × V}
    (hfull : t.entries.length = BTREE_CAPACITY)
    (hinv : BTreeInv ord isRoot h t)
    (hsplit : splitNodeAt BTREE_MIN_LEN t = some (left, sep, right)) :
    BTreeInv ord false h left ∧ BTreeInv ord false h right ∧
      (∀ p ∈ left.toList, ord.lt p.1 sep.1) ∧ (∀ p ∈ right.toList, ord.lt sep.1 p.1) := by
  have hlen := splitNodeAt_full_lenWf hfull hinv.1 hsplit
  have hht := splitNodeAt_heightWf hsplit hinv.2.1
  have hst := splitNodeAt_sorted ord hsplit (by
    cases t with
    | leaf _ => trivial
    | internal _ _ => exact ((btreeLenWf_internal_iff ..).mp hinv.1).2.2.1) hinv.2.2
  exact ⟨⟨hlen.1, hht.1, hst.1⟩, ⟨hlen.2, hht.2, hst.2.1⟩, hst.2.2.1, hst.2.2.2⟩

/-- Splitting a temporarily overfull (`BTREE_CAPACITY + 1 = 12`) node at `BTREE_MIN_LEN = 5`
    yields two valid non-root halves (`len = 5` and `len = 6`). -/
theorem splitNodeAt_overflow_lenWf {K V : Type} {t left right : BTreeNode K V} {sep : K × V}
    (hover : t.entries.length = BTREE_CAPACITY + 1)
    (hch : BTreeChildrenLenWf t)
    (hsplit : splitNodeAt BTREE_MIN_LEN t = some (left, sep, right)) :
    BTreeLenWf false left ∧ BTreeLenWf false right := by
  have hcap : BTREE_CAPACITY = 11 := rfl
  have hmin : BTREE_MIN_LEN = 5 := rfl
  cases t with
  | leaf es =>
      simp only [BTreeNode.entries] at hover
      simp only [splitNodeAt] at hsplit
      cases hget : es[BTREE_MIN_LEN]? with
      | none => have := List.getElem?_eq_none_iff.mp hget; omega
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          simp only [btreeLenWf_leaf_iff, Bool.false_eq_true, ↓reduceIte, List.length_take,
            List.length_drop]
          omega
  | internal es cs =>
      simp only [BTreeNode.entries] at hover
      simp only [btreeChildrenLenWf_internal] at hch
      simp only [splitNodeAt] at hsplit
      cases hget : es[BTREE_MIN_LEN]? with
      | none => have := List.getElem?_eq_none_iff.mp hget; omega
      | some s =>
          rw [hget] at hsplit
          simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rcases hsplit with ⟨rfl, rfl, rfl⟩
          refine ⟨(btreeLenWf_internal_iff ..).mpr ?_, (btreeLenWf_internal_iff ..).mpr ?_⟩
          · refine ⟨by simp [List.length_take]; omega, by simp [List.length_take]; omega,
              by simp [List.length_take]; omega, fun c hc => hch.2 c (List.mem_of_mem_take hc)⟩
          · refine ⟨by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
              by simp [List.length_drop]; omega, fun c hc => hch.2 c (List.mem_of_mem_drop hc)⟩

theorem ascendInsert_heightWf {K V : Type} :
    ∀ (z : BTreeZipper K V) (childH : Nat) (left : BTreeNode K V) (sep : K × V)
      (right : BTreeNode K V),
      BTreeZipper.HeightWf childH z →
      BTreeHeightWf childH left → BTreeHeightWf childH right →
      BTreeHeightWf (childH + z.length + (ascendInsert z left sep right).1)
        (ascendInsert z left sep right).2
  | [], childH, left, sep, right, _, hl, hr => by
      simp only [ascendInsert, List.length_nil, Nat.add_zero]
      rw [btreeHeightWf_internal_iff]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  | f :: rest, childH, left, sep, right, ⟨hf, hrest⟩, hl, hr => by
      have hnodeH : BTreeHeightWf (childH + 1)
          (.internal (f.leftEntries ++ sep :: f.rightEntries)
            (f.leftChildren ++ left :: right :: f.rightChildren)) := by
        rw [btreeHeightWf_internal_iff]
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hf.1 c h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hl
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hr
            · exact hf.2 c h4
      simp only [ascendInsert]
      split
      · have h1 := BTreeZipper.heightWf_plug rest (childH + 1) _ hrest hnodeH
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
      · cases hsp : splitNodeAt BTREE_MIN_LEN
            (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
              (f.leftChildren ++ left :: right :: f.rightChildren)) with
        | none =>
            have h1 := BTreeZipper.heightWf_plug rest (childH + 1) _ hrest hnodeH
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
        | some tri =>
            rcases tri with ⟨pLeft, pSep, pRight⟩
            have hspH := splitNodeAt_heightWf hsp hnodeH
            have ih := ascendInsert_heightWf rest (childH + 1) pLeft pSep pRight hrest
              hspH.1 hspH.2
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem ascendInsert_lenWf {K V : Type} :
    ∀ (z : BTreeZipper K V) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V),
      BTreeZipper.LenWf z →
      BTreeLenWf false left → BTreeLenWf false right →
      BTreeLenWf true (ascendInsert z left sep right).2
  | [], left, sep, right, _, hl, hr => by
      simp only [ascendInsert]
      rw [btreeLenWf_internal_iff]
      refine ⟨by simp, by simp [BTREE_CAPACITY, BTREE_B], rfl, ?_⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
  | f :: rest, left, sep, right, hz, hl, hr => by
      have hfRoot : f.LenWf rest.isEmpty ∧ BTreeZipper.LenWf rest := by
        cases rest with
        | nil => exact ⟨hz, trivial⟩
        | cons _ _ => exact ⟨hz.1, hz.2⟩
      rcases hfRoot with ⟨hf, hrest⟩
      have hchWf : BTreeChildrenLenWf
          (.internal (f.leftEntries ++ sep :: f.rightEntries)
            (f.leftChildren ++ left :: right :: f.rightChildren)) := by
        rw [btreeChildrenLenWf_internal]
        refine ⟨by simp [hf.2.2.1, hf.2.2.2.1]; omega, ?_⟩
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hf.2.2.2.2.1 c h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hl
          · rcases List.mem_cons.mp h3 with rfl | h4
            · exact hr
            · exact hf.2.2.2.2.2 c h4
      simp only [ascendInsert]
      split
      · rename_i hle
        refine BTreeZipper.lenWf_plug rest _ hrest ?_
        have hmin : if rest.isEmpty then 1 ≤ (f.leftEntries ++ sep :: f.rightEntries).length
            else BTREE_MIN_LEN ≤ (f.leftEntries ++ sep :: f.rightEntries).length := by
          have h1 := hf.1
          simp only [BTreeZipFrame.totalEntries] at h1
          cases hre : rest.isEmpty <;> simp only [hre, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;>
            simp only [List.length_append, List.length_cons] <;> omega
        rw [btreeChildrenLenWf_internal] at hchWf
        cases hre : rest.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [btreeLenWf_internal_iff]
          rw [hre] at hmin; simp only [Bool.false_eq_true, ↓reduceIte] at hmin
          exact ⟨hmin, hle, hchWf.1, hchWf.2⟩
        · simp only [↓reduceIte]
          rw [btreeLenWf_internal_iff]
          rw [hre] at hmin; simp only [↓reduceIte] at hmin
          exact ⟨hmin, hle, hchWf.1, hchWf.2⟩
      · rename_i hgt
        have hover : (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
            (f.leftChildren ++ left :: right :: f.rightChildren)).entries.length =
            BTREE_CAPACITY + 1 := by
          have h2 := hf.2.1
          simp only [BTreeZipFrame.totalEntries] at h2
          simp only [BTreeNode.entries, List.length_append, List.length_cons] at hgt ⊢
          omega
        cases hsp : splitNodeAt BTREE_MIN_LEN
            (BTreeNode.internal (f.leftEntries ++ sep :: f.rightEntries)
              (f.leftChildren ++ left :: right :: f.rightChildren)) with
        | none =>
            exfalso
            simp only [splitNodeAt] at hsp
            cases hget : (f.leftEntries ++ sep :: f.rightEntries)[BTREE_MIN_LEN]? with
            | none =>
                have hle := List.getElem?_eq_none_iff.mp hget
                simp only [BTreeNode.entries] at hover
                have hcap : BTREE_CAPACITY = 11 := rfl
                have hmin : BTREE_MIN_LEN = 5 := rfl
                omega
            | some _ => rw [hget] at hsp; cases hsp
        | some tri =>
            rcases tri with ⟨pLeft, pSep, pRight⟩
            have hspL := splitNodeAt_overflow_lenWf hover hchWf hsp
            exact ascendInsert_lenWf rest pLeft pSep pRight hrest hspL.1 hspL.2

theorem ascendInsert_sorted {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {left right : BTreeNode K V} {sep : K × V}
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length ∧
              f.rightChildren.length = f.rightEntries.length)
    (hsort : IsStrictSorted ord
      ((BTreeZipper.leftToList z ++ left.toList ++ sep :: right.toList ++
        BTreeZipper.rightToList z).map Prod.fst)) :
    BTreeSorted ord (ascendInsert z left sep right).2 := by
  unfold BTreeSorted
  rw [ascendInsert_toList z left sep right hlen]
  exact hsort

theorem ascendInsert_size {K V : Type}
    (z : BTreeZipper K V) (left : BTreeNode K V) (sep : K × V) (right : BTreeNode K V)
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length ∧
              f.rightChildren.length = f.rightEntries.length) :
    (ascendInsert z left sep right).2.size =
      BTreeZipper.outerSize z + left.size + 1 + right.size := by
  simp only [BTreeNode.size, BTreeZipper.outerSize, ascendInsert_toList z left sep right hlen,
    List.length_append, List.length_cons]
  omega

theorem BTreeZipper.frame_lengths_of_lenWf {K V : Type} :
    ∀ {z : BTreeZipper K V}, BTreeZipper.LenWf z →
      ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length ∧
        f.rightChildren.length = f.rightEntries.length
  | [], _, _, hf => by cases hf
  | [f], hz, g, hg => by
      simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hz.2.2.1, hz.2.2.2.1⟩
  | f :: g :: rest, ⟨hf, hrest⟩, h, hh => by
      rcases List.mem_cons.mp hh with rfl | hmem
      · exact ⟨hf.2.2.1, hf.2.2.2.1⟩
      · exact BTreeZipper.frame_lengths_of_lenWf hrest h hmem

theorem ascendInsert_inv {K V : Type} (ord : StrictOrder K) {childH : Nat}
    {z : BTreeZipper K V} {left right : BTreeNode K V} {sep : K × V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf childH z)
    (hLeftLen : BTreeLenWf false left) (hRightLen : BTreeLenWf false right)
    (hLeftH : BTreeHeightWf childH left) (hRightH : BTreeHeightWf childH right)
    (hsort : IsStrictSorted ord
      ((BTreeZipper.leftToList z ++ left.toList ++ sep :: right.toList ++
        BTreeZipper.rightToList z).map Prod.fst)) :
    BTreeInv ord true (childH + z.length + (ascendInsert z left sep right).1)
      (ascendInsert z left sep right).2 :=
  ⟨ascendInsert_lenWf z left sep right hLenZ hLeftLen hRightLen,
   ascendInsert_heightWf z childH left sep right hHeightZ hLeftH hRightH,
   ascendInsert_sorted ord (BTreeZipper.frame_lengths_of_lenWf hLenZ) hsort⟩

/-- Exact length and kind equalities for `stealFromRight`. -/
theorem stealFromRight_lengths {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right')) :
    1 ≤ k ∧ k ≤ right.entries.length ∧
      left'.entries.length = left.entries.length + k ∧
      right'.entries.length = right.entries.length - k ∧
      left'.isLeaf = left.isLeaf ∧ right'.isLeaf = right.isLeaf := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := (List.getElem?_eq_some_iff.mp hget).1
                simp [BTreeNode.entries, BTreeNode.isLeaf, List.length_take, List.length_drop]
                omega
      | internal _ _ => simp [stealFromRight] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromRight] at hs
      | internal es2 cs2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := (List.getElem?_eq_some_iff.mp hget).1
                simp [BTreeNode.entries, BTreeNode.isLeaf, List.length_take, List.length_drop]
                omega

theorem stealFromRight_internal_children_lengths {K V : Type} {k : Nat}
    {es1 es2 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)}
    {left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k (.internal es1 cs1) sep (.internal es2 cs2) = some (left', sep', right'))
    (hcs1 : cs1.length = es1.length + 1) (hcs2 : cs2.length = es2.length + 1) :
    ∃ es1' cs1' es2' cs2',
      left' = .internal es1' cs1' ∧ right' = .internal es2' cs2' ∧
      es1'.length = es1.length + k ∧ cs1'.length = cs1.length + k ∧
      cs1'.length = es1'.length + 1 ∧
      es2'.length = es2.length - k ∧ cs2'.length = cs2.length - k ∧
      cs2'.length = es2'.length + 1 := by
  simp only [stealFromRight] at hs
  split at hs
  · cases hs
  · cases hget : es2[k - 1]? with
    | none => rw [hget] at hs; cases hs
    | some ns =>
        rw [hget] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        refine ⟨_, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [List.length_take, List.length_drop] <;> omega

theorem stealFromRight_heightWf {K V : Type} {h k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right'))
    (hl : BTreeHeightWf h left) (hr : BTreeHeightWf h right) :
    BTreeHeightWf h left' ∧ BTreeHeightWf h right' := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · rename_i hne0
            cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hk : k - 1 + 1 = k := by omega
                have hsp : splitNodeAt (k - 1) (.leaf es2) =
                    some (.leaf (es2.take (k - 1)), ns, .leaf (es2.drop k)) := by
                  simp [splitNodeAt, hget, hk]
                have ⟨hMid, hR⟩ := splitNodeAt_heightWf hsp hr
                exact ⟨mergeNodes_heightWf (left := .leaf es1) (sep := sep) rfl hl hMid, hR⟩
      | internal _ _ => simp [stealFromRight] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromRight] at hs
      | internal es2 cs2 =>
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · rename_i hne0
            cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hk : k - 1 + 1 = k := by omega
                have hsp : splitNodeAt (k - 1) (.internal es2 cs2) =
                    some (.internal (es2.take (k - 1)) (cs2.take k), ns,
                          .internal (es2.drop k) (cs2.drop k)) := by
                  simp [splitNodeAt, hget, hk]
                have ⟨hMid, hR⟩ := splitNodeAt_heightWf hsp hr
                exact ⟨mergeNodes_heightWf (left := .internal es1 cs1) (sep := sep) rfl hl hMid, hR⟩

theorem stealFromRight_lenWf {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right'))
    (hl : BTreeChildrenLenWf left) (hr : BTreeChildrenLenWf right)
    (hlMin : BTREE_MIN_LEN ≤ left.entries.length + k)
    (hlMax : left.entries.length + k ≤ BTREE_CAPACITY)
    (hrMin : BTREE_MIN_LEN + k ≤ right.entries.length)
    (hrMax : right.entries.length - k ≤ BTREE_CAPACITY) :
    BTreeLenWf false left' ∧ BTreeLenWf false right' := by
  have hlen := stealFromRight_lengths hs
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          cases left' <;> cases right' <;> simp [BTreeNode.isLeaf] at hlen
          simp only [btreeLenWf_leaf_iff, Bool.false_eq_true, ↓reduceIte]
          simp only [BTreeNode.entries] at hlen hlMin hlMax hrMin hrMax
          omega
      | internal _ _ => simp [stealFromRight] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromRight] at hs
      | internal es2 cs2 =>
          simp only [btreeChildrenLenWf_internal] at hl hr
          simp only [stealFromRight] at hs
          split at hs
          · cases hs
          · cases hget : es2[k - 1]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hlt := (List.getElem?_eq_some_iff.mp hget).1
                simp only [BTreeNode.entries] at hlMin hlMax hrMin hrMax
                refine ⟨(btreeLenWf_internal_iff ..).mpr ?_,
                  (btreeLenWf_internal_iff ..).mpr ?_⟩
                · refine ⟨by simp [List.length_take]; omega, by simp [List.length_take]; omega,
                    by simp [List.length_take]; omega, ?_⟩
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hl.2 c h1
                  · exact hr.2 c (List.mem_of_mem_take h2)
                · refine ⟨by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
                    by simp [List.length_drop]; omega,
                    fun c hc => hr.2 c (List.mem_of_mem_drop hc)⟩

theorem stealFromRight_sorted {K V : Type} (ord : StrictOrder K) {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right'))
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1)
    (hcs2 : match right with | .leaf _ => True | .internal es2 cs2 => cs2.length = es2.length + 1)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeSorted ord left' ∧ BTreeSorted ord right' ∧
      IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
  have htl := stealFromRight_toList hs hcs1 hcs2
  have hsort' : IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
    rw [htl]; exact hsort
  have hsp := hsort'
  rw [List.map_append, List.map_cons, listStrictSorted_append_cons] at hsp
  exact ⟨hsp.1, hsp.2.1, hsort'⟩

theorem stealFromRight_inv {K V : Type} (ord : StrictOrder K) {h k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromRight k left sep right = some (left', sep', right'))
    (hlCh : BTreeChildrenLenWf left) (hrCh : BTreeChildrenLenWf right)
    (hlH : BTreeHeightWf h left) (hrH : BTreeHeightWf h right)
    (hlMin : BTREE_MIN_LEN ≤ left.entries.length + k)
    (hlMax : left.entries.length + k ≤ BTREE_CAPACITY)
    (hrMin : BTREE_MIN_LEN + k ≤ right.entries.length)
    (hrMax : right.entries.length - k ≤ BTREE_CAPACITY)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeInv ord false h left' ∧ BTreeInv ord false h right' ∧
      IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
  have hlen := stealFromRight_lenWf hs hlCh hrCh hlMin hlMax hrMin hrMax
  have hht := stealFromRight_heightWf hs hlH hrH
  have hst := stealFromRight_sorted ord hs
    (by cases left with | leaf _ => trivial | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hlCh).1)
    (by cases right with | leaf _ => trivial | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hrCh).1)
    hsort
  exact ⟨⟨hlen.1, hht.1, hst.1⟩, ⟨hlen.2, hht.2, hst.2.1⟩, hst.2.2⟩

/-- Exact length and kind equalities for `stealFromLeft`. -/
theorem stealFromLeft_lengths {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right')) :
    1 ≤ k ∧ k ≤ left.entries.length ∧
      left'.entries.length = left.entries.length - k ∧
      right'.entries.length = right.entries.length + k ∧
      left'.isLeaf = left.isLeaf ∧ right'.isLeaf = right.isLeaf := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp [BTreeNode.entries, BTreeNode.isLeaf, List.length_take, List.length_drop]
                omega
      | internal _ _ => simp [stealFromLeft] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromLeft] at hs
      | internal es2 cs2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp [BTreeNode.entries, BTreeNode.isLeaf, List.length_take, List.length_drop]
                omega

theorem stealFromLeft_internal_children_lengths {K V : Type} {k : Nat}
    {es1 es2 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)}
    {left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k (.internal es1 cs1) sep (.internal es2 cs2) = some (left', sep', right'))
    (hcs1 : cs1.length = es1.length + 1) (hcs2 : cs2.length = es2.length + 1) :
    ∃ es1' cs1' es2' cs2',
      left' = .internal es1' cs1' ∧ right' = .internal es2' cs2' ∧
      es1'.length = es1.length - k ∧ cs1'.length = cs1.length - k ∧
      cs1'.length = es1'.length + 1 ∧
      es2'.length = es2.length + k ∧ cs2'.length = cs2.length + k ∧
      cs2'.length = es2'.length + 1 := by
  simp only [stealFromLeft] at hs
  split at hs
  · cases hs
  · cases hget : es1[es1.length - k]? with
    | none => rw [hget] at hs; cases hs
    | some ns =>
        rw [hget] at hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        refine ⟨_, _, _, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [List.length_take, List.length_drop] <;> omega

theorem stealFromLeft_heightWf {K V : Type} {h k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right'))
    (hl : BTreeHeightWf h left) (hr : BTreeHeightWf h right) :
    BTreeHeightWf h left' ∧ BTreeHeightWf h right' := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hsp : splitNodeAt (es1.length - k) (.leaf es1) =
                    some (.leaf (es1.take (es1.length - k)), ns,
                          .leaf (es1.drop (es1.length - k + 1))) := by
                  simp [splitNodeAt, hget]
                have ⟨hL, hMid⟩ := splitNodeAt_heightWf hsp hl
                exact ⟨hL, mergeNodes_heightWf (right := .leaf es2) (sep := sep) rfl hMid hr⟩
      | internal _ _ => simp [stealFromLeft] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromLeft] at hs
      | internal es2 cs2 =>
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                have hsp : splitNodeAt (es1.length - k) (.internal es1 cs1) =
                    some (.internal (es1.take (es1.length - k)) (cs1.take (es1.length - k + 1)),
                          ns,
                          .internal (es1.drop (es1.length - k + 1)) (cs1.drop (es1.length - k + 1))) := by
                  simp [splitNodeAt, hget]
                have ⟨hL, hMid⟩ := splitNodeAt_heightWf hsp hl
                exact ⟨hL, mergeNodes_heightWf (right := .internal es2 cs2) (sep := sep) rfl hMid hr⟩

theorem stealFromLeft_lenWf {K V : Type} {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right'))
    (hl : BTreeChildrenLenWf left) (hr : BTreeChildrenLenWf right)
    (hlMin : BTREE_MIN_LEN + k ≤ left.entries.length)
    (hlMax : left.entries.length - k ≤ BTREE_CAPACITY)
    (hrMin : BTREE_MIN_LEN ≤ right.entries.length + k)
    (hrMax : right.entries.length + k ≤ BTREE_CAPACITY) :
    BTreeLenWf false left' ∧ BTreeLenWf false right' := by
  have hlen := stealFromLeft_lengths hs
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          cases left' <;> cases right' <;> simp [BTreeNode.isLeaf] at hlen
          simp only [btreeLenWf_leaf_iff, Bool.false_eq_true, ↓reduceIte]
          simp only [BTreeNode.entries] at hlen hlMin hlMax hrMin hrMax
          omega
      | internal _ _ => simp [stealFromLeft] at hs
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [stealFromLeft] at hs
      | internal es2 cs2 =>
          simp only [btreeChildrenLenWf_internal] at hl hr
          simp only [stealFromLeft] at hs
          split at hs
          · cases hs
          · cases hget : es1[es1.length - k]? with
            | none => rw [hget] at hs; cases hs
            | some ns =>
                rw [hget] at hs
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                simp only [BTreeNode.entries] at hlMin hlMax hrMin hrMax
                refine ⟨(btreeLenWf_internal_iff ..).mpr ?_,
                  (btreeLenWf_internal_iff ..).mpr ?_⟩
                · refine ⟨by simp [List.length_take]; omega, by simp [List.length_take]; omega,
                    by simp [List.length_take]; omega,
                    fun c hc => hl.2 c (List.mem_of_mem_take hc)⟩
                · refine ⟨by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
                    by simp [List.length_drop]; omega, ?_⟩
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hl.2 c (List.mem_of_mem_drop h1)
                  · exact hr.2 c h2

theorem stealFromLeft_sorted {K V : Type} (ord : StrictOrder K) {k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right'))
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeSorted ord left' ∧ BTreeSorted ord right' ∧
      IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
  have htl := stealFromLeft_toList hs hcs1
  have hsort' : IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
    rw [htl]; exact hsort
  have hsp := hsort'
  rw [List.map_append, List.map_cons, listStrictSorted_append_cons] at hsp
  exact ⟨hsp.1, hsp.2.1, hsort'⟩

theorem stealFromLeft_inv {K V : Type} (ord : StrictOrder K) {h k : Nat}
    {left right left' right' : BTreeNode K V} {sep sep' : K × V}
    (hs : stealFromLeft k left sep right = some (left', sep', right'))
    (hlCh : BTreeChildrenLenWf left) (hrCh : BTreeChildrenLenWf right)
    (hlH : BTreeHeightWf h left) (hrH : BTreeHeightWf h right)
    (hlMin : BTREE_MIN_LEN + k ≤ left.entries.length)
    (hlMax : left.entries.length - k ≤ BTREE_CAPACITY)
    (hrMin : BTREE_MIN_LEN ≤ right.entries.length + k)
    (hrMax : right.entries.length + k ≤ BTREE_CAPACITY)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeInv ord false h left' ∧ BTreeInv ord false h right' ∧
      IsStrictSorted ord ((left'.toList ++ sep' :: right'.toList).map Prod.fst) := by
  have hlen := stealFromLeft_lenWf hs hlCh hrCh hlMin hlMax hrMin hrMax
  have hht := stealFromLeft_heightWf hs hlH hrH
  have hst := stealFromLeft_sorted ord hs
    (by cases left with | leaf _ => trivial | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hlCh).1)
    hsort
  exact ⟨⟨hlen.1, hht.1, hst.1⟩, ⟨hlen.2, hht.2, hst.2.1⟩, hst.2.2⟩

theorem mergeNodes_entries_length {K V : Type} {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged) :
    merged.entries.length = left.entries.length + 1 + right.entries.length := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [mergeNodes, Option.some.injEq] at hm; subst hm
          simp [BTreeNode.entries]; omega
      | internal _ _ => simp [mergeNodes] at hm
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [mergeNodes] at hm
      | internal es2 cs2 =>
          simp only [mergeNodes, Option.some.injEq] at hm; subst hm
          simp [BTreeNode.entries]; omega

theorem mergeNodes_lenWf {K V : Type} {isRoot : Bool}
    {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hl : BTreeChildrenLenWf left) (hr : BTreeChildrenLenWf right)
    (hmin : isRoot = true ∨ BTREE_MIN_LEN ≤ left.entries.length + 1 + right.entries.length)
    (hmax : left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY) :
    BTreeLenWf isRoot merged := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          simp only [mergeNodes, Option.some.injEq] at hm; subst hm
          simp only [BTreeNode.entries] at hmin hmax
          rw [btreeLenWf_leaf_iff]
          cases isRoot
          · rcases hmin with h | h
            · cases h
            · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
              omega
          · simp only [↓reduceIte, true_and, List.length_append, List.length_cons]; omega
      | internal _ _ => simp [mergeNodes] at hm
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [mergeNodes] at hm
      | internal es2 cs2 =>
          simp only [mergeNodes, Option.some.injEq] at hm; subst hm
          simp only [btreeChildrenLenWf_internal] at hl hr
          simp only [BTreeNode.entries] at hmin hmax
          rw [btreeLenWf_internal_iff]
          refine ⟨?_, by simp; omega, by simp [hl.1, hr.1]; omega, ?_⟩
          · cases isRoot
            · rcases hmin with h | h
              · cases h
              · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
                omega
            · simp only [↓reduceIte, List.length_append, List.length_cons]; omega
          · intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hl.2 c h1
            · exact hr.2 c h2

theorem mergeNodes_sorted {K V : Type} (ord : StrictOrder K)
    {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeSorted ord merged := by
  unfold BTreeSorted
  rw [mergeNodes_toList hm hcs1]
  exact hsort

theorem mergeNodes_inv {K V : Type} (ord : StrictOrder K) {isRoot : Bool} {h : Nat}
    {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hlCh : BTreeChildrenLenWf left) (hrCh : BTreeChildrenLenWf right)
    (hlH : BTreeHeightWf h left) (hrH : BTreeHeightWf h right)
    (hmin : isRoot = true ∨ BTREE_MIN_LEN ≤ left.entries.length + 1 + right.entries.length)
    (hmax : left.entries.length + 1 + right.entries.length ≤ BTREE_CAPACITY)
    (hsort : IsStrictSorted ord ((left.toList ++ sep :: right.toList).map Prod.fst)) :
    BTreeInv ord isRoot h merged :=
  ⟨mergeNodes_lenWf hm hlCh hrCh hmin hmax,
   mergeNodes_heightWf hm hlH hrH,
   mergeNodes_sorted ord hm (by
     cases left with
     | leaf _ => trivial
     | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hlCh).1) hsort⟩

theorem mergeNodes_size {K V : Type} {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hcs1 : match left with | .leaf _ => True | .internal es1 cs1 => cs1.length = es1.length + 1) :
    merged.size = left.size + 1 + right.size := by
  simp only [BTreeNode.size, mergeNodes_toList hm hcs1, List.length_append, List.length_cons]
  omega

/-- Pure model of `BalancingContext::merge_tracking_child_edge(isRight, childIdx)`:
    merges `left`, `sep`, and `right` and returns `(merged, newChildIdx)` where
    `newChildIdx = if isRight then left.keys.length + 1 + childIdx else childIdx`. -/
@[expose] def mergeTrackingChildEdge {K V : Type} (left : BTreeNode K V) (sep : K × V)
    (right : BTreeNode K V) (isRight : Bool) (childIdx : Nat) :
    Option (BTreeNode K V × Nat) :=
  match mergeNodes left sep right with
  | none => none
  | some merged =>
      some (merged, if isRight then left.keys.length + 1 + childIdx else childIdx)

theorem mergeTrackingChildEdge_newChildIdx_le {K V : Type}
    {left right merged : BTreeNode K V} {sep : K × V} {isRight : Bool} {childIdx newIdx : Nat}
    (hm : mergeTrackingChildEdge left sep right isRight childIdx = some (merged, newIdx))
    (hbound : if isRight then childIdx ≤ right.keys.length else childIdx ≤ left.keys.length) :
    newIdx ≤ merged.keys.length := by
  simp only [mergeTrackingChildEdge] at hm
  cases hmerge : mergeNodes left sep right with
  | none => rw [hmerge] at hm; cases hm
  | some m =>
      rw [hmerge] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hlen := mergeNodes_entries_length hmerge
      simp only [BTreeNode.keys, List.length_map] at hbound ⊢
      cases isRight <;> simp only [↓reduceIte, Bool.false_eq_true] at hbound ⊢ <;> omega

theorem mergeTrackingChildEdge_internal_child {K V : Type}
    {es1 es2 : List (K × V)} {cs1 cs2 : List (BTreeNode K V)}
    {sep : K × V} {isRight : Bool} {childIdx newIdx : Nat} {merged : BTreeNode K V}
    (hm : mergeTrackingChildEdge (.internal es1 cs1) sep (.internal es2 cs2) isRight childIdx =
      some (merged, newIdx))
    (hcs1 : cs1.length = es1.length + 1)
    (hbound : if isRight then childIdx < cs2.length else childIdx < cs1.length) :
    merged = .internal (es1 ++ sep :: es2) (cs1 ++ cs2) ∧
      (cs1 ++ cs2)[newIdx]? = if isRight then cs2[childIdx]? else cs1[childIdx]? := by
  simp only [mergeTrackingChildEdge, mergeNodes, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢
    rw [List.getElem?_append_left hbound]
  · simp only [↓reduceIte, BTreeNode.keys, BTreeNode.entries, List.length_map] at hbound ⊢
    have hge : cs1.length ≤ es1.length + 1 + childIdx := by omega
    rw [List.getElem?_append_right hge]
    have hsub : es1.length + 1 + childIdx - cs1.length = childIdx := by omega
    rw [hsub]

theorem mergeTrackingChildEdge_leaf_entry {K V : Type}
    {es1 es2 : List (K × V)} {sep : K × V} {isRight : Bool} {childIdx newIdx : Nat}
    {merged : BTreeNode K V}
    (hm : mergeTrackingChildEdge (.leaf es1) sep (.leaf es2) isRight childIdx =
      some (merged, newIdx))
    (hbound : if isRight then childIdx < es2.length else childIdx < es1.length) :
    merged = .leaf (es1 ++ sep :: es2) ∧
      merged.entries[newIdx]? = if isRight then es2[childIdx]? else es1[childIdx]? := by
  simp only [mergeTrackingChildEdge, mergeNodes, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  cases isRight
  · simp only [Bool.false_eq_true, ↓reduceIte, BTreeNode.entries] at hbound ⊢
    rw [List.getElem?_append_left hbound]
  · simp only [↓reduceIte, BTreeNode.keys, BTreeNode.entries, List.length_map] at hbound ⊢
    have hge : es1.length ≤ es1.length + 1 + childIdx := by omega
    rw [List.getElem?_append_right hge]
    have hsub : es1.length + 1 + childIdx - es1.length = childIdx + 1 := by omega
    rw [hsub]
    rfl

/-! ## 4. Zipper Unplugging & Pure `btreeInsert` / `btreeRemoveLeafKv` -/

namespace BTreeZipFrame

/-- Pure counterpart of `rustBTreeInternalAt_unplug_child`: split an internal node `(es, cs)`
    at child edge `idx` into `(frame, child)`. -/
@[expose] def unplugChild {K V : Type} (es : List (K × V)) (cs : List (BTreeNode K V))
    (idx : Nat) : Option (BTreeZipFrame K V × BTreeNode K V) :=
  match cs[idx]? with
  | none => none
  | some child =>
      some ({ leftEntries := es.take idx
              rightEntries := es.drop idx
              leftChildren := cs.take idx
              rightChildren := cs.drop (idx + 1) }, child)

theorem unplugChild_plug {K V : Type} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (h : unplugChild es cs idx = some (f, child)) :
    f.plug child = .internal es cs := by
  simp only [unplugChild] at h
  cases hget : cs[idx]? with
  | none => rw [hget] at h; cases h
  | some c =>
      rw [hget] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, hce⟩
      simp only [plug, List.take_append_drop]
      congr 1
      have h1 := List.take_append_drop idx cs
      rw [List.drop_eq_getElem_cons hlt, hce] at h1
      exact h1

theorem unplugChild_holeIdx {K V : Type} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hlen : cs.length = es.length + 1)
    (h : unplugChild es cs idx = some (f, child)) :
    f.holeIdx = idx ∧ f.leftChildren.length = idx ∧
      f.rightChildren.length = f.rightEntries.length := by
  simp only [unplugChild] at h
  cases hget : cs[idx]? with
  | none => rw [hget] at h; cases h
  | some c =>
      rw [hget] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      simp only [holeIdx, List.length_take, List.length_drop]
      omega

theorem unplugChild_heightWf {K V : Type} {h : Nat} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hh : BTreeHeightWf (h + 1) (.internal es cs))
    (hu : unplugChild es cs idx = some (f, child)) :
    f.HeightWf h ∧ BTreeHeightWf h child := by
  rw [btreeHeightWf_internal_iff] at hh
  simp only [unplugChild] at hu
  cases hget : cs[idx]? with
  | none => rw [hget] at hu; cases hu
  | some c =>
      rw [hget] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      refine ⟨⟨fun x hx => hh x (List.mem_of_mem_take hx),
        fun x hx => hh x (List.mem_of_mem_drop hx)⟩, hh c (List.mem_of_getElem? hget)⟩

theorem unplugChild_exactHeight {K V : Type} {h : Nat} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hh : BTreeExactHeight (h + 1) (.internal es cs))
    (hu : unplugChild es cs idx = some (f, child)) :
    f.ExactHeight h ∧ BTreeExactHeight h child := by
  simp only [BTreeExactHeight] at hh
  simp only [unplugChild] at hu
  cases hget : cs[idx]? with
  | none => rw [hget] at hu; cases hu
  | some c =>
      rw [hget] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      refine ⟨⟨fun x hx => hh x (List.mem_of_mem_take hx),
        fun x hx => hh x (List.mem_of_mem_drop hx)⟩, hh c (List.mem_of_getElem? hget)⟩

theorem unplugChild_lenWf {K V : Type} {isRoot : Bool} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hwf : BTreeLenWf isRoot (.internal es cs))
    (hu : unplugChild es cs idx = some (f, child)) :
    f.LenWf isRoot ∧ BTreeLenWf false child := by
  rw [btreeLenWf_internal_iff] at hwf
  simp only [unplugChild] at hu
  cases hget : cs[idx]? with
  | none => rw [hget] at hu; cases hu
  | some c =>
      rw [hget] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      have htot : (es.take idx).length + (es.drop idx).length = es.length := by
        simp [List.length_take, List.length_drop]; omega
      refine ⟨⟨?_, ?_,
        by simp [List.length_take]; omega,
        by simp [List.length_drop]; omega,
        fun x hx => hwf.2.2.2 x (List.mem_of_mem_take hx),
        fun x hx => hwf.2.2.2 x (List.mem_of_mem_drop hx)⟩,
        hwf.2.2.2 c (List.mem_of_getElem? hget)⟩
      · simp only [totalEntries, htot]; exact hwf.1
      · simp only [totalEntries, htot]; exact hwf.2.1

end BTreeZipFrame

namespace BTreeZipper

theorem plug_step {K V : Type} (f : BTreeZipFrame K V) (z : BTreeZipper K V)
    (child : BTreeNode K V) :
    BTreeZipper.plug (f :: z) child = BTreeZipper.plug z (f.plug child) := rfl

theorem unplug_plug {K V : Type} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V} (z : BTreeZipper K V)
    (hu : BTreeZipFrame.unplugChild es cs idx = some (f, child)) :
    BTreeZipper.plug (f :: z) child = BTreeZipper.plug z (.internal es cs) := by
  rw [plug_step, BTreeZipFrame.unplugChild_plug hu]

theorem lenWf_cons {K V : Type} {f : BTreeZipFrame K V} {z : BTreeZipper K V}
    (hz : BTreeZipper.LenWf z) (hf : f.LenWf z.isEmpty) :
    BTreeZipper.LenWf (f :: z) := by
  cases z with
  | nil => exact hf
  | cons _ _ => exact ⟨hf, hz⟩

theorem sorted_plug {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {focus focus' : BTreeNode K V}
    (hlen : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length)
    (hsort : BTreeSorted ord (BTreeZipper.plug z focus))
    (hfocus' : BTreeSorted ord focus')
    (hlt : ∀ p ∈ BTreeZipper.leftToList z, ∀ q ∈ focus'.toList, ord.lt p.1 q.1)
    (hgt : ∀ q ∈ focus'.toList, ∀ r ∈ BTreeZipper.rightToList z, ord.lt q.1 r.1) :
    BTreeSorted ord (BTreeZipper.plug z focus') := by
  unfold BTreeSorted at hsort hfocus' ⊢
  rw [BTreeZipper.toList_plug z focus hlen, List.map_append, List.map_append] at hsort
  rw [BTreeZipper.toList_plug z focus' hlen, List.map_append, List.map_append]
  refine listStrictSorted_replace_mid ord hsort hfocus' ?_ ?_
  · intro x hx y hy
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
    exact hlt p hp q hq
  · intro x hx y hy
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
    exact hgt q hq r hr

theorem inv_plug {K V : Type} (ord : StrictOrder K) {childH : Nat}
    {z : BTreeZipper K V} {focus focus' : BTreeNode K V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf childH z)
    (hsort : BTreeSorted ord (BTreeZipper.plug z focus))
    (hLenF' : if z.isEmpty then BTreeLenWf true focus' else BTreeLenWf false focus')
    (hHeightF' : BTreeHeightWf childH focus')
    (hSortF' : BTreeSorted ord focus')
    (hlt : ∀ p ∈ BTreeZipper.leftToList z, ∀ q ∈ focus'.toList, ord.lt p.1 q.1)
    (hgt : ∀ q ∈ focus'.toList, ∀ r ∈ BTreeZipper.rightToList z, ord.lt q.1 r.1) :
    BTreeInv ord true (childH + z.length) (BTreeZipper.plug z focus') :=
  ⟨BTreeZipper.lenWf_plug z focus' hLenZ hLenF',
   BTreeZipper.heightWf_plug z childH focus' hHeightZ hHeightF',
   sorted_plug ord (fun f hf => (frame_lengths_of_lenWf hLenZ f hf).1)
     hsort hSortF' hlt hgt⟩

end BTreeZipper

private theorem sizeOf_lt_of_mem_children {K V : Type} {es : List (K × V)}
    {cs : List (BTreeNode K V)} {c : BTreeNode K V} (h : c ∈ cs) :
    sizeOf c < sizeOf (BTreeNode.internal es cs) := by
  have h1 := List.sizeOf_lt_of_mem h
  simp only [BTreeNode.internal.sizeOf_spec]
  omega

private theorem mem_of_unplugChild {K V : Type} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {idx : Nat} {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hu : BTreeZipFrame.unplugChild es cs idx = some (f, child)) : child ∈ cs := by
  simp only [BTreeZipFrame.unplugChild] at hu
  cases hget : cs[idx]? with
  | none => rw [hget] at hu; cases hu
  | some c =>
      rw [hget] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      exact List.mem_of_getElem? hget

/-- Descending zipper insertion worker returning `(heightDelta, newRoot, oldVal?)`. -/
def btreeInsertGo {K V : Type} (ord : StrictOrder K) :
    BTreeZipper K V → BTreeNode K V → K → V → Nat × BTreeNode K V × Option V
  | z, .leaf es, k, v =>
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then
        (0, BTreeZipper.plug z (.leaf (es.set idx (k, v))), es[idx]?.map Prod.snd)
      else
        let es' := es.take idx ++ (k, v) :: es.drop idx
        if es'.length ≤ BTREE_CAPACITY then
          (0, BTreeZipper.plug z (.leaf es'), none)
        else
          match splitNodeAt BTREE_MIN_LEN (.leaf es') with
          | some (left, sep, right) =>
              let (dh, root') := ascendInsert z left sep right
              (dh, root', none)
          | none => (0, BTreeZipper.plug z (.leaf es'), none)
  | z, .internal es cs, k, v =>
      let (idx, found) := searchLinear ord (es.map Prod.fst) k
      if found then
        (0, BTreeZipper.plug z (.internal (es.set idx (k, v)) cs), es[idx]?.map Prod.snd)
      else
        match _hu : BTreeZipFrame.unplugChild es cs idx with
        | some (f, child) => btreeInsertGo ord (f :: z) child k v
        | none => (0, BTreeZipper.plug z (.internal es cs), none)
termination_by _ t _ _ => sizeOf t
decreasing_by exact sizeOf_lt_of_mem_children (mem_of_unplugChild _hu)

/-- Pure `BTreeMap::insert` on `BTreeRoot K V`, returning `(newRoot, oldVal?)`. -/
def btreeInsert {K V : Type} (ord : StrictOrder K) (r : BTreeRoot K V) (k : K) (v : V) :
    BTreeRoot K V × Option V :=
  match r with
  | .empty => (.root 0 (.leaf [(k, v)]), none)
  | .root h t =>
      let (dh, t', oldVal) := btreeInsertGo ord [] t k v
      (.root (h + dh) t', oldVal)

private theorem interleaveEntries_mem_le_last {K V : Type} (ord : StrictOrder K) :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) (k : K),
      cs.length = es.length + 1 →
      IsStrictSorted ord ((interleaveEntries es cs).map Prod.fst) →
      (∀ e ∈ es, ord.lt e.1 k) →
      ∀ p ∈ interleaveEntries es (cs.take es.length ++ [[]]), ord.lt p.1 k
  | [], [_], _, _, _, _, p, hp => by simp [interleaveEntries] at hp
  | e :: es, c :: cs, k, hlen, hsort, hlt, p, hp => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [interleaveEntries, List.map_append, List.map_cons,
        listStrictSorted_append_cons] at hsort
      simp only [List.length_cons, List.take_succ_cons, List.cons_append,
        interleaveEntries, List.mem_append, List.mem_cons] at hp
      have he : ord.lt e.1 k := hlt e (List.mem_cons_self ..)
      rcases hp with hc | rfl | hrest
      · exact ord.lt_trans (hsort.2.2.1 p.1 (List.mem_map_of_mem hc)) he
      · exact he
      · exact interleaveEntries_mem_le_last ord es cs k hlen hsort.2.1
          (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) p hrest

private theorem interleaveEntries_mem_ge_first {K V : Type} (ord : StrictOrder K)
    {es : List (K × V)} {cs : List (List (K × V))} {k : K}
    (hsort : IsStrictSorted ord ((interleaveEntries es ([] :: cs)).map Prod.fst))
    (hgt : ∀ e, es.head? = some e → ord.lt k e.1) :
    ∀ p ∈ interleaveEntries es ([] :: cs), ord.lt k p.1 := by
  cases es with
  | nil => intro p hp; cases cs <;> simp [interleaveEntries] at hp
  | cons e rest =>
      have he : ord.lt k e.1 := hgt e rfl
      simp only [interleaveEntries, List.nil_append] at hsort ⊢
      rw [List.map_cons, isStrictSorted_cons_iff] at hsort
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact he
      · exact ord.lt_trans he (hsort.1 p.1 (List.mem_map_of_mem hp'))

private theorem set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (idx : Nat) (a : α), idx < xs.length →
      xs.set idx a = xs.take idx ++ a :: xs.drop (idx + 1)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | x :: xs, idx + 1, a, h => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1
      exact set_eq_take_cons_drop xs idx a (by simp at h; omega)

private theorem list_set_insertListSorted {K V : Type} (ord : StrictOrder K)
    {es : List (K × V)} (hsort : IsStrictSorted ord (es.map Prod.fst))
    {idx : Nat} {k : K} (v : V) (hfound : (es.map Prod.fst)[idx]? = some k) :
    es.set idx (k, v) = insertListSorted ord es k v ∧
      lookupList ord es k = es[idx]?.map Prod.snd := by
  rcases List.getElem?_eq_some_iff.mp hfound with ⟨hltMap, hkEq⟩
  have hlt : idx < es.length := by simpa using hltMap
  have hfst : (es[idx]'hlt).1 = k := by simpa using hkEq
  have hsplit : es = es.take idx ++ (k, (es[idx]'hlt).2) :: es.drop (idx + 1) := by
    have h1 := List.take_append_drop idx es
    rw [List.drop_eq_getElem_cons hlt] at h1
    have hp : es[idx]'hlt = (k, (es[idx]'hlt).2) := Prod.ext hfst rfl
    rw [hp] at h1; exact h1.symm
  have hset : es.set idx (k, v) = es.take idx ++ (k, v) :: es.drop (idx + 1) :=
    set_eq_take_cons_drop es idx (k, v) hlt
  have hsort' := hsort
  rw [hsplit, List.map_append, List.map_cons, listStrictSorted_append_cons] at hsort'
  have hltPre : ∀ p ∈ es.take idx, ord.lt p.1 k :=
    fun p hp => hsort'.2.2.1 p.1 (List.mem_map_of_mem hp)
  constructor
  · rw [hset]
    calc es.take idx ++ (k, v) :: es.drop (idx + 1)
        = es.take idx ++ insertListSorted ord ((k, (es[idx]'hlt).2) :: es.drop (idx + 1)) k v := by
            simp [insertListSorted, ord.cmp_refl]
      _ = insertListSorted ord (es.take idx ++ (k, (es[idx]'hlt).2) :: es.drop (idx + 1)) k v :=
            (insertListSorted_eq_append_of_lt ord v hltPre).symm
      _ = insertListSorted ord es k v := by rw [← hsplit]
  · calc lookupList ord es k
        = lookupList ord (es.take idx ++ (k, (es[idx]'hlt).2) :: es.drop (idx + 1)) k := by
            rw [← hsplit]
      _ = (lookupList ord (es.take idx) k).or
            (lookupList ord ((k, (es[idx]'hlt).2) :: es.drop (idx + 1)) k) :=
            lookupList_append ord _ _ k
      _ = some (es[idx]'hlt).2 := by
            rw [lookupList_none_of_all_lt ord hltPre]
            simp [lookupList, ord.cmp_refl]
      _ = es[idx]?.map Prod.snd := by simp [List.getElem?_eq_getElem hlt]

private theorem btreeInsertGo_functional_spec {K V : Type} (ord : StrictOrder K) :
    ∀ (z : BTreeZipper K V) (t : BTreeNode K V) (k : K) (v : V),
      BTreeZipper.LenWf z →
      (if z.isEmpty then BTreeLenWf true t else BTreeLenWf false t) →
      BTreeSorted ord (BTreeZipper.plug z t) →
      (∀ p ∈ BTreeZipper.leftToList z, ord.lt p.1 k) →
      (∀ r ∈ BTreeZipper.rightToList z, ord.lt k r.1) →
      let res := btreeInsertGo ord z t k v
      res.2.1.toList = insertListSorted ord (BTreeZipper.plug z t).toList k v ∧
      res.2.2 = lookupList ord (BTreeZipper.plug z t).toList k ∧
      BTreeLenWf true res.2.1 ∧
      BTreeSorted ord res.2.1
  | z, .leaf es, k, v, hLenZ, hLenT, hSortPlug, hLeftLt, hRightGt => by
      have hZlens := BTreeZipper.frame_lengths_of_lenWf hLenZ
      have hZleft := fun f hf => (hZlens f hf).1
      have hPlugList : (BTreeZipper.plug z (.leaf es)).toList =
          BTreeZipper.leftToList z ++ es ++ BTreeZipper.rightToList z := by
        simpa using BTreeZipper.toList_plug z (.leaf es) hZleft
      have hEsSort : IsStrictSorted ord (es.map Prod.fst) := by
        unfold BTreeSorted at hSortPlug
        rw [hPlugList, List.map_append, List.map_append, listStrictSorted_split,
          listStrictSorted_split] at hSortPlug
        exact hSortPlug.1.2.1
      have hInsertPlug :
          insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v =
            BTreeZipper.leftToList z ++ insertListSorted ord es k v ++
              BTreeZipper.rightToList z := by
        rw [hPlugList, List.append_assoc, insertListSorted_eq_append_of_lt ord v hLeftLt]
        have hrec : insertListSorted ord (es ++ BTreeZipper.rightToList z) k v =
            insertListSorted ord es k v ++ BTreeZipper.rightToList z := by
          clear hLenZ hLenT hSortPlug hLeftLt hZlens hZleft hPlugList
          induction es with
          | nil =>
              simpa [insertListSorted] using insertListSorted_eq_cons_of_gt ord v hRightGt
          | cons hd tl ih =>
              rcases hd with ⟨k', v'⟩
              rw [List.map_cons, isStrictSorted_cons_iff] at hEsSort
              simp only [List.cons_append, insertListSorted]
              cases ord.cmp k k' with
              | lt => rfl
              | eq => rfl
              | gt => simp [ih hEsSort.2]
        rw [hrec, List.append_assoc]
      have hLookupPlug :
          lookupList ord (BTreeZipper.plug z (.leaf es)).toList k = lookupList ord es k := by
        rw [hPlugList, lookupList_append, lookupList_append,
          lookupList_none_of_all_lt ord hLeftLt, lookupList_none_of_all_gt ord hRightGt]
        cases lookupList ord es k <;> rfl
      simp only [btreeInsertGo]
      generalize hsr : searchLinear ord (es.map Prod.fst) k = sr
      rcases sr with ⟨idx, found⟩
      have hidxLe : idx ≤ es.length := by
        have := searchLinear_le_length ord (es.map Prod.fst) k
        simpa [hsr] using this
      cases found with
      | true =>
          have hfound : (es.map Prod.fst)[idx]? = some k := by
            simpa [hsr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hsr])
          rcases list_set_insertListSorted ord hEsSort v hfound with ⟨hSetEq, hLkpEq⟩
          simp only [↓reduceIte]
          have hToList : (BTreeZipper.plug z (.leaf (es.set idx (k, v)))).toList =
              insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v := by
            rw [BTreeZipper.toList_plug z _ hZleft, BTreeNode.toList_leaf, hSetEq, hInsertPlug]
          refine ⟨hToList, by rw [hLookupPlug, hLkpEq], ?_, ?_⟩
          · refine BTreeZipper.lenWf_plug z _ hLenZ ?_
            cases hze : z.isEmpty <;>
              simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_leaf_iff,
                List.length_set] at hLenT ⊢ <;> exact hLenT
          · unfold BTreeSorted; rw [hToList]; exact insertListSorted_sorted ord hSortPlug k v
      | false =>
          have hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 k := by
            intro p hp
            rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
            have hjIdx : j < idx := by simp [List.length_take] at hj; omega
            have h1 := searchLinear_prefix_lt ord (es.map Prod.fst) k (j := j) (by simpa [hsr])
            simpa [List.getElem_take] using h1
          have hSufGt : ∀ p ∈ es.drop idx, ord.lt k p.1 := by
            intro p hp
            rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
            simp only [List.length_drop] at hj
            have hidxLt : idx < es.length := by omega
            have hnext : ord.lt k (es[idx]'hidxLt).1 := by
              have h1 := searchLinear_not_found_next_gt ord (es.map Prod.fst) k
                (by simp [hsr]) (by simpa [hsr] using hidxLt)
              simpa [hsr] using h1
            simp only [List.getElem_drop]
            cases j with
            | zero => simpa using hnext
            | succ j' =>
                have hDropSort : IsStrictSorted ord ((es.drop idx).map Prod.fst) := by
                  rw [List.map_drop]; exact listStrictSorted_drop ord hEsSort idx
                rw [List.drop_eq_getElem_cons hidxLt, List.map_cons, isStrictSorted_cons_iff]
                  at hDropSort
                have hmem : (es[idx + (j' + 1)]'(by omega)).1 ∈
                    (es.drop (idx + 1)).map Prod.fst := by
                  apply List.mem_map_of_mem
                  have : es[idx + (j' + 1)]'(by omega) = (es.drop (idx + 1))[j']'(by simp; omega) := by
                    simp only [List.getElem_drop]; congr 1; omega
                  rw [this]; exact List.getElem_mem _
                exact ord.lt_trans hnext (hDropSort.1 _ hmem)
          have hInsEq : es.take idx ++ (k, v) :: es.drop idx = insertListSorted ord es k v := by
            calc es.take idx ++ (k, v) :: es.drop idx
                = es.take idx ++ insertListSorted ord (es.drop idx) k v := by
                    rw [insertListSorted_eq_cons_of_gt ord v hSufGt]
              _ = insertListSorted ord (es.take idx ++ es.drop idx) k v :=
                    (insertListSorted_eq_append_of_lt ord v hPreLt).symm
              _ = insertListSorted ord es k v := by rw [List.take_append_drop]
          have hLkpNone : lookupList ord es k = none := by
            rw [← List.take_append_drop idx es, lookupList_append,
              lookupList_none_of_all_lt ord hPreLt, lookupList_none_of_all_gt ord hSufGt]
            rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hle
            have hToList : (BTreeZipper.plug z (.leaf (es.take idx ++ (k, v) :: es.drop idx))).toList =
                insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v := by
              rw [BTreeZipper.toList_plug z _ hZleft, BTreeNode.toList_leaf, hInsEq, hInsertPlug]
            refine ⟨hToList, by rw [hLookupPlug, hLkpNone], ?_, ?_⟩
            · refine BTreeZipper.lenWf_plug z _ hLenZ ?_
              cases hze : z.isEmpty
              · simp only [hze, Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff] at hLenT ⊢
                refine ⟨?_, hle⟩
                simp only [List.length_append, List.length_cons, List.length_take,
                  List.length_drop]
                omega
              · simp only [↓reduceIte, btreeLenWf_leaf_iff]; exact ⟨trivial, hle⟩
            · unfold BTreeSorted; rw [hToList]; exact insertListSorted_sorted ord hSortPlug k v
          · rename_i hgt
            have hover : (BTreeNode.leaf (es.take idx ++ (k, v) :: es.drop idx)).entries.length =
                BTREE_CAPACITY + 1 := by
              have hmax : es.length ≤ BTREE_CAPACITY := by
                cases hze : z.isEmpty <;>
                  simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_leaf_iff] at hLenT <;>
                  exact hLenT.2
              simp only [BTreeNode.entries, List.length_append, List.length_cons,
                List.length_take, List.length_drop] at hgt ⊢
              omega
            cases hsp : splitNodeAt BTREE_MIN_LEN
                (.leaf (es.take idx ++ (k, v) :: es.drop idx)) with
            | none =>
                exfalso
                simp only [splitNodeAt] at hsp
                cases hget : (es.take idx ++ (k, v) :: es.drop idx)[BTREE_MIN_LEN]? with
                | none =>
                    have hle := List.getElem?_eq_none_iff.mp hget
                    simp only [BTreeNode.entries] at hover
                    have hcap : BTREE_CAPACITY = 11 := rfl
                    have hmin : BTREE_MIN_LEN = 5 := rfl
                    omega
                | some _ => rw [hget] at hsp; cases hsp
            | some tri =>
                rcases tri with ⟨left, sep, right⟩
                have hspL := splitNodeAt_overflow_lenWf hover (by simp) hsp
                have hspList := splitNodeAt_toList hsp trivial
                have hToList : (ascendInsert z left sep right).2.toList =
                    insertListSorted ord (BTreeZipper.plug z (.leaf es)).toList k v := by
                  rw [ascendInsert_toList z left sep right hZlens]
                  have hre : BTreeZipper.leftToList z ++ left.toList ++ sep :: right.toList ++
                      BTreeZipper.rightToList z =
                      BTreeZipper.leftToList z ++ (left.toList ++ sep :: right.toList) ++
                        BTreeZipper.rightToList z := by simp [List.append_assoc]
                  rw [hre, hspList, BTreeNode.toList_leaf, hInsEq, hInsertPlug]
                refine ⟨hToList, by rw [hLookupPlug, hLkpNone],
                  ascendInsert_lenWf z left sep right hLenZ hspL.1 hspL.2, ?_⟩
                unfold BTreeSorted; rw [hToList]; exact insertListSorted_sorted ord hSortPlug k v
  | z, .internal es cs, k, v, hLenZ, hLenT, hSortPlug, hLeftLt, hRightGt => by
      have hZlens := BTreeZipper.frame_lengths_of_lenWf hLenZ
      have hZleft := fun f hf => (hZlens f hf).1
      have hcsLen : cs.length = es.length + 1 := by
        cases hze : z.isEmpty <;>
          simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_internal_iff] at hLenT <;>
          exact hLenT.2.2.1
      simp only [btreeInsertGo]
      generalize hsr : searchLinear ord (es.map Prod.fst) k = sr
      rcases sr with ⟨idx, found⟩
      have hidxLe : idx ≤ es.length := by
        have := searchLinear_le_length ord (es.map Prod.fst) k
        simpa [hsr] using this
      cases found with
      | true =>
          have hfound : (es.map Prod.fst)[idx]? = some k := by
            simpa [hsr] using searchLinear_found ord (es.map Prod.fst) k (by simp [hsr])
          rcases List.getElem?_eq_some_iff.mp hfound with ⟨hltMap, hkEq⟩
          have hlt : idx < es.length := by simpa using hltMap
          have hfst : (es[idx]'hlt).1 = k := by simpa using hkEq
          have hPlugSplit :
              (BTreeZipper.plug z (.internal es cs)).toList =
                BTreeZipper.leftToList z ++
                  interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
                  (es[idx]'hlt) ::
                    (interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) ++
                      BTreeZipper.rightToList z) := by
            rw [BTreeZipper.toList_plug z _ hZleft, BTreeNode.toList_internal]
            have hesSplit : es = es.take idx ++ (es[idx]'hlt) :: es.drop (idx + 1) := by
              have h1 := List.take_append_drop idx es
              rw [List.drop_eq_getElem_cons hlt] at h1; exact h1.symm
            have hcsSplit : cs = cs.take (idx + 1) ++ cs.drop (idx + 1) :=
              (List.take_append_drop (idx + 1) cs).symm
            have hmerge : interleaveEntries es (cs.map BTreeNode.toList) =
                interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
                  (es[idx]'hlt) :: interleaveEntries (es.drop (idx + 1))
                    ((cs.drop (idx + 1)).map BTreeNode.toList) := by
              calc interleaveEntries es (cs.map BTreeNode.toList)
                  = interleaveEntries (es.take idx ++ (es[idx]'hlt) :: es.drop (idx + 1))
                      ((cs.take (idx + 1) ++ cs.drop (idx + 1)).map BTreeNode.toList) := by
                        rw [← hesSplit, ← hcsSplit]
                _ = _ := by
                    rw [List.map_append]
                    exact interleaveEntries_merge _ _ _ _ _ (by simp [List.length_take]; omega)
            rw [hmerge]; simp [List.append_assoc]
          have hPlugSet :
              (BTreeZipper.plug z (.internal (es.set idx (k, v)) cs)).toList =
                BTreeZipper.leftToList z ++
                  interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
                  (k, v) ::
                    (interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) ++
                      BTreeZipper.rightToList z) := by
            rw [BTreeZipper.toList_plug z _ hZleft, BTreeNode.toList_internal]
            have hesSet : es.set idx (k, v) = es.take idx ++ (k, v) :: es.drop (idx + 1) :=
              set_eq_take_cons_drop es idx (k, v) hlt
            have hcsSplit : cs = cs.take (idx + 1) ++ cs.drop (idx + 1) :=
              (List.take_append_drop (idx + 1) cs).symm
            have hmerge : interleaveEntries (es.set idx (k, v)) (cs.map BTreeNode.toList) =
                interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
                  (k, v) :: interleaveEntries (es.drop (idx + 1))
                    ((cs.drop (idx + 1)).map BTreeNode.toList) := by
              calc interleaveEntries (es.set idx (k, v)) (cs.map BTreeNode.toList)
                  = interleaveEntries (es.take idx ++ (k, v) :: es.drop (idx + 1))
                      ((cs.take (idx + 1) ++ cs.drop (idx + 1)).map BTreeNode.toList) := by
                        rw [← hesSet, ← hcsSplit]
                _ = _ := by
                    rw [List.map_append]
                    exact interleaveEntries_merge _ _ _ _ _ (by simp [List.length_take]; omega)
            rw [hmerge]; simp [List.append_assoc]
          have hPreLt : ∀ p ∈ BTreeZipper.leftToList z ++
              interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList),
              ord.lt p.1 k := by
            have hs1 := hSortPlug
            unfold BTreeSorted at hs1
            rw [hPlugSplit, List.map_append, List.map_cons, listStrictSorted_append_cons] at hs1
            intro p hp
            have h1 := hs1.2.2.1 p.1 (List.mem_map_of_mem hp)
            simpa [hfst] using h1
          have hToList : (BTreeZipper.plug z (.internal (es.set idx (k, v)) cs)).toList =
              insertListSorted ord (BTreeZipper.plug z (.internal es cs)).toList k v := by
            rw [hPlugSet, hPlugSplit, insertListSorted_eq_append_of_lt ord v hPreLt]
            simp [insertListSorted, hfst, ord.cmp_refl]
          have hOld : es[idx]?.map Prod.snd =
              lookupList ord (BTreeZipper.plug z (.internal es cs)).toList k := by
            rw [hPlugSplit, lookupList_append, lookupList_none_of_all_lt ord hPreLt]
            simp [lookupList, hfst, ord.cmp_refl, List.getElem?_eq_getElem hlt]
          simp only [↓reduceIte]
          refine ⟨hToList, hOld, ?_, ?_⟩
          · refine BTreeZipper.lenWf_plug z _ hLenZ ?_
            cases hze : z.isEmpty <;>
              simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_internal_iff,
                List.length_set] at hLenT ⊢ <;> exact hLenT
          · unfold BTreeSorted; rw [hToList]; exact insertListSorted_sorted ord hSortPlug k v
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hu : BTreeZipFrame.unplugChild es cs idx with
          | none =>
              exfalso
              simp only [BTreeZipFrame.unplugChild] at hu
              cases hget : cs[idx]? with
              | none => have := List.getElem?_eq_none_iff.mp hget; omega
              | some _ => rw [hget] at hu; cases hu
          | some fc =>
              rcases fc with ⟨f, child⟩
              have hUnplugLen : f.LenWf z.isEmpty ∧ BTreeLenWf false child := by
                cases hze : z.isEmpty
                · simp only [hze, Bool.false_eq_true, ↓reduceIte] at hLenT
                  exact BTreeZipFrame.unplugChild_lenWf hLenT hu
                · simp only [hze, ↓reduceIte] at hLenT
                  exact BTreeZipFrame.unplugChild_lenWf hLenT hu
              have hPlugEq : BTreeZipper.plug (f :: z) child =
                  BTreeZipper.plug z (.internal es cs) := BTreeZipper.unplug_plug z hu
              have hIntSort : BTreeSorted ord (.internal es cs) := by
                unfold BTreeSorted at hSortPlug ⊢
                rw [BTreeZipper.toList_plug z _ hZleft, List.map_append, List.map_append,
                  listStrictSorted_split, listStrictSorted_split] at hSortPlug
                exact hSortPlug.1.2.1
              have hfEq : f = (BTreeZipFrame.mk (es.take idx) (es.drop idx) (cs.take idx)
                  (cs.drop (idx + 1))) := by
                simp only [BTreeZipFrame.unplugChild] at hu
                cases hget : cs[idx]? with
                | none => rw [hget] at hu; cases hu
                | some c =>
                    rw [hget] at hu
                    simp only [Option.some.injEq, Prod.mk.injEq] at hu
                    exact hu.1.symm
              have hFLeftLt : ∀ p ∈ f.leftToList, ord.lt p.1 k := by
                rw [hfEq]; simp only [BTreeZipFrame.leftToList]
                have hTakeMap : (cs.take idx).map BTreeNode.toList =
                    ((cs.take (idx + 1)).map BTreeNode.toList).take (es.take idx).length := by
                  rw [← List.map_take, List.take_take]
                  congr 1; simp [List.length_take]; omega
                rw [hTakeMap]
                refine interleaveEntries_mem_le_last ord (es.take idx)
                  ((cs.take (idx + 1)).map BTreeNode.toList) k
                  (by simp [List.length_take]; omega) ?_ ?_
                · have hSub := hIntSort
                  unfold BTreeSorted at hSub
                  rw [BTreeNode.toList_internal] at hSub
                  have hcsSplit : cs = cs.take (idx + 1) ++ cs.drop (idx + 1) :=
                    (List.take_append_drop (idx + 1) cs).symm
                  by_cases hidxLt : idx < es.length
                  · have hesSplit : es = es.take idx ++ (es[idx]'hidxLt) :: es.drop (idx + 1) := by
                      have h1 := List.take_append_drop idx es
                      rw [List.drop_eq_getElem_cons hidxLt] at h1; exact h1.symm
                    have hmerge : interleaveEntries es (cs.map BTreeNode.toList) =
                        interleaveEntries (es.take idx) ((cs.take (idx + 1)).map BTreeNode.toList) ++
                          (es[idx]'hidxLt) :: interleaveEntries (es.drop (idx + 1))
                            ((cs.drop (idx + 1)).map BTreeNode.toList) := by
                      calc interleaveEntries es (cs.map BTreeNode.toList)
                          = interleaveEntries (es.take idx ++ (es[idx]'hidxLt) :: es.drop (idx + 1))
                              ((cs.take (idx + 1) ++ cs.drop (idx + 1)).map BTreeNode.toList) := by
                                rw [← hesSplit, ← hcsSplit]
                        _ = _ := by
                            rw [List.map_append]
                            exact interleaveEntries_merge _ _ _ _ _ (by simp [List.length_take]; omega)
                    rw [hmerge, List.map_append, listStrictSorted_split] at hSub
                    exact hSub.1
                  · have htakeEs : es.take idx = es := List.take_of_length_le (by omega)
                    have htakeCs : cs.take (idx + 1) = cs := List.take_of_length_le (by omega)
                    simpa [htakeEs, htakeCs] using hSub
                · intro e he
                  rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
                  have hjIdx : j < idx := by simp [List.length_take] at hj; omega
                  have h2 := searchLinear_prefix_lt ord (es.map Prod.fst) k (j := j) (by simpa [hsr])
                  simpa [List.getElem_take] using h2
              have hFRightGt : ∀ p ∈ f.rightToList, ord.lt k p.1 := by
                have hPlugSort' : BTreeSorted ord (f.plug child) := by
                  rw [BTreeZipFrame.unplugChild_plug hu]; exact hIntSort
                unfold BTreeSorted at hPlugSort'
                rw [f.toList_plug child hUnplugLen.1.2.2.1,
                  List.map_append, List.map_append, listStrictSorted_split] at hPlugSort'
                refine interleaveEntries_mem_ge_first ord hPlugSort'.2.1 ?_
                intro e he
                rw [hfEq] at he
                by_cases hidxLt : idx < es.length
                · rw [List.drop_eq_getElem_cons hidxLt] at he
                  simp only [List.head?_cons, Option.some.injEq] at he
                  subst he
                  have h1 := searchLinear_not_found_next_gt ord (es.map Prod.fst) k
                    (by simp [hsr]) (by simpa [hsr] using hidxLt)
                  simpa [hsr] using h1
                · rw [List.drop_of_length_le (by omega)] at he; cases he
              have ih := btreeInsertGo_functional_spec ord (f :: z) child k v
                (BTreeZipper.lenWf_cons hLenZ hUnplugLen.1)
                (by simp [hUnplugLen.2])
                (by rw [hPlugEq]; exact hSortPlug)
                (fun p hp => by
                  rcases List.mem_append.mp hp with h1 | h2
                  · exact hLeftLt p h1
                  · exact hFLeftLt p h2)
                (fun r hr => by
                  rcases List.mem_append.mp hr with h1 | h2
                  · exact hFRightGt r h1
                  · exact hRightGt r h2)
              rw [hPlugEq] at ih
              exact ih
termination_by _ t _ _ => sizeOf t
decreasing_by exact sizeOf_lt_of_mem_children (mem_of_unplugChild hu)

private theorem btreeInsertGo_heightWf {K V : Type} (ord : StrictOrder K) :
    ∀ (z : BTreeZipper K V) (h : Nat) (t : BTreeNode K V) (k : K) (v : V),
      BTreeZipper.ExactHeight h z →
      BTreeExactHeight h t →
      BTreeHeightWf (h + z.length + (btreeInsertGo ord z t k v).1)
        (btreeInsertGo ord z t k v).2.1
  | z, h, .leaf es, k, v, hHeightZ, hHeightT => by
      have h0 : h = 0 := by cases h with | zero => rfl | succ _ => simp [BTreeExactHeight] at hHeightT
      subst h0
      simp only [btreeInsertGo]
      split
      · simpa using BTreeZipper.heightWf_plug z 0 _ hHeightZ.toHeightWf (btreeHeightWf_leaf _)
      · split
        · simpa using BTreeZipper.heightWf_plug z 0 _ hHeightZ.toHeightWf (btreeHeightWf_leaf _)
        · cases hsp : splitNodeAt BTREE_MIN_LEN _ with
          | none =>
              simpa using BTreeZipper.heightWf_plug z 0 _ hHeightZ.toHeightWf (btreeHeightWf_leaf _)
          | some tri =>
              rcases tri with ⟨left, sep, right⟩
              have hspH := splitNodeAt_heightWf hsp (btreeHeightWf_leaf _)
              exact ascendInsert_heightWf z 0 left sep right hHeightZ.toHeightWf hspH.1 hspH.2
  | z, h, .internal es cs, k, v, hHeightZ, hHeightT => by
      cases h with
      | zero => simp [BTreeExactHeight] at hHeightT
      | succ h' =>
          simp only [btreeInsertGo]
          split
          · simpa using BTreeZipper.heightWf_plug z (h' + 1) _ hHeightZ.toHeightWf
              (by simpa [btreeHeightWf_internal_iff] using fun c hc => (hHeightT c hc).toBTreeHeightWf)
          · cases hu : BTreeZipFrame.unplugChild es cs (searchLinear ord (es.map Prod.fst) k).1 with
            | none =>
                simpa using BTreeZipper.heightWf_plug z (h' + 1) _ hHeightZ.toHeightWf
                  hHeightT.toBTreeHeightWf
            | some fc =>
                rcases fc with ⟨f, child⟩
                have hUnplug := BTreeZipFrame.unplugChild_exactHeight hHeightT hu
                have ih := btreeInsertGo_heightWf ord (f :: z) h' child k v
                  ⟨hUnplug.1, hHeightZ⟩ hUnplug.2
                simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
termination_by _ _ t _ _ => sizeOf t
decreasing_by exact sizeOf_lt_of_mem_children (mem_of_unplugChild hu)

theorem btreeInsert_toList {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (hinv : BTreeRootInv ord r) (k : K) (v : V) :
    (btreeInsert ord r k v).1.toList = insertListSorted ord r.toList k v := by
  cases r with
  | empty => simp [btreeInsert, BTreeRoot.toList, insertListSorted]
  | root h t =>
      have hspec := btreeInsertGo_functional_spec ord [] t k v trivial
        (by simpa using hinv.1) (by simpa [BTreeZipper.plug] using hinv.2.2)
        (fun _ hp => by cases hp) (fun _ hr => by cases hr)
      simpa [btreeInsert, BTreeRoot.toList, BTreeZipper.plug] using hspec.1

theorem btreeInsert_oldVal {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (hinv : BTreeRootInv ord r) (k : K) (v : V) :
    (btreeInsert ord r k v).2 = lookupList ord r.toList k := by
  cases r with
  | empty => simp [btreeInsert, BTreeRoot.toList, lookupList]
  | root h t =>
      have hspec := btreeInsertGo_functional_spec ord [] t k v trivial
        (by simpa using hinv.1) (by simpa [BTreeZipper.plug] using hinv.2.2)
        (fun _ hp => by cases hp) (fun _ hr => by cases hr)
      simpa [btreeInsert, BTreeRoot.toList, BTreeZipper.plug] using hspec.2.1

theorem btreeInsert_inv {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (hinv : BTreeRootInv ord r) (hht : BTreeRootExactHeight r)
    (k : K) (v : V) :
    BTreeRootInv ord (btreeInsert ord r k v).1 := by
  cases r with
  | empty =>
      simp only [btreeInsert]
      exact BTreeRootInv_singleton ord k v
  | root h t =>
      have hspec := btreeInsertGo_functional_spec ord [] t k v trivial
        (by simpa using hinv.1) (by simpa [BTreeZipper.plug] using hinv.2.2)
        (fun _ hp => by cases hp) (fun _ hr => by cases hr)
      have hH := btreeInsertGo_heightWf ord [] h t k v trivial hht
      simp only [btreeInsert, BTreeRootInv, BTreeInv]
      exact ⟨hspec.2.2.1, by simpa using hH, hspec.2.2.2⟩

theorem btreeInsert_size {K V : Type} (ord : StrictOrder K)
    {r : BTreeRoot K V} (hinv : BTreeRootInv ord r) (k : K) (v : V) :
    (btreeInsert ord r k v).1.size =
      if (btreeInsert ord r k v).2.isSome then r.size else r.size + 1 := by
  have hsort : IsStrictSorted ord (r.toList.map Prod.fst) := by
    cases r with
    | empty => exact isStrictSorted_nil ord
    | root _ t => exact hinv.2.2
  simp only [BTreeRoot.size, btreeInsert_toList ord hinv k v, btreeInsert_oldVal ord hinv k v]
  exact insertListSorted_length ord hsort k v

/-! ### Removal Rebalancing (`btreeRebalanceStep`, `btreeRebalanceUp`, `btreeRemoveLeafKv`) -/

private def splitLast? {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
      match splitLast? (y :: rest) with
      | some (init, last) => some (x :: init, last)
      | none => none

private theorem splitLast?_eq_some {α : Type} :
    ∀ {xs init : List α} {last : α}, splitLast? xs = some (init, last) → xs = init ++ [last]
  | [], _, _, h => by cases h
  | [x], _, _, h => by simp [splitLast?] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | x :: y :: rest, init, last, h => by
      simp only [splitLast?] at h
      cases h1 : splitLast? (y :: rest) with
      | none => rw [h1] at h; cases h
      | some p =>
          rw [h1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := splitLast?_eq_some h1
          simp [ih]

private theorem splitLast?_eq_none {α : Type} :
    ∀ {xs : List α}, splitLast? xs = none → xs = []
  | [] => fun _ => rfl
  | [_] => fun h => by cases h
  | _ :: y :: rest => fun h => by
      simp only [splitLast?] at h
      cases h1 : splitLast? (y :: rest) with
      | none => cases splitLast?_eq_none h1
      | some _ => rw [h1] at h; cases h

/-- Outcome of one upward rebalancing step at a parent frame. -/
inductive BTreeRebalanceRes (K V : Type) where
  | done (parent : BTreeNode K V)
  | merged (parent : BTreeNode K V)

/-- Single underflow rebalancing step at parent frame `f` with underfull hole child `child`
    (matching Rust `alloc::collections::btree::fix::fix_node_underflow`):
    prefers the left sibling when `f.leftEntries` is non-empty, otherwise the right sibling;
    bulk-steals `(sib.len - child.len) / 2` entries if the sibling has `> BTREE_MIN_LEN` entries,
    or merges with the sibling otherwise. -/
def btreeRebalanceStep {K V : Type} (f : BTreeZipFrame K V) (child : BTreeNode K V) :
    BTreeRebalanceRes K V :=
  match splitLast? f.leftEntries, splitLast? f.leftChildren with
  | some (lEs, sep), some (lCs, leftSib) =>
      if BTREE_MIN_LEN < leftSib.entries.length then
        let k := (leftSib.entries.length - child.entries.length) / 2
        match stealFromLeft k leftSib sep child with
        | some (left', sep', child') =>
            .done (.internal (lEs ++ sep' :: f.rightEntries)
              (lCs ++ left' :: child' :: f.rightChildren))
        | none => .done (f.plug child)
      else
        match mergeNodes leftSib sep child with
        | some m => .merged (.internal (lEs ++ f.rightEntries) (lCs ++ m :: f.rightChildren))
        | none => .done (f.plug child)
  | _, _ =>
      match f.rightEntries, f.rightChildren with
      | sep :: rEs, rightSib :: rCs =>
          if BTREE_MIN_LEN < rightSib.entries.length then
            let k := (rightSib.entries.length - child.entries.length) / 2
            match stealFromRight k child sep rightSib with
            | some (child', sep', right') =>
                .done (.internal (f.leftEntries ++ sep' :: rEs)
                  (f.leftChildren ++ child' :: right' :: rCs))
            | none => .done (f.plug child)
          else
            match mergeNodes child sep rightSib with
            | some m => .merged (.internal (f.leftEntries ++ rEs) (f.leftChildren ++ m :: rCs))
            | none => .done (f.plug child)
      | _, _ => .done (f.plug child)

/-- Rebalance upward along zipper `z` from a possibly underfull node `child` at height `h`,
    collapsing the root via `collapseRoot` if the root becomes empty. -/
def btreeRebalanceUp {K V : Type} :
    Nat → BTreeZipper K V → BTreeNode K V → BTreeRoot K V
  | h, [], child => collapseRoot (.root h child)
  | h, f :: rest, child =>
      if BTREE_MIN_LEN ≤ child.entries.length then
        .root (h + (f :: rest).length) (BTreeZipper.plug (f :: rest) child)
      else
        match btreeRebalanceStep f child with
        | .done parent' => .root (h + (f :: rest).length) (BTreeZipper.plug rest parent')
        | .merged parent' => btreeRebalanceUp (h + 1) rest parent'

/-- Remove entry `idx` from focused leaf `es` inside zipper `z` and rebalance upward. -/
def btreeRemoveLeafKv {K V : Type} (z : BTreeZipper K V) (es : List (K × V)) (idx : Nat) :
    BTreeRoot K V :=
  btreeRebalanceUp 0 z (.leaf (es.eraseIdx idx))

private theorem interleaveEntries_repack_pair {K V : Type}
    (lEs rEs : List (K × V)) (sep : K × V)
    (lCs : List (List (K × V))) (a b : List (K × V)) (rCs : List (List (K × V)))
    (hl : lCs.length = lEs.length) :
    interleaveEntries (lEs ++ sep :: rEs) (lCs ++ a :: b :: rCs) =
      interleaveEntries lEs (lCs ++ [[]]) ++ (a ++ sep :: b) ++
        interleaveEntries rEs ([] :: rCs) := by
  have hre : lCs ++ a :: b :: rCs = (lCs ++ [a]) ++ (b :: rCs) := by simp [List.append_assoc]
  rw [hre, interleaveEntries_merge lEs rEs sep (lCs ++ [a]) (b :: rCs) (by simp [hl])]
  have hL := interleaveEntries_split_hole lEs [] lCs a [] hl
  simp only [List.append_nil, interleaveEntries] at hL
  have hR := interleaveEntries_split_hole [] rEs [] b rCs rfl
  simp only [List.nil_append, interleaveEntries] at hR
  rw [hL, hR]; simp [List.append_assoc]

private theorem mergeNodes_exactHeight {K V : Type} {h : Nat}
    {left right merged : BTreeNode K V} {sep : K × V}
    (hm : mergeNodes left sep right = some merged)
    (hl : BTreeExactHeight h left) (hr : BTreeExactHeight h right) :
    BTreeExactHeight h merged := by
  cases left with
  | leaf es1 =>
      cases right with
      | leaf es2 =>
          cases h with
          | zero => simp only [mergeNodes, Option.some.injEq] at hm; subst hm; trivial
          | succ _ => simp [BTreeExactHeight] at hl
      | internal _ _ => simp [mergeNodes] at hm
  | internal es1 cs1 =>
      cases right with
      | leaf _ => simp [mergeNodes] at hm
      | internal es2 cs2 =>
          cases h with
          | zero => simp [BTreeExactHeight] at hl
          | succ h' =>
              simp only [mergeNodes, Option.some.injEq] at hm; subst hm
              simp only [BTreeExactHeight] at hl hr ⊢
              intro c hc
              rcases List.mem_append.mp hc with h1 | h2
              · exact hl c h1
              · exact hr c h2

private theorem btreeRebalanceStep_spec {K V : Type} {h : Nat} {isRoot : Bool}
    {f : BTreeZipFrame K V} {child : BTreeNode K V}
    (hfLen : f.LenWf isRoot) (hfH : f.ExactHeight h)
    (hcCh : BTreeChildrenLenWf child) (hcH : BTreeExactHeight h child)
    (hcUnder : child.entries.length = BTREE_MIN_LEN - 1) :
    match btreeRebalanceStep f child with
    | .done p =>
        p.toList = (f.plug child).toList ∧ BTreeLenWf isRoot p ∧ BTreeHeightWf (h + 1) p
    | .merged p =>
        p.toList = (f.plug child).toList ∧
        BTreeChildrenLenWf p ∧
        BTreeExactHeight (h + 1) p ∧
        p.entries.length + 1 = f.totalEntries ∧
        p.entries.length ≤ BTREE_CAPACITY := by
  have hminEq : BTREE_MIN_LEN = 5 := rfl
  have hcapEq : BTREE_CAPACITY = 11 := rfl
  simp only [btreeRebalanceStep]
  cases hle : splitLast? f.leftEntries with
  | some lp =>
      rcases lp with ⟨lEs, sep⟩
      have hlEsEq := splitLast?_eq_some hle
      cases hlc : splitLast? f.leftChildren with
      | none =>
          exfalso
          have h1 := splitLast?_eq_none hlc
          have h2 := hfLen.2.2.1
          rw [h1, hlEsEq] at h2; simp at h2
      | some lcp =>
          rcases lcp with ⟨lCs, leftSib⟩
          have hlCsEq := splitLast?_eq_some hlc
          have hlCsLen : lCs.length = lEs.length := by
            have h2 := hfLen.2.2.1; rw [hlEsEq, hlCsEq] at h2; simp at h2; omega
          have hLeftSibLen : BTreeLenWf false leftSib :=
            hfLen.2.2.2.2.1 leftSib (by rw [hlCsEq]; simp)
          have hLeftSibH : BTreeExactHeight h leftSib :=
            hfH.1 leftSib (by rw [hlCsEq]; simp)
          have hPlugEq : (f.plug child).toList =
              interleaveEntries lEs (lCs.map BTreeNode.toList ++ [[]]) ++
                (leftSib.toList ++ sep :: child.toList) ++
                interleaveEntries f.rightEntries ([] :: f.rightChildren.map BTreeNode.toList) := by
            have hEsRep : f.leftEntries ++ f.rightEntries = lEs ++ sep :: f.rightEntries := by
              rw [hlEsEq]; simp [List.append_assoc]
            have hCsRep : f.leftChildren ++ child :: f.rightChildren =
                lCs ++ leftSib :: child :: f.rightChildren := by
              rw [hlCsEq]; simp [List.append_assoc]
            simp only [BTreeZipFrame.plug, BTreeNode.toList_internal, hEsRep, hCsRep,
              List.map_append, List.map_cons]
            exact interleaveEntries_repack_pair lEs f.rightEntries sep
              (lCs.map BTreeNode.toList) leftSib.toList child.toList
              (f.rightChildren.map BTreeNode.toList) (by simp [hlCsLen])
          by_cases hGtMin : BTREE_MIN_LEN < leftSib.entries.length
          · simp only [hGtMin, ↓reduceIte]
            let k := (leftSib.entries.length - child.entries.length) / 2
            have hLeftLe : leftSib.entries.length ≤ BTREE_CAPACITY := btreeLenWf_entries_le hLeftSibLen
            have hkBounds : 1 ≤ k ∧ k ≤ leftSib.entries.length ∧
                BTREE_MIN_LEN + k ≤ leftSib.entries.length ∧
                leftSib.entries.length - k ≤ BTREE_CAPACITY ∧
                BTREE_MIN_LEN ≤ child.entries.length + k ∧
                child.entries.length + k ≤ BTREE_CAPACITY := by
              dsimp only [k]; omega
            cases hst : stealFromLeft k leftSib sep child with
            | none =>
                exfalso
                cases leftSib with
                | leaf es1 =>
                    cases child with
                    | leaf es2 =>
                        simp only [stealFromLeft] at hst
                        have hnot : ¬ (k = 0 ∨ es1.length < k) := by
                          simp only [BTreeNode.entries] at hkBounds; omega
                        simp only [hnot, ↓reduceIte] at hst
                        cases hget : es1[es1.length - k]? with
                        | none =>
                            have := List.getElem?_eq_none_iff.mp hget
                            simp only [BTreeNode.entries] at hkBounds; omega
                        | some _ => rw [hget] at hst; cases hst
                    | internal _ _ =>
                        cases h with
                        | zero => simp [BTreeExactHeight] at hcH
                        | succ _ => simp [BTreeExactHeight] at hLeftSibH
                | internal es1 cs1 =>
                    cases child with
                    | leaf _ =>
                        cases h with
                        | zero => simp [BTreeExactHeight] at hLeftSibH
                        | succ _ => simp [BTreeExactHeight] at hcH
                    | internal es2 cs2 =>
                        simp only [stealFromLeft] at hst
                        have hnot : ¬ (k = 0 ∨ es1.length < k) := by
                          simp only [BTreeNode.entries] at hkBounds; omega
                        simp only [hnot, ↓reduceIte] at hst
                        cases hget : es1[es1.length - k]? with
                        | none =>
                            have := List.getElem?_eq_none_iff.mp hget
                            simp only [BTreeNode.entries] at hkBounds; omega
                        | some _ => rw [hget] at hst; cases hst
            | some tri =>
                rcases tri with ⟨left', sep', child'⟩
                dsimp only
                have hStList := stealFromLeft_toList hst (by
                  cases leftSib with
                  | leaf _ => trivial
                  | internal _ _ => exact ((btreeLenWf_internal_iff ..).mp hLeftSibLen).2.2.1)
                have hStLen := stealFromLeft_lenWf hst (btreeChildrenLenWf_of_lenWf hLeftSibLen)
                  hcCh hkBounds.2.2.1 hkBounds.2.2.2.1 hkBounds.2.2.2.2.1 hkBounds.2.2.2.2.2
                have hStH := stealFromLeft_heightWf hst hLeftSibH.toBTreeHeightWf hcH.toBTreeHeightWf
                refine ⟨?_, ?_, ?_⟩
                · simp only [BTreeNode.toList_internal, List.map_append, List.map_cons]
                  rw [interleaveEntries_repack_pair lEs f.rightEntries sep'
                    (lCs.map BTreeNode.toList) left'.toList child'.toList
                    (f.rightChildren.map BTreeNode.toList) (by simp [hlCsLen]), hStList, ← hPlugEq]
                · rw [btreeLenWf_internal_iff]
                  have hTotEq : (lEs ++ sep' :: f.rightEntries).length = f.totalEntries := by
                    simp [BTreeZipFrame.totalEntries, hlEsEq]; omega
                  refine ⟨by simpa [hTotEq] using hfLen.1, by simpa [hTotEq] using hfLen.2.1,
                    by simp [hlCsLen, hfLen.2.2.2.1]; omega, ?_⟩
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hfLen.2.2.2.2.1 c (by rw [hlCsEq]; exact List.mem_append_left _ h1)
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact hStLen.1
                    · rcases List.mem_cons.mp h3 with rfl | h4
                      · exact hStLen.2
                      · exact hfLen.2.2.2.2.2 c h4
                · rw [btreeHeightWf_internal_iff]
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact (hfH.1 c (by rw [hlCsEq]; exact List.mem_append_left _ h1)).toBTreeHeightWf
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact hStH.1
                    · rcases List.mem_cons.mp h3 with rfl | h4
                      · exact hStH.2
                      · exact (hfH.2 c h4).toBTreeHeightWf
          · simp only [hGtMin, ↓reduceIte]
            have hLeftEq5 : leftSib.entries.length = BTREE_MIN_LEN := by
              have hge : BTREE_MIN_LEN ≤ leftSib.entries.length := by
                cases leftSib with
                | leaf _ =>
                    rw [btreeLenWf_leaf_iff] at hLeftSibLen; exact hLeftSibLen.1
                | internal _ _ =>
                    rw [btreeLenWf_internal_iff] at hLeftSibLen; exact hLeftSibLen.1
              omega
            cases hm : mergeNodes leftSib sep child with
            | none =>
                exfalso
                cases leftSib <;> cases child <;> simp [mergeNodes] at hm
                · cases h with | zero => simp [BTreeExactHeight] at hcH | succ _ => simp [BTreeExactHeight] at hLeftSibH
                · cases h with | zero => simp [BTreeExactHeight] at hLeftSibH | succ _ => simp [BTreeExactHeight] at hcH
            | some m =>
                dsimp only
                have hMList := mergeNodes_toList hm (by
                  cases leftSib with
                  | leaf _ => trivial
                  | internal _ _ => exact ((btreeLenWf_internal_iff ..).mp hLeftSibLen).2.2.1)
                have hMLen := mergeNodes_lenWf (isRoot := false) hm
                  (btreeChildrenLenWf_of_lenWf hLeftSibLen) hcCh
                  (Or.inr (by omega)) (by omega)
                have hMH := mergeNodes_exactHeight hm hLeftSibH hcH
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · simp only [BTreeNode.toList_internal, List.map_append, List.map_cons]
                  rw [interleaveEntries_split_hole lEs f.rightEntries
                    (lCs.map BTreeNode.toList) m.toList (f.rightChildren.map BTreeNode.toList)
                    (by simp [hlCsLen]), hMList, ← hPlugEq]
                · rw [btreeChildrenLenWf_internal]
                  refine ⟨by simp [hlCsLen, hfLen.2.2.2.1]; omega, ?_⟩
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hfLen.2.2.2.2.1 c (by rw [hlCsEq]; exact List.mem_append_left _ h1)
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact hMLen
                    · exact hfLen.2.2.2.2.2 c h3
                · simp only [BTreeExactHeight]
                  intro c hc
                  rcases List.mem_append.mp hc with h1 | h2
                  · exact hfH.1 c (by rw [hlCsEq]; exact List.mem_append_left _ h1)
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact hMH
                    · exact hfH.2 c h3
                · simp [BTreeNode.entries, BTreeZipFrame.totalEntries, hlEsEq]; omega
                · have h2 := hfLen.2.1
                  simp [BTreeNode.entries, BTreeZipFrame.totalEntries, hlEsEq] at h2 ⊢; omega
  | none =>
      have hlEsNil := splitLast?_eq_none hle
      have hlCsNil : f.leftChildren = [] := by
        have h2 := hfLen.2.2.1; rw [hlEsNil] at h2; exact List.eq_nil_of_length_eq_zero h2
      cases hrEs : f.rightEntries with
      | nil =>
          exfalso
          have h1 := hfLen.1
          simp only [BTreeZipFrame.totalEntries, hlEsNil, hrEs, List.length_nil] at h1
          cases isRoot <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 <;> omega
      | cons sep rEs =>
          cases hrCs : f.rightChildren with
          | nil =>
              exfalso
              have h2 := hfLen.2.2.2.1; rw [hrEs, hrCs] at h2; simp at h2
          | cons rightSib rCs =>
              have hRightSibLen : BTreeLenWf false rightSib :=
                hfLen.2.2.2.2.2 rightSib (by rw [hrCs]; simp)
              have hRightSibH : BTreeExactHeight h rightSib :=
                hfH.2 rightSib (by rw [hrCs]; simp)
              have hPlugEq : (f.plug child).toList =
                  (child.toList ++ sep :: rightSib.toList) ++
                    interleaveEntries rEs ([] :: rCs.map BTreeNode.toList) := by
                simp only [BTreeZipFrame.plug, BTreeNode.toList_internal, hlEsNil, hlCsNil,
                  hrEs, hrCs, List.nil_append, List.map_cons]
                have h1 := interleaveEntries_repack_pair [] rEs sep [] child.toList
                  rightSib.toList (rCs.map BTreeNode.toList) rfl
                simpa [interleaveEntries] using h1
              by_cases hGtMin : BTREE_MIN_LEN < rightSib.entries.length
              · simp only [hGtMin, ↓reduceIte]
                let k := (rightSib.entries.length - child.entries.length) / 2
                have hRightLe : rightSib.entries.length ≤ BTREE_CAPACITY :=
                  btreeLenWf_entries_le hRightSibLen
                have hkBounds : 1 ≤ k ∧ k ≤ rightSib.entries.length ∧
                    BTREE_MIN_LEN ≤ child.entries.length + k ∧
                    child.entries.length + k ≤ BTREE_CAPACITY ∧
                    BTREE_MIN_LEN + k ≤ rightSib.entries.length ∧
                    rightSib.entries.length - k ≤ BTREE_CAPACITY := by
                  dsimp only [k]; omega
                cases hst : stealFromRight k child sep rightSib with
                | none =>
                    exfalso
                    cases child with
                    | leaf es1 =>
                        cases rightSib with
                        | leaf es2 =>
                            simp only [stealFromRight] at hst
                            have hne0 : k ≠ 0 := by omega
                            simp only [hne0, ↓reduceIte] at hst
                            cases hget : es2[k - 1]? with
                            | none =>
                                have := List.getElem?_eq_none_iff.mp hget
                                simp only [BTreeNode.entries] at hkBounds; omega
                            | some _ => rw [hget] at hst; cases hst
                        | internal _ _ =>
                            cases h with
                            | zero => simp [BTreeExactHeight] at hRightSibH
                            | succ _ => simp [BTreeExactHeight] at hcH
                    | internal es1 cs1 =>
                        cases rightSib with
                        | leaf _ =>
                            cases h with
                            | zero => simp [BTreeExactHeight] at hcH
                            | succ _ => simp [BTreeExactHeight] at hRightSibH
                        | internal es2 cs2 =>
                            simp only [stealFromRight] at hst
                            have hne0 : k ≠ 0 := by omega
                            simp only [hne0, ↓reduceIte] at hst
                            cases hget : es2[k - 1]? with
                            | none =>
                                have := List.getElem?_eq_none_iff.mp hget
                                simp only [BTreeNode.entries] at hkBounds; omega
                            | some _ => rw [hget] at hst; cases hst
                | some tri =>
                    rcases tri with ⟨child', sep', right'⟩
                    dsimp only
                    have hStList := stealFromRight_toList hst
                      (by cases child with | leaf _ => trivial | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hcCh).1)
                      (by cases rightSib with | leaf _ => trivial | internal _ _ => exact ((btreeLenWf_internal_iff ..).mp hRightSibLen).2.2.1)
                    have hStLen := stealFromRight_lenWf hst hcCh
                      (btreeChildrenLenWf_of_lenWf hRightSibLen)
                      hkBounds.2.2.1 hkBounds.2.2.2.1 hkBounds.2.2.2.2.1 hkBounds.2.2.2.2.2
                    have hStH := stealFromRight_heightWf hst hcH.toBTreeHeightWf
                      hRightSibH.toBTreeHeightWf
                    refine ⟨?_, ?_, ?_⟩
                    · simp only [BTreeNode.toList_internal, hlEsNil, hlCsNil, List.nil_append,
                        List.map_cons]
                      have h1 := interleaveEntries_repack_pair [] rEs sep' [] child'.toList
                        right'.toList (rCs.map BTreeNode.toList) rfl
                      simp only [List.nil_append, interleaveEntries] at h1
                      simp only [interleaveEntries]
                      rw [h1, hStList, ← hPlugEq]
                    · rw [btreeLenWf_internal_iff]
                      have hTotEq : (f.leftEntries ++ sep' :: rEs).length = f.totalEntries := by
                        simp [BTreeZipFrame.totalEntries, hrEs]
                      have hrLen := hfLen.2.2.2.1; rw [hrEs, hrCs] at hrLen; simp at hrLen
                      refine ⟨by simpa [hTotEq] using hfLen.1, by simpa [hTotEq] using hfLen.2.1,
                        by simp [hlEsNil, hlCsNil, hrLen], ?_⟩
                      intro c hc
                      simp only [hlCsNil, List.nil_append, List.mem_cons] at hc
                      rcases hc with rfl | rfl | hrest
                      · exact hStLen.1
                      · exact hStLen.2
                      · exact hfLen.2.2.2.2.2 c (by rw [hrCs]; exact List.mem_cons_of_mem _ hrest)
                    · rw [btreeHeightWf_internal_iff]
                      intro c hc
                      simp only [hlCsNil, List.nil_append, List.mem_cons] at hc
                      rcases hc with rfl | rfl | hrest
                      · exact hStH.1
                      · exact hStH.2
                      · exact (hfH.2 c (by rw [hrCs]; exact List.mem_cons_of_mem _ hrest)).toBTreeHeightWf
              · simp only [hGtMin, ↓reduceIte]
                have hRightEq5 : rightSib.entries.length = BTREE_MIN_LEN := by
                  have hge : BTREE_MIN_LEN ≤ rightSib.entries.length := by
                    cases rightSib with
                    | leaf _ =>
                        rw [btreeLenWf_leaf_iff] at hRightSibLen; exact hRightSibLen.1
                    | internal _ _ =>
                        rw [btreeLenWf_internal_iff] at hRightSibLen; exact hRightSibLen.1
                  omega
                cases hm : mergeNodes child sep rightSib with
                | none =>
                    exfalso
                    cases child <;> cases rightSib <;> simp [mergeNodes] at hm
                    · cases h with | zero => simp [BTreeExactHeight] at hRightSibH | succ _ => simp [BTreeExactHeight] at hcH
                    · cases h with | zero => simp [BTreeExactHeight] at hcH | succ _ => simp [BTreeExactHeight] at hRightSibH
                | some m =>
                    dsimp only
                    have hMList := mergeNodes_toList hm
                      (by cases child with | leaf _ => trivial | internal _ _ => exact ((btreeChildrenLenWf_internal ..).mp hcCh).1)
                    have hMLen := mergeNodes_lenWf (isRoot := false) hm hcCh
                      (btreeChildrenLenWf_of_lenWf hRightSibLen)
                      (Or.inr (by omega)) (by omega)
                    have hMH := mergeNodes_exactHeight hm hcH hRightSibH
                    have hrLen := hfLen.2.2.2.1; rw [hrEs, hrCs] at hrLen; simp at hrLen
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · simp only [BTreeNode.toList_internal, hlEsNil, hlCsNil, List.nil_append,
                        List.map_cons]
                      have h1 := interleaveEntries_split_hole [] rEs [] m.toList
                        (rCs.map BTreeNode.toList) rfl
                      simp only [List.nil_append, interleaveEntries] at h1
                      rw [h1, hMList, ← hPlugEq]
                    · rw [btreeChildrenLenWf_internal]
                      refine ⟨by simp [hlEsNil, hlCsNil, hrLen], ?_⟩
                      intro c hc
                      simp only [hlCsNil, List.nil_append, List.mem_cons] at hc
                      rcases hc with rfl | hrest
                      · exact hMLen
                      · exact hfLen.2.2.2.2.2 c (by rw [hrCs]; exact List.mem_cons_of_mem _ hrest)
                    · simp only [BTreeExactHeight]
                      intro c hc
                      simp only [hlCsNil, List.nil_append, List.mem_cons] at hc
                      rcases hc with rfl | hrest
                      · exact hMH
                      · exact hfH.2 c (by rw [hrCs]; exact List.mem_cons_of_mem _ hrest)
                    · simp [BTreeNode.entries, BTreeZipFrame.totalEntries, hlEsNil, hrEs]
                    · have h2 := hfLen.2.1
                      simp [BTreeNode.entries, BTreeZipFrame.totalEntries, hlEsNil, hrEs] at h2 ⊢
                      omega

theorem btreeRebalanceUp_toList {K V : Type} :
    ∀ (h : Nat) (z : BTreeZipper K V) (child : BTreeNode K V),
      BTreeZipper.LenWf z →
      BTreeZipper.ExactHeight h z →
      BTreeChildrenLenWf child →
      BTreeExactHeight h child →
      child.entries.length ≤ BTREE_CAPACITY →
      (z ≠ [] → BTREE_MIN_LEN - 1 ≤ child.entries.length) →
      (btreeRebalanceUp h z child).toList = (BTreeZipper.plug z child).toList
  | h, [], child, _, _, _, _, _, _ => by
      simp only [btreeRebalanceUp]
      rw [collapseRoot_toList]
      rfl
  | h, f :: rest, child, hz, ⟨hfH, hrestH⟩, hcCh, hcH, hcMax, hcMin => by
      have hZlens := BTreeZipper.frame_lengths_of_lenWf hz
      have hfRoot : f.LenWf rest.isEmpty ∧ BTreeZipper.LenWf rest := by
        cases rest with
        | nil => exact ⟨hz, trivial⟩
        | cons _ _ => exact ⟨hz.1, hz.2⟩
      simp only [btreeRebalanceUp]
      split
      · rfl
      · rename_i hltMin
        have hcUnder : child.entries.length = BTREE_MIN_LEN - 1 := by
          have := hcMin (by simp); omega
        have hstep := btreeRebalanceStep_spec hfRoot.1 hfH hcCh hcH hcUnder
        cases hres : btreeRebalanceStep f child with
        | done p =>
            rw [hres] at hstep
            have hrestLeft := fun g hg => (hZlens g (List.mem_cons_of_mem _ hg)).1
            simp only [BTreeRoot.toList, BTreeZipper.plug_step]
            rw [BTreeZipper.toList_plug rest p hrestLeft,
              BTreeZipper.toList_plug rest (f.plug child) hrestLeft, hstep.1]
        | merged p =>
            rw [hres] at hstep
            have hpMin : rest ≠ [] → BTREE_MIN_LEN - 1 ≤ p.entries.length := by
              intro hne
              have hre : rest.isEmpty = false := by
                cases rest with | nil => contradiction | cons _ _ => rfl
              have h1 := hfRoot.1.1; rw [hre] at h1; simp at h1
              have := hstep.2.2.2.1; omega
            have ih := btreeRebalanceUp_toList (h + 1) rest p hfRoot.2 hrestH
              hstep.2.1 hstep.2.2.1 hstep.2.2.2.2 hpMin
            rw [ih]
            have hrestLeft := fun g hg => (hZlens g (List.mem_cons_of_mem _ hg)).1
            simp only [BTreeZipper.plug_step]
            rw [BTreeZipper.toList_plug rest p hrestLeft,
              BTreeZipper.toList_plug rest (f.plug child) hrestLeft, hstep.1]

theorem btreeRebalanceUp_inv {K V : Type} (ord : StrictOrder K) :
    ∀ (h : Nat) (z : BTreeZipper K V) (child : BTreeNode K V),
      BTreeZipper.LenWf z →
      BTreeZipper.ExactHeight h z →
      BTreeChildrenLenWf child →
      BTreeExactHeight h child →
      child.entries.length ≤ BTREE_CAPACITY →
      (z ≠ [] → BTREE_MIN_LEN - 1 ≤ child.entries.length) →
      BTreeSorted ord (BTreeZipper.plug z child) →
      BTreeRootInv ord (btreeRebalanceUp h z child)
  | h, [], child, _, _, hcCh, hcH, hcMax, _, hSort => by
      simp only [btreeRebalanceUp, BTreeZipper.plug] at hSort ⊢
      cases child with
      | leaf es =>
          have h0 : h = 0 := by cases h with | zero => rfl | succ _ => simp [BTreeExactHeight] at hcH
          subst h0
          simp only [collapseRoot, BTreeRootInv, BTreeInv]
          exact ⟨(btreeLenWf_leaf_iff true es).mpr ⟨trivial, hcMax⟩, btreeHeightWf_leaf es, hSort⟩
      | internal es cs =>
          cases h with
          | zero => simp [BTreeExactHeight] at hcH
          | succ h' =>
              cases es with
              | nil =>
                  simp only [btreeChildrenLenWf_internal, List.length_nil] at hcCh
                  cases cs with
                  | nil => simp at hcCh
                  | cons only rest =>
                      cases rest with
                      | cons _ _ => simp at hcCh
                      | nil =>
                          simp only [BTreeExactHeight] at hcH
                          have hOnlyInv : BTreeInv ord false h' only :=
                            ⟨hcCh.2 only (List.mem_cons_self ..),
                             (hcH only (List.mem_cons_self ..)).toBTreeHeightWf,
                             by simpa [BTreeSorted, interleaveEntries] using hSort⟩
                          exact collapseRoot_inv ord hOnlyInv
              | cons e es' =>
                  simp only [collapseRoot, BTreeRootInv, BTreeInv]
                  rw [btreeChildrenLenWf_internal] at hcCh
                  refine ⟨(btreeLenWf_internal_iff ..).mpr ⟨by simp, hcMax, hcCh.1, hcCh.2⟩,
                    hcH.toBTreeHeightWf, hSort⟩
  | h, f :: rest, child, hz, ⟨hfH, hrestH⟩, hcCh, hcH, hcMax, hcMin, hSort => by
      have hZlens := BTreeZipper.frame_lengths_of_lenWf hz
      have hfRoot : f.LenWf rest.isEmpty ∧ BTreeZipper.LenWf rest := by
        cases rest with
        | nil => exact ⟨hz, trivial⟩
        | cons _ _ => exact ⟨hz.1, hz.2⟩
      simp only [btreeRebalanceUp]
      split
      · rename_i hgeMin
        have hcLen : BTreeLenWf false child := by
          cases child with
          | leaf es => exact (btreeLenWf_leaf_iff false es).mpr ⟨hgeMin, hcMax⟩
          | internal es cs =>
              rw [btreeChildrenLenWf_internal] at hcCh
              exact (btreeLenWf_internal_iff ..).mpr ⟨hgeMin, hcMax, hcCh.1, hcCh.2⟩
        exact ⟨BTreeZipper.lenWf_plug (f :: rest) child hz (by simpa using hcLen),
          BTreeZipper.heightWf_plug (f :: rest) h child ⟨hfH.toHeightWf, hrestH.toHeightWf⟩
            hcH.toBTreeHeightWf, hSort⟩
      · rename_i hltMin
        have hcUnder : child.entries.length = BTREE_MIN_LEN - 1 := by
          have := hcMin (by simp); omega
        have hstep := btreeRebalanceStep_spec hfRoot.1 hfH hcCh hcH hcUnder
        have hrestLeft := fun g hg => (hZlens g (List.mem_cons_of_mem _ hg)).1
        cases hres : btreeRebalanceStep f child with
        | done p =>
            rw [hres] at hstep
            have hpSort : BTreeSorted ord (BTreeZipper.plug rest p) := by
              unfold BTreeSorted at hSort ⊢
              rw [BTreeZipper.toList_plug rest p hrestLeft, hstep.1,
                ← BTreeZipper.toList_plug rest (f.plug child) hrestLeft]
              exact hSort
            have hpH := BTreeZipper.heightWf_plug rest (h + 1) p hrestH.toHeightWf hstep.2.2
            exact ⟨BTreeZipper.lenWf_plug rest p hfRoot.2
                (by cases hre : rest.isEmpty <;> simpa [hre] using hstep.2.1),
              by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpH,
              hpSort⟩
        | merged p =>
            rw [hres] at hstep
            have hpMin : rest ≠ [] → BTREE_MIN_LEN - 1 ≤ p.entries.length := by
              intro hne
              have hre : rest.isEmpty = false := by
                cases rest with | nil => contradiction | cons _ _ => rfl
              have h1 := hfRoot.1.1; rw [hre] at h1; simp at h1
              have := hstep.2.2.2.1; omega
            have hpSort : BTreeSorted ord (BTreeZipper.plug rest p) := by
              unfold BTreeSorted at hSort ⊢
              rw [BTreeZipper.toList_plug rest p hrestLeft, hstep.1,
                ← BTreeZipper.toList_plug rest (f.plug child) hrestLeft]
              exact hSort
            exact btreeRebalanceUp_inv ord (h + 1) rest p hfRoot.2 hrestH
              hstep.2.1 hstep.2.2.1 hstep.2.2.2.2 hpMin hpSort

theorem btreeRemoveLeafKv_toList {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.ExactHeight 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hget : es[idx]? = some (k, v)) :
    (btreeRemoveLeafKv z es idx).toList =
      removeListKey ord (BTreeZipper.plug z (.leaf es)).toList k := by
  have hZleft := fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hEraseMax : (es.eraseIdx idx).length ≤ BTREE_CAPACITY := by
    have hmax : es.length ≤ BTREE_CAPACITY := by
      cases hze : z.isEmpty <;>
        simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_leaf_iff] at hLenL <;>
        exact hLenL.2
    rw [List.length_eraseIdx_of_lt hlt]; omega
  have hEraseMin : z ≠ [] → BTREE_MIN_LEN - 1 ≤ (es.eraseIdx idx).length := by
    intro hne
    have hze : z.isEmpty = false := by cases z with | nil => contradiction | cons _ _ => rfl
    rw [hze] at hLenL; simp only [Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff] at hLenL
    rw [List.length_eraseIdx_of_lt hlt]; omega
  rw [btreeRemoveLeafKv,
    btreeRebalanceUp_toList 0 z (.leaf (es.eraseIdx idx)) hLenZ hHeightZ (by simp) trivial
      hEraseMax hEraseMin,
    BTreeZipper.toList_plug z (.leaf (es.eraseIdx idx)) hZleft,
    BTreeZipper.toList_plug z (.leaf es) hZleft, BTreeNode.toList_leaf, BTreeNode.toList_leaf]
  have hPlugSort := hSort
  unfold BTreeSorted at hPlugSort
  rw [BTreeZipper.toList_plug z (.leaf es) hZleft, BTreeNode.toList_leaf,
    List.map_append, List.map_append, listStrictSorted_split, listStrictSorted_split] at hPlugSort
  have hkMem : k ∈ es.map Prod.fst := List.mem_map.mpr ⟨(k, v), List.mem_of_getElem? hget, rfl⟩
  have hLeftNone : lookupList ord (BTreeZipper.leftToList z) k = none :=
    lookupList_none_of_all_lt ord (fun p hp =>
      hPlugSort.1.2.2 p.1 (List.mem_map_of_mem hp) k hkMem)
  have hEraseEq : es.eraseIdx idx = removeListKey ord es k :=
    (removeListKey_eraseIdx ord hPlugSort.1.2.1 hget).symm
  have hEsSome : lookupList ord es k = some v := by
    have h1 := List.take_append_drop idx es
    have hhe := (List.getElem?_eq_some_iff.mp hget).2
    rw [List.drop_eq_getElem_cons hlt, hhe] at h1
    have hsortEs := hPlugSort.1.2.1
    rw [← h1, List.map_append, List.map_cons, listStrictSorted_append_cons] at hsortEs
    rw [← h1, lookupList_append,
      lookupList_none_of_all_lt ord (fun p hp => hsortEs.2.2.1 p.1 (List.mem_map_of_mem hp))]
    simp [lookupList, ord.cmp_refl]
  calc BTreeZipper.leftToList z ++ es.eraseIdx idx ++ BTreeZipper.rightToList z
      = BTreeZipper.leftToList z ++ (removeListKey ord es k ++ BTreeZipper.rightToList z) := by
          rw [hEraseEq, List.append_assoc]
    _ = BTreeZipper.leftToList z ++ removeListKey ord (es ++ BTreeZipper.rightToList z) k := by
          rw [removeListKey_append_of_some_left ord hEsSome]
    _ = removeListKey ord (BTreeZipper.leftToList z ++ (es ++ BTreeZipper.rightToList z)) k :=
          (removeListKey_append_of_none_left ord hLeftNone).symm
    _ = removeListKey ord (BTreeZipper.leftToList z ++ es ++ BTreeZipper.rightToList z) k := by
          rw [List.append_assoc]

theorem btreeRemoveLeafKv_inv {K V : Type} (ord : StrictOrder K)
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.ExactHeight 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.leaf es)))
    (hget : es[idx]? = some (k, v)) :
    BTreeRootInv ord (btreeRemoveLeafKv z es idx) := by
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hEraseMax : (es.eraseIdx idx).length ≤ BTREE_CAPACITY := by
    have hmax : es.length ≤ BTREE_CAPACITY := by
      cases hze : z.isEmpty <;>
        simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_leaf_iff] at hLenL <;>
        exact hLenL.2
    rw [List.length_eraseIdx_of_lt hlt]; omega
  have hEraseMin : z ≠ [] → BTREE_MIN_LEN - 1 ≤ (es.eraseIdx idx).length := by
    intro hne
    have hze : z.isEmpty = false := by cases z with | nil => contradiction | cons _ _ => rfl
    rw [hze] at hLenL; simp only [Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff] at hLenL
    rw [List.length_eraseIdx_of_lt hlt]; omega
  have hNewSort : BTreeSorted ord (BTreeZipper.plug z (.leaf (es.eraseIdx idx))) := by
    have htl := btreeRemoveLeafKv_toList ord hLenZ hHeightZ hLenL hSort hget
    rw [btreeRemoveLeafKv,
      btreeRebalanceUp_toList 0 z (.leaf (es.eraseIdx idx)) hLenZ hHeightZ (by simp) trivial
        hEraseMax hEraseMin] at htl
    unfold BTreeSorted
    rw [htl]
    exact removeListKey_sorted ord hSort k
  exact btreeRebalanceUp_inv ord 0 z (.leaf (es.eraseIdx idx)) hLenZ hHeightZ (by simp) trivial
    hEraseMax hEraseMin hNewSort

theorem btreeRemoveLeafKv_size {K V : Type}
    {z : BTreeZipper K V} {es : List (K × V)} {idx : Nat} {k : K} {v : V}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.ExactHeight 0 z)
    (hLenL : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hget : es[idx]? = some (k, v)) :
    (btreeRemoveLeafKv z es idx).size + 1 = (BTreeZipper.plug z (.leaf es)).size := by
  have hZleft := fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hEraseMax : (es.eraseIdx idx).length ≤ BTREE_CAPACITY := by
    have hmax : es.length ≤ BTREE_CAPACITY := by
      cases hze : z.isEmpty <;>
        simp only [hze, ↓reduceIte, Bool.false_eq_true, btreeLenWf_leaf_iff] at hLenL <;>
        exact hLenL.2
    rw [List.length_eraseIdx_of_lt hlt]; omega
  have hEraseMin : z ≠ [] → BTREE_MIN_LEN - 1 ≤ (es.eraseIdx idx).length := by
    intro hne
    have hze : z.isEmpty = false := by cases z with | nil => contradiction | cons _ _ => rfl
    rw [hze] at hLenL; simp only [Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff] at hLenL
    rw [List.length_eraseIdx_of_lt hlt]; omega
  simp only [BTreeRoot.size, BTreeNode.size, btreeRemoveLeafKv,
    btreeRebalanceUp_toList 0 z (.leaf (es.eraseIdx idx)) hLenZ hHeightZ (by simp) trivial
      hEraseMax hEraseMin,
    BTreeZipper.toList_plug z _ hZleft, BTreeNode.toList_leaf, List.length_append,
    List.length_eraseIdx_of_lt hlt]
  omega

/-! ## 5. Node-Count Accounting & Post-Order Destruction (`IntoIter::dying_next` / `drop_glue`) -/

namespace BTreeNode

mutual
  /-- Number of heap-allocated nodes (`LeafNode` + `InternalNode`) in a subtree (`≥ 1`). -/
  def nodeCount {K V : Type} : BTreeNode K V → Nat
    | .leaf _ => 1
    | .internal _ cs => 1 + nodeCountChildren cs

  def nodeCountChildren {K V : Type} : List (BTreeNode K V) → Nat
    | [] => 0
    | c :: rest => nodeCount c + nodeCountChildren rest
end

theorem nodeCountChildren_eq_sum {K V : Type} :
    ∀ cs : List (BTreeNode K V), nodeCountChildren cs = (cs.map nodeCount).sum
  | [] => by simp [nodeCountChildren]
  | _ :: rest => by simp [nodeCountChildren, nodeCountChildren_eq_sum rest]

@[simp] theorem nodeCount_leaf {K V : Type} (es : List (K × V)) :
    (BTreeNode.leaf es).nodeCount = 1 := by simp [nodeCount]

@[simp] theorem nodeCount_internal {K V : Type} (es : List (K × V)) (cs : List (BTreeNode K V)) :
    (BTreeNode.internal es cs).nodeCount = 1 + (cs.map nodeCount).sum := by
  simp [nodeCount, nodeCountChildren_eq_sum]

theorem nodeCount_pos {K V : Type} (t : BTreeNode K V) : 1 ≤ t.nodeCount := by
  cases t <;> simp

end BTreeNode

namespace BTreeRoot

/-- Number of heap-allocated nodes in a `BTreeRoot` (`0` when `.empty`, `≥ 1` when allocated). -/
def nodeCount {K V : Type} : BTreeRoot K V → Nat
  | .empty => 0
  | .root _ t => t.nodeCount

@[simp] theorem nodeCount_empty {K V : Type} :
    (BTreeRoot.empty : BTreeRoot K V).nodeCount = 0 := by simp [nodeCount]

@[simp] theorem nodeCount_root {K V : Type} (h : Nat) (t : BTreeNode K V) :
    (BTreeRoot.root h t).nodeCount = t.nodeCount := by simp [nodeCount]

end BTreeRoot

namespace BTreeZipFrame

/-- Number of heap-allocated nodes owned by a zipper frame (parent + sibling subtrees). -/
def nodeCount {K V : Type} (f : BTreeZipFrame K V) : Nat :=
  1 + (f.leftChildren.map BTreeNode.nodeCount).sum + (f.rightChildren.map BTreeNode.nodeCount).sum

theorem nodeCount_plug {K V : Type} (f : BTreeZipFrame K V) (child : BTreeNode K V) :
    (f.plug child).nodeCount = f.nodeCount + child.nodeCount := by
  simp [plug, nodeCount, List.map_append, List.sum_append]
  omega

end BTreeZipFrame

namespace BTreeZipper

/-- Total heap-allocated nodes owned by all frames along a zipper. -/
def nodeCount {K V : Type} (z : BTreeZipper K V) : Nat :=
  (z.map BTreeZipFrame.nodeCount).sum

theorem nodeCount_plug {K V : Type} :
    ∀ (z : BTreeZipper K V) (child : BTreeNode K V),
      (BTreeZipper.plug z child).nodeCount = z.nodeCount + child.nodeCount
  | [], child => by simp [plug, nodeCount]
  | f :: rest, child => by
      simp only [plug]
      rw [nodeCount_plug rest (f.plug child), f.nodeCount_plug child]
      simp only [nodeCount, List.map_cons, List.sum_cons]
      omega

end BTreeZipper

/-- One active ancestor frame on the right-spine stack of a post-order dying iterator
    (`IntoIter::dying_next` / `drop_glue<BTreeSet<K>>`). -/
structure BTreeDyingFrame (K V : Type) where
  remainingEntries : List (K × V)
  remainingChildren : List (BTreeNode K V)

namespace BTreeDyingFrame

def toList {K V : Type} (f : BTreeDyingFrame K V) : List (K × V) :=
  interleaveEntries f.remainingEntries ([] :: f.remainingChildren.map BTreeNode.toList)

def nodeCount {K V : Type} (f : BTreeDyingFrame K V) : Nat :=
  1 + (f.remainingChildren.map BTreeNode.nodeCount).sum

end BTreeDyingFrame

/-- Pure state of `IntoIter::dying_next` / post-order tree destruction:
    either `.done` (zero allocated nodes remain) or `.active curLeaf ancestors`
    (holding the current leaf's remaining entries and the stack of active parent frames). -/
inductive BTreeDyingState (K V : Type) where
  | done
  | active (curLeaf : List (K × V)) (ancestors : List (BTreeDyingFrame K V))

/-- Structural invariant sufficient for post-order destruction: every internal node in a subtree
    has `children.length = entries.length + 1`. -/
def BTreeEdgeCountWf {K V : Type} : BTreeNode K V → Prop
  | .leaf _ => True
  | .internal es cs => cs.length = es.length + 1 ∧ ∀ c ∈ cs, BTreeEdgeCountWf c
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_of_mem_children (by assumption)

theorem btreeEdgeCountWf_leaf {K V : Type} (es : List (K × V)) :
    BTreeEdgeCountWf (.leaf es : BTreeNode K V) := by
  unfold BTreeEdgeCountWf; trivial

theorem btreeEdgeCountWf_internal_iff {K V : Type}
    (es : List (K × V)) (cs : List (BTreeNode K V)) :
    BTreeEdgeCountWf (.internal es cs) ↔
      cs.length = es.length + 1 ∧ ∀ c ∈ cs, BTreeEdgeCountWf c := by
  constructor
  · intro h; unfold BTreeEdgeCountWf at h; exact h
  · intro h; unfold BTreeEdgeCountWf; exact h

theorem btreeEdgeCountWf_of_lenWf {K V : Type} :
    ∀ {isRoot : Bool} {t : BTreeNode K V}, BTreeLenWf isRoot t → BTreeEdgeCountWf t
  | _, .leaf _, _ => by unfold BTreeEdgeCountWf; trivial
  | _, .internal es cs, hwf => by
      rw [btreeLenWf_internal_iff] at hwf
      unfold BTreeEdgeCountWf
      exact ⟨hwf.2.2.1, fun c hc => btreeEdgeCountWf_of_lenWf (hwf.2.2.2 c hc)⟩
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_lt_of_mem_children hc

namespace BTreeDyingState

def toList {K V : Type} : BTreeDyingState K V → List (K × V)
  | .done => []
  | .active es stack => es ++ stack.flatMap BTreeDyingFrame.toList

def nodeCount {K V : Type} : BTreeDyingState K V → Nat
  | .done => 0
  | .active _ stack => 1 + (stack.map BTreeDyingFrame.nodeCount).sum

/-- Strict termination measure for `dyingNext`: remaining entries + remaining heap nodes. -/
def measure {K V : Type} (s : BTreeDyingState K V) : Nat :=
  s.toList.length + s.nodeCount

/-- Well-formedness of a dying-iterator state: every stack frame has matching remaining
    entries/children and structurally valid remaining subtrees. -/
def Wf {K V : Type} : BTreeDyingState K V → Prop
  | .done => True
  | .active _ stack =>
      ∀ f ∈ stack, f.remainingChildren.length = f.remainingEntries.length ∧
        ∀ c ∈ f.remainingChildren, BTreeEdgeCountWf c

/-- Descend along leftmost child edges into a subtree, pushing active ancestor frames. -/
def descendLeft {K V : Type} :
    BTreeNode K V → List (BTreeDyingFrame K V) → BTreeDyingState K V
  | .leaf es, stack => .active es stack
  | .internal es (c :: cs), stack =>
      descendLeft c ({ remainingEntries := es, remainingChildren := cs } :: stack)
  | .internal _ [], _ => .done

/-- Initialize post-order destruction from a `BTreeRoot K V`. -/
def ofRoot {K V : Type} : BTreeRoot K V → BTreeDyingState K V
  | .empty => .done
  | .root _ t => descendLeft t []

/-- Ascend the ancestor stack after freeing an exhausted leaf, freeing empty internal ancestors
    until either yielding the next separator entry (and descending into its right child) or
    finishing in `.done`. -/
def ascendNext {K V : Type} : List (BTreeDyingFrame K V) → Option (K × V) × BTreeDyingState K V
  | [] => (none, .done)
  | { remainingEntries := e :: es, remainingChildren := c :: cs } :: rest =>
      (some e, descendLeft c ({ remainingEntries := es, remainingChildren := cs } :: rest))
  | _ :: rest => ascendNext rest

/-- One step of `IntoIter::dying_next` (yields the next entry in-order while freeing exhausted
    nodes in post-order, reaching `.done` with `nodeCount = 0`). -/
def dyingNext {K V : Type} : BTreeDyingState K V → Option (K × V) × BTreeDyingState K V
  | .done => (none, .done)
  | .active (e :: es) stack => (some e, .active es stack)
  | .active [] stack => ascendNext stack

theorem descendLeft_spec {K V : Type} :
    ∀ (t : BTreeNode K V) (stack : List (BTreeDyingFrame K V)),
      BTreeEdgeCountWf t →
      (∀ f ∈ stack, f.remainingChildren.length = f.remainingEntries.length ∧
        ∀ c ∈ f.remainingChildren, BTreeEdgeCountWf c) →
      (descendLeft t stack).toList = t.toList ++ stack.flatMap BTreeDyingFrame.toList ∧
      (descendLeft t stack).nodeCount = t.nodeCount + (stack.map BTreeDyingFrame.nodeCount).sum ∧
      (descendLeft t stack).Wf
  | .leaf es, stack, _, hst => by
      exact ⟨by simp [descendLeft, toList], by simp [descendLeft, nodeCount], hst⟩
  | .internal es [], stack, hwf, _ => by
      unfold BTreeEdgeCountWf at hwf; simp at hwf
  | .internal es (c :: cs), stack, hwf, hst => by
      unfold BTreeEdgeCountWf at hwf
      rcases hwf with ⟨hlen, hch⟩
      have hcWf : BTreeEdgeCountWf c := hch c (List.mem_cons_self ..)
      have hst' : ∀ f ∈ ({ remainingEntries := es, remainingChildren := cs } :: stack),
          f.remainingChildren.length = f.remainingEntries.length ∧
            ∀ x ∈ f.remainingChildren, BTreeEdgeCountWf x := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · exact ⟨by simp at hlen; omega, fun x hx => hch x (List.mem_cons_of_mem _ hx)⟩
        · exact hst f hmem
      have ih := descendLeft_spec c ({ remainingEntries := es, remainingChildren := cs } :: stack)
        hcWf hst'
      refine ⟨?_, ?_, ih.2.2⟩
      · simp only [descendLeft, ih.1, List.flatMap_cons, BTreeDyingFrame.toList,
          BTreeNode.toList_internal, List.map_cons]
        have h1 := interleaveEntries_split_hole [] es [] c.toList (cs.map BTreeNode.toList) rfl
        simp only [List.nil_append, interleaveEntries] at h1
        rw [h1, List.append_assoc]
      · simp only [descendLeft, ih.2.1, List.map_cons, List.sum_cons, BTreeDyingFrame.nodeCount,
          BTreeNode.nodeCount_internal]
        omega

theorem ofRoot_toList {K V : Type} {r : BTreeRoot K V}
    (hwf : match r with | .empty => True | .root _ t => BTreeEdgeCountWf t) :
    (ofRoot r).toList = r.toList := by
  cases r with
  | empty => simp [ofRoot, toList, BTreeRoot.toList]
  | root _ t =>
      have h := descendLeft_spec t [] hwf (fun _ hf => by cases hf)
      simpa [ofRoot, BTreeRoot.toList] using h.1

theorem ofRoot_nodeCount {K V : Type} {r : BTreeRoot K V}
    (hwf : match r with | .empty => True | .root _ t => BTreeEdgeCountWf t) :
    (ofRoot r).nodeCount = r.nodeCount := by
  cases r with
  | empty => simp [ofRoot, nodeCount]
  | root _ t =>
      have h := descendLeft_spec t [] hwf (fun _ hf => by cases hf)
      simpa [ofRoot, BTreeRoot.nodeCount] using h.2.1

theorem ofRoot_wf {K V : Type} {r : BTreeRoot K V}
    (hwf : match r with | .empty => True | .root _ t => BTreeEdgeCountWf t) :
    (ofRoot r).Wf := by
  cases r with
  | empty => simp [ofRoot, Wf]
  | root _ t => exact (descendLeft_spec t [] hwf (fun _ hf => by cases hf)).2.2

private theorem ascendNext_spec {K V : Type} :
    ∀ (stack : List (BTreeDyingFrame K V)),
      (∀ f ∈ stack, f.remainingChildren.length = f.remainingEntries.length ∧
        ∀ c ∈ f.remainingChildren, BTreeEdgeCountWf c) →
      let (out, s') := ascendNext stack
      s'.Wf ∧
      s'.nodeCount ≤ (stack.map BTreeDyingFrame.nodeCount).sum ∧
      match out with
      | none => s' = .done ∧ stack.flatMap BTreeDyingFrame.toList = [] ∧ s'.nodeCount = 0
      | some e => stack.flatMap BTreeDyingFrame.toList = e :: s'.toList
  | [], _ => by simp [ascendNext, Wf, nodeCount]
  | { remainingEntries := es, remainingChildren := cs } :: rest, hst => by
      have hf := hst _ (List.mem_cons_self ..)
      have hrest := fun g hg => hst g (List.mem_cons_of_mem _ hg)
      cases es with
      | nil =>
          cases cs with
          | nil =>
              have ih := ascendNext_spec rest hrest
              simp only [ascendNext]
              rcases hres : ascendNext rest with ⟨out, s'⟩
              rw [hres] at ih
              refine ⟨ih.1, ?_, ?_⟩
              · simp only [List.map_cons, List.sum_cons, BTreeDyingFrame.nodeCount]
                have := ih.2.1; omega
              · cases out with
                | none => simpa [BTreeDyingFrame.toList, interleaveEntries] using ih.2.2
                | some e => simpa [BTreeDyingFrame.toList, interleaveEntries] using ih.2.2
          | cons _ _ => simp at hf
      | cons e es' =>
          cases cs with
          | nil => simp at hf
          | cons c cs' =>
              have hcWf : BTreeEdgeCountWf c := hf.2 c (List.mem_cons_self ..)
              have hst' : ∀ g ∈ ({ remainingEntries := es', remainingChildren := cs' } :: rest),
                  g.remainingChildren.length = g.remainingEntries.length ∧
                    ∀ x ∈ g.remainingChildren, BTreeEdgeCountWf x := by
                intro g hg
                rcases List.mem_cons.mp hg with rfl | hmem
                · exact ⟨by simp only [List.length_cons] at hf ⊢; omega,
                    fun x hx => hf.2 x (List.mem_cons_of_mem _ hx)⟩
                · exact hrest g hmem
              have hd := descendLeft_spec c
                ({ remainingEntries := es', remainingChildren := cs' } :: rest) hcWf hst'
              simp only [ascendNext]
              refine ⟨hd.2.2, ?_, ?_⟩
              · rw [hd.2.1]
                simp only [List.map_cons, List.sum_cons, BTreeDyingFrame.nodeCount]
                omega
              · rw [hd.1]
                simp only [List.flatMap_cons, BTreeDyingFrame.toList, List.map_cons,
                  interleaveEntries, List.nil_append, List.cons_append]
                have h1 := interleaveEntries_split_hole [] es' [] c.toList
                  (cs'.map BTreeNode.toList) rfl
                simp only [List.nil_append, interleaveEntries] at h1
                rw [h1, List.append_assoc]

/-- Complete functional, deallocation, and termination specification for `dyingNext`:
    every non-`.done` step strictly decreases `measure`, preserves `Wf`, yields the head of
    `toList` on `some e`, and terminates in `.done` with `nodeCount = 0` on `none`. -/
theorem dyingNext_spec {K V : Type} {s : BTreeDyingState K V} (hwf : s.Wf) (hne : s ≠ .done) :
    let (out, s') := s.dyingNext
    s'.Wf ∧
    s'.measure < s.measure ∧
    s'.nodeCount ≤ s.nodeCount ∧
    match out with
    | none => s' = .done ∧ s.toList = [] ∧ s'.nodeCount = 0
    | some e => s.toList = e :: s'.toList := by
  cases s with
  | done => contradiction
  | active cur stack =>
      cases cur with
      | cons e es =>
          simp only [dyingNext, Wf, measure, toList, nodeCount, List.cons_append,
            List.length_cons] at hwf ⊢
          exact ⟨hwf, by omega, by omega, trivial⟩
      | nil =>
          have ha := ascendNext_spec stack hwf
          simp only [dyingNext]
          rcases hres : ascendNext stack with ⟨out, s'⟩
          rw [hres] at ha
          have hActNc : (BTreeDyingState.active [] stack).nodeCount =
              1 + (stack.map BTreeDyingFrame.nodeCount).sum := by simp [nodeCount]
          have hncLe : s'.nodeCount ≤ (BTreeDyingState.active [] stack).nodeCount := by
            rw [hActNc]; have := ha.2.1; omega
          refine ⟨ha.1, ?_, hncLe, ?_⟩
          · cases out with
            | none =>
                rcases ha.2.2 with ⟨rfl, htl, _⟩
                simp only [measure, toList, nodeCount, List.nil_append, htl, List.length_nil]
                omega
            | some e =>
                have htl := ha.2.2
                simp only [measure]
                have h1 : (BTreeDyingState.active [] stack).toList = e :: s'.toList := by
                  simpa [toList] using htl
                rw [h1, List.length_cons, hActNc]
                have := ha.2.1; omega
          · cases out with
            | none => simpa [toList] using ha.2.2
            | some e => simpa [toList] using ha.2.2

end BTreeDyingState

end VerifiedLibraries.RustStd.Pure.BTree

end
