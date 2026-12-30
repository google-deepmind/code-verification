/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure PDQSort Foundations (`VerifiedLibraries.Musl.Proofs.Pure.Qsort`)

ISA-free pure models, invariants, and bitvector arithmetic lemmas for Zig/musl `qsort`
(`std.sort.pdq`):
1. `QsortElem α`, total preorder `QsortElem.le`, and fixed-width serialization `QsortElem.rowsBytes`
2. List swaps (`listSwap`), subrange permutations (`SlicePerm`), `SortedRange`, and `SiftLeftInv`
3. PDQ recursion frames (`PdqFrame`, `stkWeight`), disjoint active-interval partition invariant
   (`GlobalPartitionInv`, including `AllDistinct`-free `GlobalPartitionInv.advance_left`), and
   stack-depth bounds (`SubtreeBound`, `SubtreeBound.depth_lt_32`, `SubtreeBound.depth_lt_64`)
4. Pure `BitVec 64`/`BitVec 32` offset, sign-bit, CLZ, and `breakPatterns` index-bound helpers.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AsmCore AtomSep.Pure

public section

/-! ## 1. Polymorphic Element Model & Fixed-Width Serialization -/

/-- Fixed-width serializable element type with a total preorder defined via a strict boolean `<`. -/
structure QsortElem (α : Type) where
  elemSize : Nat
  elemSize_pos : 1 ≤ elemSize
  elemSize_lt : elemSize < 2 ^ 64
  toBytes : α → List (BitVec 8)
  toBytes_len : ∀ x, (toBytes x).length = elemSize
  lt : α → α → Bool
  lt_asymm : ∀ a b, lt a b = true → lt b a = false
  le_trans : ∀ a b c, lt b a = false → lt c b = false → lt c a = false

/-- Total preorder `a ≤ b` induced by `E.lt` (`¬ (b < a)`). -/
@[expose] def QsortElem.le {α : Type} (E : QsortElem α) (a b : α) : Prop :=
  E.lt b a = false

theorem QsortElem.le_refl {α : Type} (E : QsortElem α) (a : α) : E.le a a := by
  unfold QsortElem.le
  cases h : E.lt a a with
  | false => rfl
  | true => exact absurd h (by rw [E.lt_asymm a a h]; decide)

theorem QsortElem.le_trans' {α : Type} (E : QsortElem α) {a b c : α}
    (h1 : E.le a b) (h2 : E.le b c) : E.le a c :=
  E.le_trans a b c h1 h2

theorem QsortElem.lt_imp_le {α : Type} (E : QsortElem α) {a b : α} (h : E.lt a b = true) :
    E.le a b :=
  E.lt_asymm a b h

theorem QsortElem.lt_false_imp_ge {α : Type} (E : QsortElem α) {a b : α} (h : E.lt a b = false) :
    E.le b a :=
  h

/-- Contiguous `elemSize`-byte serialization of a list of elements. -/
@[expose] def QsortElem.rowsBytes {α : Type} (E : QsortElem α) (cur : List α) : List (BitVec 8) :=
  cur.flatMap E.toBytes

@[simp] theorem QsortElem.rowsBytes_nil {α : Type} (E : QsortElem α) : E.rowsBytes [] = [] := rfl

@[simp] theorem QsortElem.rowsBytes_cons {α : Type} (E : QsortElem α) (r : α) (rs : List α) :
    E.rowsBytes (r :: rs) = E.toBytes r ++ E.rowsBytes rs := rfl

theorem QsortElem.rowsBytes_append {α : Type} (E : QsortElem α) (xs ys : List α) :
    E.rowsBytes (xs ++ ys) = E.rowsBytes xs ++ E.rowsBytes ys :=
  List.flatMap_append

@[simp] theorem QsortElem.rowsBytes_length {α : Type} (E : QsortElem α) (cur : List α) :
    (E.rowsBytes cur).length = E.elemSize * cur.length := by
  induction cur with
  | nil => simp [QsortElem.rowsBytes]
  | cons r rs ih =>
    simp only [QsortElem.rowsBytes_cons, List.length_append, E.toBytes_len, ih, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]

theorem QsortElem.rowsBytes_read_row {α : Type} (E : QsortElem α) (cur : List α)
    {i : Nat} (hi : i < cur.length) :
    readSlice (E.rowsBytes cur) (E.elemSize * i) E.elemSize = E.toBytes (cur[i]'hi) := by
  have hsplit : cur = cur.take i ++ (cur[i]'hi :: cur.drop (i + 1)) := by
    conv => lhs; rw [← List.take_append_drop i cur, List.drop_eq_getElem_cons hi]
  have hlen1 : ((cur.take i).flatMap E.toBytes).length = E.elemSize * i := by
    rw [← QsortElem.rowsBytes, E.rowsBytes_length, List.length_take_of_le (Nat.le_of_lt hi)]
  have hlen2 : (E.toBytes (cur[i]'hi)).length = E.elemSize := E.toBytes_len _
  conv => lhs; rw [hsplit, E.rowsBytes_append, E.rowsBytes_cons]
  dsimp only [readSlice, QsortElem.rowsBytes]
  rw [← hlen1, List.drop_left, ← hlen2, List.take_left]

/-! ## 2. List Swap, Subrange Permutations, `SortedRange`, & `SiftLeftInv` -/

/-- Swap elements `i` and `j` of a list (no-op if out of bounds or `i = j`). -/
@[expose] def listSwap {α : Type} (l : List α) (i j : Nat) : List α :=
  if hi : i < l.length then
    if hj : j < l.length then
      (l.set i (l[j]'hj)).set j (l[i]'hi)
    else l
  else l

@[simp] theorem listSwap_length {α : Type} (l : List α) (i j : Nat) :
    (listSwap l i j).length = l.length := by
  unfold listSwap; split <;> try rfl
  split <;> simp

theorem listSwap_self {α : Type} (l : List α) (i : Nat) :
    listSwap l i i = l := by
  unfold listSwap
  split
  · simp [List.set_getElem_self]
  · rfl

theorem listSwap_getElem {α : Type} (l : List α) {i j k : Nat}
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    (listSwap l i j)[k]'(by simp [hk]) =
      if k = j then l[i]'hi else if k = i then l[j]'hj else l[k]'hk := by
  unfold listSwap
  simp only [hi, hj, ↓reduceDIte]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [hkj, ↓reduceIte, List.getElem_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, List.getElem_set_ne (Ne.symm hki)]

private theorem list_perm_cons_set {α : Type} (x : α) :
    ∀ (xs : List α) (j : Nat) (hj : j < xs.length),
      (xs[j]'hj :: xs.set j x).Perm (x :: xs)
  | [], _, hj => nomatch hj
  | y :: ys, 0, _ => List.Perm.swap x y ys
  | y :: ys, k + 1, hj => by
    have hk : k < ys.length := Nat.lt_of_succ_lt_succ hj
    dsimp only [List.getElem_cons_succ, List.set_cons_succ]
    exact (List.Perm.swap y (ys[k]'hk) (ys.set k x)).trans
      ((List.Perm.cons y (list_perm_cons_set x ys k hk)).trans (List.Perm.swap x y ys))

private theorem list_perm_set_swap_lt {α : Type} :
    ∀ (l : List α) (i j : Nat) (hij : i < j) (hj : j < l.length),
      ((l.set i (l[j]'hj)).set j (l[i]'(Nat.lt_trans hij hj))).Perm l
  | [], _, _, _, hj => nomatch hj
  | x :: xs, 0, k + 1, _, hj => by
    have hk : k < xs.length := Nat.lt_of_succ_lt_succ hj
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.set_cons_zero, List.set_cons_succ]
    exact list_perm_cons_set x xs k hk
  | x :: xs, i' + 1, j' + 1, hij, hj => by
    have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
    have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
    dsimp only [List.getElem_cons_succ, List.set_cons_succ]
    exact List.Perm.cons x (list_perm_set_swap_lt xs i' j' hij' hj')

theorem listSwap_perm {α : Type} (l : List α) (i j : Nat) :
    (listSwap l i j).Perm l := by
  by_cases hi : i < l.length
  · by_cases hj : j < l.length
    · by_cases hij : i = j
      · subst hij; rw [listSwap_self]
      · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · unfold listSwap; simp only [hi, hj, ↓reduceDIte]
          exact list_perm_set_swap_lt l i j hlt hj
        · have hsymm : listSwap l i j = listSwap l j i := by
            apply List.ext_getElem (by simp)
            intro k hk1 _
            have hk : k < l.length := by simp at hk1; exact hk1
            rw [listSwap_getElem l hi hj hk, listSwap_getElem l hj hi hk]
            by_cases hkj : k = j
            · subst hkj; simp [Ne.symm hij]
            · by_cases hki : k = i
              · subst hki; simp [hij]
              · simp [hkj, hki]
          rw [hsymm]; unfold listSwap; simp only [hj, hi, ↓reduceDIte]
          exact list_perm_set_swap_lt l j i hgt hi
    · unfold listSwap; simp [hi, hj]
  · unfold listSwap; simp [hi]

/-- `cur'` is a permutation of `cur` modifying only indices in `[lo, hi)`. -/
@[expose] def SlicePerm {α : Type} (cur cur' : List α) (lo hi : Nat) : Prop :=
  cur'.Perm cur ∧
  (∀ k (hk1 : k < cur'.length) (hk2 : k < cur.length), (k < lo ∨ hi ≤ k) → cur'[k]'hk1 = cur[k]'hk2) ∧
  (∀ k (hk1 : k < cur'.length), lo ≤ k → k < hi →
    ∃ (m : Nat) (hm : m < cur.length), lo ≤ m ∧ m < hi ∧ cur'[k]'hk1 = cur[m]'hm)

theorem SlicePerm.refl {α : Type} (cur : List α) (lo hi : Nat) :
    SlicePerm cur cur lo hi :=
  ⟨List.Perm.refl _, fun _ _ _ _ => rfl, fun k hk1 hlo hhi => ⟨k, hk1, hlo, hhi, rfl⟩⟩

theorem SlicePerm.trans {α : Type} {c1 c2 c3 : List α} {lo hi : Nat}
    (h1 : SlicePerm c1 c2 lo hi) (h2 : SlicePerm c2 c3 lo hi) :
    SlicePerm c1 c3 lo hi := by
  refine ⟨h2.1.trans h1.1, ?_, ?_⟩
  · intro k hk3 hk1 hout
    have hk2 : k < c2.length := h2.1.length_eq ▸ hk3
    exact (h2.2.1 k hk3 hk2 hout).trans (h1.2.1 k hk2 hk1 hout)
  · intro k hk3 hlo hhi
    obtain ⟨m2, hm2, hl2, hh2, heq2⟩ := h2.2.2 k hk3 hlo hhi
    obtain ⟨m1, hm1, hl1, hh1, heq1⟩ := h1.2.2 m2 hm2 hl2 hh2
    exact ⟨m1, hm1, hl1, hh1, heq2.trans heq1⟩

theorem SlicePerm.widen {α : Type} {cur cur' : List α} {a lo hi b : Nat}
    (ha : a ≤ lo) (hb : hi ≤ b) (hsp : SlicePerm cur cur' lo hi) :
    SlicePerm cur cur' a b := by
  refine ⟨hsp.1, ?_, ?_⟩
  · intro k hk1 hk2 hout
    exact hsp.2.1 k hk1 hk2 (by omega)
  · intro k hk1 hka hkb
    have hk2 : k < cur.length := hsp.1.length_eq ▸ hk1
    by_cases hin : lo ≤ k ∧ k < hi
    · obtain ⟨m, hm, hmlo, hmhi, heq⟩ := hsp.2.2 k hk1 hin.1 hin.2
      exact ⟨m, hm, Nat.le_trans ha hmlo, Nat.lt_of_lt_of_le hmhi hb, heq⟩
    · exact ⟨k, hk2, hka, hkb, hsp.2.1 k hk1 hk2 (by omega)⟩

theorem SlicePerm.of_listSwap {α : Type} {cur : List α} {lo hi i j : Nat}
    (hlo_i : lo ≤ i) (hi_lt : i < hi) (hlo_j : lo ≤ j) (hj_lt : j < hi)
    (hhi : hi ≤ cur.length) :
    SlicePerm cur (listSwap cur i j) lo hi := by
  have hi_w : i < cur.length := Nat.lt_of_lt_of_le hi_lt hhi
  have hj_w : j < cur.length := Nat.lt_of_lt_of_le hj_lt hhi
  refine ⟨listSwap_perm cur i j, ?_, ?_⟩
  · intro k hk1 hk2 hout
    rw [listSwap_getElem cur hi_w hj_w hk2]
    simp [show k ≠ j by omega, show k ≠ i by omega]
  · intro k hk1 hlo hk_hi
    have hk2 : k < cur.length := by simpa using hk1
    rw [listSwap_getElem cur hi_w hj_w hk2]
    by_cases hkj : k = j
    · subst hkj; exact ⟨i, hi_w, hlo_i, hi_lt, by simp⟩
    · by_cases hki : k = i
      · subst hki; exact ⟨j, hj_w, hlo_j, hj_lt, by simp [hkj]⟩
      · exact ⟨k, hk2, hlo, hk_hi, by simp [hkj, hki]⟩

/-- Subrange `[lo, hi)` of `cur` is non-decreasing under `E.le`. -/
@[expose] def SortedRange {α : Type} (E : QsortElem α) (cur : List α) (lo hi : Nat) : Prop :=
  ∀ i j (hi_lt : i < cur.length) (hj_lt : j < cur.length),
    lo ≤ i → i < j → j < hi → E.le (cur[i]'hi_lt) (cur[j]'hj_lt)

theorem sortedRange_le_one {α : Type} (E : QsortElem α) (cur : List α) (lo hi : Nat)
    (h : hi ≤ lo + 1) : SortedRange E cur lo hi := by
  intro _ _ _ _ _ hij hj; omega

theorem sortedRange_shrink_right {α : Type} {E : QsortElem α} {cur : List α} {a hi1 hi2 : Nat}
    (hle : hi1 ≤ hi2) (hs : SortedRange E cur a hi2) : SortedRange E cur a hi1 :=
  fun u v hu hv hau huv hv1 => hs u v hu hv hau huv (Nat.lt_of_lt_of_le hv1 hle)

theorem sortedRange_of_adjacent {α : Type} {E : QsortElem α} {cur : List α} {lo hi : Nat}
    (hhi : hi ≤ cur.length)
    (hadj : ∀ k, lo ≤ k → (hk : k + 1 < hi) →
      E.le (cur[k]'(by omega)) (cur[k + 1]'(by omega))) :
    SortedRange E cur lo hi := by
  intro i j hi_lt hj_lt hlo hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => simpa using hadj i hlo hj
  | succ d ih =>
    have hd_lt : i + 1 + d < cur.length := by omega
    exact E.le_trans' (ih hd_lt (by omega) (by omega)) (hadj (i + 1 + d) (by omega) hj)

theorem sortedRange_extend_right {α : Type} {E : QsortElem α} {cur : List α} {a i : Nat}
    (hai : a + 1 ≤ i) (hi_lt : i < cur.length)
    (hs : SortedRange E cur a i)
    (hle : E.le (cur[i - 1]'(by omega)) (cur[i]'hi_lt)) :
    SortedRange E cur a (i + 1) := by
  intro u v hu hv hau huv hv1
  by_cases hvi : v < i
  · exact hs u v hu hv hau huv hvi
  · have hveq : v = i := by omega
    subst hveq
    by_cases hui : u = v - 1
    · subst hui; exact hle
    · have him1 : v - 1 < cur.length := by omega
      exact E.le_trans' (hs u (v - 1) hu him1 hau (by omega) (by omega)) hle

theorem sortedRange_of_slicePerm_right {α : Type} {E : QsortElem α} {cur cur' : List α} {a i b : Nat}
    (hsp : SlicePerm cur cur' i b) (hs : SortedRange E cur a i) :
    SortedRange E cur' a i := by
  intro u v hu' hv' hau huv hvi
  have hlen := hsp.1.length_eq
  have hu : u < cur.length := hlen ▸ hu'
  have hv : v < cur.length := hlen ▸ hv'
  rw [hsp.2.1 u hu' hu (Or.inl (Nat.lt_trans huv hvi)),
    hsp.2.1 v hv' hv (Or.inl hvi)]
  exact hs u v hu hv hau huv hvi

/-- Insertion-sort inner sift-left invariant with a single out-of-order element at `pos`. -/
structure SiftLeftInv {α : Type} (E : QsortElem α) (cur : List α) (a pos hi : Nat) : Prop where
  left_sorted  : SortedRange E cur a pos
  right_sorted : SortedRange E cur pos hi
  cross_le     : ∀ u v (hu : u < cur.length) (hv : v < cur.length),
    a ≤ u → u < pos → pos < v → v < hi →
    E.le (cur[u]'hu) (cur[v]'hv)

theorem SiftLeftInv.init {α : Type} {E : QsortElem α} {cur : List α} {a i : Nat}
    (hai : a + 1 ≤ i) (hi_lt : i < cur.length)
    (hs : SortedRange E cur a i)
    (hle : E.le (cur[i]'hi_lt) (cur[i - 1]'(by omega))) :
    SiftLeftInv E (listSwap cur (i - 1) i) a (i - 1) (i + 1) where
  left_sorted := by
    have hsp := SlicePerm.of_listSwap (cur := cur) (lo := i - 1) (hi := i + 1)
      (i := i - 1) (j := i) (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)
    exact sortedRange_of_slicePerm_right hsp (sortedRange_shrink_right (by omega) hs)
  right_sorted u v hu' hv' hlo huv hhi := by
    have hu_eq : u = i - 1 := by omega
    have hv_eq : v = i := by omega
    subst u; subst v
    have him1 : i - 1 < cur.length := by omega
    rw [listSwap_getElem cur him1 hi_lt him1, listSwap_getElem cur him1 hi_lt hi_lt]
    simp only [show ¬ (i - 1 = i) by omega, ↓reduceIte]
    exact hle
  cross_le u v hu' hv' hau hup hpv hvh := by
    have hv_eq : v = i := by omega
    subst hv_eq
    have him1 : v - 1 < cur.length := by omega
    have hu : u < cur.length := by simpa using hu'
    rw [listSwap_getElem cur him1 hi_lt hu, listSwap_getElem cur him1 hi_lt hi_lt]
    simp only [show u ≠ v by omega, show u ≠ v - 1 by omega, ↓reduceIte]
    exact hs u (v - 1) hu him1 hau hup (by omega)

theorem SiftLeftInv.step {α : Type} {E : QsortElem α} {cur : List α} {a pos hi : Nat}
    (hap : a < pos) (hphi : pos < hi) (hhi : hi ≤ cur.length)
    (hinv : SiftLeftInv E cur a pos hi)
    (hle : E.le (cur[pos]'(by omega)) (cur[pos - 1]'(by omega))) :
    SiftLeftInv E (listSwap cur (pos - 1) pos) a (pos - 1) hi where
  left_sorted := by
    have hsp := SlicePerm.of_listSwap (lo := pos - 1) (hi := hi)
      (Nat.le_refl _) (by omega) (by omega) hphi hhi
    exact sortedRange_of_slicePerm_right hsp (sortedRange_shrink_right (by omega) hinv.left_sorted)
  right_sorted u v hu' hv' hlo huv hvh := by
    have hp1 : pos - 1 < cur.length := by omega
    have hp0 : pos < cur.length := by omega
    have hu : u < cur.length := by simpa using hu'
    have hv : v < cur.length := by simpa using hv'
    rw [listSwap_getElem cur hp1 hp0 hu, listSwap_getElem cur hp1 hp0 hv]
    by_cases hu_p1 : u = pos - 1
    · subst hu_p1
      simp only [show ¬ (pos - 1 = pos) by omega, ↓reduceIte]
      by_cases hv_p : v = pos
      · subst hv_p; simp only [↓reduceIte]; exact hle
      · simp only [hv_p, show v ≠ pos - 1 by omega, ↓reduceIte]
        exact hinv.right_sorted pos v hp0 hv (Nat.le_refl _) (by omega) hvh
    · by_cases hu_p : u = pos
      · subst hu_p
        simp only [↓reduceIte, show v ≠ u by omega, show v ≠ u - 1 by omega]
        exact hinv.cross_le (u - 1) v hp1 hv (by omega) (by omega) huv hvh
      · simp only [hu_p, hu_p1, show v ≠ pos by omega, show v ≠ pos - 1 by omega, ↓reduceIte]
        exact hinv.right_sorted u v hu hv (by omega) huv hvh
  cross_le u v hu' hv' hau hup hpv hvh := by
    have hp1 : pos - 1 < cur.length := by omega
    have hp0 : pos < cur.length := by omega
    have hu : u < cur.length := by simpa using hu'
    have hv : v < cur.length := by simpa using hv'
    rw [listSwap_getElem cur hp1 hp0 hu, listSwap_getElem cur hp1 hp0 hv]
    simp only [show u ≠ pos by omega, show u ≠ pos - 1 by omega, ↓reduceIte]
    by_cases hv_p : v = pos
    · subst hv_p; simp only [↓reduceIte]
      exact hinv.left_sorted u (v - 1) hu hp1 hau hup (by omega)
    · simp only [hv_p, show v ≠ pos - 1 by omega, ↓reduceIte]
      exact hinv.cross_le u v hu hv hau (by omega) (by omega) hvh

theorem SiftLeftInv.finish {α : Type} {E : QsortElem α} {cur : List α} {a pos hi : Nat}
    (_hap : a ≤ pos) (hphi : pos < hi) (hhi : hi ≤ cur.length)
    (hinv : SiftLeftInv E cur a pos hi)
    (hstop : pos = a ∨ E.le (cur[pos - 1]'(by omega)) (cur[pos]'(by omega))) :
    SortedRange E cur a hi := by
  apply sortedRange_of_adjacent hhi
  intro k hka hkhi
  by_cases hk_lt : k + 1 < pos
  · exact hinv.left_sorted k (k + 1) (by omega) (by omega) hka (by omega) hk_lt
  · by_cases hk_eq : k + 1 = pos
    · rcases hstop with hpa | hle
      · omega
      · have hkp : k = pos - 1 := by omega
        subst k; simp only [hk_eq]; exact hle
    · exact hinv.right_sorted k (k + 1) (by omega) (by omega) (by omega) (by omega) hkhi

/-! ## 3. PDQ Recursion Frame, `GlobalPartitionInv`, & `SubtreeBound` -/

/-- Explicit 32-byte recursion frame pushed onto the PDQ worklist stack. -/
structure PdqFrame where
  a              : Nat
  b              : Nat
  limit          : Nat
  leftmost       : Bool
  wasBalanced    : Bool
  wasPartitioned : Bool

/-- First 27 initialized bytes of a 32-byte `PdqFrame` slot (followed by 5 padding bytes). -/
@[expose] def PdqFrame.headBytes (f : PdqFrame) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 f.a) ++
  leBytes64 (BitVec.ofNat 64 f.b) ++
  leBytes64 (BitVec.ofNat 64 f.limit) ++
  [if f.leftmost then 1#8 else 0#8,
   if f.wasBalanced then 1#8 else 0#8,
   if f.wasPartitioned then 1#8 else 0#8]

@[simp] theorem PdqFrame.headBytes_length (f : PdqFrame) : f.headBytes.length = 27 := by
  unfold PdqFrame.headBytes; simp

/-- Per-frame well-formedness invariant on the PDQ worklist stack. -/
@[expose] def PdqFrameWf (f : PdqFrame) : Prop :=
  (¬ f.leftmost → 1 ≤ f.a) ∧ f.limit < 2 ^ 64

theorem PdqFrameWf_nonvacuous : ∃ f : PdqFrame, PdqFrameWf f :=
  ⟨⟨0, 0, 0, true, true, false⟩, by simp [PdqFrameWf]⟩

/-- Termination weight of pending PDQ recursion frames. -/
@[expose] def stkWeight : List PdqFrame → Nat
  | [] => 0
  | f :: rest => 2 * (f.b - f.a) + 1 + stkWeight rest

/-- Disjoint active sub-intervals `Is` inside `[0, n)` such that every pair `i < j` not lying
    inside the same active interval already satisfies `E.le cur[i] cur[j]`. -/
structure GlobalPartitionInv {α : Type} (E : QsortElem α) (n : Nat)
    (cur : List α) (Is : List (Nat × Nat)) : Prop where
  len_eq : cur.length = n
  bounds : ∀ p ∈ Is, p.1 ≤ p.2 ∧ p.2 ≤ n
  disj   : Is.Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1)
  ordered : ∀ (i j : Nat) (hi : i < cur.length) (hj : j < cur.length),
    i < j → (¬ ∃ p ∈ Is, p.1 ≤ i ∧ j < p.2) →
    E.le (cur[i]'hi) (cur[j]'hj)

theorem globalPartitionInv_init {α : Type} {E : QsortElem α} {rows : List α} :
    GlobalPartitionInv E rows.length rows [(0, rows.length)] where
  len_eq := rfl
  bounds := by intro p hp; simp only [List.mem_singleton] at hp; subst hp; omega
  disj := List.pairwise_singleton _ _
  ordered := by
    intro i j _ hj hij hnot
    exfalso; exact hnot ⟨(0, rows.length), List.mem_singleton.mpr rfl, Nat.zero_le _, hj⟩

theorem globalPartitionInv_done {α : Type} {E : QsortElem α} {n : Nat} {cur : List α}
    (h : GlobalPartitionInv E n cur []) :
    cur.Pairwise (fun a b => E.le a b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h.ordered i j hi hj hij (by simp)

theorem globalPartitionInv_left_guard {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur : List α} {rest : List (Nat × Nat)}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (ha1 : 1 ≤ a) {j : Nat} (haj : a ≤ j) (hjb : j < b)
    (hi : a - 1 < cur.length) (hj : j < cur.length) :
    E.le (cur[a - 1]'hi) (cur[j]'hj) := by
  apply hinv.ordered (a - 1) j hi hj (by omega)
  rintro ⟨p, hp, hp1, hp2⟩
  rcases List.mem_cons.mp hp with rfl | hprest
  · omega
  · have hdisj := (List.pairwise_cons.mp hinv.disj).1 p hprest
    omega

/-- Any permutation of `cur` that leaves indices outside `[a, b)` untouched preserves
    `GlobalPartitionInv E n _ ((a, b) :: rest)`. -/
theorem globalPartitionInv_perm_subrange {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur cur' : List α} {rest : List (Nat × Nat)}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hperm : cur'.Perm cur)
    (hout : ∀ (k : Nat) (hk1 : k < cur'.length) (hk2 : k < cur.length),
      (k < a ∨ b ≤ k) → cur'[k]'hk1 = cur[k]'hk2)
    (hin : ∀ (k : Nat) (hk1 : k < cur'.length),
      a ≤ k → k < b → ∃ (m : Nat) (hm : m < cur.length), a ≤ m ∧ m < b ∧ cur'[k]'hk1 = cur[m]'hm) :
    GlobalPartitionInv E n cur' ((a, b) :: rest) where
  len_eq := hperm.length_eq.trans hinv.len_eq
  bounds := hinv.bounds
  disj := hinv.disj
  ordered := by
    have hlen_eq : cur'.length = cur.length := hperm.length_eq
    have hab : a ≤ b ∧ b ≤ n := hinv.bounds (a, b) List.mem_cons_self
    have hdisj_head := (List.pairwise_cons.mp hinv.disj).1
    intro i j hi' hj' hij hnot
    have hi : i < cur.length := hlen_eq ▸ hi'
    have hj : j < cur.length := hlen_eq ▸ hj'
    by_cases hi_in : a ≤ i ∧ i < b
    · have hj_out : b ≤ j := by
        by_cases hjb : j < b
        · exfalso; exact hnot ⟨(a, b), List.mem_cons_self, hi_in.1, hjb⟩
        · omega
      obtain ⟨m, hm, hma, hmb, heq_i⟩ := hin i hi' hi_in.1 hi_in.2
      rw [heq_i, hout j hj' hj (Or.inr hj_out)]
      apply hinv.ordered m j hm hj (by omega)
      rintro ⟨p, hp, hp1, hp2⟩
      rcases List.mem_cons.mp hp with rfl | hprest
      · omega
      · have hd := hdisj_head p hprest; omega
    · by_cases hj_in : a ≤ j ∧ j < b
      · have hi_out : i < a := by omega
        obtain ⟨m, hm, hma, hmb, heq_j⟩ := hin j hj' hj_in.1 hj_in.2
        rw [hout i hi' hi (Or.inl hi_out), heq_j]
        apply hinv.ordered i m hi hm (by omega)
        rintro ⟨p, hp, hp1, hp2⟩
        rcases List.mem_cons.mp hp with rfl | hprest
        · omega
        · have hd := hdisj_head p hprest; omega
      · rw [hout i hi' hi (by omega), hout j hj' hj (by omega)]
        exact hinv.ordered i j hi hj hij hnot

theorem globalPartitionInv_of_slicePerm {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur cur' : List α} {rest : List (Nat × Nat)}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hsp : SlicePerm cur cur' a b) :
    GlobalPartitionInv E n cur' ((a, b) :: rest) :=
  globalPartitionInv_perm_subrange hinv hsp.1 hsp.2.1 hsp.2.2

theorem globalPartitionInv_swap_subrange {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur : List α} {rest : List (Nat × Nat)} {i j : Nat}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hai : a ≤ i) (hib : i < b) (haj : a ≤ j) (hjb : j < b) :
    GlobalPartitionInv E n (listSwap cur i j) ((a, b) :: rest) := by
  have hb_le : b ≤ cur.length := by
    have := (hinv.bounds (a, b) List.mem_cons_self).2
    have := hinv.len_eq; omega
  exact globalPartitionInv_of_slicePerm hinv (SlicePerm.of_listSwap hai hib haj hjb hb_le)

/-- Once `[a, b)` is sorted, dropping `(a, b)` preserves `GlobalPartitionInv` on `rest`. -/
theorem globalPartitionInv_pop_sorted {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur : List α} {rest : List (Nat × Nat)}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hsorted : ∀ (i j : Nat) (hi : i < cur.length) (hj : j < cur.length),
      a ≤ i → i < j → j < b → E.le (cur[i]'hi) (cur[j]'hj)) :
    GlobalPartitionInv E n cur rest where
  len_eq := hinv.len_eq
  bounds := fun p hp => hinv.bounds p (List.mem_cons_of_mem _ hp)
  disj := (List.pairwise_cons.mp hinv.disj).2
  ordered := by
    intro i j hi hj hij hnot_rest
    by_cases hab_in : a ≤ i ∧ j < b
    · exact hsorted i j hi hj hab_in.1 hij hab_in.2
    · apply hinv.ordered i j hi hj hij
      rintro ⟨p, hp, hp1, hp2⟩
      rcases List.mem_cons.mp hp with rfl | hprest
      · exact hab_in ⟨hp1, hp2⟩
      · exact hnot_rest ⟨p, hprest, hp1, hp2⟩

/-- Splitting `[a, b)` around a pivot `p ∈ [a, b)` into `(a, p)` and `(p + 1, b)` (in either order)
    preserves `GlobalPartitionInv`. -/
theorem globalPartitionInv_split_pivot {α : Type} {E : QsortElem α} {n a p b : Nat}
    {cur : List α} {rest : List (Nat × Nat)}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hap : a ≤ p) (hpb : p < b)
    (hleft : ∀ (i : Nat) (hi : i < cur.length) (hp_lt : p < cur.length),
      a ≤ i → i < p → E.le (cur[i]'hi) (cur[p]'hp_lt))
    (hright : ∀ (j : Nat) (hp_lt : p < cur.length) (hj : j < cur.length),
      p < j → j < b → E.le (cur[p]'hp_lt) (cur[j]'hj)) :
    GlobalPartitionInv E n cur ((a, p) :: (p + 1, b) :: rest) ∧
    GlobalPartitionInv E n cur ((p + 1, b) :: (a, p) :: rest) := by
  have hab := hinv.bounds (a, b) List.mem_cons_self
  have hp_lt : p < cur.length := by have := hinv.len_eq; omega
  have hdisj_cons := List.pairwise_cons.mp hinv.disj
  have hord : ∀ (Is' : List (Nat × Nat)),
      (∀ q, q ∈ Is' ↔ q = (a, p) ∨ q = (p + 1, b) ∨ q ∈ rest) →
      ∀ (i j : Nat) (hi : i < cur.length) (hj : j < cur.length),
        i < j → (¬ ∃ q ∈ Is', q.1 ≤ i ∧ j < q.2) →
        E.le (cur[i]'hi) (cur[j]'hj) := by
    intro Is' hmem i j hi hj hij hnot
    by_cases hab_in : a ≤ i ∧ j < b
    · have hcross : ¬ (j < p) ∧ ¬ (p + 1 ≤ i) := by
        refine ⟨fun hjp => hnot ⟨(a, p), (hmem _).mpr (Or.inl rfl), hab_in.1, hjp⟩,
          fun hpi => hnot ⟨(p + 1, b), (hmem _).mpr (Or.inr (Or.inl rfl)), hpi, hab_in.2⟩⟩
      by_cases hip : i = p
      · subst hip; exact hright j hp_lt hj hij hab_in.2
      · by_cases hjp : j = p
        · subst hjp; exact hleft i hi hp_lt hab_in.1 (by omega)
        · exact E.le_trans'
            (hleft i hi hp_lt hab_in.1 (by omega))
            (hright j hp_lt hj (by omega) hab_in.2)
    · apply hinv.ordered i j hi hj hij
      rintro ⟨q, hq, hq1, hq2⟩
      rcases List.mem_cons.mp hq with rfl | hqrest
      · exact hab_in ⟨hq1, hq2⟩
      · exact hnot ⟨q, (hmem _).mpr (Or.inr (Or.inr hqrest)), hq1, hq2⟩
  constructor
  · refine ⟨hinv.len_eq, ?_, ?_, hord _ (by simp)⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq2
      · omega
      · rcases List.mem_cons.mp hq2 with rfl | hqr
        · omega
        · exact hinv.bounds q (List.mem_cons_of_mem _ hqr)
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hdisj_cons.2⟩⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · have hd := hdisj_cons.1 q hqr; omega
      · intro q hqr; have hd := hdisj_cons.1 q hqr; omega
  · refine ⟨hinv.len_eq, ?_, ?_, hord _ (by intro q; simp [or_left_comm])⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq2
      · omega
      · rcases List.mem_cons.mp hq2 with rfl | hqr
        · omega
        · exact hinv.bounds q (List.mem_cons_of_mem _ hqr)
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hdisj_cons.2⟩⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · have hd := hdisj_cons.1 q hqr; omega
      · intro q hqr; have hd := hdisj_cons.1 q hqr; omega

/-- If `1 ≤ a` and `¬ (cur[a - 1] < piv)`, then `piv` is a minimum on `[a, b)` via `left_guard`. -/
theorem globalPartitionInv_min_of_left_guard {α : Type} {E : QsortElem α} {n a b : Nat}
    {cur : List α} {rest : List (Nat × Nat)} {piv : α}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (ha1 : 1 ≤ a) (ha1_lt : a - 1 < cur.length)
    (hge : E.lt (cur[a - 1]'ha1_lt) piv = false) :
    ∀ v (hv : v < cur.length), a ≤ v → v < b → E.le piv (cur[v]'hv) := by
  intro v hv hav hvb
  exact E.le_trans' hge (globalPartitionInv_left_guard hinv ha1 hav hvb ha1_lt hv)

/-- `partitionLeft` completion without `AllDistinct`: if `piv` is a minimum on `[a, b)` and every
    element in `[a, p]` satisfies `≤ piv`, then `[a, p]` is all-equivalent (hence sorted) and
    `GlobalPartitionInv` advances directly to `(p + 1, b) :: rest`. -/
theorem GlobalPartitionInv.advance_left {α : Type} {E : QsortElem α} {n a p b : Nat}
    {cur : List α} {rest : List (Nat × Nat)} {piv : α}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (hap : a ≤ p) (hpb : p < b)
    (hmin : ∀ v (hv : v < cur.length), a ≤ v → v < b → E.le piv (cur[v]'hv))
    (hlo : ∀ u (hu : u < cur.length), a ≤ u → u ≤ p → E.le (cur[u]'hu) piv) :
    GlobalPartitionInv E n cur ((p + 1, b) :: rest) := by
  have hsplit := (globalPartitionInv_split_pivot hinv hap hpb
    (fun i hi hp_lt hai hip =>
      E.le_trans' (hlo i hi hai (Nat.le_of_lt hip)) (hmin p hp_lt hap hpb))
    (fun j hp_lt hj hpj hjb =>
      E.le_trans' (hlo p hp_lt hap (Nat.le_refl _)) (hmin j hj (by omega) hjb))).1
  refine globalPartitionInv_pop_sorted hsplit ?_
  intro i j hi hj hai hij hjp
  exact E.le_trans' (hlo i hi hai (by omega)) (hmin j hj (by omega) (by omega))

/-- Convenience form of `GlobalPartitionInv.advance_left` discharging `hmin` from `cur[a - 1]`. -/
theorem GlobalPartitionInv.advance_left_of_guard {α : Type} {E : QsortElem α} {n a p b : Nat}
    {cur : List α} {rest : List (Nat × Nat)} {piv : α}
    (hinv : GlobalPartitionInv E n cur ((a, b) :: rest))
    (ha1 : 1 ≤ a) (ha1_lt : a - 1 < cur.length)
    (hap : a ≤ p) (hpb : p < b)
    (hge : E.lt (cur[a - 1]'ha1_lt) piv = false)
    (hlo : ∀ u (hu : u < cur.length), a ≤ u → u ≤ p → E.le (cur[u]'hu) piv) :
    GlobalPartitionInv E n cur ((p + 1, b) :: rest) :=
  hinv.advance_left hap hpb (globalPartitionInv_min_of_left_guard hinv ha1 ha1_lt hge) hlo

/-- Telescoping size invariant bounding PDQ worklist stack depth. -/
@[expose] def SubtreeBound (n : Nat) : Nat → List PdqFrame → Prop
  | curMax, [] => curMax ≤ n
  | curMax, f :: rest => curMax ≤ f.b - f.a ∧ SubtreeBound n ((f.b - f.a) + 1 + curMax) rest

theorem subtreeBound_mono {n c1 c2 : Nat} {stk : List PdqFrame} (hc : c1 ≤ c2) :
    SubtreeBound n c2 stk → SubtreeBound n c1 stk := by
  induction stk generalizing c1 c2 with
  | nil => intro h; exact Nat.le_trans hc h
  | cons f rest ih =>
    rintro ⟨h1, h2⟩
    exact ⟨Nat.le_trans hc h1, ih (Nat.add_le_add_left hc _) h2⟩

theorem subtreeBound_mul_pow {n curMax : Nat} {stk : List PdqFrame} :
    SubtreeBound n curMax stk → curMax * 2 ^ stk.length ≤ n := by
  induction stk generalizing curMax with
  | nil => simp [SubtreeBound]
  | cons f rest ih =>
    rintro ⟨h1, h2⟩
    have hrec := ih h2
    simp only [List.length_cons, Nat.pow_succ]
    have hle : curMax * 2 ≤ (f.b - f.a) + 1 + curMax := by omega
    calc curMax * (2 ^ rest.length * 2)
      _ = (curMax * 2) * 2 ^ rest.length := by
          rw [Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc]
      _ ≤ ((f.b - f.a) + 1 + curMax) * 2 ^ rest.length := Nat.mul_le_mul_right _ hle
      _ ≤ n := hrec

/-- Unconditional telescoping bound `(curMax + 1) * 2 ^ stk.length ≤ n + 1` (valid even when
    `curMax = 0`, using the `+ 1` pivot element at each pushed frame). -/
theorem subtreeBound_succ_mul_pow {n curMax : Nat} {stk : List PdqFrame} :
    SubtreeBound n curMax stk → (curMax + 1) * 2 ^ stk.length ≤ n + 1 := by
  induction stk generalizing curMax with
  | nil =>
    intro h; simp only [SubtreeBound] at h; simp; omega
  | cons f rest ih =>
    rintro ⟨h1, h2⟩
    have hrec := ih h2
    simp only [List.length_cons, Nat.pow_succ]
    have hle : (curMax + 1) * 2 ≤ (f.b - f.a) + 1 + curMax + 1 := by omega
    calc (curMax + 1) * (2 ^ rest.length * 2)
      _ = ((curMax + 1) * 2) * 2 ^ rest.length := by
          rw [Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc]
      _ ≤ ((f.b - f.a) + 1 + curMax + 1) * 2 ^ rest.length := Nat.mul_le_mul_right _ hle
      _ ≤ n + 1 := hrec

theorem SubtreeBound.depth_lt_of_pow {n curMax k : Nat} {stk : List PdqFrame}
    (hn : n < 2 ^ k) (hb : SubtreeBound n curMax stk) :
    stk.length < k + 1 := by
  have hpow := subtreeBound_succ_mul_pow hb
  by_cases hlt : stk.length < k + 1
  · exact hlt
  · exfalso
    have hge : 2 ^ (k + 1) ≤ 2 ^ stk.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 1 * 2 ^ (k + 1) ≤ (curMax + 1) * 2 ^ stk.length :=
      Nat.mul_le_mul (by omega) hge
    rw [Nat.one_mul, Nat.pow_succ] at hmul
    omega

theorem SubtreeBound.depth_lt_32 {n curMax : Nat} {stk : List PdqFrame}
    (hn : n < 2 ^ 31) (hb : SubtreeBound n curMax stk) :
    stk.length < 32 :=
  SubtreeBound.depth_lt_of_pow (k := 31) hn hb

theorem SubtreeBound.depth_lt_64 {n curMax : Nat} {stk : List PdqFrame}
    (hn : n < 2 ^ 63) (hb : SubtreeBound n curMax stk) :
    stk.length < 64 :=
  SubtreeBound.depth_lt_of_pow (k := 63) hn hb

theorem subtreeBound_depth_lt_16 {n curMax : Nat} {stk : List PdqFrame}
    (hn : n ≤ 1048576) (hcur : 25 ≤ curMax) (hb : SubtreeBound n curMax stk) :
    stk.length < 16 := by
  have hpow := subtreeBound_mul_pow hb
  by_cases hlt : stk.length < 16
  · exact hlt
  · exfalso
    have h16 : 2 ^ 16 ≤ 2 ^ stk.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 25 * 2 ^ 16 ≤ curMax * 2 ^ stk.length := Nat.mul_le_mul hcur h16
    omega

/-! ## 4. Pure `BitVec 64` / `BitVec 32` Arithmetic, CLZ, & `breakPatterns` Helpers -/

theorem bit31_eq_slt_zero (v : BitVec 32) :
    v.getLsbD 31 = v.slt 0#32 := by
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.slt_eq_decide, BitVec.toInt_zero,
    BitVec.toInt_eq_msb_cond]
  have hlt_pow : v.toNat < 2 ^ 32 := v.isLt
  cases v.msb <;> simp <;> omega

theorem bv64_mul_ofNat (s i : Nat) :
    BitVec.ofNat 64 s * BitVec.ofNat 64 i = BitVec.ofNat 64 (s * i) :=
  (BitVec.ofNat_mul s i).symm

theorem bv64_mul_ofNat_comm (s i : Nat) :
    BitVec.ofNat 64 i * BitVec.ofNat 64 s = BitVec.ofNat 64 (s * i) := by
  rw [BitVec.mul_comm, bv64_mul_ofNat]

theorem bv64_elem_add_step (s i : Nat) :
    BitVec.ofNat 64 (s * i) + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (i + 1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ]

theorem bv64_elem_ptr_add_step (p : BitVec 64) (s i : Nat) :
    (p + BitVec.ofNat 64 (s * i)) + BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (i + 1)) := by
  rw [BitVec.add_assoc, bv64_elem_add_step]

theorem bv64_elem_sub_step (s i : Nat) (hi : 1 ≤ i) :
    BitVec.ofNat 64 (s * i) - BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (i - 1)) := by
  have h : s * i = s * (i - 1) + s := by
    cases i with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  rw [h, BitVec.ofNat_add]; bv_omega

theorem bv64_elem_ptr_sub_step (p : BitVec 64) (s i : Nat) (hi : 1 ≤ i) :
    (p + BitVec.ofNat 64 (s * i)) - BitVec.ofNat 64 s = p + BitVec.ofNat 64 (s * (i - 1)) := by
  have h : s * i = s * (i - 1) + s := by
    cases i with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  rw [h, BitVec.ofNat_add]; bv_omega

theorem bv64_elem_add_mul (p : BitVec 64) (s a d : Nat) :
    (p + BitVec.ofNat 64 (s * a)) + BitVec.ofNat 64 (s * d) = p + BitVec.ofNat 64 (s * (a + d)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

theorem bv64_elem_sub_mul (s a b : Nat) (hab : a ≤ b) :
    BitVec.ofNat 64 (s * b) - BitVec.ofNat 64 (s * a) = BitVec.ofNat 64 (s * (b - a)) := by
  have h : s * b = s * (b - a) + s * a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
  rw [h, BitVec.ofNat_add]; bv_omega

theorem elem_mul_lt_of_bnd {s i n : Nat} (hi : i < n) (hb : s * n ≤ 2 ^ 64) :
    s * i < 2 ^ 64 := by
  have hle : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  by_cases hs : s = 0
  · subst hs; simp
  · have : s * i < s * (i + 1) := by rw [Nat.mul_succ]; omega
    omega

theorem elem_mul_le_of_bnd {s i n : Nat} (hi : i ≤ n) (hb : s * n ≤ 2 ^ 64) :
    s * i ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.mul_le_mul_left s hi) hb

theorem ptr_add_off_bound {p : BitVec 64} {k w : Nat}
    (hb : p.toNat + (k + w) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat + w ≤ 2 ^ 64 := by
  bv_omega

theorem and_two_pow_sub_one_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  rw [hmask]
  have heq : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hik : i < k
    · simp only [hi, hik, decide_true, Bool.true_and, Bool.and_true]
    · simp only [hi, hik, decide_false, Bool.false_and, Bool.and_false]
  rw [heq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat hpow_pos
    omega
  exact Nat.mod_eq_of_lt hlt

theorem mvn32_lsr31_zext64 (w : BitVec 32) :
    (((~~~w) >>> 31).setWidth 64) = if w.getLsbD 31 then 0#64 else 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    cases hw : w.getLsbD 31 <;> rfl
  · have hge : ¬ (31 + i < 32) := by omega
    simp only [hge, decide_false, Bool.false_and]
    cases hw : w.getLsbD 31 <;> simp [hi0]

theorem lsr32_31_zext64 (w : BitVec 32) :
    ((w >>> 31).setWidth 64) = if w.getLsbD 31 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases hi0 : i = 0
  · subst hi0
    cases hw : w.getLsbD 31 <;> rfl
  · have hlt_f : w.getLsbD (31 + i) = false := BitVec.getLsbD_of_ge w (31 + i) (by omega)
    rw [hlt_f]
    cases hw : w.getLsbD 31 <;> simp [hi0]

theorem sub64_msb_false {x y : Nat} (hle : y ≤ x) (hx : x < 2 ^ 63) :
    (BitVec.ofNat 64 x - BitVec.ofNat 64 y).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt]
  bv_omega

theorem cmp0_32_msb (w : BitVec 32) :
    (w - 0#32).msb = w.getLsbD 31 := by
  rw [BitVec.sub_zero, BitVec.msb_eq_getLsbD_last]

private theorem clz_loop_spec (r : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    let c := AsmCore.countLeadingZeros.loop r k
    (c = 64 ∧ ∀ j < k, r.getLsbD j = false) ∨
    (64 - k ≤ c ∧ c < 64 ∧ r.getLsbD (63 - c) = true ∧
      ∀ j, 63 - c < j → j < k → r.getLsbD j = false) := by
  induction k with
  | zero =>
    left
    unfold AsmCore.countLeadingZeros.loop
    exact ⟨rfl, fun _ hj => by omega⟩
  | succ k' ih =>
    dsimp only []
    unfold AsmCore.countLeadingZeros.loop
    by_cases hbk : r.getLsbD k' = true
    · right
      simp only [hbk, ↓reduceIte]
      refine ⟨by omega, by omega, ?_, fun _ hj1 hj2 => by omega⟩
      have hidx : 63 - (64 - 1 - k') = k' := by omega
      rw [hidx]; exact hbk
    · have hbf : r.getLsbD k' = false := Bool.eq_false_iff.mpr hbk
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rcases ih (by omega) with ⟨hc64, hall⟩ | ⟨hlo, hhi, htrue, hprev⟩
      · left
        refine ⟨hc64, fun j hj => ?_⟩
        by_cases hjk : j = k'
        · subst hjk; exact hbf
        · exact hall j (by omega)
      · right
        refine ⟨by omega, hhi, htrue, fun j hj1 hj2 => ?_⟩
        by_cases hjk : j = k'
        · subst hjk; exact hbf
        · exact hprev j hj1 (by omega)

private theorem getLsbD_false_of_lt_pow {v : BitVec 64} {b : Nat} (hlt : v.toNat < 2 ^ b) :
    v.getLsbD b = false := by
  change v.toNat.testBit b = false
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

theorem clz_pow2_bounds {d m : Nat} (hm : m ≤ 63) (hd_lo : 1 ≤ d) (hd_hi : d < 2 ^ m) :
    let c := AsmCore.countLeadingZeros (BitVec.ofNat 64 d)
    ∃ s : Nat, 1 ≤ s ∧ s ≤ m ∧ c = 64 - s ∧ 2 ^ s ≤ 2 * d := by
  dsimp only []
  have hm64 : 2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hm
  let v := BitVec.ofNat 64 d
  have hv_nat : v.toNat = d := by
    dsimp only [v]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv_ne : v ≠ 0#64 := by
    intro h0
    have ht := congrArg BitVec.toNat h0
    rw [hv_nat, BitVec.toNat_zero] at ht
    omega
  unfold AsmCore.countLeadingZeros
  rcases clz_loop_spec v 64 (Nat.le_refl 64) with ⟨_, hall⟩ | ⟨_, hlt, htrue, _⟩
  · exfalso; apply hv_ne
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hall j hj]
  · let b := 63 - AsmCore.countLeadingZeros.loop v 64
    have hpow_le : 2 ^ b ≤ d := by
      by_cases hle : 2 ^ b ≤ d
      · exact hle
      · exfalso
        have hf := getLsbD_false_of_lt_pow (v := v) (b := b) (by omega)
        dsimp only [b] at hf
        rw [hf] at htrue; cases htrue
    have hb_lt_m : b < m := by
      by_cases hbm : b < m
      · exact hbm
      · exfalso
        have hge : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    refine ⟨b + 1, by omega, by omega, by dsimp only [b, v] at hlt ⊢; omega, ?_⟩
    rw [Nat.pow_succ]; omega

theorem clz_perturb_bounds {d : Nat} (hd_lo : 7 ≤ d) (hd_hi : d < 2 ^ 31) :
    let c := AsmCore.countLeadingZeros (BitVec.ofNat 64 d)
    ∃ s : Nat, 1 ≤ s ∧ s ≤ 31 ∧ c = 64 - s ∧ 2 ^ s ≤ 2 * d :=
  clz_pow2_bounds (m := 31) (by decide) (by omega) hd_hi

/-- One step of the 64-bit xorshift PRNG used in `breakPatterns` (`<< 13`, `>> 7`, `<< 17`). -/
@[expose] def xorshift64Step (x : BitVec 64) : BitVec 64 :=
  let x1 := x ^^^ (x <<< 13)
  let x2 := x1 ^^^ (x1 >>> 7)
  x2 ^^^ (x2 <<< 17)

/-- Masked swap-partner index inside `[a, b)` computed by `breakPatterns`. -/
@[expose] def breakPatternsOther (a b r : Nat) : Nat :=
  if r < b - a then a + r else a + r - (b - a)

theorem breakPatternsOther_bounds {a b r : Nat} (hr : r < 2 * (b - a)) :
    a ≤ breakPatternsOther a b r ∧ breakPatternsOther a b r < b := by
  unfold breakPatternsOther; split <;> omega

theorem breakPatterns_mid_bounds {a b : Nat} (h8 : 8 ≤ b - a) :
    let mid := a + 2 * ((b - a) / 4)
    a + 4 ≤ mid ∧ mid + 4 ≤ b := by
  dsimp only []; omega

theorem breakPatterns_madd_other_eq (esPtr rV : BitVec 64) {elemSize a b : Nat}
    (hb : b < 2 ^ 31) (hr : rV.toNat < 2 * (b - a)) :
    esPtr + (rV + BitVec.ofNat 64 a -
      if decide (rV < BitVec.ofNat 64 (b - a)) = true then 0#64 else BitVec.ofNat 64 (b - a)) *
        BitVec.ofNat 64 elemSize =
    esPtr + BitVec.ofNat 64 (elemSize * breakPatternsOther a b rV.toNat) := by
  unfold breakPatternsOther
  have hlt_iff : rV < BitVec.ofNat 64 (b - a) ↔ rV.toNat < b - a := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrv : BitVec.ofNat 64 rV.toNat = rV := by simp
  by_cases hbv : rV < BitVec.ofNat 64 (b - a)
  · have hlt : rV.toNat < b - a := hlt_iff.mp hbv
    simp only [hbv, hlt, decide_true, ↓reduceIte, BitVec.sub_zero]
    have hsum : rV + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + rV.toNat) := by
      conv => lhs; rw [← hrv]
      rw [← BitVec.ofNat_add, Nat.add_comm]
    rw [hsum, bv64_mul_ofNat_comm]
  · have hlt : ¬ (rV.toNat < b - a) := fun h => hbv (hlt_iff.mpr h)
    have hge : BitVec.ofNat 64 (b - a) ≤ rV + BitVec.ofNat 64 a := by
      rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp only [hbv, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hdiff : rV + BitVec.ofNat 64 a - BitVec.ofNat 64 (b - a) =
        BitVec.ofNat 64 (a + rV.toNat - (b - a)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hge, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    rw [hdiff, bv64_mul_ofNat_comm]

end

end VerifiedLibraries.Musl.Pure
