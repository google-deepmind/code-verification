/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure

/-!
# ISA-Free Pure Theory for Rust 1.98.1 `core::slice::sort::unstable` (`ipnsort`)

Polymorphic over an arbitrary element type `α` and key function `key : α → Nat`, bridging
directly to `VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure` (`SortedByKey`,
`StableSortedByKey`, `StrictlyDescendingByKey`, `median3RecDepth`, `bidirectional_merge_even`,
`bidirectional_merge_odd`).

Covers every algorithmic building block emitted by Rust 1.98.1 `core::slice::sort::unstable`:
1. `UnstableSortedByKey` (`ys.Perm xs ∧ SortedByKey key ys`) and uniqueness for injective keys
   (including `BitVec.toNat` on `u16`/`u32`/`u64`/`usize`).
2. `ipnsortLimit` (`2 * (63 - clz(n | 1)) ≤ 126`) and its exact AArch64 `clz`/`lsl`/`eor #0x7e`
   bitvector identity.
3. **Knuth 0-1 Principle** for comparator networks (`applyCompNet`, `applyCompNet_perm`,
   `applyCompNet_sorted_of_bool`) plus kernel-verified Rust 1.98.1 `sort9_optimal` (25 pairs)
   and `sort13_optimal` (45 pairs) networks (`sort9Net_unstable`, `sort13Net_unstable`).
4. Hole-based `insertion_sort_shift_left` invariants (`InsShiftHoleInv`).
5. Swap-based `heapsort` max-heap and sift-down invariants (`IsMaxHeapFrom`, `SiftDownInv`).
6. Branchless cyclic Lomuto partition (`LomutoCyclicInv`) for both normal (`< pivot`) and
   equal-ancestor (`≤ pivot`) partition paths, plus quicksort splice theorems.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

open VerifiedLibraries.RustStd.Pure.Driftsort

/-! ## 1. `UnstableSortedByKey` & Bridges to `DriftsortPure` -/

/-- `ys` is an unstable sort of `xs` with respect to `key`: a permutation that is non-decreasing
    in `key`. -/
@[expose] def UnstableSortedByKey {α : Type} (key : α → Nat) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ SortedByKey key ys

section UnstableBasic
variable {α : Type} {key : α → Nat}

theorem UnstableSortedByKey.nil : UnstableSortedByKey key ([] : List α) [] :=
  ⟨List.Perm.nil, SortedByKey.nil⟩

theorem UnstableSortedByKey.singleton (a : α) : UnstableSortedByKey key [a] [a] :=
  ⟨List.Perm.refl _, SortedByKey.singleton a⟩

theorem UnstableSortedByKey.of_sorted {xs : List α} (h : SortedByKey key xs) :
    UnstableSortedByKey key xs xs :=
  ⟨List.Perm.refl _, h⟩

theorem UnstableSortedByKey.of_stable {xs ys : List α} (h : StableSortedByKey key xs ys) :
    UnstableSortedByKey key xs ys :=
  ⟨h.1, h.2.1⟩

theorem UnstableSortedByKey.length_eq {xs ys : List α} (h : UnstableSortedByKey key xs ys) :
    ys.length = xs.length :=
  h.1.length_eq

theorem UnstableSortedByKey.of_perm_left {xs₁ xs₂ ys : List α}
    (hp : xs₂.Perm xs₁) (h : UnstableSortedByKey key xs₂ ys) :
    UnstableSortedByKey key xs₁ ys :=
  ⟨h.1.trans hp, h.2⟩

theorem UnstableSortedByKey.reverse_of_strictly_desc {xs : List α}
    (h : StrictlyDescendingByKey key xs) :
    UnstableSortedByKey key xs xs.reverse :=
  .of_stable (StrictlyDescendingByKey.reverse_stable h)

/-- For an injective key (such as `BitVec.toNat`), any two unstable sorts of `xs` are equal. -/
theorem UnstableSortedByKey.unique_of_inj (hinj : ∀ a b : α, key a = key b → a = b)
    {xs ys₁ ys₂ : List α} (h1 : UnstableSortedByKey key xs ys₁)
    (h2 : UnstableSortedByKey key xs ys₂) : ys₁ = ys₂ := by
  have hp : ys₁.Perm ys₂ := h1.1.trans h2.1.symm
  refine SortedByKey.eq_of_filter_eq h1.2 h2.2 fun k => ?_
  have hpf : (ys₁.filter (fun x => key x == k)).Perm (ys₂.filter (fun x => key x == k)) :=
    hp.filter _
  have hall1 : ∀ x ∈ ys₁.filter (fun x => key x == k), key x = k := by
    intro x hx; exact eq_of_beq (List.mem_filter.mp hx).2
  have hall2 : ∀ x ∈ ys₂.filter (fun x => key x == k), key x = k := by
    intro x hx; exact eq_of_beq (List.mem_filter.mp hx).2
  have hlen := hpf.length_eq
  refine List.ext_getElem hlen fun i h1i h2i => ?_
  exact hinj _ _ ((hall1 _ (List.getElem_mem h1i)).trans (hall2 _ (List.getElem_mem h2i)).symm)

/-- Combine sorted left `< p`, pivot `p`, and sorted right `≥ p` after a normal partition. -/
theorem UnstableSortedByKey.of_partition_pivot {xs ls rs ls' rs' : List α} {p : α}
    (hperm : (ls ++ p :: rs).Perm xs)
    (hlP : ∀ x ∈ ls, key x ≤ key p)
    (hrP : ∀ x ∈ rs, key p ≤ key x)
    (hls : UnstableSortedByKey key ls ls')
    (hrs : UnstableSortedByKey key rs rs') :
    UnstableSortedByKey key xs (ls' ++ p :: rs') := by
  refine ⟨?_, ?_⟩
  · exact ((hls.1.append (hrs.1.cons p)).trans hperm)
  · rw [SortedByKey.append_iff, SortedByKey.cons_iff]
    refine ⟨hls.2, ⟨?_, hrs.2⟩, ?_⟩
    · intro b hb
      exact hrP b (hrs.1.subset hb)
    · intro a ha b hb
      have hap : key a ≤ key p := hlP a (hls.1.subset ha)
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hap
      · exact Nat.le_trans hap (hrP b (hrs.1.subset hb'))

/-- Combine an all-equal-key left prefix `eqs` (all keys `= key p`) with a sorted right suffix `rs'`. -/
theorem UnstableSortedByKey.of_partition_equal {xs eqs rs rs' : List α} {p : Nat}
    (hperm : (eqs ++ rs).Perm xs)
    (heq : ∀ x ∈ eqs, key x = p)
    (hrP : ∀ x ∈ rs, p ≤ key x)
    (hrs : UnstableSortedByKey key rs rs') :
    UnstableSortedByKey key xs (eqs ++ rs') := by
  refine ⟨(List.Perm.refl eqs |>.append hrs.1).trans hperm, ?_⟩
  rw [SortedByKey.append_iff]
  refine ⟨SortedByKey.of_all_eq heq, hrs.2, fun a ha b hb => ?_⟩
  rw [heq a ha]
  exact hrP b (hrs.1.subset hb)

/-- Unstable-sort corollary of `DriftsortPure.bidirectional_merge_even`. -/
theorem UnstableSortedByKey.biMerge_even {xs ys : List α}
    (hx : SortedByKey key xs) (hy : SortedByKey key ys) (heq : xs.length = ys.length) :
    let m := xs.length
    let fwd := (fwdMerge key xs ys m).2.2
    let bwd := (bwdMerge key xs ys m).2.2
    UnstableSortedByKey key (xs ++ ys) (fwd ++ bwd) := by
  intro m fwd bwd
  have h := bidirectional_merge_even hx hy heq
  rw [h.2.2]
  exact ⟨stableMerge_perm xs ys, stableMerge_sorted hx hy⟩

/-- Unstable-sort corollary of `DriftsortPure.bidirectional_merge_odd`. -/
theorem UnstableSortedByKey.biMerge_odd {xs ys : List α}
    (hx : SortedByKey key xs) (hy : SortedByKey key ys) (hodd : ys.length = xs.length + 1) :
    let m := xs.length
    let fwd := fwdMerge key xs ys m
    let bwd := bwdMerge key xs ys m
    let midElem := if fwd.1 < bwd.1 then xs[fwd.1]?.getD (ys[0]'(by omega))
                   else ys[fwd.2.1]?.getD (ys[0]'(by omega))
    UnstableSortedByKey key (xs ++ ys) (fwd.2.2 ++ [midElem] ++ bwd.2.2) := by
  intro m fwd bwd midElem
  have h := bidirectional_merge_odd hx hy hodd
  by_cases hlt : fwd.1 < bwd.1
  · obtain ⟨hlt1, _, _, hmerge⟩ := h.1 hlt
    have hmid : midElem = xs[fwd.1]'hlt1 := by
      dsimp only [midElem]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hlt hn), List.getElem?_eq_getElem hlt1, Option.getD_some]
    rw [hmid, hmerge]
    exact ⟨stableMerge_perm xs ys, stableMerge_sorted hx hy⟩
  · obtain ⟨hlt2, _, _, hmerge⟩ := h.2 hlt
    have hmid : midElem = ys[fwd.2.1]'hlt2 := by
      dsimp only [midElem]
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hlt), List.getElem?_eq_getElem hlt2, Option.getD_some]
    rw [hmid, hmerge]
    exact ⟨stableMerge_perm xs ys, stableMerge_sorted hx hy⟩

end UnstableBasic

/-! ## 2. `ipnsortLimit` & AArch64 `clz`/`eor` Identity -/

/-- Rust `ipnsort` recursion-budget formula `2 * ilog2(len | 1) = 2 * (63 - clz(len | 1))`. -/
@[expose] def ipnsortLimit (n : Nat) : Nat :=
  2 * (63 - (BitVec.ofNat 64 n ||| 1#64).clz.toNat)

theorem ipnsortLimit_le_126 (n : Nat) : ipnsortLimit n ≤ 126 := by
  unfold ipnsortLimit; omega

private theorem ipnsort_limit_fin64 :
    ∀ cf : Fin 64,
      ((BitVec.truncate 32 (BitVec.ofNat 64 cf.val) <<< 1) ^^^ 0x7e#32).toNat =
        2 * (63 - cf.val) := by
  decide

/-- Exact AArch64 `orr x8, x1, #1; clz x8, x8; lsl w8, w8, #1; eor w3, w8, #0x7e` identity. -/
theorem ipnsortLimit_clz_eq (x : BitVec 64) :
    ((BitVec.truncate 32 (BitVec.ofNat 64 (x ||| 1#64).clz.toNat) <<< 1) ^^^ 0x7e#32).toNat =
      ipnsortLimit x.toNat := by
  have hlt := bv64_or_one_clz_lt x
  have hfin := ipnsort_limit_fin64 ⟨(x ||| 1#64).clz.toNat, hlt⟩
  simpa [ipnsortLimit] using hfin

/-! ## 3. Knuth 0-1 Principle & Rust 1.98.1 `sort9_optimal` / `sort13_optimal` Networks -/

section CompNet

/-- Key-ordered minimum (matching `csel a, b, lo` on `cmp a, b`). -/
@[expose] def cmin {α : Type} (key : α → Nat) (a b : α) : α :=
  if key b < key a then b else a

/-- Key-ordered maximum (matching `csel a, b, hi` on `cmp a, b`). -/
@[expose] def cmax {α : Type} (key : α → Nat) (a b : α) : α :=
  if key b < key a then a else b

theorem cmin_comm_key {α : Type} (key : α → Nat) (a b : α) :
    key (cmin key a b) = Nat.min (key a) (key b) := by
  unfold cmin; split
  · exact (Nat.min_eq_right (by omega)).symm
  · exact (Nat.min_eq_left (by omega)).symm

theorem cmax_comm_key {α : Type} (key : α → Nat) (a b : α) :
    key (cmax key a b) = Nat.max (key a) (key b) := by
  unfold cmax; split
  · exact (Nat.max_eq_left (by omega)).symm
  · exact (Nat.max_eq_right (by omega)).symm

theorem cmin_cmax_perm {α : Type} (key : α → Nat) (a b : α) :
    [cmin key a b, cmax key a b].Perm [a, b] := by
  unfold cmin cmax; split
  · exact List.Perm.swap a b []
  · exact List.Perm.refl _

/-- Swap two indices `i, j` in a list. -/
@[expose] def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  if hi : i < xs.length then
    if hj : j < xs.length then
      (xs.set i xs[j]).set j xs[i]
    else xs
  else xs

theorem listSwap_length {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  unfold listSwap
  split
  · split <;> simp
  · rfl

theorem listSwap_perm {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).Perm xs := by
  unfold listSwap
  split
  · rename_i hi
    split
    · rename_i hj
      by_cases hij : i = j
      · subst hij; simp
      · classical
        rw [List.perm_iff_count]
        intro a
        have hcount_set : ∀ (l : List α) (k : Nat) (hk : k < l.length) (v : α),
            (l.set k v).count a + (if l[k] == a then 1 else 0) =
              l.count a + (if v == a then 1 else 0) := by
          intro l k
          induction l generalizing k with
          | nil => intro hk; simp at hk
          | cons x rest ih =>
            intro hk v
            cases k with
            | zero =>
              simp only [List.set_cons_zero, List.getElem_cons_zero, List.count_cons]
              omega
            | succ k' =>
              simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
              have hk' : k' < rest.length := by simpa using hk
              have hrec := ih k' hk' v
              omega
        have hli : (xs.set i xs[j]).length = xs.length := List.length_set ..
        have h2 := hcount_set (xs.set i xs[j]) j (by rw [hli]; exact hj) xs[i]
        have h3 := hcount_set xs i hi xs[j]
        have hget : (xs.set i xs[j])[j]'(by rw [hli]; exact hj) = xs[j] := by
          rw [List.getElem_set_ne (by omega)]
        rw [hget] at h2
        omega
    · exact List.Perm.refl _
  · exact List.Perm.refl _

theorem listSwap_getElem {α : Type} (xs : List α) {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length) :
    (listSwap xs i j)[k]'(by rw [listSwap_length]; exact hk) =
      if k = j then xs[i] else if k = i then xs[j] else xs[k] := by
  unfold listSwap
  simp only [hi, hj, ↓reduceDIte]
  by_cases hkj : k = j
  · subst hkj; simp [List.getElem_set_self]
  · rw [List.getElem_set_ne (by omega)]
    by_cases hki : k = i
    · subst hki; simp [hkj, List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega)]
      simp [hkj, hki]

/-- Apply a single comparator `(i, j)` (putting `cmin` at `i`, `cmax` at `j`) to `xs`. -/
@[expose] def cswapAt {α : Type} (key : α → Nat) (xs : List α) (i j : Nat) : List α :=
  if hi : i < xs.length then
    if hj : j < xs.length then
      if key xs[j] < key xs[i] then listSwap xs i j else xs
    else xs
  else xs

theorem cswapAt_length {α : Type} (key : α → Nat) (xs : List α) (i j : Nat) :
    (cswapAt key xs i j).length = xs.length := by
  unfold cswapAt
  split
  · split
    · split
      · exact listSwap_length xs i j
      · rfl
    · rfl
  · rfl

theorem cswapAt_perm {α : Type} (key : α → Nat) (xs : List α) (i j : Nat) :
    (cswapAt key xs i j).Perm xs := by
  unfold cswapAt
  split
  · split
    · split
      · exact listSwap_perm xs i j
      · exact List.Perm.refl _
    · exact List.Perm.refl _
  · exact List.Perm.refl _

/-- Apply a comparator network `net : List (Nat × Nat)` to `xs`. -/
@[expose] def applyCompNet {α : Type} (key : α → Nat) (net : List (Nat × Nat))
    (xs : List α) : List α :=
  net.foldl (fun acc p => cswapAt key acc p.1 p.2) xs

theorem applyCompNet_length {α : Type} (key : α → Nat) (net : List (Nat × Nat)) (xs : List α) :
    (applyCompNet key net xs).length = xs.length := by
  unfold applyCompNet
  induction net generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih, cswapAt_length]

theorem applyCompNet_perm {α : Type} (key : α → Nat) (net : List (Nat × Nat)) (xs : List α) :
    (applyCompNet key net xs).Perm xs := by
  unfold applyCompNet
  induction net generalizing xs with
  | nil => exact List.Perm.refl _
  | cons p rest ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (cswapAt_perm key xs p.1 p.2)

/-- Threshold boolean key `b ↦ if b then 1 else 0`. -/
@[expose] def boolKey (b : Bool) : Nat := if b then 1 else 0

/-- Boolean comparator-network evaluator on a bitmask `m : Nat` of `n` bits (fast for `decide`). -/
@[expose] def applyCompNetMask (net : List (Nat × Nat)) (m : Nat) : Nat :=
  net.foldl (fun acc p =>
    let bi := (acc >>> p.1) &&& 1
    let bj := (acc >>> p.2) &&& 1
    if bj < bi then
      (acc ^^^ (1 <<< p.1)) ||| (1 <<< p.2)
    else acc) m

/-- Check that all `n` bits of `m` are sorted (`0`s before `1`s). -/
@[expose] def isSortedMask : Nat → Nat → Bool
  | 0, _ => true
  | 1, _ => true
  | k + 2, m =>
    let b0 := m &&& 1
    let b1 := (m >>> 1) &&& 1
    (b0 ≤ b1) && isSortedMask (k + 1) (m >>> 1)

/-- Check `applyCompNetMask net` sorts every `n`-bit boolean vector `0 .. 2^n - 1`. -/
@[expose] def checkCompNet01 (n : Nat) (net : List (Nat × Nat)) : Bool :=
  go (1 <<< n)
where
  go : Nat → Bool
    | 0 => true
    | k + 1 => isSortedMask n (applyCompNetMask net k) && go k

private theorem checkCompNet01_go_true {n : Nat} {net : List (Nat × Nat)} {lim k : Nat}
    (h : checkCompNet01.go n net lim = true) (hk : k < lim) :
    isSortedMask n (applyCompNetMask net k) = true := by
  induction lim with
  | zero => omega
  | succ m ih =>
    simp only [checkCompNet01.go, Bool.and_eq_true] at h
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 (by omega)

private theorem isSortedMask_bit_mono {n m : Nat} (h : isSortedMask n m = true)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≤ j) :
    ((m >>> i) &&& 1) ≤ ((m >>> j) &&& 1) := by
  induction n generalizing m i j with
  | zero => omega
  | succ n' ih =>
    cases n' with
    | zero =>
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; exact Nat.le_refl _
    | succ n'' =>
      simp only [isSortedMask, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl _
        | succ j' =>
          have h1 := ih h.2 (i := 0) (j := j') (by omega) (by omega) (by omega)
          have hsh : ((m >>> 1) >>> j') = (m >>> (j' + 1)) := by
            rw [← Nat.shiftRight_add, Nat.add_comm]
          rw [hsh] at h1
          simp only [Nat.shiftRight_zero] at h1 ⊢
          exact Nat.le_trans h.1 h1
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have h1 := ih h.2 (i := i') (j := j') (by omega) (by omega) (by omega)
          have hsh1 : ((m >>> 1) >>> i') = (m >>> (i' + 1)) := by
            rw [← Nat.shiftRight_add, Nat.add_comm]
          have hsh2 : ((m >>> 1) >>> j') = (m >>> (j' + 1)) := by
            rw [← Nat.shiftRight_add, Nat.add_comm]
          rw [hsh1, hsh2] at h1
          exact h1

/-- Encode `xs` as an `n`-bit threshold mask at cut `t`: bit `i` is `1` iff `t ≤ key xs[i]`. -/
private def threshMask {α : Type} (key : α → Nat) (t : Nat) : List α → Nat
  | [] => 0
  | x :: rest => (if t ≤ key x then 1 else 0) + 2 * threshMask key t rest

private theorem threshMask_lt {α : Type} (key : α → Nat) (t : Nat) (xs : List α) :
    threshMask key t xs < 1 <<< xs.length := by
  induction xs with
  | nil => simp [threshMask]
  | cons x rest ih =>
    simp only [threshMask, List.length_cons, Nat.shiftLeft_eq] at ih ⊢
    split <;> omega

private theorem threshMask_bit {α : Type} (key : α → Nat) (t : Nat) (xs : List α)
    {i : Nat} (hi : i < xs.length) :
    ((threshMask key t xs >>> i) &&& 1) = if t ≤ key xs[i] then 1 else 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [threshMask, Nat.shiftRight_zero, List.getElem_cons_zero]
      rw [Nat.and_one_is_mod]
      split <;> omega
    | succ i' =>
      simp only [threshMask, List.getElem_cons_succ]
      have hdiv : ((if t ≤ key x then 1 else 0) + 2 * threshMask key t rest) >>> (i' + 1) =
          threshMask key t rest >>> i' := by
        rw [Nat.add_comm i' 1, Nat.shiftRight_add, Nat.shiftRight_succ, Nat.shiftRight_zero]
        have : ((if t ≤ key x then 1 else 0) + 2 * threshMask key t rest) / 2 =
            threshMask key t rest := by split <;> omega
        rw [this]
      rw [hdiv]
      exact ih (by simpa using hi)

private theorem threshMask_bit_ge {α : Type} (key : α → Nat) (t : Nat) (xs : List α)
    {i : Nat} (hi : xs.length ≤ i) :
    ((threshMask key t xs >>> i) &&& 1) = 0 := by
  have hlt := threshMask_lt key t xs
  have hpow : 1 <<< xs.length ≤ 2 ^ i := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_le_pow_right (by omega) hi
  have hdiv : threshMask key t xs >>> i = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
  simp [hdiv]

private theorem nat_eq_of_testBit {a b : Nat}
    (h : ∀ k, ((a >>> k) &&& 1) = ((b >>> k) &&& 1)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := h k
  simp only [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]
  rw [hk]

private theorem threshMask_cswapAt {α : Type} (key : α → Nat) (t : Nat) (xs : List α)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    threshMask key t (cswapAt key xs i j) =
      let m := threshMask key t xs
      let bi := (m >>> i) &&& 1
      let bj := (m >>> j) &&& 1
      if bj < bi then (m ^^^ (1 <<< i)) ||| (1 <<< j) else m := by
  apply nat_eq_of_testBit
  intro k
  have htb : ∀ x, ((x >>> k) &&& 1) = if x.testBit k then 1 else 0 := by
    intro x
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]
    have hlt2 : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [Nat.and_one_is_mod]
    by_cases h1 : (x >>> k) % 2 = 1 <;> simp [h1] <;> omega
  have h1sh : ∀ p, (1 <<< p).testBit k = decide (p = k) := by
    intro p
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases hk : k < xs.length
  · have hlen : (cswapAt key xs i j).length = xs.length := cswapAt_length key xs i j
    rw [threshMask_bit key t (cswapAt key xs i j) (by rw [hlen]; exact hk)]
    let m := threshMask key t xs
    have hbi : (m >>> i) &&& 1 = if t ≤ key xs[i] then 1 else 0 := threshMask_bit key t xs hi
    have hbj : (m >>> j) &&& 1 = if t ≤ key xs[j] then 1 else 0 := threshMask_bit key t xs hj
    have hbk : (m >>> k) &&& 1 = if t ≤ key xs[k] then 1 else 0 := threshMask_bit key t xs hk
    have hbit_flip : ∀ (a p q : Nat),
        ((((a ^^^ (1 <<< p)) ||| (1 <<< q)) >>> k) &&& 1) =
          if k = q then 1 else if k = p then 1 - ((a >>> k) &&& 1) else ((a >>> k) &&& 1) := by
      intro a p q
      rw [htb, htb, Nat.testBit_or, Nat.testBit_xor, h1sh, h1sh]
      by_cases hkq : k = q
      · subst hkq; simp
      · by_cases hkp : k = p
        · subst hkp; simp [hkq, show q ≠ k by omega]; cases a.testBit k <;> rfl
        · simp [hkq, hkp, show p ≠ k by omega, show q ≠ k by omega]
    unfold cswapAt
    simp only [hi, hj, ↓reduceDIte]
    dsimp only [m] at hbi hbj hbk ⊢
    by_cases hlt : key xs[j] < key xs[i]
    · simp only [hlt, ↓reduceIte]
      rw [listSwap_getElem xs hi hj hk]
      by_cases hi_t : t ≤ key xs[i] <;> by_cases hj_t : t ≤ key xs[j]
      · have hnb : ¬(((threshMask key t xs >>> j) &&& 1) < ((threshMask key t xs >>> i) &&& 1)) := by
          rw [hbi, hbj]; simp [hi_t, hj_t]
        simp only [hnb, ↓reduceIte, hbk]
        by_cases hkj : k = j
        · subst k; simp [hi_t, hj_t]
        · by_cases hki : k = i
          · subst k; simp [hkj, hi_t, hj_t]
          · simp [hkj, hki]
      · have hb : ((threshMask key t xs >>> j) &&& 1) < ((threshMask key t xs >>> i) &&& 1) := by
          rw [hbi, hbj]; simp [hi_t, hj_t]
        simp only [hb, ↓reduceIte, hbit_flip]
        by_cases hkj : k = j
        · subst k; simp [hi_t]
        · by_cases hki : k = i
          · subst k; simp [hkj, hj_t, hbk, hi_t]
          · simp [hkj, hki, hbk]
      · omega
      · have hnb : ¬(((threshMask key t xs >>> j) &&& 1) < ((threshMask key t xs >>> i) &&& 1)) := by
          rw [hbi, hbj]; simp [hi_t, hj_t]
        simp only [hnb, ↓reduceIte, hbk]
        by_cases hkj : k = j
        · subst k; simp [hi_t, hj_t]
        · by_cases hki : k = i
          · subst k; simp [hkj, hi_t, hj_t]
          · simp [hkj, hki]
    · simp only [hlt, ↓reduceIte]
      have hnbjbi : ¬(((threshMask key t xs >>> j) &&& 1) < ((threshMask key t xs >>> i) &&& 1)) := by
        rw [hbi, hbj]; split <;> split <;> omega
      simp only [hnbjbi, ↓reduceIte, hbk]
  · have hlen : (cswapAt key xs i j).length = xs.length := cswapAt_length key xs i j
    rw [threshMask_bit_ge key t (cswapAt key xs i j) (by omega)]
    let m := threshMask key t xs
    have hbk : (m >>> k) &&& 1 = 0 := threshMask_bit_ge key t xs (by omega)
    change 0 = (((if ((m >>> j) &&& 1) < ((m >>> i) &&& 1) then (m ^^^ (1 <<< i)) ||| (1 <<< j) else m) >>> k) &&& 1)
    split
    · rw [htb, Nat.testBit_or, Nat.testBit_xor, h1sh, h1sh]
      have hkm : m.testBit k = false := by
        rw [htb] at hbk; cases hm : m.testBit k <;> simp [hm] at hbk ⊢
      simp [hkm, show i ≠ k by omega, show j ≠ k by omega]
    · exact hbk.symm

private theorem threshMask_applyCompNet {α : Type} (key : α → Nat) (t : Nat)
    (net : List (Nat × Nat)) (xs : List α)
    (hin : ∀ p ∈ net, p.1 < xs.length ∧ p.2 < xs.length) :
    threshMask key t (applyCompNet key net xs) = applyCompNetMask net (threshMask key t xs) := by
  unfold applyCompNet applyCompNetMask
  induction net generalizing xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp := hin p List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 < (cswapAt key xs p.1 p.2).length ∧
        q.2 < (cswapAt key xs p.1 p.2).length := by
      intro q hq
      rw [cswapAt_length]
      exact hin q (List.mem_cons_of_mem p hq)
    rw [ih (cswapAt key xs p.1 p.2) hrest, threshMask_cswapAt key t xs hp.1 hp.2]

/-- **Knuth 0-1 Principle**: if `checkCompNet01 n net = true` and every comparator pair lies in
    `[0, n)`, then `applyCompNet key net xs` is an unstable sort of `xs` for **all** `α`, `key`,
    and `xs` of length `n`. -/
theorem applyCompNet_unstable_of_01 {α : Type} (key : α → Nat) (n : Nat)
    (net : List (Nat × Nat))
    (hin : ∀ p ∈ net, p.1 < n ∧ p.2 < n)
    (h01 : checkCompNet01 n net = true)
    {xs : List α} (hlen : xs.length = n) :
    UnstableSortedByKey key xs (applyCompNet key net xs) := by
  refine ⟨applyCompNet_perm key net xs, SortedByKey.of_getElem fun i j hi hj hij => ?_⟩
  let ys := applyCompNet key net xs
  have hylen : ys.length = n := by rw [applyCompNet_length, hlen]
  have htm := threshMask_applyCompNet key (key ys[i]) net xs (by simpa [hlen] using hin)
  have hlt : threshMask key (key ys[i]) xs < 1 <<< n := by
    rw [← hlen]; exact threshMask_lt key (key ys[i]) xs
  have hsortedMask : isSortedMask n (threshMask key (key ys[i]) ys) = true := by
    rw [htm]; exact checkCompNet01_go_true h01 hlt
  have hi' : i < n := by rw [← hylen]; exact hi
  have hj' : j < n := by rw [← hylen]; exact hj
  have hmono := isSortedMask_bit_mono hsortedMask hi' hj' hij
  rw [threshMask_bit key (key ys[i]) ys hi, threshMask_bit key (key ys[i]) ys hj] at hmono
  simp only [Nat.le_refl, ↓reduceIte] at hmono
  split at hmono
  · assumption
  · omega

/-- Rust 1.98.1 `sort9_optimal` 25-comparator network. -/
@[expose] def sort9Pairs : List (Nat × Nat) :=
  [(0, 3), (1, 7), (2, 5), (4, 8),
   (0, 7), (2, 4), (3, 8), (5, 6),
   (0, 2), (1, 3), (4, 5), (7, 8),
   (1, 4), (3, 6), (5, 7),
   (0, 1), (2, 4), (3, 5), (6, 8),
   (2, 3), (4, 5), (6, 7),
   (1, 2), (3, 4), (5, 6)]

/-- Rust 1.98.1 `sort13_optimal` 45-comparator network. -/
@[expose] def sort13Pairs : List (Nat × Nat) :=
  [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8),
   (1, 6), (2, 3), (4, 11), (7, 9), (8, 10),
   (0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12),
   (4, 6), (5, 9), (8, 11), (10, 12),
   (0, 5), (3, 8), (4, 7), (6, 11), (9, 10),
   (0, 1), (2, 5), (6, 9), (7, 8), (10, 11),
   (1, 3), (2, 4), (5, 6), (9, 10),
   (1, 2), (3, 4), (5, 7), (6, 8),
   (2, 3), (4, 5), (6, 7), (8, 9),
   (3, 4), (5, 6)]

private theorem sort9Pairs_01 : checkCompNet01 9 sort9Pairs = true := by decide +kernel
private theorem sort13Pairs_01 : checkCompNet01 13 sort13Pairs = true := by decide +kernel

private theorem sort9Pairs_in : ∀ p ∈ sort9Pairs, p.1 < 9 ∧ p.2 < 9 := by decide
private theorem sort13Pairs_in : ∀ p ∈ sort13Pairs, p.1 < 13 ∧ p.2 < 13 := by decide

/-- Rust 1.98.1 `sort9_optimal` produces an unstable sort of any 9-element list. -/
theorem sort9Net_unstable {α : Type} (key : α → Nat) {xs : List α} (hlen : xs.length = 9) :
    UnstableSortedByKey key xs (applyCompNet key sort9Pairs xs) :=
  applyCompNet_unstable_of_01 key 9 sort9Pairs sort9Pairs_in sort9Pairs_01 hlen

/-- Rust 1.98.1 `sort13_optimal` produces an unstable sort of any 13-element list. -/
theorem sort13Net_unstable {α : Type} (key : α → Nat) {xs : List α} (hlen : xs.length = 13) :
    UnstableSortedByKey key xs (applyCompNet key sort13Pairs xs) :=
  applyCompNet_unstable_of_01 key 13 sort13Pairs sort13Pairs_in sort13Pairs_01 hlen

end CompNet

/-! ## 4. Hole-Based `insertion_sort_shift_left` Invariants -/

section InsShift
variable {α : Type} {key : α → Nat}

/-- Inner-loop invariant for `insertion_sort_shift_left`:
    the prefix `0 .. stop` had `xs.set hole x` as a permutation of `xs0` (`stop < xs.length`),
    `0 .. hole` and `hole+1 .. stop+1` are sorted (with `hole < stop`), every element in
    `hole+1 .. stop+1` is `> x`, and every element in `0 .. hole` is `≤` every element in
    `hole+1 .. stop+1`. -/
@[expose] def InsShiftHoleInv (key : α → Nat) (xs0 xs : List α) (x : α) (hole stop : Nat) : Prop :=
  xs.length = xs0.length ∧
  hole ≤ stop ∧ stop < xs.length ∧
  (xs.set hole x).Perm xs0 ∧
  SortedByKey key (xs.take hole) ∧
  SortedByKey key ((xs.drop (hole + 1)).take (stop - hole)) ∧
  (∀ j (hj : j < xs.length), hole < j → j ≤ stop → key x < key xs[j]) ∧
  (∀ i j (hi : i < xs.length) (hj : j < xs.length),
    i < hole → hole < j → j ≤ stop → key xs[i] ≤ key xs[j])

/-- @[inv_witness InsShiftHoleInv reachable]
    Entering the inner shift loop when `xs[stop] < xs[stop - 1]`. -/
theorem insShiftHole_init {xs0 xs : List α} {stop : Nat}
    (hperm : xs.Perm xs0)
    (hstop : 0 < stop) (hlt : stop < xs.length)
    (hpref : SortedByKey key (xs.take stop))
    (hcmp : key xs[stop] < key (xs[stop - 1]'(by omega))) :
    let x := xs[stop]
    let xs' := xs.set stop (xs[stop - 1]'(by omega))
    InsShiftHoleInv key xs0 xs' x (stop - 1) stop := by
  intro x xs'
  have hlen' : xs'.length = xs.length := List.length_set ..
  have hperm' : (xs'.set (stop - 1) x).Perm xs0 := by
    have hsw : xs'.set (stop - 1) x = listSwap xs stop (stop - 1) := by
      unfold listSwap
      simp only [hlt, show stop - 1 < xs.length by omega, ↓reduceDIte, xs', x]
    rw [hsw]
    exact (listSwap_perm xs stop (stop - 1)).trans hperm
  refine ⟨by rw [hlen', hperm.length_eq], by omega, by omega, hperm', ?_, ?_, ?_, ?_⟩
  · have htake : xs'.take (stop - 1) = xs.take (stop - 1) := by
      refine List.ext_getElem (by simp [hlen']) fun i h1 h2 => ?_
      simp only [List.getElem_take, xs']
      rw [List.getElem_set_ne (by simp at h1; omega)]
    rw [htake]
    have hsub : xs.take (stop - 1) = (xs.take stop).take (stop - 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hsub]
    exact hpref.take _
  · have hsing : (xs'.drop (stop - 1 + 1)).take (stop - (stop - 1)) = [xs[stop - 1]'(by omega)] := by
      have h1 : stop - 1 + 1 = stop := by omega
      have h2 : stop - (stop - 1) = 1 := by omega
      rw [h1, h2]
      refine List.ext_getElem (by simp [hlen']; omega) fun i h1i h2i => ?_
      have hi0 : i = 0 := by simpa using h2i
      subst hi0
      simp [xs', List.getElem_take, List.getElem_drop]
    rw [hsing]
    exact SortedByKey.singleton _
  · intro j hj hgj hle
    have hjs : j = stop := by omega
    subst j
    simp only [xs', List.getElem_set_self]
    exact hcmp
  · intro i j hi hj hil hjg hle
    have hjs : j = stop := by omega
    subst j
    simp only [xs', List.getElem_set_self, List.getElem_set_ne (by omega : stop ≠ i)]
    have hget := hpref.getElem_le (i := i) (j := stop - 1)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) (by omega)
    simpa [List.getElem_take] using hget

/-- One backward shift step when `0 < hole` and `key x < key xs[hole - 1]`. -/
theorem insShiftHole_step {xs0 xs : List α} {x : α} {hole stop : Nat}
    (hinv : InsShiftHoleInv key xs0 xs x hole stop)
    (hhole : 0 < hole)
    (hcmp : key x < key (xs[hole - 1]'(by have := hinv.2.1; have := hinv.2.2.1; omega))) :
    let xs' := xs.set hole (xs[hole - 1]'(by have := hinv.2.1; have := hinv.2.2.1; omega))
    InsShiftHoleInv key xs0 xs' x (hole - 1) stop := by
  rcases hinv with ⟨hlen, hle, hstop, hperm, hpre, hsuf, hgt, hcross⟩
  intro xs'
  have hlen' : xs'.length = xs.length := List.length_set ..
  have hperm' : (xs'.set (hole - 1) x).Perm xs0 := by
    have hsw : xs'.set (hole - 1) x = listSwap (xs.set hole x) hole (hole - 1) := by
      unfold listSwap
      have hls : (xs.set hole x).length = xs.length := List.length_set ..
      simp only [hls, show hole < xs.length by omega, show hole - 1 < xs.length by omega, ↓reduceDIte]
      have hg1 : (xs.set hole x)[hole - 1]'(by rw [hls]; omega) = xs[hole - 1]'(by omega) := by
        rw [List.getElem_set_ne (by omega)]
      have hg2 : (xs.set hole x)[hole]'(by rw [hls]; omega) = x := List.getElem_set_self ..
      rw [hg1, hg2]
      simp [xs', List.set_set]
    rw [hsw]
    exact (listSwap_perm _ hole (hole - 1)).trans hperm
  refine ⟨by omega, by omega, by omega, hperm', ?_, ?_, ?_, ?_⟩
  · have htake : xs'.take (hole - 1) = (xs.take hole).take (hole - 1) := by
      refine List.ext_getElem (by simp [hlen']; omega) fun i h1 h2 => ?_
      simp only [List.getElem_take, xs']
      rw [List.getElem_set_ne (by simp at h1; omega)]
    rw [htake]; exact hpre.take _
  · refine SortedByKey.of_getElem fun i j hi hj hij => ?_
    simp only [List.length_take, List.length_drop, hlen'] at hi hj
    simp only [List.getElem_take, List.getElem_drop]
    have hidx : ∀ k, hole - 1 + 1 + k = hole + k := fun k => by omega
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; exact Nat.le_refl _
      · have h1 : hole - 1 + 1 + 0 = hole := by omega
        have h2 : hole - 1 + 1 + j = hole + j := by omega
        have ha : xs'[hole - 1 + 1 + 0]'(by rw [hlen']; omega) = xs[hole - 1]'(by omega) := by
          have : xs'[hole]'(by rw [hlen']; omega) = xs[hole - 1]'(by omega) := List.getElem_set_self ..
          simpa [h1] using this
        have hb : xs'[hole - 1 + 1 + j]'(by rw [hlen']; omega) = xs[hole + j]'(by omega) := by
          have : xs'[hole + j]'(by rw [hlen']; omega) = xs[hole + j]'(by omega) :=
            List.getElem_set_ne (by omega : hole ≠ hole + j) _
          simpa [h2] using this
        rw [ha, hb]
        exact hcross (hole - 1) (hole + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have h1 : hole - 1 + 1 + i = hole + i := by omega
      have h2 : hole - 1 + 1 + j = hole + j := by omega
      simp only [h1, h2, xs', List.getElem_set_ne (by omega : hole ≠ hole + i),
        List.getElem_set_ne (by omega : hole ≠ hole + j)]
      have hg := hsuf.getElem_le (i := i - 1) (j := j - 1)
        (by rw [List.length_take, List.length_drop]; omega)
        (by rw [List.length_take, List.length_drop]; omega) (by omega)
      simp only [List.getElem_take, List.getElem_drop] at hg
      have he1 : hole + 1 + (i - 1) = hole + i := by omega
      have he2 : hole + 1 + (j - 1) = hole + j := by omega
      simpa [he1, he2] using hg
  · intro j hj hgj hle_j
    by_cases hjh : j = hole
    · subst hjh; simp only [xs', List.getElem_set_self]; exact hcmp
    · simp only [xs', List.getElem_set_ne (by omega : hole ≠ j)]
      exact hgt j (by omega) (by omega) hle_j
  · intro i j hi hj hil hjg hle_j
    simp only [xs', List.getElem_set_ne (by omega : hole ≠ i)]
    by_cases hjh : j = hole
    · subst j
      simp only [List.getElem_set_self]
      have hg := hpre.getElem_le (i := i) (j := hole - 1)
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) (by omega)
      simpa [List.getElem_take] using hg
    · simp only [List.getElem_set_ne (by omega : hole ≠ j)]
      exact hcross i j (by omega) (by omega) (by omega) (by omega) hle_j

/-- Finishing the inner shift loop by writing `x` into `hole`: prefix `0 .. stop + 1` is sorted! -/
theorem insShiftHole_finish {xs0 xs : List α} {x : α} {hole stop : Nat}
    (hinv : InsShiftHoleInv key xs0 xs x hole stop)
    (hdone : hole = 0 ∨ ∀ hlt : hole - 1 < xs.length, key (xs[hole - 1]'hlt) ≤ key x) :
    let xs' := xs.set hole x
    xs'.Perm xs0 ∧ SortedByKey key (xs'.take (stop + 1)) := by
  rcases hinv with ⟨hlen, hle, hstop, hperm, hpre, hsuf, hgt, hcross⟩
  refine ⟨hperm, SortedByKey.of_getElem fun i j hi hj hij => ?_⟩
  have hlen' : (xs.set hole x).length = xs.length := List.length_set ..
  simp only [List.length_take, hlen'] at hi hj
  simp only [List.getElem_take]
  by_cases hi_lt : i < hole
  · rw [List.getElem_set_ne (by omega)]
    by_cases hj_lt : j < hole
    · rw [List.getElem_set_ne (by omega)]
      have hg := hpre.getElem_le (i := i) (j := j)
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) hij
      simpa [List.getElem_take] using hg
    · by_cases hj_eq : j = hole
      · subst j
        rw [List.getElem_set_self]
        rcases hdone with h0 | hle_prev
        · omega
        · have hg := hpre.getElem_le (i := i) (j := hole - 1)
            (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) (by omega)
          simp only [List.getElem_take] at hg
          exact Nat.le_trans hg (hle_prev (by omega))
      · rw [List.getElem_set_ne (by omega)]
        exact hcross i j (by omega) (by omega) hi_lt (by omega) (by omega)
  · by_cases hi_eq : i = hole
    · subst i
      rw [List.getElem_set_self]
      by_cases hj_eq : j = hole
      · subst j; rw [List.getElem_set_self]; exact Nat.le_refl _
      · rw [List.getElem_set_ne (by omega)]
        exact Nat.le_of_lt (hgt j (by omega) (by omega) (by omega))
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hg := hsuf.getElem_le (i := i - (hole + 1)) (j := j - (hole + 1))
        (by rw [List.length_take, List.length_drop]; omega)
        (by rw [List.length_take, List.length_drop]; omega) (by omega)
      simp only [List.getElem_take, List.getElem_drop] at hg
      have he1 : hole + 1 + (i - (hole + 1)) = i := by omega
      have he2 : hole + 1 + (j - (hole + 1)) = j := by omega
      simpa [he1, he2] using hg

/-- Skipping the inner shift loop when `xs[stop - 1] ≤ xs[stop]`. -/
theorem insShift_outer_skip {xs : List α} {stop : Nat}
    (hstop : 0 < stop) (hlt : stop < xs.length)
    (hpref : SortedByKey key (xs.take stop))
    (hge : key (xs[stop - 1]'(by omega)) ≤ key xs[stop]) :
    SortedByKey key (xs.take (stop + 1)) := by
  refine SortedByKey.of_getElem fun i j hi hj hij => ?_
  simp only [List.length_take] at hi hj
  simp only [List.getElem_take]
  by_cases hj_lt : j < stop
  · have hg := hpref.getElem_le (i := i) (j := j)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) hij
    simpa [List.getElem_take] using hg
  · have hjs : j = stop := by omega
    subst j
    by_cases his : i = stop
    · subst i; exact Nat.le_refl _
    · have hg := hpref.getElem_le (i := i) (j := stop - 1)
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) (by omega)
      simp only [List.getElem_take] at hg
      exact Nat.le_trans hg hge

end InsShift

/-! ## 5. Swap-Based `heapsort` Invariants -/

section Heapsort
variable {α : Type} {key : α → Nat}

/-- Every node `i ∈ [start, end_)` satisfies the binary max-heap parent ≥ child invariant. -/
@[expose] def IsMaxHeapFrom (key : α → Nat) (xs : List α) (start end_ : Nat) : Prop :=
  ∀ i, start ≤ i →
    (∀ h1 : 2 * i + 1 < end_, ∀ h1' : 2 * i + 1 < xs.length, ∀ hi : i < xs.length,
      key xs[2 * i + 1] ≤ key xs[i]) ∧
    (∀ h2 : 2 * i + 2 < end_, ∀ h2' : 2 * i + 2 < xs.length, ∀ hi : i < xs.length,
      key xs[2 * i + 2] ≤ key xs[i])

/-- Swap-based sift-down invariant: every node `i ∈ [start, end_)` except possibly `root`
    satisfies the max-heap invariant, and if `root > start` then `root`'s parent is `≥`
    both children of `root`. -/
@[expose] def SiftDownInv (key : α → Nat) (xs : List α) (root start end_ : Nat) : Prop :=
  start ≤ root ∧
  (∀ i, start ≤ i → i ≠ root →
    (∀ h1 : 2 * i + 1 < end_, ∀ h1' : 2 * i + 1 < xs.length, ∀ hi : i < xs.length,
      key xs[2 * i + 1] ≤ key xs[i]) ∧
    (∀ h2 : 2 * i + 2 < end_, ∀ h2' : 2 * i + 2 < xs.length, ∀ hi : i < xs.length,
      key xs[2 * i + 2] ≤ key xs[i])) ∧
  (∀ p, start ≤ p → (2 * p + 1 = root ∨ 2 * p + 2 = root) → ∀ hp : p < xs.length,
    (∀ h1 : 2 * root + 1 < end_, ∀ h1' : 2 * root + 1 < xs.length,
      key xs[2 * root + 1] ≤ key xs[p]) ∧
    (∀ h2 : 2 * root + 2 < end_, ∀ h2' : 2 * root + 2 < xs.length,
      key xs[2 * root + 2] ≤ key xs[p]))

theorem isMaxHeapFrom_half (xs : List α) :
    IsMaxHeapFrom key xs (xs.length / 2) xs.length := by
  intro i hi
  exact ⟨fun h1 => by omega, fun h2 => by omega⟩

/-- @[inv_witness SiftDownInv reachable]
    Initialize `SiftDownInv` at the start of `sift_down`. -/
theorem siftDown_init {xs : List α} {start end_ : Nat}
    (h : IsMaxHeapFrom key xs (start + 1) end_) :
    SiftDownInv key xs start start end_ := by
  refine ⟨Nat.le_refl _, fun i hi hne => h i (by omega),
    fun p hp hch _ => ⟨fun _ _ => by omega, fun _ _ => by omega⟩⟩

theorem siftDown_stop_leaf {xs : List α} {root start end_ : Nat}
    (h : SiftDownInv key xs root start end_) (hleaf : end_ ≤ 2 * root + 1) :
    IsMaxHeapFrom key xs start end_ := by
  intro i hi
  by_cases hir : i = root
  · subst hir; exact ⟨fun h1 => by omega, fun h2 => by omega⟩
  · exact h.2.1 i hi hir

theorem siftDown_stop_ge {xs : List α} {root child start end_ : Nat}
    (h : SiftDownInv key xs root start end_)
    (hc : child < xs.length)
    (hmax : (∀ _ : 2 * root + 1 < end_, ∀ _ : 2 * root + 1 < xs.length,
      key xs[2 * root + 1] ≤ key xs[child]) ∧
      (∀ _ : 2 * root + 2 < end_, ∀ _ : 2 * root + 2 < xs.length,
      key xs[2 * root + 2] ≤ key xs[child]))
    (hge : ∀ _ : root < xs.length, key xs[child] ≤ key xs[root]) :
    IsMaxHeapFrom key xs start end_ := by
  intro i hi
  by_cases hir : i = root
  · subst i
    exact ⟨fun h1 h1' hr => Nat.le_trans (hmax.1 h1 h1') (hge hr),
           fun h2 h2' hr => Nat.le_trans (hmax.2 h2 h2') (hge hr)⟩
  · exact h.2.1 i hi hir

/-- One sift-down swap step swapping `root` with its larger child `child ∈ {2*root+1, 2*root+2}`. -/
theorem siftDown_step {xs : List α} {root child start end_ : Nat}
    (h : SiftDownInv key xs root start end_)
    (hend : end_ ≤ xs.length)
    (hch_lt : child < end_)
    (hch : child = 2 * root + 1 ∨ child = 2 * root + 2)
    (hmax : (∀ h1 : 2 * root + 1 < end_, key (xs[2 * root + 1]'(by omega)) ≤ key (xs[child]'(by omega))) ∧
            (∀ h2 : 2 * root + 2 < end_, key (xs[2 * root + 2]'(by omega)) ≤ key (xs[child]'(by omega))))
    (hlt : key (xs[root]'(by rcases hch with rfl | rfl <;> omega)) < key (xs[child]'(by omega))) :
    SiftDownInv key (listSwap xs root child) child start end_ := by
  have hst : start ≤ root := h.1
  have hroot_lt : root < xs.length := by rcases hch with rfl | rfl <;> omega
  have hchild_lt : child < xs.length := by omega
  have hne_rc : root ≠ child := by rcases hch with rfl | rfl <;> omega
  have hlen : (listSwap xs root child).length = xs.length := listSwap_length xs root child
  have hget : ∀ k (hk : k < xs.length),
      (listSwap xs root child)[k]'(by rw [hlen]; exact hk) =
        if k = child then xs[root] else if k = root then xs[child] else xs[k] :=
    fun k hk => listSwap_getElem xs hroot_lt hchild_lt hk
  refine ⟨by rcases hch with rfl | rfl <;> omega, ?_, ?_⟩
  · intro i hi hne_ic
    refine ⟨fun h1 h1' hi' => ?_, fun h2 h2' hi' => ?_⟩
    · rw [hget (2 * i + 1) (by omega), hget i (by omega)]
      by_cases hir : i = root
      · subst i
        simp only [hne_rc, ↓reduceIte]
        by_cases h1c : 2 * root + 1 = child
        · simp only [h1c, ↓reduceIte]; exact Nat.le_of_lt hlt
        · have h1r : 2 * root + 1 ≠ root := by omega
          simp only [h1c, h1r, ↓reduceIte]
          exact hmax.1 h1
      · simp only [hne_ic, hir, ↓reduceIte]
        have h1nc : 2 * i + 1 ≠ child := by rcases hch with rfl | rfl <;> omega
        simp only [h1nc, ↓reduceIte]
        by_cases h1eqr : 2 * i + 1 = root
        · simp only [h1eqr, ↓reduceIte]
          rcases hch with rfl | rfl
          · exact (h.2.2 i hi (Or.inl h1eqr) (by omega)).1 hch_lt hchild_lt
          · exact (h.2.2 i hi (Or.inl h1eqr) (by omega)).2 hch_lt hchild_lt
        · simp only [h1eqr, ↓reduceIte]
          exact (h.2.1 i hi hir).1 h1 (by omega) (by omega)
    · rw [hget (2 * i + 2) (by omega), hget i (by omega)]
      by_cases hir : i = root
      · subst i
        simp only [hne_rc, ↓reduceIte]
        by_cases h2c : 2 * root + 2 = child
        · simp only [h2c, ↓reduceIte]; exact Nat.le_of_lt hlt
        · have h2r : 2 * root + 2 ≠ root := by omega
          simp only [h2c, h2r, ↓reduceIte]
          exact hmax.2 h2
      · simp only [hne_ic, hir, ↓reduceIte]
        have h2nc : 2 * i + 2 ≠ child := by rcases hch with rfl | rfl <;> omega
        simp only [h2nc, ↓reduceIte]
        by_cases h2eqr : 2 * i + 2 = root
        · simp only [h2eqr, ↓reduceIte]
          rcases hch with rfl | rfl
          · exact (h.2.2 i hi (Or.inr h2eqr) (by omega)).1 hch_lt hchild_lt
          · exact (h.2.2 i hi (Or.inr h2eqr) (by omega)).2 hch_lt hchild_lt
        · simp only [h2eqr, ↓reduceIte]
          exact (h.2.1 i hi hir).2 h2 (by omega) (by omega)
  · intro p hp hpch hp'
    have hpr : p = root := by rcases hch with rfl | rfl <;> rcases hpch with heq | heq <;> omega
    subst p
    have h1nc : 2 * child + 1 ≠ child := by omega
    have h1nr : 2 * child + 1 ≠ root := by rcases hch with rfl | rfl <;> omega
    have h2nc : 2 * child + 2 ≠ child := by omega
    have h2nr : 2 * child + 2 ≠ root := by rcases hch with rfl | rfl <;> omega
    refine ⟨fun h1 h1' => ?_, fun h2 h2' => ?_⟩
    · rw [hget (2 * child + 1) (by omega), hget root hroot_lt]
      simp only [h1nc, h1nr, hne_rc, ↓reduceIte]
      exact (h.2.1 child (by rcases hch with rfl | rfl <;> omega) hne_rc.symm).1 h1 (by omega) hchild_lt
    · rw [hget (2 * child + 2) (by omega), hget root hroot_lt]
      simp only [h2nc, h2nr, hne_rc, ↓reduceIte]
      exact (h.2.1 child (by rcases hch with rfl | rfl <;> omega) hne_rc.symm).2 h2 (by omega) hchild_lt

/-- The root `xs[0]` of a binary max-heap over `[0, end_)` is `≥` every element in `[0, end_)`. -/
theorem isMaxHeapFrom_zero_max {xs : List α} {end_ : Nat}
    (h : IsMaxHeapFrom key xs 0 end_) (hend : end_ ≤ xs.length)
    {i : Nat} (hi : i < end_) :
    key (xs[i]'(by omega)) ≤ key (xs[0]'(by omega)) := by
  refine Nat.strongRecOn (motive := fun k => ∀ hk : k < end_,
      key (xs[k]'(by omega)) ≤ key (xs[0]'(by omega))) i (fun k ih hk => ?_) hi
  cases k with
  | zero => exact Nat.le_refl _
  | succ k' =>
    let p := k' / 2
    have hp_lt : p < k' + 1 := by omega
    have hparent := ih p hp_lt (by omega)
    have hch : k' + 1 = 2 * p + 1 ∨ k' + 1 = 2 * p + 2 := by omega
    have hstep : key (xs[k' + 1]'(by omega)) ≤ key (xs[p]'(by omega)) := by
      rcases hch with heq | heq
      · have h1 := (h p (Nat.zero_le _)).1 (by omega) (by omega) (by omega)
        simpa [heq] using h1
      · have h2 := (h p (Nat.zero_le _)).2 (by omega) (by omega) (by omega)
        simpa [heq] using h2
    exact Nat.le_trans hstep hparent

/-- Popping the max root `xs[0]` to `xs[end_]` preserves the sorted suffix `[end_, len)` and
    leaves `SiftDownInv` at `root = 0` for `[0, end_)`. -/
theorem heapsort_pop_step {xs : List α} {end_ : Nat}
    (hheap : IsMaxHeapFrom key xs 0 (end_ + 1))
    (hend : end_ + 1 ≤ xs.length)
    (hsuf : SortedByKey key (xs.drop (end_ + 1)))
    (hbound : ∀ i j (hi : i < xs.length) (hj : j < xs.length),
      i < end_ + 1 → end_ + 1 ≤ j → key xs[i] ≤ key xs[j]) :
    let xs' := listSwap xs 0 end_
    SiftDownInv key xs' 0 0 end_ ∧
    SortedByKey key (xs'.drop end_) ∧
    (∀ i j (hi : i < xs'.length) (hj : j < xs'.length),
      i < end_ → end_ ≤ j → key xs'[i] ≤ key xs'[j]) := by
  intro xs'
  have hlen : xs'.length = xs.length := listSwap_length xs 0 end_
  have h0 : 0 < xs.length := by omega
  have he : end_ < xs.length := by omega
  have hget : ∀ k (hk : k < xs.length),
      xs'[k]'(by rw [hlen]; exact hk) =
        if k = end_ then xs[0] else if k = 0 then xs[end_] else xs[k] :=
    fun k hk => listSwap_getElem xs h0 he hk
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Nat.le_refl _, fun i hi hne0 => ?_,
      fun p hp hch _ => ⟨fun _ _ => by omega, fun _ _ => by omega⟩⟩
    refine ⟨fun h1 h1' hi' => ?_, fun h2 h2' hi' => ?_⟩
    · rw [hget (2 * i + 1) (by omega), hget i (by omega)]
      simp only [show 2 * i + 1 ≠ end_ by omega, show 2 * i + 1 ≠ 0 by omega,
        show i ≠ end_ by omega, hne0, ↓reduceIte]
      exact (hheap i (Nat.zero_le _)).1 (by omega) (by omega) (by omega)
    · rw [hget (2 * i + 2) (by omega), hget i (by omega)]
      simp only [show 2 * i + 2 ≠ end_ by omega, show 2 * i + 2 ≠ 0 by omega,
        show i ≠ end_ by omega, hne0, ↓reduceIte]
      exact (hheap i (Nat.zero_le _)).2 (by omega) (by omega) (by omega)
  · refine SortedByKey.of_getElem fun i j hi hj hij => ?_
    simp only [List.length_drop, hlen] at hi hj
    simp only [List.getElem_drop]
    rw [hget (end_ + i) (by omega), hget (end_ + j) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; exact Nat.le_refl _
      · simp only [Nat.add_zero, ↓reduceIte, show end_ + j ≠ end_ by omega,
          show end_ + j ≠ 0 by omega]
        exact hbound 0 (end_ + j) h0 (by omega) (by omega) (by omega)
    · simp only [show end_ + i ≠ end_ by omega, show end_ + i ≠ 0 by omega,
        show end_ + j ≠ end_ by omega, show end_ + j ≠ 0 by omega, ↓reduceIte]
      have hg := hsuf.getElem_le (i := i - 1) (j := j - 1)
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) (by omega)
      simp only [List.getElem_drop] at hg
      have he1 : end_ + 1 + (i - 1) = end_ + i := by omega
      have he2 : end_ + 1 + (j - 1) = end_ + j := by omega
      simpa [he1, he2] using hg
  · intro i j hi hj hil hje
    rw [hget i (by omega), hget j (by omega)]
    have hmax_i : key (if i = end_ then xs[0] else if i = 0 then xs[end_] else xs[i]) ≤ key xs[0] := by
      simp only [show i ≠ end_ by omega, ↓reduceIte]
      split
      · exact isMaxHeapFrom_zero_max hheap hend (by omega)
      · exact isMaxHeapFrom_zero_max hheap hend (by omega)
    by_cases hjeq : j = end_
    · subst hjeq; simp only [↓reduceIte]; exact hmax_i
    · simp only [hjeq, show j ≠ 0 by omega, ↓reduceIte]
      exact Nat.le_trans hmax_i (hbound 0 j h0 (by omega) (by omega) (by omega))

/-- Sift-down inside `[0, end_)` never touches indices `≥ end_`, preserving the sorted suffix. -/
theorem listSwap_preserves_suffix {xs : List α} {a b end_ : Nat}
    (ha : a < end_) (hb : b < end_) (hend : end_ ≤ xs.length) :
    (listSwap xs a b).drop end_ = xs.drop end_ ∧
    ((listSwap xs a b).take end_).Perm (xs.take end_) := by
  have hlen := listSwap_length xs a b
  have hdrop : (listSwap xs a b).drop end_ = xs.drop end_ := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp only [List.getElem_drop]
    rw [listSwap_getElem xs (by omega) (by omega) (by simp at h2; omega)]
    simp [show end_ + i ≠ b by omega, show end_ + i ≠ a by omega]
  refine ⟨hdrop, ?_⟩
  have hfull : ((listSwap xs a b).take end_ ++ (listSwap xs a b).drop end_).Perm
      (xs.take end_ ++ xs.drop end_) := by
    simpa [List.take_append_drop] using listSwap_perm xs a b
  rw [hdrop] at hfull
  exact (List.perm_append_right_iff _).mp hfull

end Heapsort

/-! ## 6. Branchless Cyclic Lomuto Partition (`partition_lomuto_branchless_simple`) -/

section LomutoCyclic
variable {α : Type} {key : α → Nat}

/-- Loop invariant for Rust 1.98.1's branchless cyclic Lomuto partition on `xs[0..len)`:
    - `xs[0] = piv` is the pivot.
    - Index `r - 1` is the gap (its displaced element is held in `gapVal`).
    - `(xs.set (r - 1) gapVal).Perm xs0`.
    - Every `i ∈ [1, 1 + lt)` satisfies `pred xs[i] = true`.
    - Every `i ∈ [1 + lt, r - 1)` satisfies `pred xs[i] = false`. -/
@[expose] def LomutoCyclicInv (pred : α → Bool) (xs0 xs : List α)
    (piv gapVal : α) (lt r : Nat) : Prop :=
  xs.length = xs0.length ∧
  2 ≤ r ∧ r ≤ xs.length ∧ lt + 2 ≤ r ∧
  (∀ h0 : 0 < xs.length, xs[0] = piv) ∧
  (xs.set (r - 1) gapVal).Perm xs0 ∧
  (∀ i (hi : i < xs.length), 1 ≤ i → i < 1 + lt → pred xs[i] = true) ∧
  (∀ i (hi : i < xs.length), 1 + lt ≤ i → i < r - 1 → pred xs[i] = false)

/-- @[inv_witness LomutoCyclicInv reachable]
    Initialize `LomutoCyclicInv` after swapping the pivot into `xs[0]` and reading `gapVal = xs[1]`. -/
theorem lomutoCyclic_init (pred : α → Bool) {xs0 xs : List α}
    (hperm : xs.Perm xs0) (hlen : 2 ≤ xs.length) :
    LomutoCyclicInv pred xs0 xs (xs[0]'(by omega)) (xs[1]'(by omega)) 0 2 := by
  refine ⟨hperm.length_eq, Nat.le_refl _, hlen, Nat.le_refl _, fun _ => rfl, ?_,
    fun _ _ h1 h2 => by omega, fun _ _ h1 h2 => by omega⟩
  have hset : xs.set 1 (xs[1]'(by omega)) = xs := List.set_getElem_self ..
  simpa [hset] using hperm

/-- One cyclic Lomuto step scanning `elem = xs[r]`:
    write `disp = xs[1 + lt]` to `xs[r - 1]`, write `elem` to `xs[1 + lt]`,
    advance `lt' = lt + (if pred elem then 1 else 0)` and `r' = r + 1`. -/
theorem lomutoCyclic_step (pred : α → Bool) {xs0 xs : List α} {piv gapVal : α} {lt r : Nat}
    (hinv : LomutoCyclicInv pred xs0 xs piv gapVal lt r) (hr : r < xs.length) :
    let elem := xs[r]
    let disp := xs[1 + lt]'(by have := hinv.2.2.2.1; omega)
    let xs' := (xs.set (r - 1) disp).set (1 + lt) elem
    let lt' := lt + if pred elem then 1 else 0
    LomutoCyclicInv pred xs0 xs' piv gapVal lt' (r + 1) := by
  rcases hinv with ⟨hlen, hr2, hrle, hltle, hpiv, hperm, htrue, hfalse⟩
  intro elem disp xs' lt'
  have hlen' : xs'.length = xs.length := by simp [xs']
  have hlt1 : 1 + lt < xs.length := by omega
  have hrm1 : r - 1 < xs.length := by omega
  have hperm' : (xs'.set r gapVal).Perm xs0 := by
    let ys := xs.set (r - 1) gapVal
    have hylen : ys.length = xs.length := List.length_set ..
    by_cases heq : 1 + lt = r - 1
    · have hsw : xs'.set r gapVal = listSwap ys (r - 1) r := by
        refine List.ext_getElem (by simp [xs', listSwap_length, hylen]) fun k hk1 hk2 => ?_
        have hk : k < xs.length := by rw [listSwap_length, hylen] at hk2; exact hk2
        rw [listSwap_getElem ys (by rw [hylen]; omega) (by rw [hylen]; omega) (by rw [hylen]; exact hk)]
        by_cases hkr : k = r
        · subst k
          simp only [List.getElem_set_self, ↓reduceIte, ys]
        · rw [List.getElem_set_ne (by omega)]
          by_cases hk1l : k = 1 + lt
          · subst k
            simp only [heq, ↓reduceIte, xs', List.getElem_set_self, elem, ys]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), List.getElem_set_ne (by omega)]
          · simp only [xs', List.getElem_set_ne (by omega : 1 + lt ≠ k),
              List.getElem_set_ne (by omega : r - 1 ≠ k), hkr, show k ≠ r - 1 by omega, ↓reduceIte, ys]
      rw [hsw]; exact (listSwap_perm ys (r - 1) r).trans hperm
    · have hsw : xs'.set r gapVal = listSwap (listSwap ys (r - 1) (1 + lt)) (1 + lt) r := by
        have hlen1 : (listSwap ys (r - 1) (1 + lt)).length = xs.length := by
          rw [listSwap_length, hylen]
        refine List.ext_getElem (by simp [xs', listSwap_length, hlen1]) fun k hk1 hk2 => ?_
        have hk : k < xs.length := by rw [listSwap_length, hlen1] at hk2; exact hk2
        rw [listSwap_getElem _ (by rw [hlen1]; exact hlt1) (by rw [hlen1]; exact hr) (by rw [hlen1]; exact hk)]
        rw [listSwap_getElem ys (by rw [hylen]; omega) (by rw [hylen]; omega) (by rw [hylen]; exact hlt1),
            listSwap_getElem ys (by rw [hylen]; omega) (by rw [hylen]; omega) (by rw [hylen]; exact hr),
            listSwap_getElem ys (by rw [hylen]; omega) (by rw [hylen]; omega) (by rw [hylen]; exact hk)]
        by_cases hkr : k = r
        · subst k
          simp only [List.getElem_set_self, ↓reduceIte, ys]
        · rw [List.getElem_set_ne (by omega)]
          by_cases hk1l : k = 1 + lt
          · subst k
            simp only [xs', List.getElem_set_self, hkr, ↓reduceIte, show r ≠ 1 + lt by omega,
              show r ≠ r - 1 by omega, elem, ys]
            rw [List.getElem_set_ne (by omega)]
          · by_cases hkrm : k = r - 1
            · subst k
              simp only [xs', List.getElem_set_ne (by omega : 1 + lt ≠ r - 1),
                List.getElem_set_self, hkr, hk1l, ↓reduceIte, disp, ys]
              rw [List.getElem_set_ne (by omega)]
            · simp only [xs', List.getElem_set_ne (by omega : 1 + lt ≠ k),
                List.getElem_set_ne (by omega : r - 1 ≠ k), hkr, hk1l, hkrm, ↓reduceIte, ys]
      rw [hsw]
      exact ((listSwap_perm _ (1 + lt) r).trans (listSwap_perm ys (r - 1) (1 + lt))).trans hperm
  refine ⟨by omega, by omega, by omega, by dsimp only [lt']; split <;> omega, ?_, ?_, ?_, ?_⟩
  · intro h0
    simp only [xs', List.getElem_set_ne (by omega : 1 + lt ≠ 0),
      List.getElem_set_ne (by omega : r - 1 ≠ 0)]
    exact hpiv (by omega)
  · simpa [Nat.add_sub_cancel] using hperm'
  · intro i hi h1i hilt'
    by_cases hi_eq : i = 1 + lt
    · subst hi_eq
      simp only [xs', List.getElem_set_self]
      dsimp only [lt'] at hilt'
      cases hp : pred elem <;> simp [hp] at hilt' ⊢
    · have hi_lt : i < 1 + lt := by dsimp only [lt'] at hilt'; split at hilt' <;> omega
      simp only [xs', List.getElem_set_ne (by omega : 1 + lt ≠ i),
        List.getElem_set_ne (by omega : r - 1 ≠ i)]
      exact htrue i (by omega) h1i hi_lt
  · intro i hi hilt' hirm
    have hir1 : i < r := by omega
    by_cases hi_eq : i = 1 + lt
    · subst hi_eq
      simp only [xs', List.getElem_set_self]
      dsimp only [lt'] at hilt'
      cases hp : pred elem <;> simp [hp] at hilt' ⊢ <;> omega
    · rw [show xs'[i] = (xs.set (r - 1) disp)[i]'(by simp [hlen'] at hi ⊢; omega) from
        List.getElem_set_ne (by omega) _]
      by_cases hi_rm : i = r - 1
      · subst hi_rm
        simp only [List.getElem_set_self]
        exact hfalse (1 + lt) hlt1 (Nat.le_refl _) (by omega)
      · rw [List.getElem_set_ne (by omega)]
        exact hfalse i (by omega) (by dsimp only [lt'] at hilt'; split at hilt' <;> omega) (by omega)

/-- Finish cyclic Lomuto partition when `r = xs.length`: close the final gap with `gapVal`,
    then swap `xs[0]` (`piv`) into `mid = lt + (if pred gapVal then 1 else 0)`. -/
theorem lomutoCyclic_finish_swap (pred : α → Bool) {xs0 xs : List α} {piv gapVal : α} {lt : Nat}
    (hinv : LomutoCyclicInv pred xs0 xs piv gapVal lt xs.length) :
    let disp := xs[1 + lt]'(by have := hinv.2.2.2.1; have := hinv.2.1; omega)
    let xs1 := (xs.set (xs.length - 1) disp).set (1 + lt) gapVal
    let mid := lt + if pred gapVal then 1 else 0
    let xs2 := listSwap xs1 0 mid
    mid < xs.length ∧
    xs2.length = xs0.length ∧
    xs2.Perm xs0 ∧
    xs2[mid]'(by rw [listSwap_length]; simp only [xs1, List.length_set]; dsimp only [mid]; have := hinv.2.2.2.1; split <;> omega) = piv ∧
    (∀ i (hi : i < xs2.length), i < mid → pred xs2[i] = true) ∧
    (∀ i (hi : i < xs2.length), mid < i → pred xs2[i] = false) := by
  rcases hinv with ⟨hlen, hr2, _, hltle, hpiv, hperm, htrue, hfalse⟩
  intro disp xs1 mid xs2
  have hlt1 : 1 + lt < xs.length := by omega
  have hmid_lt : mid < xs.length := by dsimp only [mid]; split <;> omega
  have hlen1 : xs1.length = xs.length := by simp [xs1]
  have hlen2 : xs2.length = xs.length := by rw [listSwap_length, hlen1]
  have hperm1 : xs1.Perm xs0 := by
    let ys := xs.set (xs.length - 1) gapVal
    have hylen : ys.length = xs.length := List.length_set ..
    have hsw : xs1 = listSwap ys (xs.length - 1) (1 + lt) := by
      refine List.ext_getElem (by simp [xs1, listSwap_length, hylen]) fun k hk1 hk2 => ?_
      have hk : k < xs.length := by rw [listSwap_length, hylen] at hk2; exact hk2
      rw [listSwap_getElem ys (by rw [hylen]; omega) (by rw [hylen]; omega) (by rw [hylen]; exact hk)]
      by_cases hk1l : k = 1 + lt
      · subst k
        simp only [xs1, List.getElem_set_self, ↓reduceIte, ys]
      · rw [show xs1[k] = (xs.set (xs.length - 1) disp)[k]'(by simp; exact hk) from
          List.getElem_set_ne (by omega) _]
        by_cases hkrm : k = xs.length - 1
        · subst k
          simp only [List.getElem_set_self, hk1l, ↓reduceIte, disp, ys]
          rw [List.getElem_set_ne (by omega)]
        · simp only [List.getElem_set_ne (by omega : xs.length - 1 ≠ k), hk1l, hkrm, ↓reduceIte, ys]
    rw [hsw]
    exact (listSwap_perm ys (xs.length - 1) (1 + lt)).trans hperm
  have hperm2 : xs2.Perm xs0 := (listSwap_perm xs1 0 mid).trans hperm1
  have h1_piv : xs1[0]'(by omega) = piv := by
    simp only [xs1, List.getElem_set_ne (by omega : 1 + lt ≠ 0),
      List.getElem_set_ne (by omega : xs.length - 1 ≠ 0)]
    exact hpiv (by omega)
  have h1_true : ∀ i (hi : i < xs.length), 1 ≤ i → i ≤ mid → pred (xs1[i]'(by omega)) = true := by
    intro i hi h1i himid
    by_cases hi1l : i = 1 + lt
    · subst hi1l
      simp only [xs1, List.getElem_set_self]
      dsimp only [mid] at himid
      cases hp : pred gapVal <;> simp [hp] at himid ⊢ <;> omega
    · have hilt : i < 1 + lt := by dsimp only [mid] at himid; split at himid <;> omega
      simp only [xs1, List.getElem_set_ne (by omega : 1 + lt ≠ i),
        List.getElem_set_ne (by omega : xs.length - 1 ≠ i)]
      exact htrue i hi h1i hilt
  have h1_false : ∀ i (hi : i < xs.length), mid < i → pred (xs1[i]'(by omega)) = false := by
    intro i hi himid
    by_cases hi1l : i = 1 + lt
    · subst hi1l
      simp only [xs1, List.getElem_set_self]
      dsimp only [mid] at himid
      cases hp : pred gapVal <;> simp [hp] at himid ⊢ <;> omega
    · rw [show xs1[i]'(by omega) = (xs.set (xs.length - 1) disp)[i]'(by simp; exact hi) from
        List.getElem_set_ne (by omega) _]
      by_cases hirm : i = xs.length - 1
      · subst hirm
        simp only [List.getElem_set_self]
        exact hfalse (1 + lt) hlt1 (Nat.le_refl _) (by omega)
      · rw [List.getElem_set_ne (by omega)]
        exact hfalse i hi (by dsimp only [mid] at himid; split at himid <;> omega) (by omega)
  refine ⟨hmid_lt, by omega, hperm2, ?_, ?_, ?_⟩
  · rw [listSwap_getElem xs1 (by omega) (by omega) (by omega)]
    simp [h1_piv]
  · intro i hi himid
    rw [listSwap_getElem xs1 (by omega) (by omega) (by omega)]
    simp only [show i ≠ mid by omega, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]; exact h1_true mid hmid_lt (by omega) (Nat.le_refl _)
    · simp only [hi0, ↓reduceIte]; exact h1_true i (by omega) (by omega) (by omega)
  · intro i hi himid
    rw [listSwap_getElem xs1 (by omega) (by omega) (by omega)]
    simp only [show i ≠ mid by omega, show i ≠ 0 by omega, ↓reduceIte]
    exact h1_false i (by omega) himid

end LomutoCyclic

end VerifiedLibraries.RustStd.Pure

end
