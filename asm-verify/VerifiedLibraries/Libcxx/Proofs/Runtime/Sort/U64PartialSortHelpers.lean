/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs

import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.PartialSortHelpers

/-!
# Shared Pure & ProofLib V5 Tier-1 Helpers for 64-bit `libc++` `__partial_sort_impl`

Provides stride-8 / `BitVec 64` / `.w64` helpers shared between both LLVM 22 `libc++`
64-bit unsigned-ascending `__partial_sort_impl` proofs (`U64PartialSort` and
`U64NoBitsetPartialSort`):
1. `u64ListBytes` Tier-1 `BufCell` read/write lemmas and VA-bound extraction.
2. Canonical sorted `List (BitVec 64)` uniqueness (`u64CanonicalSorted`).
3. Floyd bottom-up `pop_heap` invariant and sift-up finish lemmas for `u64Lt`.
4. Stride-8 pointer arithmetic, `ult`/`ule` bridge, and max-child selection lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Sort
  (list_drop_set_of_lt list_perm_take_of_drop_eq bv64_ofNat_add)

public section

/-! ## 1. `u64ListBytes` Tier-1 `BufCell` Read / Write & VA Bound -/

theorem u64ListBytes_drop_take_eight (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    ((u64ListBytes xs).drop (8 * i)).take 8 = Arm64.leBytes64 xs[i] := by
  have hdecomp := u64List_decompose xs i hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil, List.append_assoc]
  rw [← hlenTake, List.drop_left]
  have hlen8 : (Arm64.leBytes64 xs[i]).length = 8 := rfl
  simp [hlen8]

theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

theorem updateBytes_u64ListBytes (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length)
    (v : BitVec 64) :
    updateBytes (u64ListBytes xs) (8 * i) (Arm64.leBytes64 v) =
      u64ListBytes (xs.set i v) := by
  unfold updateBytes
  have hdecomp := u64List_decompose xs i hi
  have hset := u64List_set_decompose xs i v hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  have hlenPre : (u64ListBytes (xs.take i) ++ Arm64.leBytes64 xs[i]).length = 8 * i + 8 := by
    rw [List.length_append, hlenTake, leBytes64_length]
  rw [hset, u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil]
  have hbytes : u64ListBytes xs =
      (u64ListBytes (xs.take i) ++ Arm64.leBytes64 xs[i]) ++ u64ListBytes (xs.drop (i + 1)) := by
    conv => lhs; rw [hdecomp]
    rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
      List.append_nil]
  have htake : (u64ListBytes xs).take (8 * i) = u64ListBytes (xs.take i) := by
    rw [hbytes, List.append_assoc, ← hlenTake, List.take_left]
  have hdrop : (u64ListBytes xs).drop (8 * i + (Arm64.leBytes64 v).length) =
      u64ListBytes (xs.drop (i + 1)) := by
    rw [leBytes64_length, hbytes, ← hlenPre, List.drop_left]
  rw [htake, hdrop, List.append_assoc]

theorem bv64_sub_base_eight_mul (base : BitVec 64) {i : Nat} (hi : 8 * i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i := by
  have heq : (base + BitVec.ofNat 64 (8 * i)) - base = BitVec.ofNat 64 (8 * i) := by bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

theorem bufCell_read_u64List (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    {i : Nat} (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u64ListBytes xs)).read (base + BitVec.ofNat 64 (8 * i)) .w64 =
      some (.int .w64 xs[i]) := by
  unfold BufCell.read
  have hlen : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i :=
    bv64_sub_base_eight_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : 8 * xs.length ≤ 2 ^ 64 ∧ 8 * i + 8 ≤ 8 * xs.length := ⟨hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [u64ListBytes_drop_take_eight xs hi, val_decodeLE_leBytes64]

theorem bufCell_read_u64List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u64ListBytes xs)).read addr .w64 =
      some (.int .w64 xs[i]) := by
  rw [hAddr]; exact bufCell_read_u64List base dq xs hi hBound

theorem bufCell_write_u64List (base : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hi : i < xs.length) (v : BitVec 64) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).write (base + BitVec.ofNat 64 (8 * i)) .w64 (.int .w64 v) =
      some [.init base .full (u64ListBytes (xs.set i v))] := by
  unfold BufCell.write
  have hlen : (u64ListBytes xs).length = 8 * xs.length := u64ListBytes_length xs
  have hoff : ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i :=
    bv64_sub_base_eight_mul base (by omega)
  simp only [hoff, MemW.bytes, hlen]
  have hcond : (Dfrac.full = Dfrac.full) ∧ 8 * xs.length ≤ 2 ^ 64 ∧ 8 * i + 8 ≤ 8 * xs.length :=
    ⟨rfl, hBound, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [val_encodeLE_w64, updateBytes_u64ListBytes xs hi v]

theorem bufCell_write_u64List_addr (base addr : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (v : BitVec 64) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).write addr .w64 (.int .w64 v) =
      some [.init base .full (u64ListBytes (xs.set i v))] := by
  rw [hAddr]; exact bufCell_write_u64List base xs hi v hBound

/-- Extract `8 * xs.length ≤ 2 ^ 48` (hence `< 2 ^ 63`) from `ptsTo base dq (u64ListBytes xs)`. -/
theorem ptsTo_u64List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u64ListBytes (x :: tl) ≠ [] := by simp [u64ListBytes_cons, Arm64.leBytes64]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u64ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

/-! ## 2. Uniqueness of Sorted `List (BitVec 64)` -/

/-- Canonical sorted permutation of a `List (BitVec 64)` via `List.mergeSort`. -/
@[expose] def u64CanonicalSorted (xs : List (BitVec 64)) : List (BitVec 64) :=
  xs.mergeSort (fun a b => decide (a ≤ b))

theorem u64CanonicalSorted_perm (xs : List (BitVec 64)) :
    (u64CanonicalSorted xs).Perm xs :=
  List.mergeSort_perm xs (fun a b => decide (a ≤ b))

theorem u64CanonicalSorted_pairwise (xs : List (BitVec 64)) :
    (u64CanonicalSorted xs).Pairwise (· ≤ ·) := by
  have hBool : (u64CanonicalSorted xs).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort
      (le := fun a b : BitVec 64 => decide (a ≤ b))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact BitVec.le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact BitVec.le_total a b)
      xs
  exact hBool.imp (fun {a b} h => of_decide_eq_true h)

theorem u64_eq_canonicalSorted {orig xs : List (BitVec 64)}
    (hperm : xs.Perm orig) (hpair : xs.Pairwise (· ≤ ·)) :
    xs = u64CanonicalSorted orig :=
  List.Perm.eq_of_pairwise
    (fun _ _ _ _ hab hba => BitVec.le_antisymm hab hba)
    hpair
    (u64CanonicalSorted_pairwise orig)
    (hperm.trans (u64CanonicalSorted_perm orig).symm)

/-! ## 3. Floyd Bottom-Up `pop_heap` Lemmas for `u64Lt` -/

/-- Floyd bottom-up `pop_heap` downward-pass hole invariant on `xs[0..len)` for `BitVec 64`. -/
@[expose] def FloydPopInvU64 (xs₀ xs : List (BitVec 64)) (len hole : Nat) : Prop :=
  xs.length = xs₀.length ∧
  hole < len ∧ len ≤ xs.length ∧
  (∀ h0 : 0 < xs₀.length, (xs.set hole (xs₀[0]'h0)).Perm xs₀) ∧
  xs.drop len = xs₀.drop len ∧
  (∀ p c (hp : p < xs.length) (hc : c < xs.length),
    c < len → p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    u64Lt xs[p] xs[c] = false) ∧
  (∀ p (hp : p < xs.length),
    (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
    ∀ c (hc : c < xs.length), c < len → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      u64Lt xs[p] xs[c] = false)

theorem floydPopInvU64_init {xs₀ : List (BitVec 64)} {len : Nat}
    (hlen2 : 2 ≤ len) (hlen : len ≤ xs₀.length) (hheap : IsMaxHeap u64Lt xs₀ len) :
    FloydPopInvU64 xs₀ xs₀ len 0 := by
  refine ⟨rfl, by omega, hlen, ?_, rfl, ?_, ?_⟩
  · intro h0
    simp [List.set_getElem_self]
  · intro p c hp hc hcl _ _ hch
    exact hheap p c hp hc (Nat.zero_le p) hcl hch
  · intro p _ hch; omega

theorem floydPopInvU64_step {xs₀ xs : List (BitVec 64)} {len hole child : Nat}
    (hinv : FloydPopInvU64 xs₀ xs len hole)
    (hcn : child < len)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < len →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      u64Lt (xs[child]'(by have := hinv.2.2.1; omega)) xs[sib] = false) :
    FloydPopInvU64 xs₀ (xs.set hole (xs[child]'(by have := hinv.2.2.1; omega))) len child := by
  rcases hinv with ⟨hlen, hhl, hlx, hperm, hdrop, hedges, hpar⟩
  have hhole_lt : hole < xs.length := by omega
  have hchild_lt : child < xs.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], hcn, by simp [hlx], ?_, ?_, ?_, ?_⟩
  · intro h0
    have hset : (xs.set hole xs[child]).set child (xs₀[0]'h0) =
        listSwap (xs.set hole (xs₀[0]'h0)) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 _
      have hk : k < xs.length := by simpa using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hchild_lt])]
        simp [List.getElem_set_ne (Ne.symm hne_hc), List.getElem_set_ne hne_hc]
      · by_cases hkc : k = child
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hchild_lt])]
          simp
        · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hchild_lt]) (by simp [hk]) hkh hkc]
          simp [List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkc)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans (hperm h0)
  · rw [list_drop_set_of_lt xs (by omega), hdrop]
  · intro p c hp hc hc_l hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_l hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact hpar p hp' hpc_ch child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hc_l hph hch' hpc_ch
  · intro p hp hpc_ch c hc hc_l hcc_ch
    have hpeq : p = hole := by omega
    subst p
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' hc_l (by omega) (by omega) hcc_ch

/-- When Floyd's downward pass lands at `hole = len - 1`, storing `xs₀[0]` at `len - 1`
    completes the `pop_heap` step directly without sifting up. -/
theorem floydPopInvU64_leaf_at_end {xs₀ xs : List (BitVec 64)} {len : Nat}
    (hlen2 : 2 ≤ len)
    (hheap₀ : IsMaxHeap u64Lt xs₀ len)
    (hsuf₀ : SuffixSorted u64Lt xs₀ len)
    (hpl₀ : PrefixLeSuffix u64Lt xs₀ len)
    (hinv : FloydPopInvU64 xs₀ xs len (len - 1)) :
    let ys := xs.set (len - 1) (xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega))
    ys.Perm xs₀ ∧ IsMaxHeap u64Lt ys (len - 1) ∧
      SuffixSorted u64Lt ys (len - 1) ∧ PrefixLeSuffix u64Lt ys (len - 1) := by
  rcases hinv with ⟨hlen, hhl, hlx, hperm, hdrop, hedges, _⟩
  intro ys
  have hperm0 := hperm (by omega : 0 < xs₀.length)
  have hylen : ys.length = xs₀.length := by simp [ys, hlen]
  have hys_drop : ys.drop len = xs₀.drop len := by
    rw [list_drop_set_of_lt xs (by omega), hdrop]
  have htake_perm : (ys.take len).Perm (xs₀.take len) :=
    list_perm_take_of_drop_eq hperm0 hys_drop
  have hys_k : ys[len - 1]'(by omega) = xs₀[0]'(by omega) := by
    simp [ys]
  have hys_suf : ∀ j (hj : j < xs₀.length), (len - 1) + 1 ≤ j →
      ys[j]'(by omega) = xs₀[j] := by
    intro j hj hjge
    have h1 : (ys.drop len)[j - len]'(by simp [hylen]; omega) =
        (xs₀.drop len)[j - len]'(by simp; omega) := by simp [hys_drop]
    simp only [List.getElem_drop] at h1
    have heq : len + (j - len) = j := by omega
    simpa [heq] using h1
  have hys_pref : ∀ i (hi : i < len - 1), ∃ (j : Nat) (hj : j < (len - 1) + 1),
      ys[i]'(by omega) = xs₀[j]'(by omega) := by
    intro i hi
    have hmem : ys[i]'(by omega) ∈ ys.take len := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hylen]; omega, by simp⟩
    have hmem' := htake_perm.subset hmem
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨j, hj, hjeq⟩
    simp only [List.length_take, Nat.min_eq_left (by omega : len ≤ xs₀.length)] at hj
    exact ⟨j, by omega, by simpa using hjeq.symm⟩
  have hExt := sortHeap_pop_extends_suffix strictWeakOrder_u64 (k := len - 1)
    (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hheap₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hsuf₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hpl₀)
    hylen (Or.inr hys_pref) hys_k hys_suf
  refine ⟨hperm0, ?_, hExt.1, hExt.2⟩
  intro p c hp hc _ hc_l hch
  have hp' : p < xs.length := by simpa [ys] using hp
  have hc' : c < xs.length := by simpa [ys] using hc
  simp only [ys, List.getElem_set_ne (by omega : len - 1 ≠ p),
    List.getElem_set_ne (by omega : len - 1 ≠ c)]
  exact hedges p c hp' hc' (by omega) (by omega) (by omega) hch

/-- When Floyd's downward pass lands at a leaf `hole < len - 1`, writing `xs[len - 1]`
    into `hole` and `xs₀[0]` into `len - 1` establishes `SiftUpHoleInv` on `[0..len - 1)`. -/
theorem floydPopInvU64_leaf_lt_end {xs₀ xs : List (BitVec 64)} {len hole : Nat}
    (hlen2 : 2 ≤ len) (hhl : hole < len - 1) (hleaf : len ≤ 2 * hole + 1)
    (hinv : FloydPopInvU64 xs₀ xs len hole) :
    let v := xs[len - 1]'(by have := hinv.2.2.1; omega)
    let ys := (xs.set hole v).set (len - 1) (xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega))
    ys.Perm xs₀ ∧ ys.drop len = xs₀.drop len ∧
      ys[len - 1]'(by simp [ys]; have := hinv.2.2.1; omega) = xs₀[0]'(by have := hinv.1; have := hinv.2.2.1; omega) ∧
      SiftUpHoleInv u64Lt ys ys (len - 1) hole v := by
  rcases hinv with ⟨hlen, _, hlx, hperm, hdrop, hedges, _⟩
  intro v ys
  have hhole_lt : hole < xs.length := by omega
  have hlast_lt : len - 1 < xs.length := by omega
  have hys_swap : ys = listSwap (xs.set hole (xs₀[0]'(by omega))) hole (len - 1) := by
    apply List.ext_getElem (by simp [ys, listSwap_length])
    intro k hk1 _
    have hk : k < xs.length := by simpa [ys] using hk1
    by_cases hkh : k = hole
    · subst k
      rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hlast_lt])]
      simp [ys, v, List.getElem_set_ne (by omega : len - 1 ≠ hole),
        List.getElem_set_ne (by omega : hole ≠ len - 1)]
    · by_cases hkl : k = len - 1
      · subst k
        rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hlast_lt])]
        simp [ys]
      · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hlast_lt]) (by simp [hk]) hkh hkl]
        simp [ys, List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkl)]
  have hys_perm : ys.Perm xs₀ := by
    rw [hys_swap]
    exact (listSwap_perm _ _ _).trans (hperm (by omega))
  have hys_drop : ys.drop len = xs₀.drop len := by
    simp only [ys]
    rw [list_drop_set_of_lt _ (by omega), list_drop_set_of_lt _ (by omega), hdrop]
  have hys_last : ys[len - 1]'(by simp [ys]; omega) = xs₀[0]'(by omega) := by
    simp [ys]
  refine ⟨hys_perm, hys_drop, hys_last, ?_⟩
  refine ⟨rfl, hhl, by simp [ys]; omega, ?_, ?_, ?_⟩
  · have hself : ys.set hole v = ys := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hkh : k = hole
      · subst k
        simp [ys, List.getElem_set_ne (by omega : len - 1 ≠ hole)]
      · simp [List.getElem_set_ne (Ne.symm hkh)]
    rw [hself]
  · intro p c hp hc hc_l hph hch hpc
    have hp' : p < xs.length := by simpa [ys] using hp
    have hc' : c < xs.length := by simpa [ys] using hc
    simp only [ys, List.getElem_set_ne (by omega : len - 1 ≠ p),
      List.getElem_set_ne (by omega : len - 1 ≠ c),
      List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch)]
    exact hedges p c hp' hc' (by omega) hph hch hpc
  · intro c _ hc_l hch; omega

/-- Finishing `sift_up` extends `SuffixSorted` and `PrefixLeSuffix` from `len` down to
    `len - 1` and establishes `IsMaxHeap u64Lt zs' (len - 1)`. -/
theorem siftUp_pop_finish_u64 {xs₀ ys zs : List (BitVec 64)} {len hole : Nat} {v : BitVec 64}
    (hlen2 : 2 ≤ len)
    (hheap₀ : IsMaxHeap u64Lt xs₀ len)
    (hsuf₀ : SuffixSorted u64Lt xs₀ len)
    (hpl₀ : PrefixLeSuffix u64Lt xs₀ len)
    (hys_perm : ys.Perm xs₀)
    (hys_drop : ys.drop len = xs₀.drop len)
    (hinv_len : len ≤ xs₀.length)
    (hys_last : ys[len - 1]'(by have := hys_perm.length_eq; omega) =
      xs₀[0]'(by omega))
    (hinv : SiftUpHoleInv u64Lt ys zs (len - 1) hole v)
    (hzs_drop : zs.drop (len - 1) = ys.drop (len - 1))
    (hstop : hole = 0 ∨
      ∀ p (hp : p < zs.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
        u64Lt zs[p] v = false) :
    let zs' := zs.set hole v
    zs'.Perm xs₀ ∧ IsMaxHeap u64Lt zs' (len - 1) ∧
      SuffixSorted u64Lt zs' (len - 1) ∧ PrefixLeSuffix u64Lt zs' (len - 1) := by
  intro zs'
  have ⟨hzs'_perm_ys, hzs'_heap⟩ := siftUpHoleInv_finish hinv hstop
  have hzs'_perm : zs'.Perm xs₀ := hzs'_perm_ys.trans hys_perm
  have hzs'_len : zs'.length = xs₀.length := hzs'_perm.length_eq
  have hhole_lt : hole < len - 1 := hinv.2.1
  have hzs'_drop1 : zs'.drop (len - 1) = ys.drop (len - 1) := by
    rw [list_drop_set_of_lt zs hhole_lt, hzs_drop]
  have hzs'_drop : zs'.drop len = xs₀.drop len := by
    have h1 : (zs'.drop (len - 1)).drop 1 = (ys.drop (len - 1)).drop 1 := by rw [hzs'_drop1]
    simp only [List.drop_drop, Nat.sub_add_cancel (by omega : 1 ≤ len)] at h1
    rw [h1, hys_drop]
  have hzs'_last : zs'[len - 1]'(by omega) = xs₀[0]'(by omega) := by
    have h1 : (zs'.drop (len - 1))[0]'(by simp [hzs'_len]; omega) =
        (ys.drop (len - 1))[0]'(by simp [hys_perm.length_eq]; omega) := by simp [hzs'_drop1]
    simp only [List.getElem_drop, Nat.add_zero] at h1
    rw [h1, hys_last]
  have hzs'_suf : ∀ j (hj : j < xs₀.length), (len - 1) + 1 ≤ j →
      zs'[j]'(by omega) = xs₀[j] := by
    intro j hj hjge
    have h1 : (zs'.drop len)[j - len]'(by simp [hzs'_len]; omega) =
        (xs₀.drop len)[j - len]'(by simp; omega) := by simp [hzs'_drop]
    simp only [List.getElem_drop] at h1
    have heq : len + (j - len) = j := by omega
    simpa [heq] using h1
  have htake_perm : (zs'.take len).Perm (xs₀.take len) :=
    list_perm_take_of_drop_eq hzs'_perm hzs'_drop
  have hzs'_pref : ∀ i (hi : i < len - 1), ∃ (j : Nat) (hj : j < (len - 1) + 1),
      zs'[i]'(by omega) = xs₀[j]'(by omega) := by
    intro i hi
    have hmem : zs'[i]'(by omega) ∈ zs'.take len := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hzs'_len]; omega, by simp⟩
    have hmem' := htake_perm.subset hmem
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨j, hj, hjeq⟩
    simp only [List.length_take, Nat.min_eq_left hinv_len] at hj
    exact ⟨j, by omega, by simpa using hjeq.symm⟩
  have hExt := sortHeap_pop_extends_suffix strictWeakOrder_u64 (k := len - 1)
    (by omega) (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hheap₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hsuf₀)
    (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hpl₀)
    hzs'_len (Or.inr hzs'_pref) hzs'_last hzs'_suf
  exact ⟨hzs'_perm, hzs'_heap, hExt.1, hExt.2⟩

/-! ## 4. Stride-8 & 64-bit `BitVec` Arithmetic Lemmas -/

theorem bv64_eq_add_eight_mul_iff (base : BitVec 64) {n : Nat} (hn : 8 * n < 2 ^ 64) :
    (base == base + BitVec.ofNat 64 (8 * n)) = decide (n = 0) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro heq
    have hdiff : (base + BitVec.ofNat 64 (8 * n)) - base = 0#64 := by
      rw [← heq]; simp
    have hsub : (base + BitVec.ofNat 64 (8 * n)) - base = BitVec.ofNat 64 (8 * n) := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub] at hdiff
    have hnat := congrArg BitVec.toNat hdiff
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hnat
    omega

theorem bv64_add_eight_mul_eq_iff (base : BitVec 64) {i j : Nat}
    (hi : 8 * i < 2 ^ 64) (hj : 8 * j < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * i) == base + BitVec.ofNat 64 (8 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have hsub : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * j) := by
      have h1 := congrArg (fun x => x - base) heq
      simpa [BitVec.add_comm, BitVec.add_sub_cancel] using h1
    have hnat := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hnat
    omega

theorem bv64_asr3_eight_mul (n : Nat) (hBound : 8 * n < 2 ^ 63) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt64 : 8 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (8 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem bv64_ofNat_lshr3 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 3 = BitVec.ofNat 64 (a / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show a / 8 < 2 ^ 64 by omega)]

theorem bv64_ofNat_shl3 (a : Nat) :
    BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm 8 a]
  simp [Nat.mul_mod]

theorem bv64_ofNat_shl4 (a : Nat) :
    BitVec.ofNat 64 a <<< 4 = BitVec.ofNat 64 (16 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_comm 16 a]
  simp [Nat.mul_mod]

theorem bv64_eight_mul_sub_eight (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) - 8#64 = base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have h : 8 * i = 8 * (i - 1) + 8 := by omega
  rw [h]
  bv_omega

theorem bv64_add_neg8_of_pos (base : BitVec 64) {i : Nat} (hi : 0 < i) :
    base + BitVec.ofNat 64 (8 * i) + 0xfffffffffffffff8#64 =
      base + BitVec.ofNat 64 (8 * (i - 1)) := by
  have hadd : (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 := by decide
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  have h1 : 8 * i = 8 * (i - 1) + 8 := by omega
  rw [h1, ← bv64_ofNat_add]
  change BitVec.ofNat 64 (8 * (i - 1)) + 8#64 + 0xfffffffffffffff8#64 =
    BitVec.ofNat 64 (8 * (i - 1))
  rw [BitVec.add_assoc, hadd, BitVec.add_zero]

theorem bv64_addr_add_sixteen (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 16#64 = base + BitVec.ofNat 64 (8 * (2 * i + 2)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = BitVec.ofNat 64 (8 * (2 * i + 2))
  rw [bv64_ofNat_add]
  congr 1; omega

theorem bv64_addr_add_eight_mul_add_eight (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * i) + 8#64 =
      base + BitVec.ofNat 64 (8 * (2 * i + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * i) + (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 8) =
    BitVec.ofNat 64 (8 * (2 * i + 1))
  rw [bv64_ofNat_add, bv64_ofNat_add]
  congr 1; omega

theorem bv64_addr_add_eight_mul_add_sixteen (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * i) + 16#64 =
      base + BitVec.ofNat 64 (8 * (2 * i + 2)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (8 * i) + (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 16) =
    BitVec.ofNat 64 (8 * (2 * i + 2))
  rw [bv64_ofNat_add, bv64_ofNat_add]
  congr 1; omega

theorem bv64_ult_eq_u64Lt (a b : BitVec 64) : a.ult b = u64Lt a b := by
  simp only [BitVec.ult, u64Lt, BitVec.lt_def]

theorem bv64_ule_eq_not_u64Lt (a b : BitVec 64) : a.ule b = !u64Lt b a := by
  simp only [BitVec.ule, u64Lt, BitVec.lt_def]
  by_cases h : a.toNat ≤ b.toNat <;> simp [h] <;> omega

theorem bv64_ofNat_ule {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## 5. Max-Child Selection Lemmas for `BitVec 64` -/

/-- Index of the larger child of `i` given left child `a` and right child `b`. -/
@[expose] def maxChildIdxU64 (a b : BitVec 64) (i : Nat) : Nat :=
  if u64Lt a b then 2 * i + 2 else 2 * i + 1

theorem maxChildIdxU64_rel (a b : BitVec 64) (i : Nat) :
    maxChildIdxU64 a b i = 2 * i + 1 ∨ maxChildIdxU64 a b i = 2 * i + 2 := by
  unfold maxChildIdxU64; split <;> simp

theorem maxChildIdxU64_lt {a b : BitVec 64} {i n : Nat} (h : 2 * i + 2 < n) :
    maxChildIdxU64 a b i < n := by
  rcases maxChildIdxU64_rel a b i with h1 | h1 <;> omega

theorem maxChildIdxU64_gt (a b : BitVec 64) (i : Nat) : i < maxChildIdxU64 a b i := by
  rcases maxChildIdxU64_rel a b i with h1 | h1 <;> omega

theorem maxChildIdxU64_bv64_shl (a b : BitVec 64) (i : Nat) :
    (if a.ult b = true
      then (BitVec.ofNat 64 i <<< 1) + 2#64
      else (BitVec.ofNat 64 i <<< 1) + 1#64) = BitVec.ofNat 64 (maxChildIdxU64 a b i) := by
  unfold maxChildIdxU64
  rw [bv64_ult_eq_u64Lt, VerifiedLibraries.Libcxx.Sort.bv64_ofNat_shl1]
  cases u64Lt a b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · change BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 1 = _; rw [bv64_ofNat_add]
  · change BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_ofNat_add]

theorem maxChildIdxU64_bv64_plain (a b : BitVec 64) (i : Nat) :
    (if a.ult b = true
      then BitVec.ofNat 64 (2 * i + 2)
      else BitVec.ofNat 64 (2 * i + 1)) = BitVec.ofNat 64 (maxChildIdxU64 a b i) := by
  unfold maxChildIdxU64; rw [bv64_ult_eq_u64Lt]
  cases u64Lt a b <;> simp

theorem maxChildIdxU64_ptr_ite (base : BitVec 64) (a b : BitVec 64) (i : Nat) :
    (if a.ult b = true
      then base + BitVec.ofNat 64 (8 * (2 * i + 2))
      else base + BitVec.ofNat 64 (8 * (2 * i + 1))) =
      base + BitVec.ofNat 64 (8 * maxChildIdxU64 a b i) := by
  unfold maxChildIdxU64; rw [bv64_ult_eq_u64Lt]
  cases u64Lt a b <;> simp

theorem maxChildIdxU64_getElem_ite (xs : List (BitVec 64)) {i : Nat}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length) :
    let a := xs[2 * i + 1]'hL
    let b := xs[2 * i + 2]'hR
    let c := maxChildIdxU64 a b i
    (if b.ult a = true then a else b) = xs[c]'(maxChildIdxU64_lt hR) := by
  intro a b c
  rw [bv64_ult_eq_u64Lt]
  by_cases hba : u64Lt b a = true
  · have hab : u64Lt a b = false := strictWeakOrder_u64.asymm _ _ hba
    have hc : c = 2 * i + 1 := by simp [c, maxChildIdxU64, hab]
    simp [hba, hc, a]
  · have hbaF : u64Lt b a = false := Bool.eq_false_iff.mpr hba
    simp only [hbaF, Bool.false_eq_true, ite_false]
    by_cases hab : u64Lt a b = true
    · have hc : c = 2 * i + 2 := by simp [c, maxChildIdxU64, hab]
      simp [hc, b]
    · have habF : u64Lt a b = false := Bool.eq_false_iff.mpr hab
      have hc : c = 2 * i + 1 := by simp [c, maxChildIdxU64, habF]
      have heq : a = b := BitVec.le_antisymm
        ((u64Lt_eq_false_iff_le a b).mp hbaF) ((u64Lt_eq_false_iff_le b a).mp habF)
      simp [hc, a, b, heq]

theorem maxChildIdxU64_dominates (xs : List (BitVec 64)) {i : Nat}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length) :
    let c := maxChildIdxU64 (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) i
    ∀ sib (hsib : sib < xs.length), (sib = 2 * i + 1 ∨ sib = 2 * i + 2) →
      u64Lt (xs[c]'(maxChildIdxU64_lt hR)) xs[sib] = false := by
  intro c sib hsib hch
  by_cases hLR : u64Lt (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) = true
  · have hc : c = 2 * i + 2 := by simp [c, maxChildIdxU64, hLR]
    rcases hch with rfl | rfl
    · simp only [hc]; exact strictWeakOrder_u64.asymm _ _ hLR
    · simp only [hc]; exact strictWeakOrder_u64.irrefl _
  · have hLRf : u64Lt (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) = false := Bool.eq_false_iff.mpr hLR
    have hc : c = 2 * i + 1 := by simp [c, maxChildIdxU64, hLRf]
    rcases hch with rfl | rfl
    · simp only [hc]; exact strictWeakOrder_u64.irrefl _
    · simp only [hc]; exact hLRf

theorem maxChildIdxU64_dom_of_gt (xs : List (BitVec 64)) {i : Nat} {v : BitVec 64}
    (hL : 2 * i + 1 < xs.length) (hR : 2 * i + 2 < xs.length)
    (hlt : u64Lt (xs[maxChildIdxU64 (xs[2 * i + 1]'hL) (xs[2 * i + 2]'hR) i]'(maxChildIdxU64_lt hR)) v = true) :
    ∀ c (hc : c < xs.length), (c = 2 * i + 1 ∨ c = 2 * i + 2) → u64Lt v xs[c] = false := by
  intro c hc hch
  have hmax := maxChildIdxU64_dominates xs hL hR c hc hch
  exact strictWeakOrder_u64.le_trans hmax (strictWeakOrder_u64.le_of_lt hlt)

end

end VerifiedLibraries.Libcxx.SortU64
