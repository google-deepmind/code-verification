/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdSiftDownPod16IndDecomp
import VerifiedLibraries.Libcxx.Generated.StdSortHeapPod16IndDecomp

/-!
# ProofLib V5 Verification of `libc++` `__sift_down` and `__sort_heap` (16-Byte POD, Indirect Comparator)

Verifies placement-generic `FnSpecAt` and `AbiCallOk` contracts for LLVM 22 `libc++`:
- `std::__1::__sift_down<..., false, bool (*&)(T, T), T*>` (`stdSiftDownPod16IndSpec`)
- `std::__1::__sort_heap<..., bool (*&)(T, T), T*>` (`stdSortHeapPod16IndSpec`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSiftDownPod16IndDecomp
open VerifiedLibraries.Libcxx.Generated.StdSortHeapPod16IndDecomp

/-! ## 1. Pure Heap & BitVec Helpers -/

/-- `SiftDownHoleInv` step requiring only `lt xs[child] v = false` (matching `libc++`'s
    `!comp(child, v)` condition). -/
private theorem siftDownHoleInv_step_le {α : Type} {lt : α → α → Bool}
    {orig xs : List α} {start n hole child : Nat} {v : α}
    (hinv : SiftDownHoleInv lt orig xs start n hole v)
    (hcn : child < n)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length), sib < n →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (xs[child]'(by have := hinv.2.2.2.1; omega)) xs[sib] = false)
    (hle : lt (xs[child]'(by have := hinv.2.2.2.1; omega)) v = false) :
    SiftDownHoleInv lt orig
      (xs.set hole (xs[child]'(by have := hinv.2.2.2.1; omega))) start n child v := by
  rcases hinv with ⟨hlen, hsh, hhn, hnx, hperm, hedges, hpar⟩
  have hhole_lt : hole < xs.length := by omega
  have hchild_lt : child < xs.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], by omega, hcn, by simp [hnx], ?_, ?_, ?_⟩
  · have hset : (xs.set hole xs[child]).set child v = listSwap (xs.set hole v) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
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
    exact (listSwap_perm _ _ _).trans hperm
  · intro p c hp hc hsp hc_n hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_n hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact (hpar p hp' hsp hpc_ch).2 child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hsp hc_n hph hch' hpc_ch
  · intro p hp hsp hpc_ch
    have hpeq : p = hole := by omega
    subst p
    simp only [List.getElem_set_self]
    refine ⟨hle, ?_⟩
    intro c hc hc_n hcc_ch
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' (by omega) hc_n (by omega) (by omega) hcc_ch

/-- Floyd bottom-up `pop_heap` push-down invariant: pushes the root hole down to a leaf of
    `ys[0..len)` without comparing against any replacement value, preserving `ys.drop len`
    and all heap edges not incident to `hole`. -/
private def FloydHoleInv {α : Type} (lt : α → α → Bool)
    (cur0 ys : List α) (len hole : Nat) : Prop :=
  ys.length = cur0.length ∧
  hole < len ∧ len ≤ ys.length ∧
  ys.drop len = cur0.drop len ∧
  (∀ h0 : 0 < cur0.length, (ys.set hole (cur0[0]'h0)).Perm cur0) ∧
  (∀ p c (hp : p < ys.length) (hc : c < ys.length),
    c < len → p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    lt ys[p] ys[c] = false) ∧
  (∀ p (hp : p < ys.length),
    (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
    ∀ c (hc : c < ys.length), c < len → (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      lt ys[p] ys[c] = false)

private theorem floydHoleInv_init {α : Type} {lt : α → α → Bool} {cur0 : List α} {len : Nat}
    (hlen : 0 < len) (hbound : len ≤ cur0.length) (hheap : IsMaxHeap lt cur0 len) :
    FloydHoleInv lt cur0 cur0 len 0 := by
  refine ⟨rfl, hlen, hbound, rfl, ?_, ?_, ?_⟩
  · intro h0
    simp [List.set_getElem_self]
  · intro p c hp hc hcn _ _ hch
    exact hheap p c hp hc (Nat.zero_le p) hcn hch
  · intro p _ hch; omega

private theorem list_drop_set_lt {α : Type} (xs : List α) {i len : Nat} (v : α) (hi : i < len) :
    (xs.set i v).drop len = xs.drop len := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ len + k)]

private theorem floydHoleInv_step {α : Type} {lt : α → α → Bool}
    {cur0 ys : List α} {len hole child : Nat}
    (hinv : FloydHoleInv lt cur0 ys len hole)
    (hcn : child < len)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < ys.length), sib < len →
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (ys[child]'(by have := hinv.2.2.1; omega)) ys[sib] = false) :
    FloydHoleInv lt cur0 (ys.set hole (ys[child]'(by have := hinv.2.2.1; omega))) len child := by
  rcases hinv with ⟨hlen, hhn, hny, hdrop, hperm, hedges, hpar⟩
  have hhole_lt : hole < ys.length := by omega
  have hchild_lt : child < ys.length := by omega
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], hcn, by simp [hny], ?_, ?_, ?_, ?_⟩
  · rw [list_drop_set_lt ys _ hhn, hdrop]
  · intro h0
    have hset : (ys.set hole ys[child]).set child (cur0[0]'h0) =
        listSwap (ys.set hole (cur0[0]'h0)) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 hk2
      have hk : k < ys.length := by simpa using hk1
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
  · intro p c hp hc hc_n hpc hcc hpc_ch
    have hp' : p < ys.length := by simpa using hp
    have hc' : c < ys.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hc_n hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact hpar p hp' hpc_ch child hchild_lt hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hc_n hph hch' hpc_ch
  · intro p hp hpc_ch c hc hc_n hcc_ch
    have hpeq : p = hole := by omega
    subst p
    have hc' : c < ys.length := by simpa using hc
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hchild_lt hc' hc_n (by omega) (by omega) hcc_ch

private theorem floydHoleInv_finish_eq_last {α : Type} {lt : α → α → Bool}
    {cur0 ys : List α} {len : Nat}
    (hlen2 : 2 ≤ len)
    (hinv : FloydHoleInv lt cur0 ys len (len - 1)) :
    have h0 : 0 < cur0.length := by have := hinv.1; have := hinv.2.2.1; omega
    let ys' := ys.set (len - 1) (cur0[0]'h0)
    ys'.Perm cur0 ∧ IsMaxHeap lt ys' (len - 1) ∧
    ys'.drop len = cur0.drop len ∧
    ys'[len - 1]'(by have := hinv.2.2.1; simp [ys']; omega) = cur0[0]'h0 := by
  rcases hinv with ⟨hlen, hhn, hny, hdrop, hperm, hedges, _⟩
  have h0 : 0 < cur0.length := by omega
  refine ⟨hperm h0, ?_, ?_, ?_⟩
  · intro p c hp hc _ hc_lt hch
    have hp' : p < ys.length := by simpa using hp
    have hc' : c < ys.length := by simpa using hc
    simp only [List.getElem_set_ne (by omega : len - 1 ≠ p),
      List.getElem_set_ne (by omega : len - 1 ≠ c)]
    exact hedges p c hp' hc' (by omega) (by omega) (by omega) hch
  · rw [list_drop_set_lt ys _ (by omega), hdrop]
  · simp

private theorem floydHoleInv_to_siftUp {α : Type} {lt : α → α → Bool}
    {cur0 ys : List α} {len hole : Nat}
    (hinv : FloydHoleInv lt cur0 ys len hole)
    (hleaf : len ≤ 2 * hole + 1)
    (hne : hole ≠ len - 1) :
    have h0 : 0 < cur0.length := by have := hinv.1; have := hinv.2.1; have := hinv.2.2.1; omega
    let lastVal := ys[len - 1]'(by have := hinv.2.1; have := hinv.2.2.1; omega)
    let ys1 := (ys.set hole lastVal).set (len - 1) (cur0[0]'h0)
    SiftUpHoleInv lt cur0 ys1 (len - 1) hole lastVal ∧
    ys1.drop len = cur0.drop len ∧
    ys1[len - 1]'(by have := hinv.2.1; have := hinv.2.2.1; simp [ys1]; omega) = cur0[0]'h0 ∧
    ys1[hole]'(by have := hinv.2.1; have := hinv.2.2.1; simp [ys1]; omega) = lastVal := by
  rcases hinv with ⟨hlen, hhn, hny, hdrop, hperm, hedges, _⟩
  have h0 : 0 < cur0.length := by omega
  have hltLast : hole < len - 1 := by omega
  have hhole_lt : hole < ys.length := by omega
  have hlast_lt : len - 1 < ys.length := by omega
  let top := cur0[0]'h0
  let lastVal := ys[len - 1]'hlast_lt
  let ys1 := (ys.set hole lastVal).set (len - 1) top
  have hys1_perm : ys1.Perm cur0 := by
    have hswap : ys1 = listSwap (ys.set hole top) hole (len - 1) := by
      apply List.ext_getElem (by simp [ys1, listSwap_length])
      intro k hk1 hk2
      have hk : k < ys.length := by simpa [ys1] using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hlast_lt])]
        simp [ys1, lastVal, List.getElem_set_ne (by omega : len - 1 ≠ hole),
          List.getElem_set_ne (by omega : hole ≠ len - 1)]
      · by_cases hkl : k = len - 1
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hlast_lt])]
          simp [ys1]
        · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hlast_lt]) (by simp [hk]) hkh hkl]
          simp [ys1, List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkl)]
    rw [hswap]
    exact (listSwap_perm _ _ _).trans (hperm h0)
  have hys1_hole : ys1[hole]'(by simp [ys1]; omega) = lastVal := by
    simp [ys1, List.getElem_set_ne (by omega : len - 1 ≠ hole)]
  have hys1_set_self : ys1.set hole lastVal = ys1 := by
    rw [← hys1_hole, List.set_getElem_self]
  refine ⟨⟨by simp [hlen], hltLast, by simp; omega, ?_, ?_, ?_⟩, ?_, ?_, hys1_hole⟩
  · rw [hys1_set_self]; exact hys1_perm
  · intro p c hp hc hc_lt hph hch hpc
    have hp' : p < ys.length := by simpa [ys1] using hp
    have hc' : c < ys.length := by simpa [ys1] using hc
    simp only [List.getElem_set_ne (by omega : len - 1 ≠ p),
      List.getElem_set_ne (by omega : len - 1 ≠ c),
      List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch)]
    exact hedges p c hp' hc' (by omega) hph hch hpc
  · intro c _ hc_lt hch; omega
  · rw [list_drop_set_lt _ _ (by omega), list_drop_set_lt _ _ hhn, hdrop]
  · simp

private theorem sortHeap_pop_suffix_of_perm_drop {α : Type} {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {cur0 ys : List α} {k : Nat}
    (hk : k + 1 ≤ cur0.length)
    (hheap : IsMaxHeap lt cur0 (k + 1))
    (hsuf : SuffixSorted lt cur0 (k + 1))
    (hpl : PrefixLeSuffix lt cur0 (k + 1))
    (hperm : ys.Perm cur0)
    (hdrop : ys.drop (k + 1) = cur0.drop (k + 1))
    (hyk : ys[k]'(by have := hperm.length_eq; omega) = cur0[0]'(by omega)) :
    SuffixSorted lt ys k ∧ PrefixLeSuffix lt ys k := by
  have hylen : ys.length = cur0.length := hperm.length_eq
  have hTakePerm : (ys.take (k + 1)).Perm (cur0.take (k + 1)) := by
    have h1 : (ys.take (k + 1) ++ ys.drop (k + 1)).Perm (cur0.take (k + 1) ++ cur0.drop (k + 1)) := by
      simpa [List.take_append_drop] using hperm
    rw [hdrop] at h1
    exact (List.perm_append_right_iff (cur0.drop (k + 1))).mp h1
  refine sortHeap_pop_extends_suffix hord hk hheap hsuf hpl hylen (Or.inr ?_) hyk ?_
  · intro i hi
    have hmem : ys[i]'(by omega) ∈ ys.take (k + 1) := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hylen]; omega, by simp⟩
    have hmem' := hTakePerm.subset hmem
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨j, hj, hjeq⟩
    have hjlt : j < k + 1 := by simp at hj; omega
    exact ⟨j, hjlt, by simpa using hjeq.symm⟩
  · intro j hj hjk
    have hget := congrArg (fun l => l[j - (k + 1)]?) hdrop
    simp only [List.getElem?_drop, show k + 1 + (j - (k + 1)) = j by omega,
      List.getElem?_eq_getElem (show j < ys.length by omega),
      List.getElem?_eq_getElem hj, Option.some.injEq] at hget
    exact hget

private theorem sortedBy_of_len_le_one {α : Type} {lt : α → α → Bool} {xs : List α}
    (hle : xs.length ≤ 1) : SortedBy lt xs := by
  rw [sortedBy_iff_forall_lt]
  intro i j hi hj hij
  omega

private theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * a < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]
  simp

private theorem bv64_sle_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).sle (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * a < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]
  simp

private theorem bv64_shl1_add2_ofNat (n : Nat) :
    BitVec.ofNat 64 n <<< 1 + 2#64 = BitVec.ofNat 64 (2 * n + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem bv64_bfi_1_63_ofNat (n : Nat) :
    bvInsertBits 1 63 1#64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 * n + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold bvInsertBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have hmAll : ∀ j : Fin 63, (2 ^ 63 - 1).testBit j.1 = true := by decide
    have hm : (2 ^ 63 - 1).testBit k = true := hmAll ⟨k, by omega⟩
    have h1 : (1 / 2).testBit k = false := by simp
    simp [hm, h1, show k < 64 by omega, Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]

private theorem bv64_trunc32_and1_ne0 (r : BitVec 64) :
    ((r.truncate 32 &&& 1#32) != 0#32) = r.getLsbD 0 := by
  have h1 : (r.truncate 32 &&& 1#32).getLsbD 0 = r.getLsbD 0 := by
    simp [BitVec.truncate]
  cases h : r.getLsbD 0
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => rw [h1, h]; rfl
    | succ k =>
      have hk1 : (1#32).getLsbD (k + 1) = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
      simp [hk1]
  · simp only [bne_iff_ne, ne_eq]
    intro heq
    have h0 := congrArg (fun x : BitVec 32 => x.getLsbD 0) heq
    rw [h1, h] at h0
    simp at h0

private theorem bv64_and1_ne0 (r : BitVec 64) :
    ((r &&& 1#64) != 0#64) = r.getLsbD 0 := by
  have h1 : (r &&& 1#64).getLsbD 0 = r.getLsbD 0 := by simp
  cases h : r.getLsbD 0
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => rw [h1, h]; rfl
    | succ k =>
      have hk1 : (1#64).getLsbD (k + 1) = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
      simp [hk1]
  · simp only [bne_iff_ne, ne_eq]
    intro heq
    have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) heq
    rw [h1, h] at h0
    simp at h0

private theorem bv64_and1_eq0 (r : BitVec 64) :
    ((r &&& 1#64) == 0#64) = !r.getLsbD 0 := by
  have h := bv64_and1_ne0 r
  rw [bne] at h
  cases h1 : (r &&& 1#64 == 0#64) <;> rw [h1] at h <;> simp at h <;> simp [h]

private theorem bv64_ptr_eq_iff_16 (first : BitVec 64) {a b : Nat}
    (ha : 16 * a < 2 ^ 64) (hb : 16 * b < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * a) == first + BitVec.ofNat 64 (16 * b)) = decide (a = b) := by
  by_cases hab : a = b
  · subst hab; simp
  · rw [decide_eq_false hab, beq_eq_false_iff_ne]
    intro heq
    have h1 : BitVec.ofNat 64 (16 * a) = BitVec.ofNat 64 (16 * b) := by
      have := congrArg (fun x => x - first) heq
      simpa using this
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    omega

private theorem bv64_eq0_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h0 : n = 0
  · subst h0; decide
  · rw [decide_eq_false h0, beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt hn] at h1
    omega

private theorem bv64_asr4_sub_add16 (first : BitVec 64) {hole : Nat}
    (hBound : 16 * (hole + 1) < 2 ^ 63) :
    (first + BitVec.ofNat 64 (16 * hole) - first + 16#64).sshiftRight 4 =
      BitVec.ofNat 64 (hole + 1) := by
  have h1 : first + BitVec.ofNat 64 (16 * hole) - first + 16#64 =
      BitVec.ofNat 64 (16 * (hole + 1)) := by
    have : BitVec.ofNat 64 (16 * hole) + 16#64 = BitVec.ofNat 64 (16 * (hole + 1)) := by bv_omega
    rw [← this]; bv_omega
  rw [h1]
  exact bv64_asr4_16_mul (hole + 1) hBound

private theorem unpack_cmp_post {φ : Prop} {cmpMem A B Q : SepProp}
    (h : φ → (A ∗ B ∗ cmpMem) ⊢ Q) :
    ((⌜φ⌝ ∗ cmpMem) ∗ A ∗ B) ⊢ Q := by
  refine Entails.trans (Q := ⌜φ⌝ ∗ (A ∗ B ∗ cmpMem)) (by sep_perm) ?_
  exact pure_sepConj_elim_left h

private theorem unpack_cmp4_post {φ : Prop} {cmpMem A B C Q : SepProp}
    (h : φ → (A ∗ B ∗ C ∗ cmpMem) ⊢ Q) :
    ((⌜φ⌝ ∗ cmpMem) ∗ A ∗ B ∗ C) ⊢ Q := by
  refine Entails.trans (Q := ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ cmpMem)) (by sep_perm) ?_
  exact pure_sepConj_elim_left h

local macro "unpack_cmp4 " h:ident : tactic =>
  `(tactic| (dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, List.getD, AbiVal.as64]; refine unpack_cmp4_post ?_; intro $h:term))

local macro "unpack_cmp " h:ident : tactic =>
  `(tactic| (dsimp only [CallSpec.a64, CallSpec.listGetD, List.map, List.getD, AbiVal.as64]; refine unpack_cmp_post ?_; intro $h:term))

private theorem valid_set {α : Type} {valid : α → Prop} {xs : List α} {i : Nat} {v : α}
    (hxs : ∀ x ∈ xs, valid x) (hv : valid v) : ∀ x ∈ xs.set i v, valid x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  by_cases hki : k = i
  · subst k; simp [hv]
  · simp only [List.getElem_set_ne (Ne.symm hki)]
    exact hxs _ (List.getElem_mem _)

local macro "step_load_pod16_lo " idx:term : tactic =>
  `(tactic| (refine wpOps_load_pod16_lo (i := $idx) ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega)))

local macro "step_load_pod16_hi " idx:term : tactic =>
  `(tactic| (refine wpOps_load_pod16_hi (i := $idx) ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega)))

local macro "step_load_pod16_v128 " idx:term : tactic =>
  `(tactic| (refine wpOps_load_pod16_v128 (i := $idx) ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega)))

local macro "step_store_pod16_v128 " idx:term ", " val:term : tactic =>
  `(tactic| (refine wpOps_store_pod16_v128 (i := $idx) (v := $val) ?_ ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega); (simp [envGet]; try rfl)))

local macro "step_store_pod16_lo " idx:term ", " val:term : tactic =>
  `(tactic| (refine wpOps_store_pod16_lo (i := $idx) (lo' := $val) ?_ ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega); (simp [envGet]; try rfl)))

local macro "step_store_pod16_hi " idx:term ", " val:term : tactic =>
  `(tactic| (refine wpOps_store_pod16_hi (i := $idx) (hi' := $val) ?_ ?_ ?_ ?_ ?_ ?_; rfl; (try simp only [List.length_set]); omega; (try simp only [List.length_set]); omega; (simp [envGet, bv64_shl4_eq_16_mul]; try bv_omega); (simp [envGet]; try rfl)))

private theorem bv64_lsr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega)]
  omega

private theorem bv64_sub_ofNat_le {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

private theorem list_set_pod16_lo_hi (xs : List Pod16) {i : Nat} (hi : i < xs.length) (v : Pod16) :
    (xs.set i (v.1, (xs[i]'hi).2)).set i
      (((xs.set i (v.1, (xs[i]'hi).2))[i]'(by simp [hi])).1, v.2) = xs.set i v := by
  simp [List.set_set]

/-! ## 2. `std::__1::__sift_down` (16-Byte POD, Indirect Comparator) -/

/-- Shared `MidProg` for `std::__1::__sift_down` (16-byte POD, indirect comparator). -/
private abbrev siftDownProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdSiftDownPod16Ind_l2, cc := 0 }

/-- Shared `MidProg` for `std::__1::__sort_heap` (16-byte POD, indirect comparator). -/
private abbrev sortHeapProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdSortHeapPod16Ind_l2, cc := 0 }

private theorem siftDown_block10_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (orig cur : List Pod16) (startIdx hole : Nat) (v : Pod16)
    (ab : AllocaId → BitVec 64)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hLen : cur.length = orig.length)
    (hHole : hole < cur.length)
    (hPerm : (cur.set hole v).Perm orig)
    (hHeap : IsMaxHeapFrom lt (cur.set hole v) startIdx (cur.set hole v).length) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSiftDownPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let post : List Val → SepProp := fun rets =>
      matchGprList 0 rets (fun _ =>
        ∃ₛ xs' : List Pod16,
          ⌜xs'.Perm orig ∧ IsMaxHeapFrom lt xs' startIdx xs'.length⌝ ∗
          ptsTo first .full (pod16ListBytes xs') ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSiftDownPod16Ind_l2 ab post post (fun o _ => onExit o) 10
        [.int .w64 v.1, .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 hole <<< 4)] := by
  intro ext post
  prog_steps_block
  step_store_pod16_lo hole, v.1
  prog_steps_block
  step_store_pod16_hi hole, v.2
  rw [list_set_pod16_lo_hi cur hHole v]
  prog_steps
  dsimp only [post, matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ (cur.set hole v))
  exact pure_sepConj_intro_left ⟨hPerm, hHeap⟩ (Entails.refl _)

private theorem siftDown_loop_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (orig : List Pod16) (startIdx : Nat) (v : Pod16)
    (ab : AllocaId → BitVec 64)
    (hLen2 : 2 ≤ orig.length)
    (hValidV : valid v)
    (hBound : 16 * orig.length ≤ 2 ^ 48) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSiftDownPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let post : List Val → SepProp := fun rets =>
      matchGprList 0 rets (fun _ =>
        ∃ₛ xs' : List Pod16,
          ⌜xs'.Perm orig ∧ IsMaxHeapFrom lt xs' startIdx xs'.length⌝ ∗
          ptsTo first .full (pod16ListBytes xs') ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    ∀ (rem : Nat) (args : List Val),
      (∃ₛ (cur : List Pod16) (hole child : Nat),
        ⌜rem = orig.length - hole ∧
          SiftDownHoleInv lt orig cur startIdx orig.length hole v ∧
          child < orig.length ∧
          (child = 2 * hole + 1 ∨ child = 2 * hole + 2) ∧
          (∀ hch : child < cur.length,
            (∀ sib (hsib : sib < cur.length), sib < orig.length →
              (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
              lt (cur[child]'hch) (cur[sib]'hsib) = false) ∧
            lt (cur[child]'hch) v = false) ∧
          (∀ x ∈ cur, valid x) ∧
          args = [.int .w64 (BitVec.ofNat 64 hole),
                  .int .w64 (BitVec.ofNat 64 ((orig.length - 2) / 2)),
                  .int .w64 (BitVec.ofNat 64 orig.length),
                  .int .w64 compSlot, .int .w64 first,
                  .int .w64 (BitVec.ofNat 64 child),
                  .int .w64 v.1, .int .w64 v.2]⌝ ∗
        ptsTo first .full (pod16ListBytes cur) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSiftDownPod16Ind_l2 ab post post (fun o _ => onExit o) 7 args := by
  intro ext post
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    7 _ (fun rem args ih => ?_)
  refine sepExists_elim fun cur => sepExists_elim fun hole => sepExists_elim fun child => ?_
  refine pure_sepConj_elim_left fun ⟨hRem, hInv, hChLt, hChRel, hChildProp, hCurVal, hArgs⟩ => ?_
  subst hArgs
  have hCurLen : cur.length = orig.length := hInv.1
  have hHoleLt : hole < orig.length := hInv.2.2.1
  have hChildCurLt : child < cur.length := by omega
  obtain ⟨hMax, hLe⟩ := hChildProp hChildCurLt
  prog_steps_block
  step_load_pod16_v128 child
  prog_steps_block
  step_store_pod16_v128 hole, (cur[child]'hChildCurLt)
  prog_steps_block
  let cur1 := cur.set hole (cur[child]'hChildCurLt)
  have hInv1 : SiftDownHoleInv lt orig cur1 startIdx orig.length child v :=
    siftDownHoleInv_step_le hInv hChLt hChRel (by
      intro sib hsib hsibN hrel
      exact hMax sib hsib hsibN hrel) hLe
  have hCur1Len : cur1.length = orig.length := by simp [cur1, hCurLen]
  have hCur1Val : ∀ x ∈ cur1, valid x := valid_set hCurVal (hCurVal _ (List.getElem_mem _))
  rw [bv64_slt_ofNat (by omega) (by omega)]
  by_cases hLeaf : (orig.length - 2) / 2 < child
  · simp only [decide_eq_true hLeaf, ↓reduceIte]
    have hFin := siftDownHoleInv_finish hInv1 (by intro c _ hcn hrel; omega)
    exact siftDown_block10_wp entry lt valid cmpMem dqComp cmpFn cmpStack first compSlot orig cur1
      startIdx child v ab hBound hCur1Len (by omega) hFin.1 (by simpa [hCur1Len] using hFin.2)
  · simp only [decide_eq_false hLeaf, Bool.false_eq_true, ↓reduceIte]
    have hBlk6 : ∀ (child' : Nat) (hCh'Lt : child' < orig.length)
        (hCh'Rel : child' = 2 * child + 1 ∨ child' = 2 * child + 2)
        (hMax' : ∀ sib (hsib : sib < cur1.length), sib < orig.length →
          (sib = 2 * child + 1 ∨ sib = 2 * child + 2) →
          lt (cur1[child']'(by omega)) cur1[sib] = false),
        (ptsTo first .full (pod16ListBytes cur1) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } stdSiftDownPod16Ind_l2 ab post post (fun o _ => onExit o) 6
          [.int .w64 (BitVec.ofNat 64 child),
           .int .w64 (BitVec.ofNat 64 ((orig.length - 2) / 2)),
           .int .w64 (BitVec.ofNat 64 orig.length),
           .int .w64 compSlot, .int .w64 first,
           .int .w64 (BitVec.ofNat 64 child'),
           .int .w64 v.1, .int .w64 v.2,
           .int .w64 (first + BitVec.ofNat 64 child <<< 4)] := by
      intro child' hCh'Lt hCh'Rel hMax'
      prog_steps_block
      step_load_pod16_lo child'
      prog_steps_block
      step_load_pod16_hi child'
      prog_ind_call! => r0
      · exact ⟨hCur1Val _ (List.getElem_mem _), hValidV⟩
      · prog_steps_block
        unpack_cmp hr0
        rw [bv64_and1_ne0, hr0]
        cases hCmp : lt (cur1[child']'(by omega)) v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_ (ih (orig.length - child) _ (by omega))
          refine Entails.trans ?_ (sepExists_intro _ cur1)
          refine Entails.trans ?_ (sepExists_intro _ child)
          refine Entails.trans ?_ (sepExists_intro _ child')
          refine pure_sepConj_intro_left ?_ (Entails.refl _)
          exact ⟨rfl, hInv1, hCh'Lt, hCh'Rel, fun _ => ⟨hMax', hCmp⟩, hCur1Val, rfl⟩
        · simp only [↓reduceIte]
          have hFin := siftDownHoleInv_finish hInv1 (by
            intro c hc hcn hrel
            have h1 : lt (cur1[child']'(by omega)) (cur1[c]'hc) = false := hMax' c hc hcn hrel
            have h2 : lt v (cur1[child']'(by omega)) = false := hord.asymm _ _ hCmp
            exact hord.le_trans h1 h2)
          exact siftDown_block10_wp entry lt valid cmpMem dqComp cmpFn cmpStack first compSlot orig cur1
            startIdx child v ab hBound hCur1Len (by omega) hFin.1 (by simpa [hCur1Len] using hFin.2)
    prog_steps_block
    rw [bv64_shl1_add2_ofNat, bv64_bfi_1_63_ofNat, bv64_sle_ofNat (by omega) (by omega)]
    by_cases hNoRight : orig.length ≤ 2 * child + 2
    · simp only [decide_eq_true hNoRight, ↓reduceIte]
      exact hBlk6 (2 * child + 1) (by omega) (Or.inl rfl) (by
        intro sib hsib hsibN hrel
        have hEq : sib = 2 * child + 1 := by omega
        subst hEq; exact hord.irrefl _)
    · simp only [decide_eq_false hNoRight, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      step_load_pod16_lo (2 * child + 1)
      prog_steps_block
      step_load_pod16_hi (2 * child + 1)
      step_load_pod16_lo (2 * child + 2)
      prog_steps_block
      step_load_pod16_hi (2 * child + 2)
      prog_ind_call! => r0
      · exact ⟨hCur1Val _ (List.getElem_mem _), hCur1Val _ (List.getElem_mem _)⟩
      · prog_steps_block
        unpack_cmp hr0
        rw [bv64_trunc32_and1_ne0, hr0]
        cases hLR : lt (cur1[2 * child + 1]'(by omega)) (cur1[2 * child + 2]'(by omega))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hBlk6 (2 * child + 1) (by omega) (Or.inl rfl) (by
            intro sib hsib hsibN hrel
            rcases hrel with rfl | rfl
            · exact hord.irrefl _
            · exact hLR)
        · simp only [↓reduceIte]
          exact hBlk6 (2 * child + 2) (by omega) (Or.inr rfl) (by
            intro sib hsib hsibN hrel
            rcases hrel with rfl | rfl
            · exact hord.asymm _ _ hLR
            · exact hord.irrefl _)

private theorem siftDown_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (xs : List Pod16) (startIdx : Nat)
    (hStart : startIdx < xs.length)
    (hHeap : IsMaxHeapFrom lt xs (startIdx + 1) xs.length)
    (hValid : ∀ x ∈ xs, valid x)
    (hBound : 16 * xs.length ≤ 2 ^ 48) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSiftDownPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let post : List Val → SepProp := fun rets =>
      matchGprList 0 rets (fun _ =>
        ∃ₛ xs' : List Pod16,
          ⌜xs'.Perm xs ∧ IsMaxHeapFrom lt xs' startIdx xs'.length⌝ ∗
          ptsTo first .full (pod16ListBytes xs') ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpProgCall arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 first, .int .w64 compSlot, .int .w64 (BitVec.ofNat 64 xs.length),
             .int .w64 (BitVec.ofNat 64 startIdx)] post := by
  intro ext post
  prog_inline
  intro ab _
  prog_steps_block
  rw [bv64_slt_ofNat (by omega) (by omega)]
  by_cases hLen2 : xs.length < 2
  · simp only [decide_eq_true hLen2, ↓reduceIte]
    prog_steps_block
    dsimp only [post, matchGprList]
    refine Entails.trans ?_ (sepExists_intro _ xs)
    exact pure_sepConj_intro_left ⟨List.Perm.refl xs, isMaxHeapFrom_vacuous lt xs (by omega)⟩ (Entails.refl _)
  · simp only [decide_eq_false hLen2, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_sub_ofNat_le (by omega) (by omega), bv64_lsr1_ofNat (by omega),
      bv64_slt_ofNat (by omega) (by omega)]
    by_cases hLeaf : (xs.length - 2) / 2 < startIdx
    · simp only [decide_eq_true hLeaf, ↓reduceIte]
      prog_steps
      dsimp only [post, matchGprList]
      refine Entails.trans ?_ (sepExists_intro _ xs)
      exact pure_sepConj_intro_left ⟨List.Perm.refl xs, isMaxHeapFrom_vacuous lt xs (by omega)⟩ (Entails.refl _)
    · simp only [decide_eq_false hLeaf, Bool.false_eq_true, ↓reduceIte]
      have hBlk4 : ∀ (child0 : Nat) (hCh0Lt : child0 < xs.length)
          (hCh0Rel : child0 = 2 * startIdx + 1 ∨ child0 = 2 * startIdx + 2)
          (hMax0 : ∀ sib (hsib : sib < xs.length), sib < xs.length →
            (sib = 2 * startIdx + 1 ∨ sib = 2 * startIdx + 2) →
            lt (xs[child0]'hCh0Lt) (xs[sib]'hsib) = false),
          (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } stdSiftDownPod16Ind_l2 ab post post (fun o _ => onExit o) 4
            [.int .w64 (BitVec.ofNat 64 startIdx),
             .int .w64 (BitVec.ofNat 64 ((xs.length - 2) / 2)),
             .int .w64 (BitVec.ofNat 64 xs.length),
             .int .w64 compSlot, .int .w64 first,
             .int .w64 (BitVec.ofNat 64 child0)] := by
        intro child0 hCh0Lt hCh0Rel hMax0
        prog_steps_block
        step_load_pod16_lo child0
        prog_steps_block
        step_load_pod16_hi child0
        step_load_pod16_lo startIdx
        prog_steps_block
        step_load_pod16_hi startIdx
        prog_ind_call! => r0
        · exact ⟨hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _)⟩
        · prog_steps_block
          unpack_cmp hr0
          rw [bv64_and1_ne0, hr0]
          cases hCmp : lt (xs[child0]'hCh0Lt) (xs[startIdx]'hStart)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            step_load_pod16_lo startIdx
            prog_steps_block
            step_load_pod16_hi startIdx
            prog_term
            refine ProofLib.V4.Tactics.wpTerm_br_erased
              (A := progArch arm64V4Arch .erased siftDownProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) ?_
            dsimp only [envGetList, envGet]
            have hInv0 := siftDownHoleInv_init (List.Perm.refl xs) hStart (Nat.le_refl _) hHeap
            refine Entails.trans ?_
              (siftDown_loop_wp entry lt hord valid cmpMem dqComp cmpFn cmpStack first compSlot xs
                startIdx (xs[startIdx]'hStart) ab (by omega)
                (hValid _ (List.getElem_mem _)) hBound (xs.length - startIdx) _)
            refine Entails.trans ?_ (sepExists_intro _ xs)
            refine Entails.trans ?_ (sepExists_intro _ startIdx)
            refine Entails.trans ?_ (sepExists_intro _ child0)
            refine pure_sepConj_intro_left ?_ (Entails.refl _)
            exact ⟨rfl, hInv0, hCh0Lt, hCh0Rel, fun _ => ⟨hMax0, hCmp⟩, hValid, rfl⟩
          · simp only [↓reduceIte]
            prog_steps
            dsimp only [post, matchGprList]
            have hInv0 := siftDownHoleInv_init (List.Perm.refl xs) hStart (Nat.le_refl _) hHeap
            have hFin := siftDownHoleInv_finish hInv0 (by
              intro c hc hcn hrel
              have h1 : lt (xs[child0]'hCh0Lt) (xs[c]'hc) = false := hMax0 c hc hcn hrel
              have h2 : lt (xs[startIdx]'hStart) (xs[child0]'hCh0Lt) = false := hord.asymm _ _ hCmp
              exact hord.le_trans h1 h2)
            rw [List.set_getElem_self] at hFin
            refine Entails.trans ?_ (sepExists_intro _ xs)
            exact pure_sepConj_intro_left ⟨hFin.1, hFin.2⟩ (Entails.refl _)
      prog_steps_block
      rw [bv64_shl1_add2_ofNat, bv64_bfi_1_63_ofNat, bv64_sle_ofNat (by omega) (by omega)]
      by_cases hNoRight : xs.length ≤ 2 * startIdx + 2
      · simp only [decide_eq_true hNoRight, ↓reduceIte]
        exact hBlk4 (2 * startIdx + 1) (by omega) (Or.inl rfl) (by
          intro sib hsib hsibN hrel
          have hEq : sib = 2 * startIdx + 1 := by omega
          subst hEq; exact hord.irrefl _)
      · simp only [decide_eq_false hNoRight, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        step_load_pod16_lo (2 * startIdx + 1)
        prog_steps_block
        step_load_pod16_hi (2 * startIdx + 1)
        step_load_pod16_lo (2 * startIdx + 2)
        prog_steps_block
        step_load_pod16_hi (2 * startIdx + 2)
        prog_ind_call! => r0
        · exact ⟨hValid _ (List.getElem_mem _), hValid _ (List.getElem_mem _)⟩
        · prog_steps_block
          unpack_cmp hr0
          rw [bv64_trunc32_and1_ne0, hr0]
          cases hLR : lt (xs[2 * startIdx + 1]'(by omega)) (xs[2 * startIdx + 2]'(by omega))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hBlk4 (2 * startIdx + 1) (by omega) (Or.inl rfl) (by
              intro sib hsib hsibN hrel
              rcases hrel with rfl | rfl
              · exact hord.irrefl _
              · exact hLR)
          · simp only [↓reduceIte]
            exact hBlk4 (2 * startIdx + 2) (by omega) (Or.inr rfl) (by
              intro sib hsib hsibN hrel
              rcases hrel with rfl | rfl
              · exact hord.asymm _ _ hLR
              · exact hord.irrefl _)

private theorem v4Pre_fn4_elim {pre : List (BitVec 64) → SepProp}
    {args : List Val} {Q : SepProp}
    (h : ∀ x0 x1 x2 x3 : BitVec 64, args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] →
      pre [x0, x1, x2, x3] ⊢ Q) :
    matchGprList 4 args pre ⊢ Q := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  · exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> first | (cases w0 <;> exact pure_elim False.elim) | exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> first | (cases w1 <;> exact pure_elim False.elim) | exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    rcases v2 with ⟨w2, _⟩ | _ | _ <;> first | (cases w2 <;> exact pure_elim False.elim) | exact pure_elim False.elim
  · rcases v0 with ⟨w0, x0⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, x1⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    rcases v2 with ⟨w2, x2⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w2 <;> try exact pure_elim False.elim
    rcases v3 with ⟨w3, x3⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w3 <;> try exact pure_elim False.elim
    exact h x0 x1 x2 x3 rfl
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    rcases v2 with ⟨w2, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w2 <;> try exact pure_elim False.elim
    rcases v3 with ⟨w3, _⟩ | _ | _ <;> first | (cases w3 <;> exact pure_elim False.elim) | exact pure_elim False.elim

private theorem v4Pre_fn3_elim {pre : List (BitVec 64) → SepProp}
    {args : List Val} {Q : SepProp}
    (h : ∀ x0 x1 x2 : BitVec 64, args = [.int .w64 x0, .int .w64 x1, .int .w64 x2] →
      pre [x0, x1, x2] ⊢ Q) :
    matchGprList 3 args pre ⊢ Q := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> first | (cases w0 <;> exact pure_elim False.elim) | exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> first | (cases w1 <;> exact pure_elim False.elim) | exact pure_elim False.elim
  · rcases v0 with ⟨w0, x0⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, x1⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    rcases v2 with ⟨w2, x2⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w2 <;> try exact pure_elim False.elim
    exact h x0 x1 x2 rfl
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    rcases v2 with ⟨w2, _⟩ | _ | _ <;> first | (cases w2 <;> exact pure_elim False.elim) | exact pure_elim False.elim

private theorem siftDown_lower_l2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (cmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdSiftDownPod16IndCanonAtom pl)
    (hInd : ∀ targetPc spec, envCtx.callsInd targetPc 1 spec →
      ctx ⊢ FnSpecAt onExit targetPc
        (V4CallSpec.toCallSpec (CallSig.c 4 1 cmpStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdSiftDownPod16IndCanonAtom.id) ctx envCtx
      stdSiftDownPod16Ind_cc (96 + cmpStack) .sysv stdSiftDownPod16Ind_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded stdSiftDownPod16IndCanonAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)
  have hAllInd : ∀ d ∈ stdSiftDownPod16Ind_hints.indCalls,
      d.ccId = 1 ∧ d.flavor = .sysv ∧ d.isTail = false := by decide
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdSiftDownPod16IndCanonAtom.id)
      ctx envCtx stdSiftDownPod16Ind_cc (96 + cmpStack) .sysv stdSiftDownPod16Ind_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit stdSiftDownPod16IndCanonAtom pl ctx
      stdSiftDownPod16Ind_ccTable stdSiftDownPod16Ind_cc stdSiftDownPod16Ind_hints
      stdSiftDownPod16Ind_l1 envCtx cmpStack (fun _ => 0)
      (by decide)
      (fun l hl => by simpa [stdSiftDownPod16Ind_cc] using hl)
      hCode hVen stdSiftDownPod16Ind_atom_ok stdSiftDownPod16Ind_no_tpidr
      (by intro _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hMem hCc hCallInd => by
        rcases hAllInd desc hMem with ⟨hCcId, hFlav, hTail⟩
        rw [hCcId] at hCc hCallInd
        rw [hFlav, hTail]
        have hCcEq : calleeCc = aapcs64CallConv 4 1 0 0 false := by
          have : stdSiftDownPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        exact ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, Nat.le_refl _,
          rfl, hInd targetPc spec hCallInd⟩)).forget
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines
    (fnHi := stdSiftDownPod16Ind_l2) (fnLo := stdSiftDownPod16Ind_l1) (ctxRef := emp)
    (hAlloc := rfl) (hCtx := by ipm enter as [_]; ipm frame!)
    (hRef := L2.raiseFn_refines_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      stdSiftDownPod16Ind_l1 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h))
    hL1

public section

/-- Placement-generic `FnSpecAt` contract for LLVM 22 `libc++`
    `std::__1::__sift_down<..., false, bool (*&)(T, T), T*>` on 16-byte POD structs. -/
theorem libcxx_std_sift_down_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (startIdx cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSiftDownPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn xs startIdx cmpStack) := by
  have hM : real.bytes = stdSiftDownPod16IndCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdSiftDownPod16IndAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdSiftDownPod16IndId real.id) id
  have hCanonId : stdSiftDownPod16IndCanonAtom.id = canonStdSiftDownPod16IndId := rfl
  have hCanonRel : stdSiftDownPod16IndCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdSiftDownPod16IndCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdSiftDownPod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdSiftDownPod16IndId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (fun _ => pl.atomAddr real.id) stdSiftDownPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
  have hExt : Arm64ExtSound onExit ctx ext (fun _ => 96 + cmpStack) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hCmpV4 := fnSpecAt_toCallSpec_pod16IndCmp (ccId := 1) (Nat.le_refl cmpStack) hCmp
  have hCc0 : stdSiftDownPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by decide
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 0) (fn := stdSiftDownPod16Ind_l2)
    hExt hCc0 rfl (Nat.le_refl _) ?_ ?_
  · intro envCtx _ hInd _ _
    have hLow := siftDown_lower_l2 envCtx cmpStack hCodeCanon (fun targetPc spec hC => by
      rw [hInd] at hC
      rcases hC with ⟨rfl, _, rfl⟩ | hOld
      · exact hCmpV4
      · cases hOld)
    rw [hAddr] at hLow
    exact hLow
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, stdSiftDownPod16IndSpec, CallSpec.fn4_void,
      Bridges.mkV4GprSpec]
    refine v4Pre_fn4_elim (fun first compSlot lenArg startArg hEq => ?_)
    subst hEq
    dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLen, hStartEq, hStartLt, hHeap, hValid⟩ => ?_
    subst hLen; subst hStartEq
    refine Entails.trans (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_ ?_
    · ipm enter as [hArr, hComp, hCmpM]
      ipm have [hB, hArr'] consuming hArr by ptsTo_pod16List_len_bound first .full xs
      ipm frame!
    · refine pure_sepConj_elim_left fun hBound => ?_
      exact siftDown_wp (pl.atomAddr real.id) lt hord valid cmpMem dqComp cmpFn cmpStack
        first compSlot xs startIdx hStartLt hHeap hValid hBound

/-- ABI-level correctness (`AbiCallOk`) of LLVM 22 `libc++`
    `std::__1::__sift_down<..., false, bool (*&)(T, T), T*>` on 16-byte POD structs. -/
theorem libcxx_std_sift_down_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (startIdx cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSiftDownPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn xs startIdx cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sift_down_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn xs startIdx cmpStack
      hMatch hCode hCmp)

end

/-! ## 3. `std::__1::__sort_heap` (16-Byte POD, Indirect Comparator) -/

private theorem sortHeap_siftUp_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (cur0 : List Pod16) (len : Nat)
    (top lastVal : Pod16) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (hLen2 : 2 ≤ len) (hLenLe : len ≤ cur0.length)
    (hValidLast : valid lastVal)
    (hBound : 16 * cur0.length ≤ 2 ^ 48)
    (hBlk3 : ∀ (ysFin : List Pod16) (hP : ysFin.Perm cur0),
      IsMaxHeap lt ysFin (len - 1) →
      ysFin.drop len = cur0.drop len →
      ysFin[len - 1]'(by have := hP.length_eq; omega) = top →
      (ptsTo first .full (pod16ListBytes ysFin) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg
          ((Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
            cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        ((Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
          cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
        { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets))
        (fun o _ => onExit o) 3
        [.int .w64 (BitVec.ofNat 64 len),
         .int .w64 (first + BitVec.ofNat 64 (16 * (len - 1))),
         .int .w64 first, .int .w64 compSlot]) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let rpost : List Val → SepProp :=
      fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets)
    ∀ (curHole : Nat) (args : List Val),
      (∃ₛ (zs : List Pod16),
        ⌜0 < curHole ∧
          SiftUpHoleInv lt cur0 zs (len - 1) curHole lastVal ∧
          zs.drop len = cur0.drop len ∧
          (∀ hlm : len - 1 < zs.length, zs[len - 1]'hlm = top) ∧
          (∀ hp : (curHole - 1) / 2 < zs.length, lt (zs[(curHole - 1) / 2]'hp) lastVal = true) ∧
          (∀ x ∈ zs, valid x) ∧
          args = [.int .w64 (BitVec.ofNat 64 len),
                  .int .w64 (first + BitVec.ofNat 64 (16 * (len - 1))),
                  .int .w64 first, .int .w64 compSlot,
                  .int .w64 lastVal.1, .int .w64 lastVal.2,
                  .int .w64 (first + BitVec.ofNat 64 (16 * curHole)),
                  .int .w64 (BitVec.ofNat 64 ((curHole - 1) / 2)),
                  .int .w64 (first + BitVec.ofNat 64 (16 * ((curHole - 1) / 2)))]⌝ ∗
        ptsTo first .full (pod16ListBytes zs) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 13 args := by
  intro ext rpost
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    13 _ (fun curHole args ih => ?_)
  refine sepExists_elim fun zs => ?_
  refine pure_sepConj_elim_left fun ⟨hPos, hInv, hDrop, hTop, hLtPar, hZsVal, hArgs⟩ => ?_
  subst hArgs
  have hZsLen : zs.length = cur0.length := hInv.1
  have hHoleLt : curHole < len - 1 := hInv.2.1
  let par := (curHole - 1) / 2
  have hParLt : par < curHole := by omega
  have hParZs : par < zs.length := by omega
  prog_steps_block
  step_load_pod16_v128 par
  step_store_pod16_v128 curHole, (zs[par]'hParZs)
  prog_steps_block
  let zs1 := zs.set curHole (zs[par]'hParZs)
  have hInv1 : SiftUpHoleInv lt cur0 zs1 (len - 1) par lastVal :=
    siftUpHoleInv_step hord hInv hPos (hLtPar hParZs)
  have hZs1Len : zs1.length = cur0.length := by simp [zs1, hZsLen]
  have hZs1Drop : zs1.drop len = cur0.drop len := by
    rw [list_drop_set_lt zs _ (by omega), hDrop]
  have hZs1Top : ∀ hlm : len - 1 < zs1.length, zs1[len - 1]'hlm = top := by
    intro hlm
    simp only [zs1, List.getElem_set_ne (by omega : curHole ≠ len - 1)]
    exact hTop (by omega)
  have hZs1Val : ∀ x ∈ zs1, valid x := valid_set hZsVal (hZsVal _ (List.getElem_mem _))
  have hBlk15 : ∀ (hStop : par = 0 ∨ ∀ p (hp : p < zs1.length),
        (par = 2 * p + 1 ∨ par = 2 * p + 2) → lt (zs1[p]'hp) lastVal = false),
      (ptsTo first .full (pod16ListBytes zs1) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 15
        [.int .w64 (BitVec.ofNat 64 len),
         .int .w64 (first + BitVec.ofNat 64 (16 * (len - 1))),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 lastVal.1, .int .w64 lastVal.2,
         .int .w64 (first + BitVec.ofNat 64 (16 * par))] := by
    intro hStop
    have hFin := siftUpHoleInv_finish hInv1 hStop
    prog_steps_block
    step_store_pod16_lo par, lastVal.1
    prog_steps_block
    step_store_pod16_hi par, lastVal.2
    rw [list_set_pod16_lo_hi zs1 (by omega) lastVal]
    prog_term
    refine ProofLib.V4.Tactics.wpTerm_br_erased
      (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) ?_
    dsimp only [envGetList, envGet]
    exact hBlk3 (zs1.set par lastVal) hFin.1 hFin.2
      (by rw [list_drop_set_lt zs1 _ (by omega), hZs1Drop])
      (by simp only [List.getElem_set_ne (by omega : par ≠ len - 1)]; exact hZs1Top (by omega))
  rw [bv64_eq0_ofNat (by omega)]
  have hParOr : evalCorePureOp
      ((progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext) ab
      ((progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).tlsBase { tlsBase := 0#64 })
      (CorePureOp.bin BinOp.or W.w64)
      (envGetList
        [evalCorePureOp
            ((progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr ext) ab
            ((progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)).tlsBase { tlsBase := 0#64 })
            (CorePureOp.const W.w64 0#64)
            (envGetList
              [Val.v128 (pod16ToU128 (zs[par]'hParZs)), Val.int W.w64 (first + BitVec.ofNat 64 (16 * par)),
                Val.int W.w64 (BitVec.ofNat 64 par), Val.int W.w64 (first + BitVec.ofNat 64 (16 * curHole)),
                Val.int W.w64 lastVal.snd, Val.int W.w64 lastVal.fst, Val.int W.w64 compSlot, Val.int W.w64 first,
                Val.int W.w64 (first + BitVec.ofNat 64 (16 * (len - 1))), Val.int W.w64 (BitVec.ofNat 64 len)] []),
          Val.v128 (pod16ToU128 (zs[par]'hParZs)), Val.int W.w64 (first + BitVec.ofNat 64 (16 * par)),
          Val.int W.w64 (BitVec.ofNat 64 par), Val.int W.w64 (first + BitVec.ofNat 64 (16 * curHole)),
          Val.int W.w64 lastVal.snd, Val.int W.w64 lastVal.fst, Val.int W.w64 compSlot, Val.int W.w64 first,
          Val.int W.w64 (first + BitVec.ofNat 64 (16 * (len - 1))), Val.int W.w64 (BitVec.ofNat 64 len)] [0, 2]) =
      Val.int W.w64 (first + BitVec.ofNat 64 (16 * par)) := by
    dsimp only [evalCorePureOp, evalBinOp, envGetList, envGet, List.map, Val.asInt]
    simp
  rw [hParOr]
  by_cases hPar0 : par = 0
  · simp only [show decide ((curHole - 1) / 2 = 0) = true from decide_eq_true hPar0, ↓reduceIte]
    exact hBlk15 (Or.inl hPar0)
  · simp only [show decide ((curHole - 1) / 2 = 0) = false from decide_eq_false hPar0,
      Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    rw [bv64_sub_ofNat_le (by omega) (by omega), bv64_lsr1_ofNat (by omega)]
    let newPar := (par - 1) / 2
    step_load_pod16_lo newPar
    prog_steps_block
    step_load_pod16_hi newPar
    prog_ind_call! => r0
    · exact ⟨hZs1Val _ (List.getElem_mem _), hValidLast⟩
    · prog_steps_block
      unpack_cmp4 hr0
      rw [bv64_and1_ne0, hr0]
      cases hCmp : lt (zs1[newPar]'(by omega)) lastVal
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hBlk15 (Or.inr fun p hp hrel => by
          have hpEq : p = newPar := by omega
          subst hpEq; exact hCmp)
      · simp only [↓reduceIte]
        refine Entails.trans ?_ (ih par _ hParLt)
        refine Entails.trans ?_ (sepExists_intro _ zs1)
        refine pure_sepConj_intro_left ?_ (Entails.refl _)
        exact ⟨by omega, hInv1, hZs1Drop, hZs1Top, fun _ => hCmp, hZs1Val, by
          simp [par, bv64_shl4_eq_16_mul]⟩

private theorem sortHeap_floyd_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (cur0 : List Pod16) (len : Nat) (top : Pod16)
    (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (hLen2 : 2 ≤ len) (hLenLe : len ≤ cur0.length)
    (hBound : 16 * cur0.length ≤ 2 ^ 48)
    (hBlk9 : ∀ (ys : List Pod16) (hole : Nat),
      FloydHoleInv lt cur0 ys len hole → 1 ≤ hole → len ≤ 2 * hole + 1 →
      (∀ x ∈ ys, valid x) →
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg
          ((Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
            cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased
        ((Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
          cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
        { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets))
        (fun o _ => onExit o) 9
        [.int .w64 (BitVec.ofNat 64 len),
         .int .w64 (first + BitVec.ofNat 64 (16 * len)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 (first + BitVec.ofNat 64 (16 * hole))]) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let rpost : List Val → SepProp :=
      fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets)
    ∀ (rem : Nat) (args : List Val),
      (∃ₛ (ys : List Pod16) (hole : Nat),
        ⌜rem = len - hole ∧
          FloydHoleInv lt cur0 ys len hole ∧
          hole ≤ (len - 2) / 2 ∧
          (∀ x ∈ ys, valid x) ∧
          args = [.int .w64 (BitVec.ofNat 64 len),
                  .int .w64 (first + BitVec.ofNat 64 (16 * len)),
                  .int .w64 first, .int .w64 compSlot,
                  .int .w64 (BitVec.ofNat 64 hole),
                  .int .w64 (BitVec.ofNat 64 ((len - 2) / 2)),
                  .int .w64 (first + BitVec.ofNat 64 (16 * hole))]⌝ ∗
        ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 7 args := by
  intro ext rpost
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    7 _ (fun rem args ih => ?_)
  refine sepExists_elim fun ys => sepExists_elim fun hole => ?_
  refine pure_sepConj_elim_left fun ⟨hRem, hInv, hNonLeaf, hYsVal, hArgs⟩ => ?_
  subst hArgs
  have hYsLen : ys.length = cur0.length := hInv.1
  have hHoleLt : hole < len := hInv.2.1
  have hBlk6 : ∀ (child : Nat) (hChLt : child < len)
      (hChRel : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
      (hMax : ∀ sib (hsib : sib < ys.length), sib < len →
        (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
        lt (ys[child]'(by omega)) (ys[sib]'hsib) = false),
      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 6
        [.int .w64 (BitVec.ofNat 64 len),
         .int .w64 (first + BitVec.ofNat 64 (16 * len)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 (BitVec.ofNat 64 child),
         .int .w64 (BitVec.ofNat 64 ((len - 2) / 2)),
         .int .w64 (first + BitVec.ofNat 64 (16 * hole)),
         .int .w64 (first + BitVec.ofNat 64 (16 * child))] := by
    intro child hChLt hChRel hMax
    prog_steps_block
    step_load_pod16_v128 child
    step_store_pod16_v128 hole, (ys[child]'(by omega))
    prog_steps_block
    let ys1 := ys.set hole (ys[child]'(by omega))
    have hInv1 : FloydHoleInv lt cur0 ys1 len child := floydHoleInv_step hInv hChLt hChRel hMax
    have hYs1Val : ∀ x ∈ ys1, valid x := valid_set hYsVal (hYsVal _ (List.getElem_mem _))
    rw [bv64_slt_ofNat (by omega) (by omega)]
    by_cases hLeaf : (len - 2) / 2 < child
    · simp only [decide_eq_true hLeaf, ↓reduceIte]
      exact hBlk9 ys1 child hInv1 (by omega) (by omega) hYs1Val
    · simp only [decide_eq_false hLeaf, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (ih (len - child) _ (by omega))
      refine Entails.trans ?_ (sepExists_intro _ ys1)
      refine Entails.trans ?_ (sepExists_intro _ child)
      refine pure_sepConj_intro_left ?_ (Entails.refl _)
      exact ⟨rfl, hInv1, by omega, hYs1Val, rfl⟩
  prog_steps_block
  rw [bv64_shl1_add2_ofNat, bv64_bfi_1_63_ofNat, bv64_slt_ofNat (by omega) (by omega)]
  have hPtr2 : first + BitVec.ofNat 64 (16 * hole) + BitVec.ofNat 64 hole <<< 4 =
      first + BitVec.ofNat 64 (16 * (2 * hole)) := by
    rw [bv64_shl4_eq_16_mul, bv64_16_mul_add_off]; congr 2; omega
  have hPtrL : first + BitVec.ofNat 64 (16 * hole) + BitVec.ofNat 64 hole <<< 4 + 16#64 =
      first + BitVec.ofNat 64 (16 * (2 * hole + 1)) := by
    rw [hPtr2, bv64_16_mul_add_16]
  by_cases hHasRight : 2 * hole + 2 < len
  · simp only [decide_eq_true hHasRight, ↓reduceIte]
    rw [hPtrL, hPtr2]
    prog_steps_block
    step_load_pod16_lo (2 * hole + 2)
    prog_steps_block
    step_load_pod16_lo (2 * hole + 1)
    prog_steps_block
    step_load_pod16_hi (2 * hole + 1)
    prog_steps_block
    step_load_pod16_hi (2 * hole + 2)
    prog_ind_call! => r0
    · exact ⟨hYsVal _ (List.getElem_mem _), hYsVal _ (List.getElem_mem _)⟩
    · prog_steps_block
      unpack_cmp4 hr0
      rw [bv64_trunc32_and1_ne0, hr0]
      have hPtrR : first + BitVec.ofNat 64 (16 * (2 * hole)) + 32#64 =
          first + BitVec.ofNat 64 (16 * (2 * hole + 2)) := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [hPtrR]
      cases hLR : lt (ys[2 * hole + 1]'(by omega)) (ys[2 * hole + 2]'(by omega))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hBlk6 (2 * hole + 1) (by omega) (Or.inl rfl) (by
          intro sib hsib hsibN hrel
          rcases hrel with rfl | rfl
          · exact hord.irrefl _
          · exact hLR)
      · simp only [↓reduceIte]
        exact hBlk6 (2 * hole + 2) (by omega) (Or.inr rfl) (by
          intro sib hsib hsibN hrel
          rcases hrel with rfl | rfl
          · exact hord.asymm _ _ hLR
          · exact hord.irrefl _)
  · simp only [decide_eq_false hHasRight, Bool.false_eq_true, ↓reduceIte]
    rw [hPtrL]
    prog_steps_block
    exact hBlk6 (2 * hole + 1) (by omega) (Or.inl rfl) (by
      intro sib hsib hsibN hrel
      have hEq : sib = 2 * hole + 1 := by omega
      subst hEq; exact hord.irrefl _)

private theorem sortHeap_outer_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (orig : List Pod16)
    (ab : AllocaId → BitVec 64)
    (hValidOrig : ∀ x ∈ orig, valid x)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hAb : (ab 0).toNat + ({ size := 16, align := 16 } : AllocaSlot).size ≤ 2 ^ 64) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let post : List Val → SepProp := fun rets =>
      matchGprList 0 rets (fun _ =>
        ∃ₛ xs' : List Pod16,
          ⌜xs'.Perm orig ∧ SortedBy lt xs'⌝ ∗
          ptsTo first .full (pod16ListBytes xs') ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    let rpost : List Val → SepProp :=
      fun rets => |==> (midAllocaRes arm64V4Arch.logic stdSortHeapPod16Ind_l2.allocas ab ∗ post rets)
    ∀ (len : Nat) (args : List Val),
      (∃ₛ (cur : List Pod16) (optBs : Option (List (BitVec 8))),
        ⌜2 ≤ len ∧ len ≤ orig.length ∧
          (∀ bs, optBs = some bs → bs.length = 16) ∧
          cur.Perm orig ∧
          IsMaxHeap lt cur len ∧
          SuffixSorted lt cur len ∧
          PrefixLeSuffix lt cur len ∧
          args = [.int .w64 (BitVec.ofNat 64 len),
                  .int .w64 (first + BitVec.ofNat 64 (16 * len)),
                  .int .w64 first, .int .w64 compSlot]⌝ ∗
        ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        (match optBs with | none => ptsToUninit (ab 0) 16 | some bs => ptsTo (ab 0) .full bs) ∗
        cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 4 args := by
  intro ext post rpost
  refine wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
    4 _ (fun len args ih => ?_)
  refine sepExists_elim fun cur => sepExists_elim fun optBs => ?_
  refine pure_sepConj_elim_left fun ⟨hLen2, hLenLe, hBsLen, hPerm, hHeap, hSuf, hPl, hArgs⟩ => ?_
  subst hArgs
  have hCurLen : cur.length = orig.length := hPerm.length_eq
  have hCurVal : ∀ x ∈ cur, valid x := valid_of_perm hValidOrig hPerm
  have h0Cur : 0 < cur.length := by omega
  let top : Pod16 := cur[0]'h0Cur
  have hAfterStore :
      (ptsTo first .full (pod16ListBytes cur) ∗ ptsToU64 compSlot dqComp cmpFn ∗
        ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 7
        [.int .w64 (BitVec.ofNat 64 len),
         .int .w64 (first + BitVec.ofNat 64 (16 * len)),
         .int .w64 first, .int .w64 compSlot,
         .int .w64 0#64, .int .w64 (BitVec.ofNat 64 ((len - 2) / 2)),
         .int .w64 first] := by
    have hBlk3 : ∀ (ysFin : List Pod16) (hP : ysFin.Perm cur),
        IsMaxHeap lt ysFin (len - 1) →
        ysFin.drop len = cur.drop len →
        ysFin[len - 1]'(by have := hP.length_eq; omega) = top →
        (ptsTo first .full (pod16ListBytes ysFin) ∗ ptsToU64 compSlot dqComp cmpFn ∗
          ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 3
          [.int .w64 (BitVec.ofNat 64 len),
           .int .w64 (first + BitVec.ofNat 64 (16 * (len - 1))),
           .int .w64 first, .int .w64 compSlot] := by
      intro ysFin hPermFin hHeapFin hDropFin hLastFin
      have hExt := sortHeap_pop_suffix_of_perm_drop hord (k := len - 1)
        (by omega) (by simpa [show len - 1 + 1 = len by omega] using hHeap)
        (by simpa [show len - 1 + 1 = len by omega] using hSuf)
        (by simpa [show len - 1 + 1 = len by omega] using hPl)
        hPermFin (by simpa [show len - 1 + 1 = len by omega] using hDropFin) hLastFin
      prog_steps_block
      rw [bv64_sle_ofNat (by omega) (by omega), bv64_sub_ofNat_le (by omega) (by omega)]
      by_cases hDone : len ≤ 2
      · simp only [decide_eq_true hDone, ↓reduceIte]
        prog_steps_block
        dsimp only [rpost]
        refine Entails.trans (Q := (ptsTo first .full (pod16ListBytes ysFin) ∗
            ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
            (⌜(ab 0).toNat + ({ size := 16, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
              ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top))))
          (pure_sepConj_intro_right hAb (by sep_perm) |>.trans (by sep_perm)) ?_
        prog_reclaim
        dsimp only [post, matchGprList]
        refine Entails.trans ?_ (sepExists_intro _ ysFin)
        exact pure_sepConj_intro_left
          ⟨hPermFin.trans hPerm, sortedBy_of_suffixSorted_le_one (by omega) hExt.1 hExt.2⟩
          (by sep_perm)
      · simp only [decide_eq_false hDone, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (ih (len - 1) _ (by omega))
        refine Entails.trans ?_ (sepExists_intro _ ysFin)
        refine Entails.trans ?_ (sepExists_intro _ (some (Arm64.leBytes128 (pod16ToU128 top))))
        refine pure_sepConj_intro_left ?_ (Entails.refl _)
        exact ⟨by omega, by omega, fun bs hbs => by cases hbs; simp,
          hPermFin.trans hPerm, hHeapFin, hExt.1, hExt.2, rfl⟩
    have hBlk9 : ∀ (ys : List Pod16) (hole : Nat),
        FloydHoleInv lt cur ys len hole → 1 ≤ hole → len ≤ 2 * hole + 1 →
        (∀ x ∈ ys, valid x) →
        (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
          ptsTo (ab 0) .full (Arm64.leBytes128 (pod16ToU128 top)) ∗ cmpMem) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } stdSortHeapPod16Ind_l2 ab rpost rpost (fun o _ => onExit o) 9
          [.int .w64 (BitVec.ofNat 64 len),
           .int .w64 (first + BitVec.ofNat 64 (16 * len)),
           .int .w64 first, .int .w64 compSlot,
           .int .w64 (first + BitVec.ofNat 64 (16 * hole))] := by
      intro ys hole hFInv hHole1 hLeaf hYsVal
      have hYsLen : ys.length = cur.length := hFInv.1
      have hHoleLt : hole < len := hFInv.2.1
      prog_steps_block
      rw [bv64_16_mul_sub_16 first (by omega), bv64_ptr_eq_iff_16 first (by omega) (by omega)]
      by_cases hEqLast : hole = len - 1
      · simp only [decide_eq_true hEqLast, ↓reduceIte]
        subst hEqLast
        prog_steps_block
        step_store_pod16_v128 (len - 1), top
        prog_term
        refine ProofLib.V4.Tactics.wpTerm_br_erased
          (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) ?_
        dsimp only [envGetList, envGet]
        have hFin := floydHoleInv_finish_eq_last hLen2 hFInv
        exact hBlk3 (ys.set (len - 1) top) hFin.1 hFin.2.1 hFin.2.2.1 hFin.2.2.2
      · simp only [decide_eq_false hEqLast, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        step_load_pod16_v128 (len - 1)
        prog_steps_block
        let lastVal : Pod16 := ys[len - 1]'(by omega)
        step_store_pod16_v128 hole, lastVal
        prog_steps_block
        step_store_pod16_v128 (len - 1), top
        prog_steps_block
        rw [bv64_asr4_sub_add16 first (by omega), bv64_slt_ofNat (by omega) (by omega)]
        have hNotLt2 : ¬(hole + 1 < 2) := by omega
        simp only [decide_eq_false hNotLt2, Bool.false_eq_true, ↓reduceIte]
        let ys1 := (ys.set hole lastVal).set (len - 1) top
        have hSU := floydHoleInv_to_siftUp hFInv hLeaf hEqLast
        have hYs1Len : ys1.length = cur.length := by simp [ys1, hYsLen]
        have hYs1Val : ∀ x ∈ ys1, valid x :=
          valid_set (valid_set hYsVal (hYsVal _ (List.getElem_mem _))) (hCurVal _ (List.getElem_mem _))
        have hValidLast : valid lastVal := hYsVal _ (List.getElem_mem _)
        prog_steps_block
        rw [bv64_sub_ofNat_le (by omega) (by omega), bv64_lsr1_ofNat (by omega)]
        let par0 := (hole - 1) / 2
        have hPar0Eq : (hole + 1 - 2) / 2 = par0 := by omega
        rw [hPar0Eq]
        step_load_pod16_lo hole
        prog_steps_block
        step_load_pod16_hi hole
        prog_steps_block
        step_load_pod16_lo par0
        prog_steps_block
        step_load_pod16_hi par0
        prog_ind_call! => r0
        · exact ⟨hYs1Val _ (List.getElem_mem _), hYs1Val _ (List.getElem_mem _)⟩
        · prog_steps_block
          unpack_cmp4 hr0
          rw [bv64_and1_eq0, hr0]
          have hYs1Hole : ys1[hole]'(by omega) = lastVal := hSU.2.2.2
          cases hCmp0 : lt (ys1[par0]'(by omega)) (ys1[hole]'(by omega))
          · simp only [Bool.not_false, ↓reduceIte]
            have hFin := siftUpHoleInv_finish hSU.1 (Or.inr fun p hp hrel => by
              have hpEq : p = par0 := by omega
              subst hpEq
              change lt (ys1[par0]'(by omega)) lastVal = false
              rw [← hYs1Hole]; exact hCmp0)
            have hSetSelf : ys1.set hole lastVal = ys1 := by rw [← hYs1Hole, List.set_getElem_self]
            have hFin' : ys1.Perm cur ∧ IsMaxHeap lt ys1 (len - 1) := by
              rw [← hSetSelf]; exact hFin
            exact hBlk3 ys1 hFin'.1 hFin'.2 hSU.2.1 hSU.2.2.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            step_load_pod16_lo hole
            prog_steps_block
            step_load_pod16_hi hole
            prog_term
            refine ProofLib.V4.Tactics.wpTerm_br_erased
              (A := progArch arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)) ?_
            dsimp only [envGetList, envGet]
            refine Entails.trans ?_ (sortHeap_siftUp_wp entry lt hord valid cmpMem dqComp cmpFn
              cmpStack first compSlot cur len top lastVal ab post hLen2 (by omega)
              hValidLast (by omega) hBlk3 hole _)
            refine Entails.trans ?_ (sepExists_intro _ ys1)
            refine pure_sepConj_intro_left ?_ (Entails.refl _)
            exact ⟨by omega, hSU.1, hSU.2.1, fun _ => hSU.2.2.1,
              fun _ => by rw [← hYs1Hole]; exact hCmp0, hYs1Val,
              by simp [ys1, hYs1Hole, par0, bv64_shl4_eq_16_mul]⟩
    refine Entails.trans ?_ (sortHeap_floyd_wp entry lt hord valid cmpMem dqComp cmpFn cmpStack
      first compSlot cur len top ab post hLen2 (by omega) (by omega) hBlk9 (len - 0) _)
    refine Entails.trans ?_ (sepExists_intro _ cur)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    exact ⟨rfl, floydHoleInv_init (by omega) (by omega) hHeap, by omega, hCurVal, by simp⟩
  cases optBs with
  | none =>
    dsimp only
    prog_steps_block
    step_load_pod16_v128 0
    prog_steps_block
    rw [bv64_sub_ofNat_le (by omega) (by omega), bv64_lsr1_ofNat (by omega)]
    exact Entails.trans (by sep_perm) hAfterStore
  | some bsSpill =>
    have hBs16 : bsSpill.length = 16 := hBsLen bsSpill rfl
    dsimp only
    prog_steps_block
    step_load_pod16_v128 0
    prog_steps_block
    rw [bv64_sub_ofNat_le (by omega) (by omega), bv64_lsr1_ofNat (by omega)]
    exact Entails.trans (by sep_perm) hAfterStore

private theorem sortHeap_wp
    {onExit : ProcessOutcome → Prop} (entry : BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat)
    (first compSlot : BitVec 64) (xs : List Pod16)
    (hHeap : IsMaxHeap lt xs xs.length)
    (hValid : ∀ x ∈ xs, valid x)
    (hBound : 16 * xs.length ≤ 2 ^ 48) :
    let ext := (Arm64EnvCtx.empty (fun _ => entry) stdSortHeapPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
    let post : List Val → SepProp := fun rets =>
      matchGprList 0 rets (fun _ =>
        ∃ₛ xs' : List Pod16,
          ⌜xs'.Perm xs ∧ SortedBy lt xs'⌝ ∗
          ptsTo first .full (pod16ListBytes xs') ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)
    (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpProgCall arm64V4Arch .erased sortHeapProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * xs.length)),
             .int .w64 compSlot] post := by
  intro ext post
  prog_inline
  intro ab _
  prog_steps_block
  have hDiff : first + BitVec.ofNat 64 (16 * xs.length) - first = BitVec.ofNat 64 (16 * xs.length) := by
    bv_omega
  rw [hDiff, bv64_asr4_16_mul xs.length (by omega), bv64_slt_ofNat (by omega) (by omega)]
  by_cases hLen2 : xs.length < 2
  · simp only [decide_eq_true hLen2, ↓reduceIte]
    prog_steps_block
    prog_reclaim
    dsimp only [post, matchGprList]
    refine Entails.trans ?_ (sepExists_intro _ xs)
    exact pure_sepConj_intro_left ⟨List.Perm.refl xs, sortedBy_of_len_le_one (by omega)⟩ (by sep_perm)
  · simp only [decide_eq_false hLen2, Bool.false_eq_true, ↓reduceIte]
    prog_alloca_split (ab 0) into [16]
    refine Entails.trans (Q := ⌜(ab 0).toNat + ({ size := 16, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 16 ∗ (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hAb => ?_
    refine Entails.trans (Q := ptsTo first .full (pod16ListBytes xs) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ ptsToUninit (ab 0) 16 ∗ cmpMem) (by sep_perm) ?_
    prog_steps_block
    refine Entails.trans ?_ (sortHeap_outer_wp entry lt hord valid cmpMem dqComp cmpFn cmpStack
      first compSlot xs ab hValid hBound hAb xs.length _)
    refine Entails.trans ?_ (sepExists_intro _ xs)
    refine Entails.trans ?_ (sepExists_intro _ none)
    refine pure_sepConj_intro_left ?_ (Entails.refl _)
    exact ⟨by omega, Nat.le_refl _, (fun _ h => by cases h), List.Perm.refl xs, hHeap,
      fun i j hi hj hle hij => by omega, fun i j hi hj hilt hge => by omega, rfl⟩

private theorem sortHeap_lower_l2
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (cmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdSortHeapPod16IndCanonAtom pl)
    (hInd : ∀ targetPc spec, envCtx.callsInd targetPc 1 spec →
      ctx ⊢ FnSpecAt onExit targetPc
        (V4CallSpec.toCallSpec (CallSig.c 4 1 cmpStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdSortHeapPod16IndCanonAtom.id) ctx envCtx
      stdSortHeapPod16Ind_cc (112 + cmpStack) .sysv stdSortHeapPod16Ind_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded stdSortHeapPod16IndCanonAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl)
  have hAllInd : ∀ d ∈ stdSortHeapPod16Ind_hints.indCalls,
      d.ccId = 1 ∧ d.flavor = .sysv ∧ d.isTail = false := by decide
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdSortHeapPod16IndCanonAtom.id)
      ctx envCtx stdSortHeapPod16Ind_cc (112 + cmpStack) .sysv stdSortHeapPod16Ind_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit stdSortHeapPod16IndCanonAtom pl ctx
      stdSortHeapPod16Ind_ccTable stdSortHeapPod16Ind_cc stdSortHeapPod16Ind_hints
      stdSortHeapPod16Ind_l1 envCtx cmpStack (fun _ => 0)
      (by decide)
      (fun l hl => by simpa [stdSortHeapPod16Ind_cc] using hl)
      hCode hVen stdSortHeapPod16Ind_atom_ok stdSortHeapPod16Ind_no_tpidr
      (by intro _ h; cases h)
      (by intro _ _ _ _ h; cases h)
      (hIndCalls := fun desc calleeCc targetPc spec hMem hCc hCallInd => by
        rcases hAllInd desc hMem with ⟨hCcId, hFlav, hTail⟩
        rw [hCcId] at hCc hCallInd
        rw [hFlav, hTail]
        have hCcEq : calleeCc = aapcs64CallConv 4 1 0 0 false := by
          have : stdSortHeapPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
          rw [this] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        exact ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, Nat.le_refl _,
          rfl, hInd targetPc spec hCallInd⟩)).forget
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines
    (fnHi := stdSortHeapPod16Ind_l2) (fnLo := stdSortHeapPod16Ind_l1) (ctxRef := emp)
    (hAlloc := rfl) (hCtx := by ipm enter as [_]; ipm frame!)
    (hRef := L2.raiseFn_refines_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      stdSortHeapPod16Ind_l1 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h))
    hL1

public section

/-- Placement-generic `FnSpecAt` contract for LLVM 22 `libc++`
    `std::__1::__sort_heap<..., bool (*&)(T, T), T*>` on 16-byte POD structs. -/
theorem libcxx_std_sort_heap_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSortHeapPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack) := by
  have hM : real.bytes = stdSortHeapPod16IndCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdSortHeapPod16IndAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdSortHeapPod16IndId real.id) id
  have hCanonId : stdSortHeapPod16IndCanonAtom.id = canonStdSortHeapPod16IndId := rfl
  have hCanonRel : stdSortHeapPod16IndCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdSortHeapPod16IndCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdSortHeapPod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdSortHeapPod16IndId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (fun _ => pl.atomAddr real.id) stdSortHeapPod16Ind_ccTable).withCallInd
      cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
  have hExt : Arm64ExtSound onExit ctx ext (fun _ => 112 + cmpStack) .sysv :=
    fun _ _ _ _ _ h => False.elim h
  have hCmpV4 := fnSpecAt_toCallSpec_pod16IndCmp (ccId := 1) (Nat.le_refl cmpStack) hCmp
  have hCc0 : stdSortHeapPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 0) (fn := stdSortHeapPod16Ind_l2)
    hExt hCc0 rfl (Nat.le_refl _) ?_ ?_
  · intro envCtx _ hInd _ _
    have hLow := sortHeap_lower_l2 envCtx cmpStack hCodeCanon (fun targetPc spec hC => by
      rw [hInd] at hC
      rcases hC with ⟨rfl, _, rfl⟩ | hOld
      · exact hCmpV4
      · cases hOld)
    rw [hAddr] at hLow
    exact hLow
  · intro args
    dsimp only [V4CallSpec.ofCallSpecExact, stdSortHeapPod16IndSpec, CallSpec.fn3_void,
      Bridges.mkV4GprSpec]
    refine v4Pre_fn3_elim (fun first last compSlot hEq => ?_)
    subst hEq
    dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    refine pure_sepConj_elim_left fun ⟨hLast, hHeap, hValid⟩ => ?_
    subst hLast
    refine Entails.trans (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_ ?_
    · ipm enter as [hArr, hComp, hCmpM]
      ipm have [hB, hArr'] consuming hArr by ptsTo_pod16List_len_bound first .full xs
      ipm frame!
    · refine pure_sepConj_elim_left fun hBound => ?_
      exact sortHeap_wp (pl.atomAddr real.id) lt hord valid cmpMem dqComp cmpFn cmpStack
        first compSlot xs hHeap hValid hBound

/-- ABI-level correctness (`AbiCallOk`) of LLVM 22 `libc++`
    `std::__1::__sort_heap<..., bool (*&)(T, T), T*>` on 16-byte POD structs. -/
theorem libcxx_std_sort_heap_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (lt : Pod16 → Pod16 → Bool) (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSortHeapPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn xs cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort_heap_pod16_ind_fnSpecAt lt hord valid cmpMem dqComp cmpFn xs cmpStack
      hMatch hCode hCmp)

end

end VerifiedLibraries.Libcxx.Sort
