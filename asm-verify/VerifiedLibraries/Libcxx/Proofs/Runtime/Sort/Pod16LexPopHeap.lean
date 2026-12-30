/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs

import ProofLib.Core.BV.Solve
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort

/-!
# ProofLib V1 Symbolic-Execution Verification of `std::__1::__pop_heap` (16-Byte Lexicographical Slice Family)

Proves functional correctness (`FnSpecAt` and `AbiCallOk`) of LLVM 22 `libc++`'s
`std::__1::__pop_heap<..., __less<void, void>&, Slice16*>` (`131` insns, `0` relocs, `0` calls,
shrink-wrapped `str q0, [sp, #-0x10]!` frame allocation) directly via `AbiCallOk.of_exact_stack`
and `ProofLib.SymExec.Stepper` (`sym_*`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Pure.Introsort

/-! ## 1. Pure Floyd `pop_heap`, `SliceBytesReader`, & Bitvector Helpers -/

/-- Floyd bottom-up `pop_heap` downward-pass hole invariant on `xs[0..xs.length)`:
    `xs₀` is the initial max-heap (with root `xs₀[0]`). Each step promotes the larger child
    into `hole`, pushing `hole` from `0` down to a leaf. -/
private def FloydPopInv {α : Type} (lt : α → α → Bool) (xs₀ xs : List α) (hole : Nat) : Prop :=
  xs.length = xs₀.length ∧
  hole < xs.length ∧
  (∀ h0 : 0 < xs₀.length, (xs.set hole (xs₀[0]'h0)).Perm xs₀) ∧
  (∀ p c (hp : p < xs.length) (hc : c < xs.length),
    p ≠ hole → c ≠ hole → (c = 2 * p + 1 ∨ c = 2 * p + 2) →
    lt xs[p] xs[c] = false) ∧
  (∀ p (hp : p < xs.length),
    (hole = 2 * p + 1 ∨ hole = 2 * p + 2) →
    ∀ c (hc : c < xs.length), (c = 2 * hole + 1 ∨ c = 2 * hole + 2) →
      lt xs[p] xs[c] = false)

private theorem floydPopInv_init {α : Type} {lt : α → α → Bool} {xs₀ : List α}
    (hlen2 : 2 ≤ xs₀.length) (hheap : IsMaxHeap lt xs₀ xs₀.length) :
    FloydPopInv lt xs₀ xs₀ 0 := by
  refine ⟨rfl, by omega, ?_, ?_, ?_⟩
  · intro h0
    simp [List.set_getElem_self]
  · intro p c hp hc _ _ hch
    exact hheap p c hp hc (Nat.zero_le p) hc hch
  · intro p _ hch; omega

private theorem floydPopInv_step {α : Type} {lt : α → α → Bool}
    {xs₀ xs : List α} {hole child : Nat}
    (hinv : FloydPopInv lt xs₀ xs hole)
    (hcn : child < xs.length)
    (hch : child = 2 * hole + 1 ∨ child = 2 * hole + 2)
    (hmax : ∀ sib (hsib : sib < xs.length),
      (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) →
      lt (xs[child]'hcn) xs[sib] = false) :
    FloydPopInv lt xs₀ (xs.set hole (xs[child]'hcn)) child := by
  rcases hinv with ⟨hlen, hhl, hperm, hedges, hpar⟩
  have hne_hc : hole ≠ child := by omega
  refine ⟨by simp [hlen], by simp [hcn], ?_, ?_, ?_⟩
  · intro h0
    have hset : (xs.set hole (xs[child]'hcn)).set child (xs₀[0]'h0) =
        listSwap (xs.set hole (xs₀[0]'h0)) hole child := by
      apply List.ext_getElem (by simp [listSwap_length])
      intro k hk1 _
      have hk : k < xs.length := by simpa using hk1
      by_cases hkh : k = hole
      · subst k
        rw [listSwap_getElem_left _ (by simp [hhl]) (by simp [hcn])]
        simp [List.getElem_set_ne (Ne.symm hne_hc), List.getElem_set_ne hne_hc]
      · by_cases hkc : k = child
        · subst k
          rw [listSwap_getElem_right _ (by simp [hhl]) (by simp [hcn])]
          simp
        · rw [listSwap_getElem_other _ (by simp [hhl]) (by simp [hcn]) (by simp [hk]) hkh hkc]
          simp [List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkc)]
    rw [hset]
    exact (listSwap_perm _ _ _).trans (hperm h0)
  · intro p c hp hc hpc hcc hpc_ch
    have hp' : p < xs.length := by simpa using hp
    have hc' : c < xs.length := by simpa using hc
    by_cases hph : p = hole
    · subst p
      simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
      exact hmax c hc' hpc_ch
    · by_cases hch' : c = hole
      · subst c
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hph)]
        exact hpar p hp' hpc_ch child hcn hch
      · simp only [List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch')]
        exact hedges p c hp' hc' hph hch' hpc_ch
  · intro p hp hpc_ch c hc hcc_ch
    have hpeq : p = hole := by omega
    subst p
    have hc' : c < xs.length := by simpa using hc
    simp only [List.getElem_set_self, List.getElem_set_ne (by omega : hole ≠ c)]
    exact hedges child c hcn hc' (by omega) (by omega) hcc_ch

private theorem floydPopInv_leaf_at_end {α : Type} {lt : α → α → Bool}
    {xs₀ xs : List α} (hlen2 : 2 ≤ xs₀.length)
    (hinv : FloydPopInv lt xs₀ xs (xs₀.length - 1)) :
    let ys := xs.set (xs₀.length - 1) (xs₀[0]'(by omega))
    ys.Perm xs₀ ∧ IsMaxHeap lt ys (ys.length - 1) ∧
      ∀ (h0 : 0 < xs₀.length) (hl : ys.length - 1 < ys.length),
        ys[ys.length - 1]'hl = xs₀[0]'h0 := by
  rcases hinv with ⟨hlen, hhl, hperm, hedges, _⟩
  intro ys
  refine ⟨hperm (by omega), ?_, ?_⟩
  · intro p c hp hc _ hc_l hch
    have hp' : p < xs.length := by simpa [ys] using hp
    have hc' : c < xs.length := by simpa [ys] using hc
    have hlen_ys : ys.length = xs₀.length := by simp [ys, hlen]
    simp only [ys, List.getElem_set_ne (by omega : xs₀.length - 1 ≠ p),
      List.getElem_set_ne (by omega : xs₀.length - 1 ≠ c)]
    exact hedges p c hp' hc' (by omega) (by omega) hch
  · intro h0 hl
    have hidx : ys.length - 1 = xs₀.length - 1 := by simp [ys, hlen]
    simp only [ys, hidx, List.getElem_set_self]

private theorem floydPopInv_leaf_lt_end {α : Type} {lt : α → α → Bool}
    {xs₀ xs : List α} {hole : Nat}
    (hlen2 : 2 ≤ xs₀.length) (hhl : hole < xs₀.length - 1) (hleaf : xs₀.length ≤ 2 * hole + 1)
    (hinv : FloydPopInv lt xs₀ xs hole) :
    let v := xs[xs₀.length - 1]'(by have := hinv.1; omega)
    let ys := (xs.set hole v).set (xs₀.length - 1) (xs₀[0]'(by omega))
    ys.Perm xs₀ ∧
      ys[xs₀.length - 1]'(by simp [ys, hinv.1]; omega) = xs₀[0]'(by omega) ∧
      SiftUpHoleInv lt ys ys (xs₀.length - 1) hole v := by
  rcases hinv with ⟨hlen, _, hperm, hedges, _⟩
  intro v ys
  have hhole_lt : hole < xs.length := by omega
  have hlast_lt : xs₀.length - 1 < xs.length := by omega
  have hys_swap : ys = listSwap (xs.set hole (xs₀[0]'(by omega))) hole (xs₀.length - 1) := by
    apply List.ext_getElem (by simp [ys, listSwap_length])
    intro k hk1 _
    have hk : k < xs.length := by simpa [ys] using hk1
    by_cases hkh : k = hole
    · subst k
      rw [listSwap_getElem_left _ (by simp [hhole_lt]) (by simp [hlast_lt])]
      simp [ys, v, List.getElem_set_ne (by omega : xs₀.length - 1 ≠ hole),
        List.getElem_set_ne (by omega : hole ≠ xs₀.length - 1)]
    · by_cases hkl : k = xs₀.length - 1
      · subst k
        rw [listSwap_getElem_right _ (by simp [hhole_lt]) (by simp [hlast_lt])]
        simp [ys]
      · rw [listSwap_getElem_other _ (by simp [hhole_lt]) (by simp [hlast_lt]) (by simp [hk]) hkh hkl]
        simp [ys, List.getElem_set_ne (Ne.symm hkh), List.getElem_set_ne (Ne.symm hkl)]
  have hys_perm : ys.Perm xs₀ := by
    rw [hys_swap]
    exact (listSwap_perm _ _ _).trans (hperm (by omega))
  have hys_last : ys[xs₀.length - 1]'(by simp [ys, hlen]; omega) = xs₀[0]'(by omega) := by
    simp [ys]
  refine ⟨hys_perm, hys_last, ?_⟩
  refine ⟨rfl, hhl, by simp [ys, hlen], ?_, ?_, ?_⟩
  · have hself : ys.set hole v = ys := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hkh : k = hole
      · subst k; simp [ys, List.getElem_set_ne (by omega : xs₀.length - 1 ≠ hole)]
      · simp [List.getElem_set_ne (Ne.symm hkh)]
    rw [hself]
  · intro p c hp hc hc_l hph hch hpc
    have hp' : p < xs.length := by simpa [ys] using hp
    have hc' : c < xs.length := by simpa [ys] using hc
    simp only [ys, List.getElem_set_ne (by omega : xs₀.length - 1 ≠ p),
      List.getElem_set_ne (by omega : xs₀.length - 1 ≠ c),
      List.getElem_set_ne (Ne.symm hph), List.getElem_set_ne (Ne.symm hch)]
    exact hedges p c hp' hc' hph hch hpc
  · intro c _ hc_l hch; omega

private theorem siftUp_finish_pop {α : Type} {lt : α → α → Bool}
    {xs₀ ys cur : List α} {hole : Nat} {v : α}
    (hlen2 : 2 ≤ xs₀.length)
    (hys_perm : ys.Perm xs₀)
    (hinv : SiftUpHoleInv lt ys cur (xs₀.length - 1) hole v)
    (hcur_last : cur[xs₀.length - 1]'(by have := hys_perm.length_eq; have := hinv.1; omega) =
      xs₀[0]'(by omega))
    (hstop : hole = 0 ∨
      ∀ p (hp : p < cur.length), (hole = 2 * p + 1 ∨ hole = 2 * p + 2) → lt cur[p] v = false) :
    let zs := cur.set hole v
    zs.Perm xs₀ ∧ IsMaxHeap lt zs (zs.length - 1) ∧
      ∀ (h0 : 0 < xs₀.length) (hl : zs.length - 1 < zs.length),
        zs[zs.length - 1]'hl = xs₀[0]'h0 := by
  intro zs
  have hys_len : ys.length = xs₀.length := hys_perm.length_eq
  have hcur_len : cur.length = xs₀.length := hinv.1.trans hys_len
  have hhole_lt : hole < xs₀.length - 1 := hinv.2.1
  have hfin := siftUpHoleInv_finish hinv hstop
  refine ⟨hfin.1.trans hys_perm, ?_, ?_⟩
  · simpa [zs, hcur_len] using hfin.2
  · intro h0 hl
    have hidx : zs.length - 1 = xs₀.length - 1 := by simp [zs, hcur_len]
    have hne : hole ≠ xs₀.length - 1 := by omega
    simp only [zs, hidx, List.getElem_set_ne hne]
    exact hcur_last

private theorem valid_set {α : Type} {P : α → Prop} {xs : List α} {i : Nat} {v : α}
    (hxs : ∀ x ∈ xs, P x) (hv : P v) : ∀ x ∈ xs.set i v, P x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < xs.length := by simpa using hk
  by_cases hki : k = i
  · subst k; simp [hv]
  · simp [List.getElem_set_ne (Ne.symm hki), hxs _ (List.getElem_mem hk')]

private theorem lexLt_of_lenA_zero {r : SliceBytesReader} {a b : Pod16}
    (ha : r.valid a) (hb : r.valid b) (h0 : a.2 = 0#64) :
    r.lexLt a b = decide (b.2 ≠ 0#64) := by
  have hLenA : (r.bytesOf a).length ≤ 0 := by rw [r.len_eq a ha, h0]; simp
  have h := bytesLt_drop_eq_left_done (r.bytesOf a) (r.bytesOf b) 0 hLenA
  simp only [List.drop_zero] at h
  rw [SliceBytesReader.lexLt, h, r.len_eq b hb]
  by_cases hb0 : b.2 = 0#64
  · simp [hb0]
  · have hpos : 0 < b.2.toNat := by
      have : b.2.toNat ≠ 0 := fun hz => hb0 (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    simp [hb0, hpos]

private theorem lexLt_of_lenB_zero {r : SliceBytesReader} {a b : Pod16}
    (hb : r.valid b) (h0 : b.2 = 0#64) :
    r.lexLt a b = false := by
  have hLenB : (r.bytesOf b).length ≤ 0 := by rw [r.len_eq b hb, h0]; simp
  simpa [SliceBytesReader.lexLt] using
    bytesLt_drop_eq_right_done (r.bytesOf a) (r.bytesOf b) 0 hLenB

private theorem bytesLt_drop_step_lt {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hLt : (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
      (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)) :
    r.lexLt a b = true := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA)
    (by rw [r.len_eq b hb]; exact hiB)]
  simp [hLt]

private theorem bytesLt_drop_step_gt {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hGt : (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB) <
      (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA)) :
    r.lexLt a b = false := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA)
    (by rw [r.len_eq b hb]; exact hiB)]
  have hNotLt : ¬ ((r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
      (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)) := by bv_omega
  simp [hNotLt, hGt]

private theorem bytesLt_drop_step_eq {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hiA : i < a.2.toNat) (hiB : i < b.2.toNat)
    (hInv : bytesLt ((r.bytesOf a).drop i) ((r.bytesOf b).drop i) = r.lexLt a b)
    (hNotLt : ¬ ((r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA) <
      (r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB)))
    (hNotGt : ¬ ((r.bytesOf b)[i]'(by rw [r.len_eq b hb]; exact hiB) <
      (r.bytesOf a)[i]'(by rw [r.len_eq a ha]; exact hiA))) :
    bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b := by
  rw [← hInv, bytesLt_drop_succ _ _ i (by rw [r.len_eq a ha]; exact hiA)
    (by rw [r.len_eq b hb]; exact hiB)]
  simp [hNotLt, hNotGt]

private theorem bytesLt_drop_done_left {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (ha : r.valid a) (hb : r.valid b) (hEndA : a.2.toNat ≤ i + 1)
    (hInv : bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b) :
    r.lexLt a b = decide (i + 1 < b.2.toNat) := by
  rw [← hInv, bytesLt_drop_eq_left_done _ _ (i + 1) (by rw [r.len_eq a ha]; exact hEndA),
    r.len_eq b hb]

private theorem bytesLt_drop_done_right {r : SliceBytesReader} {a b : Pod16} {i : Nat}
    (hb : r.valid b) (hEndB : b.2.toNat ≤ i + 1)
    (hInv : bytesLt ((r.bytesOf a).drop (i + 1)) ((r.bytesOf b).drop (i + 1)) = r.lexLt a b) :
    r.lexLt a b = false := by
  rw [← hInv, bytesLt_drop_eq_right_done _ _ (i + 1) (by rw [r.len_eq b hb]; exact hEndB)]

/-! ## 2. Separation-Logic Helpers for `Reaches` -/

private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hent : P ⊢ P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  Reaches.conseq hent (fun _ => Entails.refl _) h

private theorem reaches_focus_pod16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (xs[i]'hi)) ∗
       (∀ₛ v : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) -∗
          ptsTo first .full (pod16ListBytes (xs.set i v))) ∗ R) post) :
    Reaches onExit pc (ptsTo first .full (pod16ListBytes xs) ∗ R) post := by
  refine reaches_of_entails ?_ h
  refine Entails.trans (sepConj_mono (pod16Array_focus_elem first .full xs i hi hBound) (Entails.refl R)) ?_
  sep_perm

private theorem reaches_unfocus_pod16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {v : Pod16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsTo first .full (pod16ListBytes (xs.set i v)) ∗ R) post) :
    Reaches onExit pc
      (ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) ∗
       (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
          ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R) post := by
  refine reaches_of_entails ?_ h
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) ∗
     (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
        ptsTo first .full (pod16ListBytes (xs.set i w)))) ∗ R) ?_
  refine sepConj_mono ?_ (Entails.refl R)
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepForall_elim _ v)) ?_
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

private theorem reaches_unfocus_pod16_same {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} (hi : i < xs.length)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsTo first .full (pod16ListBytes xs) ∗ R) post) :
    Reaches onExit pc
      (ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (xs[i]'hi)) ∗
       (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
          ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R) post := by
  refine reaches_unfocus_pod16 ?_
  simpa [List.set_getElem_self] using h

private theorem reaches_focus_pod16_adj {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hi2 : i + 1 < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2 ∗
       ((ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2) -∗
          ptsTo first .full (pod16ListBytes xs)) ∗ R) post) :
    Reaches onExit pc (ptsTo first .full (pod16ListBytes xs) ∗ R) post := by
  have hi : i < xs.length := by omega
  have hSplit1 := pod16Array_split3 first .full xs i hi hBound
  have hDrop : xs.drop (i + 1) = (xs[i + 1]'hi2) :: xs.drop (i + 2) :=
    List.drop_eq_getElem_cons hi2
  have hLenRest : (pod16ListBytes (xs.drop (i + 2))).length = 16 * (xs.length - (i + 2)) := by
    rw [pod16ListBytes_length, List.length_drop]
  have hSplit2 :
      ptsTo (first + BitVec.ofNat 64 (16 * (i + 1))) .full (pod16ListBytes (xs.drop (i + 1))) =
        ptsTo (first + BitVec.ofNat 64 (16 * (i + 1))) .full (pod16Bytes (xs[i + 1]'hi2)) ∗
        ptsTo (first + BitVec.ofNat 64 (16 * (i + 1)) + 16#64) .full
          (pod16ListBytes (xs.drop (i + 2))) := by
    rw [hDrop, pod16ListBytes_cons, ptsTo_append (by rw [pod16Bytes_length, hLenRest]; omega),
      pod16Bytes_length]
  refine reaches_of_entails ?_ h
  rw [hSplit1, hSplit2, ptsToPod16_eq_pair64, ptsToPod16_eq_pair64]
  have hFocus : ∀ (B1 A1 A2 A3 A4 B2 : SepProp),
      ((B1 ∗ (A1 ∗ A2) ∗ (A3 ∗ A4) ∗ B2) ∗ R) ⊢
        (A1 ∗ A2 ∗ A3 ∗ A4 ∗ ((A1 ∗ A2 ∗ A3 ∗ A4) -∗ (B1 ∗ (A1 ∗ A2) ∗ (A3 ∗ A4) ∗ B2)) ∗ R) := by
    intro B1 A1 A2 A3 A4 B2
    refine Entails.trans (by sep_perm : _ ⊢ A1 ∗ A2 ∗ A3 ∗ A4 ∗ (B1 ∗ B2) ∗ R) ?_
    refine sepConj_mono_right A1 (sepConj_mono_right A2 (sepConj_mono_right A3
      (sepConj_mono_right A4 (sepConj_mono_left R (sepImp_intro (by sep_perm))))))
  exact hFocus _ _ _ _ _ _

private theorem reaches_unfocus_pod16_adj {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} (hi2 : i + 1 < xs.length)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsTo first .full (pod16ListBytes xs) ∗ R) post) :
    Reaches onExit pc
      (ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2 ∗
       ((ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
         ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2) -∗
          ptsTo first .full (pod16ListBytes xs)) ∗ R) post := by
  refine reaches_of_entails ?_ h
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
      ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
      ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
      ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2) ∗
     ((ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'(by omega)).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'(by omega)).2 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1))) .full (xs[i + 1]'hi2).1 ∗
       ptsToU64 (first + BitVec.ofNat 64 (16 * (i + 1)) + 8#64) .full (xs[i + 1]'hi2).2) -∗
        ptsTo first .full (pod16ListBytes xs))) ∗ R) ?_
  refine sepConj_mono ?_ (Entails.refl R)
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

private theorem reaches_focus_reader_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {reader : SliceBytesReader} {s : Pod16} {i : Nat} (hi : i < s.2.toNat) (hv : reader.valid s)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ dq : Dfrac,
      Reaches onExit pc
        (ptsTo (s.1 + BitVec.ofNat 64 i) dq [(reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)] ∗
         (ptsTo (s.1 + BitVec.ofNat 64 i) dq [(reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)] -∗
            reader.mem) ∗ R) post) :
    Reaches onExit pc (reader.mem ∗ R) post := by
  obtain ⟨dq, hread⟩ := reader.byte_read s i hi hv
  refine reaches_of_entails ?_ (h dq)
  refine Entails.trans (sepConj_mono hread (Entails.refl R)) ?_
  sep_perm

private theorem reaches_unfocus_reader_byte {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {reader : SliceBytesReader} {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (reader.mem ∗ R) post) :
    Reaches onExit pc
      (ptsTo addr dq [b] ∗ (ptsTo addr dq [b] -∗ reader.mem) ∗ R) post := by
  refine reaches_of_entails ?_ h
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo addr dq [b] ∗ (ptsTo addr dq [b] -∗ reader.mem)) ∗ R) ?_
  refine sepConj_mono ?_ (Entails.refl R)
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

private theorem reaches_focus_reader_byte_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {reader : SliceBytesReader} {s : Pod16} {i : Nat} (hi : i < s.2.toNat) (hv : reader.valid s)
    {post : BitVec 64 → SepProp}
    (h : ∀ dq : Dfrac,
      Reaches onExit pc
        (ctx ∗ regsOwn rb ∗
          ptsTo (s.1 + BitVec.ofNat 64 i) dq [(reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)] ∗
          ((ptsTo (s.1 + BitVec.ofNat 64 i) dq [(reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)] -∗
              reader.mem) ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ reader.mem ∗ R) post := by
  obtain ⟨dq, hread⟩ := reader.byte_read s i hi hv
  refine reaches_of_entails ?_ (h dq)
  refine Entails.trans (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb))
    (sepConj_mono hread (Entails.refl R)))) ?_
  sep_perm

private theorem reaches_unfocus_reader_byte_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {reader : SliceBytesReader} {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8}
    {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ reader.mem ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo addr dq [b] ∗ ((ptsTo addr dq [b] -∗ reader.mem) ∗ R)) post := by
  refine reaches_of_entails ?_ h
  refine sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo addr dq [b] ∗ (ptsTo addr dq [b] -∗ reader.mem)) ∗ R) ?_
  refine sepConj_mono ?_ (Entails.refl R)
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

private theorem reaches_focus_pod16_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {post : BitVec 64 → SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (xs[i]'hi)) ∗
        ((∀ₛ v : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) -∗
            ptsTo first .full (pod16ListBytes (xs.set i v))) ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post := by
  refine reaches_of_entails ?_ h
  refine Entails.trans (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb))
    (sepConj_mono (pod16Array_focus_elem first .full xs i hi hBound) (Entails.refl R)))) ?_
  sep_perm

private theorem reaches_unfocus_pod16_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {v : Pod16} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes (xs.set i v)) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) ∗
        ((∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
            ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post := by
  refine reaches_of_entails ?_ h
  refine sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes v) ∗
     (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
        ptsTo first .full (pod16ListBytes (xs.set i w)))) ∗ R) ?_
  refine sepConj_mono ?_ (Entails.refl R)
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepForall_elim _ v)) ?_
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

private theorem reaches_unfocus_pod16_mid_same {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} (hi : i < xs.length) {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes (xs[i]'hi)) ∗
        ((∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
            ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post := by
  refine reaches_unfocus_pod16_mid ?_
  simpa [List.set_getElem_self] using h

private theorem reaches_swap34 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A B R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ B ∗ A ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ A ∗ B ∗ R) post :=
  reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) (by sep_perm))) h

private theorem reaches_rot345 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A B C : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ C ∗ A ∗ B) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ A ∗ B ∗ C) post :=
  reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) (by sep_perm))) h

private theorem reaches_rot345_inv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A B C : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ B ∗ C ∗ A) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ A ∗ B ∗ C) post :=
  reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) (by sep_perm))) h

private theorem reaches_focus_pod16_u64_hi_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {post : BitVec 64 → SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ∗
        (ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
          (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
              ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post := by
  refine reaches_focus_pod16_mid hi hBound ?_
  rw [ptsToPod16_eq_pair64]
  exact reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) (by sep_perm))) h

private theorem reaches_unfocus_pod16_u64_hi_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} (hi : i < xs.length) {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ∗
        (ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
          (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
              ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post := by
  refine reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb))
      (by rw [ptsToPod16_eq_pair64]; sep_perm)))
    (reaches_unfocus_pod16_mid_same hi h)

private theorem reaches_focus_pod16_u64_lo_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} {post : BitVec 64 → SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (h : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
        (ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ∗
          (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
              ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post := by
  refine reaches_focus_pod16_mid hi hBound ?_
  rw [ptsToPod16_eq_pair64]
  exact reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb)) (by sep_perm))) h

private theorem reaches_unfocus_pod16_u64_lo_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs}
    {first : BitVec 64} {xs : List Pod16} {i : Nat} (hi : i < xs.length) {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo first .full (pod16ListBytes xs) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (first + BitVec.ofNat 64 (16 * i)) .full (xs[i]'hi).1 ∗
        (ptsToU64 (first + BitVec.ofNat 64 (16 * i) + 8#64) .full (xs[i]'hi).2 ∗
          (∀ₛ w : Pod16, ptsTo (first + BitVec.ofNat 64 (16 * i)) .full (pod16Bytes w) -∗
              ptsTo first .full (pod16ListBytes (xs.set i w))) ∗ R)) post := by
  refine reaches_of_entails
    (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl (regsOwn rb))
      (by rw [ptsToPod16_eq_pair64]; sep_perm)))
    (reaches_unfocus_pod16_mid_same hi h)

/-! ## 3. Epilogue & Postcondition Helpers (`+0x1fc`, `+0x200`, `+0x204`) -/

/-- Callee-saved registers, link register, and frame-adjusted stack pointer invariant
    maintained throughout the body of `std::__1::__pop_heap` (`+0x18 .. +0x204`). -/
private def PopCsOk (rb0 rb : MachineRegs) : Prop :=
  rb.x19 = rb0.x19 ∧ rb.x20 = rb0.x20 ∧ rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧
  rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧
  rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧
  rb.sp = rb0.sp - 16#64 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem popCsOk_to_calleeSaved {rb0 rb : MachineRegs} (h : PopCsOk rb0 rb) :
    CalleeSavedPreservedFor .sysv rb0 { rb with sp := rb.sp + 16#64 } := by
  rcases h with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  exact {
    x19_eq := h19, x20_eq := h20, x21_eq := h21, x22_eq := h22,
    x23_eq := h23, x24_eq := h24, x25_eq := h25, x26_eq := h26,
    x27_eq := h27, x28_eq := h28, x29_eq := h29,
    sp_eq := by rw [hsp]; bv_omega,
    d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11,
    d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15
  }

private def popHeapPost (reader : SliceBytesReader) (xs₀ : List Pod16)
    (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
      (stdPopHeapPod16LexSpec reader xs₀).toAbiSpec.post rb0 rb'

private theorem epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ xs' : List Pod16)
    (rb0 rb : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hRootLen : rootBs.length = 16)
    (hCs : PopCsOk rb0 rb)
    (hPerm : xs'.Perm xs₀)
    (hHeap' : IsMaxHeap reader.lexLt xs' (xs'.length - 1))
    (hLast : ∀ (h0 : 0 < xs₀.length) (hl : xs'.length - 1 < xs'.length),
      xs'[xs'.length - 1]'hl = xs₀[0]'h0) :
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x204#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb0.sp - 16#64) .full rootBs ∗
        ptsTo rb0.x0 .full (pod16ListBytes xs') ∗ reader.mem)
      (popHeapPost reader xs₀ rb0) := by
  sym_steps 2
  change Reaches onExit rb.x30
    (ctx ∗ regsOwn { rb with sp := rb.sp + 16#64 } ∗
      ptsTo (rb0.sp - 16#64) .full rootBs ∗
      ptsTo rb0.x0 .full (pod16ListBytes xs') ∗ reader.mem)
    (popHeapPost reader xs₀ rb0)
  have hUninit : ptsTo (rb0.sp - 16#64) .full rootBs ⊢ |==> ptsToUninit (rb0.sp - 16#64) 16 := by
    simpa [hRootLen] using ptsTo_uninit_of_full (rb0.sp - 16#64) rootBs
  refine reaches_of_entails (P' := |==> (ptsToUninit (rb0.sp - 16#64) 16 ∗
      (ctx ∗ regsOwn { rb with sp := rb.sp + 16#64 } ∗
        ptsTo rb0.x0 .full (pod16ListBytes xs') ∗ reader.mem))) ?_
    (Reaches.bupd_elim ?_)
  · refine Entails.trans (Q := ptsTo (rb0.sp - 16#64) .full rootBs ∗
        (ctx ∗ regsOwn { rb with sp := rb.sp + 16#64 } ∗
          ptsTo rb0.x0 .full (pod16ListBytes xs') ∗ reader.mem)) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono hUninit (bupd_intro _)) (bupd_sepConj _ _)
  · refine reaches_of_entails ?_ (Reaches.refl_post _ _ _)
    dsimp only [popHeapPost, stdPopHeapPod16LexSpec, CallSpec.fn4_void, CallSpec.toAbiSpec,
      CallSig.c, CallSig.readArgs, CallSig.readRets, AbiVal.as64,
      CallSpec.a64, CallSpec.listGetD, List.map, StackBelow]
    have hx30 : rb.x30 = rb0.x30 := hCs.2.2.2.2.2.2.2.2.2.2.2.1
    refine pure_sepConj_intro_left hx30 ?_
    refine Entails.trans ?_ (sepExists_intro _ { rb with sp := rb.sp + 16#64 })
    refine pure_sepConj_intro_left (popCsOk_to_calleeSaved hCs) ?_
    refine Entails.trans (Q := regsOwn { rb with sp := rb.sp + 16#64 } ∗
        (ptsToUninit (rb0.sp - 16#64) 16 ∗
          (ctx ∗ ptsTo rb0.x0 .full (pod16ListBytes xs') ∗ reader.mem))) (by sep_perm) ?_
    refine sepConj_mono (Entails.refl _) ?_
    refine sepConj_mono (pure_sepConj_intro_left hsp16 (Entails.refl _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ xs')
    refine pure_sepConj_intro_left ⟨hPerm, hHeap', hLast⟩ ?_
    exact Entails.trans (sepConj_elim_right ctx _) (Entails.refl _)

private theorem store_epilogue_x8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ cur : List Pod16) (hole : Nat) (v : Pod16)
    (rb0 rb : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hBound : 16 * cur.length ≤ 2 ^ 64)
    (hHole : hole < cur.length)
    (hRootLen : rootBs.length = 16)
    (hRbX8 : rb.x8 = rb0.x0 + BitVec.ofNat 64 (16 * hole))
    (hRbX10 : rb.x10 = v.1) (hRbX9 : rb.x9 = v.2)
    (hCs : PopCsOk rb0 rb)
    (hPerm : (cur.set hole v).Perm xs₀)
    (hHeap' : IsMaxHeap reader.lexLt (cur.set hole v) ((cur.set hole v).length - 1))
    (hLast : ∀ (h0 : 0 < xs₀.length) (hl : (cur.set hole v).length - 1 < (cur.set hole v).length),
      (cur.set hole v)[(cur.set hole v).length - 1]'hl = xs₀[0]'h0) :
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb0.sp - 16#64) .full rootBs ∗
        ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ reader.mem)
      (popHeapPost reader xs₀ rb0) := by
  refine reaches_of_entails
    (P' := ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
      (ctx ∗ regsOwn rb ∗ ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem))
    (by sep_perm) (reaches_focus_pod16 hHole hBound ?_)
  rw [ptsToPod16_eq_pair64]
  refine reaches_of_entails (by sep_perm : _ ⊢
    ctx ∗ regsOwn rb ∗
      ptsToU64 (rb0.x0 + BitVec.ofNat 64 (16 * hole)) .full (cur[hole]'hHole).1 ∗
      ptsToU64 (rb0.x0 + BitVec.ofNat 64 (16 * hole) + 8#64) .full (cur[hole]'hHole).2 ∗
      ((∀ₛ w : Pod16, ptsTo (rb0.x0 + BitVec.ofNat 64 (16 * hole)) .full (pod16Bytes w) -∗
          ptsTo rb0.x0 .full (pod16ListBytes (cur.set hole w))) ∗
        ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)) ?_
  rw [← hRbX8]
  sym_steps 1
  rw [hRbX8, hRbX10, hRbX9]
  refine reaches_of_entails (P' :=
      ptsTo (rb0.x0 + BitVec.ofNat 64 (16 * hole)) .full (pod16Bytes v) ∗
      (∀ₛ w : Pod16, ptsTo (rb0.x0 + BitVec.ofNat 64 (16 * hole)) .full (pod16Bytes w) -∗
          ptsTo rb0.x0 .full (pod16ListBytes (cur.set hole w))) ∗
      (ctx ∗ regsOwn rb ∗ ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem))
    ?_ (reaches_unfocus_pod16 (xs := cur) (i := hole) (v := v) ?_)
  · rw [ptsToPod16_eq_pair64, ← hRbX8, ← hRbX9, ← hRbX10]
    sep_perm
  · refine reaches_of_entails (by sep_perm)
      (epilogue_ok reader xs₀ (cur.set hole v) rb0 rb rootBs hCode hsp16 hRootLen
        hCs hPerm hHeap' hLast)

private theorem store_epilogue_x11_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ cur : List Pod16) (hole : Nat) (v : Pod16)
    (rb0 rb : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hBound : 16 * cur.length ≤ 2 ^ 64)
    (hHole : hole < cur.length)
    (hRootLen : rootBs.length = 16)
    (hRbX11 : rb.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole))
    (hRbX10 : rb.x10 = v.1) (hRbX9 : rb.x9 = v.2)
    (hCs : PopCsOk rb0 rb)
    (hPerm : (cur.set hole v).Perm xs₀)
    (hHeap' : IsMaxHeap reader.lexLt (cur.set hole v) ((cur.set hole v).length - 1))
    (hLast : ∀ (h0 : 0 < xs₀.length) (hl : (cur.set hole v).length - 1 < (cur.set hole v).length),
      (cur.set hole v)[(cur.set hole v).length - 1]'hl = xs₀[0]'h0) :
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x1fc#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (rb0.sp - 16#64) .full rootBs ∗
        ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ reader.mem)
      (popHeapPost reader xs₀ rb0) := by
  sym_steps 1
  exact store_epilogue_x8_ok reader xs₀ cur hole v rb0 _ rootBs hCode hsp16 hBound hHole
    hRootLen hRbX11 hRbX10 hRbX9 hCs hPerm hHeap' hLast

/-! ## 4. Inlined Unsigned Bytewise Lexicographical Comparison Loops -/

private theorem bv8_lt_of_zext32_decide {x y : BitVec 8}
    (h : decide (BitVec.zeroExtend 32 x < BitVec.zeroExtend 32 y) = true) : x < y := by
  have := of_decide_eq_true h; bv_omega

private theorem bv8_not_lt_of_zext32_decide {x y : BitVec 8}
    (h : decide (BitVec.zeroExtend 32 x < BitVec.zeroExtend 32 y) = false) : ¬ (x < y) := by
  have := of_decide_eq_false h; bv_omega

/-- Preservation predicate for registers untouched by the downward-pass byte loop (`+0x84..+0xbc`). -/
private def DownLexPres (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x3 = rb.x3 ∧
  rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp ∧
  rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem downLexPres_trans {r1 r2 r3 : MachineRegs}
    (h1 : DownLexPres r1 r2) (h2 : DownLexPres r2 r3) : DownLexPres r1 r3 := by
  rcases h1 with ⟨a0, a1, a3, a8, a9, a10, a11, a12, a13, a19, a20, a21, a22, a23, a24, a25, a26,
    a27, a28, a29, a30, asp, d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases h2 with ⟨b0, b1, b3, b8, b9, b10, b11, b12, b13, b19, b20, b21, b22, b23, b24, b25, b26,
    b27, b28, b29, b30, bsp, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨b0.trans a0, b1.trans a1, b3.trans a3, b8.trans a8, b9.trans a9, b10.trans a10,
    b11.trans a11, b12.trans a12, b13.trans a13, b19.trans a19, b20.trans a20, b21.trans a21,
    b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27,
    b28.trans a28, b29.trans a29, b30.trans a30, bsp.trans asp, e8.trans d8, e9.trans d9,
    e10.trans d10, e11.trans d11, e12.trans d12, e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem lex_loop_down_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (reader : SliceBytesReader) (a b : Pod16) (ha : reader.valid a) (hb : reader.valid b)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl) :
    ∀ (remA i : Nat) (rb : MachineRegs),
      remA = a.2.toNat - 1 - i →
      i < a.2.toNat → i < b.2.toNat →
      bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b →
      rb.x15 = a.1 + BitVec.ofNat 64 i →
      rb.x14 = b.1 + BitVec.ofNat 64 i →
      rb.x16 = BitVec.ofNat 64 (a.2.toNat - 1 - i) →
      rb.x17 = BitVec.ofNat 64 (b.2.toNat - 1 - i) →
      (∀ rb', DownLexPres rb rb' → reader.lexLt a b = true →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x20#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      (∀ rb', DownLexPres rb rb' → reader.lexLt a b = false →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x28#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x84#64)
        (ctx ∗ regsOwn rb ∗ reader.mem ∗ R) post := by
  intro remA
  induction remA with
  | zero =>
      intro i rb hRem hiA hiB hInv hX15 hX14 hX16 hX17 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      let bA := (reader.bytesOf a)[i]'(by rw [reader.len_eq a ha]; exact hiA)
      rw [← hX15]
      sym_steps 1
      rw [hX15]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      let bB := (reader.bytesOf b)[i]'(by rw [reader.len_eq b hb]; exact hiB)
      rw [← hX14]
      sym_steps 1
      rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hEndA : a.2.toNat ≤ i + 1 := by omega
          have hLex := bytesLt_drop_done_left ha hb hEndA hInv'
          have hX16Zero : rb.x16 = 0#64 := by rw [hX16, ← hRem]
          sym_steps 2
          rw [hX16Zero]
          sym_steps 1
          sym_branch hbr3
          · have hMoreB : i + 1 < b.2.toNat := by
              rw [hX17] at hbr3
              refine Classical.byContradiction fun hle => ?_
              have hz : b.2.toNat - 1 - i = 0 := by omega
              simp [hz] at hbr3
            exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hMoreB])
          · have hEndB : ¬ (i + 1 < b.2.toNat) := by
              rw [hX17] at hbr3
              have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
              intro hlt
              have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                intro hz
                have := congrArg BitVec.toNat hz
                simp [Nat.mod_eq_of_lt hlt64] at this
                omega
              simp [hne] at hbr3
            sym_steps 1
            exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hEndB])
  | succ remA' ih =>
      intro i rb hRem hiA hiB hInv hX15 hX14 hX16 hX17 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      let bA := (reader.bytesOf a)[i]'(by rw [reader.len_eq a ha]; exact hiA)
      rw [← hX15]
      sym_steps 1
      rw [hX15]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      let bB := (reader.bytesOf b)[i]'(by rw [reader.len_eq b hb]; exact hiB)
      rw [← hX14]
      sym_steps 1
      rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hX16Nz : rb.x16 ≠ 0#64 := by
            rw [hX16, ← hRem]
            have hlt64 : remA' + 1 < 2 ^ 64 := by have := a.2.isLt; omega
            intro hz
            have := congrArg BitVec.toNat hz
            simp [Nat.mod_eq_of_lt hlt64] at this
          sym_steps 2
          sym_branch hbr3
          · exfalso; exact hX16Nz (by simpa using hbr3)
          · sym_steps 3
            sym_branch hbr4
            · have hMoreB : i + 1 < b.2.toNat := by
                rw [hX17] at hbr4
                refine Classical.byContradiction fun hle => ?_
                have hz : b.2.toNat - 1 - i = 0 := by omega
                simp [hz] at hbr4
              have hPresStep : DownLexPres rb _ :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ih (i + 1) _ (by omega) (by omega) hMoreB hInv'
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [hX16]; apply BitVec.eq_of_toNat_eq; have := a.2.isLt; bv_omega)
                (by rw [hX17]; apply BitVec.eq_of_toNat_eq; have := b.2.isLt; bv_omega)
                (fun rb' hP hL => hT rb' (downLexPres_trans hPresStep hP) hL)
                (fun rb' hP hL => hF rb' (downLexPres_trans hPresStep hP) hL)
            · have hEndB : b.2.toNat ≤ i + 1 := by
                rw [hX17] at hbr4
                have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
                refine Classical.byContradiction fun hlt => ?_
                have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                  intro hz
                  have := congrArg BitVec.toNat hz
                  simp [Nat.mod_eq_of_lt hlt64] at this
                  omega
                simp [hne] at hbr4
              have hX17Zero : rb.x17 = 0#64 := by
                rw [hX17]
                have hz : b.2.toNat - 1 - i = 0 := by omega
                rw [hz]
              rw [hX17Zero]
              sym_steps 2
              exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                (bytesLt_drop_done_right hb hEndB hInv')

/-- Preservation predicate for registers untouched by the sift-up byte loops (`+0x170`, `+0x1c4`). -/
private def UpLexPres (rb rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp ∧
  rb'.simd.v8.truncate 64 = rb.simd.v8.truncate 64 ∧
  rb'.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧
  rb'.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  rb'.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧
  rb'.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  rb'.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧
  rb'.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  rb'.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem upLexPres_trans {r1 r2 r3 : MachineRegs}
    (h1 : UpLexPres r1 r2) (h2 : UpLexPres r2 r3) : UpLexPres r1 r3 := by
  rcases h1 with ⟨a0, a8, a9, a10, a11, a12, a13, a19, a20, a21, a22, a23, a24, a25, a26,
    a27, a28, a29, a30, asp, d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases h2 with ⟨b0, b8, b9, b10, b11, b12, b13, b19, b20, b21, b22, b23, b24, b25, b26,
    b27, b28, b29, b30, bsp, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨b0.trans a0, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12,
    b13.trans a13, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23,
    b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28, b29.trans a29,
    b30.trans a30, bsp.trans asp, e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11,
    e12.trans d12, e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem lex_loop_up2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (reader : SliceBytesReader) (a b : Pod16) (ha : reader.valid a) (hb : reader.valid b)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl) :
    ∀ (remA i : Nat) (rb : MachineRegs),
      remA = a.2.toNat - 1 - i →
      i < a.2.toNat → i < b.2.toNat →
      bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b →
      rb.x14 = a.1 + BitVec.ofNat 64 i →
      rb.x17 = b.1 + BitVec.ofNat 64 i →
      rb.x15 = BitVec.ofNat 64 (a.2.toNat - 1 - i) →
      rb.x16 = BitVec.ofNat 64 (b.2.toNat - 1 - i) →
      (∀ rb', UpLexPres rb rb' → reader.lexLt a b = true →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x14c#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      (∀ rb', UpLexPres rb rb' → reader.lexLt a b = false →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x1fc#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x170#64)
        (ctx ∗ regsOwn rb ∗ reader.mem ∗ R) post := by
  intro remA
  induction remA with
  | zero =>
      intro i rb hRem hiA hiB hInv hX14 hX17 hX15 hX16 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      rw [← hX14]; sym_steps 1; rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      rw [← hX17]; sym_steps 1; rw [hX17]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hEndA : a.2.toNat ≤ i + 1 := by omega
          have hLex := bytesLt_drop_done_left ha hb hEndA hInv'
          have hX15Zero : rb.x15 = 0#64 := by rw [hX15, ← hRem]
          sym_steps 2
          rw [hX15Zero]
          sym_steps 1
          -- Now at +0x148: cbz w18, 0x1fc (taken -> +0x1fc, fallthrough -> +0x14c)
          sym_branch hbr3
          · have hEndB : ¬ (i + 1 < b.2.toNat) := by
              rw [hX16] at hbr3
              have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
              intro hlt
              have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                intro hz
                have := congrArg BitVec.toNat hz
                simp [Nat.mod_eq_of_lt hlt64] at this
                omega
              simp [hne] at hbr3
            exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hEndB])
          · have hMoreB : i + 1 < b.2.toNat := by
              rw [hX16] at hbr3
              refine Classical.byContradiction fun hle => ?_
              have hz : b.2.toNat - 1 - i = 0 := by omega
              simp [hz] at hbr3
            exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hMoreB])
  | succ remA' ih =>
      intro i rb hRem hiA hiB hInv hX14 hX17 hX15 hX16 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      rw [← hX14]; sym_steps 1; rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      rw [← hX17]; sym_steps 1; rw [hX17]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hX15Nz : rb.x15 ≠ 0#64 := by
            rw [hX15, ← hRem]
            have hlt64 : remA' + 1 < 2 ^ 64 := by have := a.2.isLt; omega
            intro hz
            have := congrArg BitVec.toNat hz
            simp [Nat.mod_eq_of_lt hlt64] at this
          sym_steps 2
          sym_branch hbr3
          · exfalso; exact hX15Nz (by simpa using hbr3)
          · sym_steps 3
            sym_branch hbr4
            · have hMoreB : i + 1 < b.2.toNat := by
                rw [hX16] at hbr4
                refine Classical.byContradiction fun hle => ?_
                have hz : b.2.toNat - 1 - i = 0 := by omega
                simp [hz] at hbr4
              have hPresStep : UpLexPres rb _ :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ih (i + 1) _ (by omega) (by omega) hMoreB hInv'
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [hX15]; apply BitVec.eq_of_toNat_eq; have := a.2.isLt; bv_omega)
                (by rw [hX16]; apply BitVec.eq_of_toNat_eq; have := b.2.isLt; bv_omega)
                (fun rb' hP hL => hT rb' (upLexPres_trans hPresStep hP) hL)
                (fun rb' hP hL => hF rb' (upLexPres_trans hPresStep hP) hL)
            · have hEndB : b.2.toNat ≤ i + 1 := by
                rw [hX16] at hbr4
                have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
                refine Classical.byContradiction fun hlt => ?_
                have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                  intro hz
                  have := congrArg BitVec.toNat hz
                  simp [Nat.mod_eq_of_lt hlt64] at this
                  omega
                simp [hne] at hbr4
              have hX16Zero : rb.x16 = 0#64 := by
                rw [hX16]
                have hz : b.2.toNat - 1 - i = 0 := by omega
                rw [hz]
              rw [hX16Zero]
              sym_steps 2
              exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                (bytesLt_drop_done_right hb hEndB hInv')

private theorem lex_loop_up1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (reader : SliceBytesReader) (a b : Pod16) (ha : reader.valid a) (hb : reader.valid b)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl) :
    ∀ (remA i : Nat) (rb : MachineRegs),
      remA = a.2.toNat - 1 - i →
      i < a.2.toNat → i < b.2.toNat →
      bytesLt ((reader.bytesOf a).drop i) ((reader.bytesOf b).drop i) = reader.lexLt a b →
      rb.x14 = a.1 + BitVec.ofNat 64 i →
      rb.x17 = b.1 + BitVec.ofNat 64 i →
      rb.x15 = BitVec.ofNat 64 (a.2.toNat - 1 - i) →
      rb.x16 = BitVec.ofNat 64 (b.2.toNat - 1 - i) →
      (∀ rb', UpLexPres rb rb' → reader.lexLt a b = true →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x11c#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      (∀ rb', UpLexPres rb rb' → reader.lexLt a b = false →
        Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x204#64)
          (ctx ∗ regsOwn rb' ∗ reader.mem ∗ R) post) →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x1c4#64)
        (ctx ∗ regsOwn rb ∗ reader.mem ∗ R) post := by
  intro remA
  induction remA with
  | zero =>
      intro i rb hRem hiA hiB hInv hX14 hX17 hX15 hX16 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      rw [← hX14]; sym_steps 1; rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      rw [← hX17]; sym_steps 1; rw [hX17]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hEndA : a.2.toNat ≤ i + 1 := by omega
          have hLex := bytesLt_drop_done_left ha hb hEndA hInv'
          have hX15Zero : rb.x15 = 0#64 := by rw [hX15, ← hRem]
          sym_steps 2
          rw [hX15Zero]
          sym_steps 1
          -- Now at +0x118: cbz w18, 0x204 (taken -> +0x204, fallthrough -> +0x11c)
          sym_branch hbr3
          · have hEndB : ¬ (i + 1 < b.2.toNat) := by
              rw [hX16] at hbr3
              have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
              intro hlt
              have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                intro hz
                have := congrArg BitVec.toNat hz
                simp [Nat.mod_eq_of_lt hlt64] at this
                omega
              simp [hne] at hbr3
            exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hEndB])
          · have hMoreB : i + 1 < b.2.toNat := by
              rw [hX16] at hbr3
              refine Classical.byContradiction fun hle => ?_
              have hz : b.2.toNat - 1 - i = 0 := by omega
              simp [hz] at hbr3
            exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hLex]; simp [hMoreB])
  | succ remA' ih =>
      intro i rb hRem hiA hiB hInv hX14 hX17 hX15 hX16 hT hF
      refine reaches_focus_reader_byte_mid hiA ha fun dqA => ?_
      rw [← hX14]; sym_steps 1; rw [hX14]
      refine reaches_unfocus_reader_byte_mid ?_
      refine reaches_focus_reader_byte_mid hiB hb fun dqB => ?_
      rw [← hX17]; sym_steps 1; rw [hX17]
      refine reaches_unfocus_reader_byte_mid ?_
      sym_steps 1
      sym_branch hbr1
      · exact hT _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (bytesLt_drop_step_lt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr1))
      · have hNotLt := bv8_not_lt_of_zext32_decide hbr1
        sym_steps 1
        sym_branch hbr2
        · exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (bytesLt_drop_step_gt ha hb hiA hiB hInv (bv8_lt_of_zext32_decide hbr2))
        · have hNotGt := bv8_not_lt_of_zext32_decide hbr2
          have hInv' := bytesLt_drop_step_eq ha hb hiA hiB hInv hNotLt hNotGt
          have hX15Nz : rb.x15 ≠ 0#64 := by
            rw [hX15, ← hRem]
            have hlt64 : remA' + 1 < 2 ^ 64 := by have := a.2.isLt; omega
            intro hz
            have := congrArg BitVec.toNat hz
            simp [Nat.mod_eq_of_lt hlt64] at this
          sym_steps 2
          sym_branch hbr3
          · exfalso; exact hX15Nz (by simpa using hbr3)
          · sym_steps 3
            sym_branch hbr4
            · have hMoreB : i + 1 < b.2.toNat := by
                rw [hX16] at hbr4
                refine Classical.byContradiction fun hle => ?_
                have hz : b.2.toNat - 1 - i = 0 := by omega
                simp [hz] at hbr4
              have hPresStep : UpLexPres rb _ :=
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              exact ih (i + 1) _ (by omega) (by omega) hMoreB hInv'
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [BitVec.add_assoc]; congr 1; bv_omega)
                (by rw [hX15]; apply BitVec.eq_of_toNat_eq; have := a.2.isLt; bv_omega)
                (by rw [hX16]; apply BitVec.eq_of_toNat_eq; have := b.2.isLt; bv_omega)
                (fun rb' hP hL => hT rb' (upLexPres_trans hPresStep hP) hL)
                (fun rb' hP hL => hF rb' (upLexPres_trans hPresStep hP) hL)
            · have hEndB : b.2.toNat ≤ i + 1 := by
                rw [hX16] at hbr4
                have hlt64 : b.2.toNat - 1 - i < 2 ^ 64 := by have := b.2.isLt; omega
                refine Classical.byContradiction fun hlt => ?_
                have hne : BitVec.ofNat 64 (b.2.toNat - 1 - i) ≠ 0#64 := by
                  intro hz
                  have := congrArg BitVec.toNat hz
                  simp [Nat.mod_eq_of_lt hlt64] at this
                  omega
                simp [hne] at hbr4
              have hX16Zero : rb.x16 = 0#64 := by
                rw [hX16]
                have hz : b.2.toNat - 1 - i = 0 := by omega
                rw [hz]
              rw [hX16Zero]
              sym_steps 2
              exact hF _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                (bytesLt_drop_done_right hb hEndB hInv')

/-! ## 5. Sift-Up Loop (`+0x128`) & Post-Downward-Pass Join (`+0xc0`) -/

private theorem cset_ne_zero_eq (x : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (x == 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
        else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) =
      (if x = 0#64 then 0#64 else 1#64) := by
  by_cases h : x = 0#64 <;> simp [h]

private theorem bv64_sub_one_eq_ofNat {x : BitVec 64} (h : 0 < x.toNat) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  bv_omega

private theorem bv64_lsr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 2 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem bv64_asr4_ofNat {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.sshiftRight (BitVec.ofNat 64 n) 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  have hlt64 : n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_decide]
    have : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hlt64]
    rw [this]; exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hlt64,
    Nat.mod_eq_of_lt (by omega : n / 16 < 2 ^ 64), Nat.shiftRight_eq_div_pow]

private theorem popCsOk_of_upLexPres {rb0 rb rb' : MachineRegs}
    (hCs : PopCsOk rb0 rb) (hPres : UpLexPres rb rb') : PopCsOk rb0 rb' := by
  rcases hCs with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hsp,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases hPres with ⟨_, _, _, _, _, _, _, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28,
    p29, p30, psp, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨p19.trans h19, p20.trans h20, p21.trans h21, p22.trans h22, p23.trans h23, p24.trans h24,
    p25.trans h25, p26.trans h26, p27.trans h27, p28.trans h28, p29.trans h29, p30.trans h30,
    psp.trans hsp, e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11, e12.trans d12,
    e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem popCsOk_of_downLexPres {rb0 rb rb' : MachineRegs}
    (hCs : PopCsOk rb0 rb) (hPres : DownLexPres rb rb') : PopCsOk rb0 rb' := by
  rcases hCs with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hsp,
    d8, d9, d10, d11, d12, d13, d14, d15⟩
  rcases hPres with ⟨_, _, _, _, _, _, _, _, _, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28,
    p29, p30, psp, e8, e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨p19.trans h19, p20.trans h20, p21.trans h21, p22.trans h22, p23.trans h23, p24.trans h24,
    p25.trans h25, p26.trans h26, p27.trans h27, p28.trans h28, p29.trans h29, p30.trans h30,
    psp.trans hsp, e8.trans d8, e9.trans d9, e10.trans d10, e11.trans d11, e12.trans d12,
    e13.trans d13, e14.trans d14, e15.trans d15⟩

private theorem sift_up_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ ys : List Pod16) (v : Pod16)
    (rb0 : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hRootLen : rootBs.length = 16)
    (hlen2 : 2 ≤ xs₀.length)
    (hBound48 : 16 * xs₀.length ≤ 2 ^ 48)
    (hys_perm : ys.Perm xs₀)
    (hvValid : reader.valid v) :
    ∀ (bound hole : Nat) (cur : List Pod16) (rb : MachineRegs),
      hole ≤ bound →
      0 < hole →
      (hInv : SiftUpHoleInv reader.lexLt ys cur (xs₀.length - 1) hole v) →
      cur[xs₀.length - 1]'(by have := hys_perm.length_eq; have := hInv.1; omega) =
        xs₀[0]'(by omega) →
      (∀ x ∈ cur, reader.valid x) →
      rb.x0 = rb0.x0 →
      rb.x9 = v.2 →
      rb.x10 = v.1 →
      rb.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      rb.x12 = BitVec.ofNat 64 hole →
      rb.x13 = (if v.2 = 0#64 then 0#64 else 1#64) →
      PopCsOk rb0 rb →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x128#64)
        (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
          ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
        (popHeapPost reader xs₀ rb0) := by
  intro bound
  induction bound with
  | zero =>
      intro hole _ _ hle hpos; omega
  | succ bound' ih =>
      intro hole cur rb hle hpos hInv hLast hValid hX0 hX9 hX10 hX11 hX12 hX13 hCs
      have hysLen : ys.length = xs₀.length := hys_perm.length_eq
      have hcurLen : cur.length = xs₀.length := hInv.1.trans hysLen
      have hBound64 : 16 * cur.length ≤ 2 ^ 64 := by omega
      have hHoleLt : hole < xs₀.length - 1 := hInv.2.1
      have hHoleCur : hole < cur.length := by omega
      let par : Nat := (hole - 1) / 2
      have hParLt : par < hole := by omega
      have hParCur : par < cur.length := by omega
      let parVal : Pod16 := cur[par]'hParCur
      have hParValid : reader.valid parVal := hValid _ (List.getElem_mem hParCur)
      -- Step +0x128..+0x134: sub x8, x12, #1; mov w18, w13; lsr x12, x8, #1; add x8, x0, x12, lsl #4
      sym_steps 4
      have hParIdx :
          (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then (rb.x12 - 1#64) >>> 1
            else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then (rb.x12 - 1#64).sshiftRight 1
            else (rb.x12 - 1#64) >>> 1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) =
            BitVec.ofNat 64 par := by
        change (rb.x12 - 1#64) >>> 1 = BitVec.ofNat 64 par
        rw [hX12]
        have hSub : BitVec.ofNat 64 hole - 1#64 = BitVec.ofNat 64 (hole - 1) := by
          apply BitVec.eq_of_toNat_eq; bv_omega
        rw [hSub, bv64_lsr1_ofNat (by omega)]
      rw [hParIdx]
      have hParAddr : rb.x0 + (BitVec.ofNat 64 par <<< 4) = rb0.x0 + BitVec.ofNat 64 (16 * par) := by
        rw [hX0]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hParAddr]
      -- Focus cur[par] to read parVal.2 at +0x138 (ldr x15, [x8, #8])
      refine reaches_focus_pod16_u64_hi_mid hParCur hBound64 ?_
      sym_steps 1
      refine reaches_unfocus_pod16_u64_hi_mid hParCur ?_
      -- Shared continuation for +0x14c (parVal < v) and +0x1fc (¬ (parVal < v))
      have hStop : ∀ rb',
          rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
          rb'.x10 = v.1 → rb'.x9 = v.2 → PopCsOk rb0 rb' →
          reader.lexLt parVal v = false →
          Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x1fc#64)
            (ctx ∗ regsOwn rb' ∗ reader.mem ∗
              (ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
            (popHeapPost reader xs₀ rb0) := by
        intro rb' h11' h10' h9' hCs' hGe
        have hFin := siftUp_finish_pop hlen2 hys_perm hInv hLast (Or.inr fun p hp hch => by
          have hpEq : p = par := by omega
          subst hpEq; exact hGe)
        refine reaches_of_entails (by sep_perm)
          (store_epilogue_x11_ok reader xs₀ cur hole v rb0 rb' rootBs hCode hsp16 hBound64
            hHoleCur hRootLen h11' h10' h9' hCs' hFin.1 hFin.2.1 hFin.2.2)
      have hStep14c : ∀ rb',
          rb'.x0 = rb0.x0 →
          rb'.x8 = rb0.x0 + BitVec.ofNat 64 (16 * par) →
          rb'.x9 = v.2 → rb'.x10 = v.1 →
          rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
          rb'.x12 = BitVec.ofNat 64 par →
          rb'.x13 = (if v.2 = 0#64 then 0#64 else 1#64) →
          PopCsOk rb0 rb' →
          reader.lexLt parVal v = true →
          Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x14c#64)
            (ctx ∗ regsOwn rb' ∗ reader.mem ∗
              (ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
            (popHeapPost reader xs₀ rb0) := by
        intro rb' h0' h8' h9' h10' h11' h12' h13' hCs' hLt
        -- +0x14c: ldr q0, [x8]
        refine reaches_rot345_inv ?_
        refine reaches_focus_pod16_mid hParCur hBound64 ?_
        rw [← leBytes128_pod16ToU128, ← h8']
        sym_steps 1
        rw [h8', leBytes128_pod16ToU128]
        refine reaches_unfocus_pod16_mid_same hParCur ?_
        -- +0x150: str q0, [x11]
        refine reaches_focus_pod16_mid hHoleCur hBound64 ?_
        rw [← leBytes128_pod16ToU128, ← h11']
        sym_steps 1
        rw [h11', leBytes128_pod16ToU128]
        refine reaches_unfocus_pod16_mid (v := parVal) ?_
        let cur' := cur.set hole parVal
        have hInv' : SiftUpHoleInv reader.lexLt ys cur' (xs₀.length - 1) par v :=
          siftUpHoleInv_step (strictWeakOrder_lexLt reader) hInv hpos hLt
        have hLast' : cur'[xs₀.length - 1]'(by simp [cur', hcurLen]; omega) = xs₀[0]'(by omega) := by
          simp [cur', List.getElem_set_ne (by omega : hole ≠ xs₀.length - 1), hLast]
        have hValid' : ∀ x ∈ cur', reader.valid x := valid_set hValid hParValid
        -- +0x154: mov x11, x8; +0x158: cbnz x12, 0x128
        sym_steps 1
        sym_branch hbrPar
        · -- par != 0: recurse at +0x128
          have hParPos : 0 < par := by
            rw [h12'] at hbrPar
            refine Classical.byContradiction fun h0 => ?_
            have hpz : par = 0 := by omega
            simp [hpz] at hbrPar
          exact ih par cur' _ (by omega) hParPos hInv' hLast' hValid' h0' h9' h10' rfl h12' h13' hCs'
        · -- par == 0: +0x15c: b 0x200 -> store_epilogue_x8_ok
          have hParZero : par = 0 := by
            rw [h12'] at hbrPar
            have hlt64 : par < 2 ^ 64 := by omega
            have hz : BitVec.ofNat 64 par = 0#64 := by simpa using hbrPar
            have := congrArg BitVec.toNat hz
            simpa [Nat.mod_eq_of_lt hlt64] using this
          sym_steps 1
          have hFin := siftUp_finish_pop hlen2 hys_perm hInv' hLast' (Or.inl hParZero)
          refine reaches_swap34
            (store_epilogue_x8_ok reader xs₀ cur' par v rb0 _ rootBs hCode hsp16 (by simp [cur', hBound64])
              (by simp [cur', hParCur]) hRootLen rfl h10' h9' hCs' hFin.1 hFin.2.1 hFin.2.2)
      -- Now step +0x13c: cmp x15, #0; +0x140: ccmp x9, #0, #4, ne; +0x144: b.ne 0x160
      sym_steps 1
      sym_step
      have hCondEq :
          (Arm64.ConditionHolds .NE
            (if (parVal.2 != 0#64) = true then subPState rb.x9 0#64 else Arm64.PState.ofBits4 4#4)) =
          (decide (parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64)) := by
        rw [hX9]
        by_cases hp0 : parVal.2 = 0#64
        · simp [hp0, Arm64.ConditionHolds, Arm64.PState.ofBits4]
        · by_cases hv0 : v.2 = 0#64
          · simp [hp0, hv0]
          · simp [hp0, hv0]
      sym_branch hbrNe
      · -- Both parVal.2 ≠ 0 and v.2 ≠ 0: b.ne 0x160 taken!
        have hBoth : parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64 := by
          rw [hCondEq] at hbrNe; exact of_decide_eq_true hbrNe
        -- +0x160: ldr x14, [x8]
        refine reaches_focus_pod16_u64_lo_mid hParCur hBound64 ?_
        sym_steps 1
        refine reaches_unfocus_pod16_u64_lo_mid hParCur ?_
        -- +0x164..+0x16c: sub x15, x15, #1; sub x16, x9, #1; mov x17, x10
        sym_steps 3
        have hPosA : 0 < parVal.2.toNat := by
          have : parVal.2.toNat ≠ 0 := fun hz => hBoth.1 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        have hPosB : 0 < v.2.toNat := by
          have : v.2.toNat ≠ 0 := fun hz => hBoth.2 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        refine reaches_rot345 ?_
        refine lex_loop_up2_ok reader parVal v hParValid hvValid hCode
          (parVal.2.toNat - 1) 0 _ rfl hPosA hPosB rfl
          (by dsimp only [parVal]; bv_omega)
          (by rw [hX10]; bv_omega)
          (bv64_sub_one_eq_ofNat hPosA)
          (by rw [hX9]; exact bv64_sub_one_eq_ofNat hPosB)
          (fun rb' hPres hLt => hStep14c rb'
            (hPres.1.trans hX0)
            hPres.2.1
            (hPres.2.2.1.trans hX9)
            (hPres.2.2.2.1.trans hX10)
            (hPres.2.2.2.2.1.trans hX11)
            hPres.2.2.2.2.2.1
            (hPres.2.2.2.2.2.2.1.trans hX13)
            (popCsOk_of_upLexPres (by exact hCs) hPres) hLt)
          (fun rb' hPres hGe => hStop rb'
            (hPres.2.2.2.2.1.trans hX11)
            (hPres.2.2.2.1.trans hX10)
            (hPres.2.2.1.trans hX9)
            (popCsOk_of_upLexPres (by exact hCs) hPres) hGe)
      · -- At least one of parVal.2, v.2 is 0: b.ne 0x160 NOT taken -> +0x148 (cbz w18, 0x1fc)
        have hNotBoth : ¬ (parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64) := by
          rw [hCondEq] at hbrNe; exact of_decide_eq_false hbrNe
        by_cases hv0 : v.2 = 0#64
        · have hX13Z : rb.x13 = 0#64 := by rw [hX13, ite_eq_left_iff.mpr (fun h => absurd hv0 h)]
          rw [hX13Z]
          sym_steps 1
          refine reaches_rot345
            (hStop _ hX11 hX10 hX9 hCs (lexLt_of_lenB_zero hvValid hv0))
        · have hp0 : parVal.2 = 0#64 := by
            refine Classical.byContradiction fun hne => hNotBoth ⟨hne, hv0⟩
          have hX13One : rb.x13 = 1#64 := by rw [hX13, ite_eq_right_iff.mpr (fun h => absurd h hv0)]
          rw [hX13One]
          sym_steps 1
          have hLt : reader.lexLt parVal v = true := by
            rw [lexLt_of_lenA_zero hParValid hvValid hp0]; simp [hv0]
          refine reaches_rot345
            (hStep14c _ hX0 rfl hX9 hX10 hX11 rfl (by simp [hv0]) hCs hLt)

/-- First sift-up iteration at `+0x0f0` after placing `v` at `ys[hole]` and `xs₀[0]` at `ys[len - 1]`. -/
private theorem after_down_sift_first_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ ys : List Pod16) (hole : Nat) (v : Pod16)
    (rb0 rb : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hRootLen : rootBs.length = 16)
    (hlen2 : 2 ≤ xs₀.length)
    (hBound48 : 16 * xs₀.length ≤ 2 ^ 48)
    (hys_perm : ys.Perm xs₀)
    (hHolePos : 1 ≤ hole)
    (hSiftInv : SiftUpHoleInv reader.lexLt ys ys (xs₀.length - 1) hole v)
    (hys_last : ys[xs₀.length - 1]'(by have := hys_perm.length_eq; omega) = xs₀[0]'(by omega))
    (hYsHole : ys[hole]'(by have := hys_perm.length_eq; have := hSiftInv.2.1; omega) = v)
    (hValid : ∀ x ∈ ys, reader.valid x)
    (hvValid : reader.valid v)
    (hX0 : rb.x0 = rb0.x0)
    (hX8 : rb.x8 = rb0.x0 + BitVec.ofNat 64 (16 * hole))
    (hX10 : rb.x10 = BitVec.ofNat 64 (hole - 1))
    (hCs : PopCsOk rb0 rb) :
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0xf0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (pod16ListBytes ys) ∗
        ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
      (popHeapPost reader xs₀ rb0) := by
  have hysLen : ys.length = xs₀.length := hys_perm.length_eq
  have hBound64_y : 16 * ys.length ≤ 2 ^ 64 := by omega
  have hHoleLt : hole < xs₀.length - 1 := hSiftInv.2.1
  have hHoleY : hole < ys.length := by omega
  let par : Nat := (hole - 1) / 2
  have hParLt : par < hole := by omega
  have hParY : par < ys.length := by omega
  let parVal : Pod16 := ys[par]'hParY
  have hParValid : reader.valid parVal := hValid _ (List.getElem_mem hParY)
  -- +0x0f0: lsr x12, x10, #1 -> par = (hole - 1) / 2
  sym_steps 1
  have hParIdx :
      (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then rb.x10 >>> 1
        else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then rb.x10.sshiftRight 1
        else rb.x10 >>> 1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) =
        BitVec.ofNat 64 par := by
    change rb.x10 >>> 1 = BitVec.ofNat 64 par
    rw [hX10, bv64_lsr1_ofNat (by omega)]
  rw [hParIdx]
  -- +0x0f4: ldp x10, x9, [x8] (reads ys[hole] = v -> x10 = v.1, x9 = v.2)
  refine reaches_focus_pod16_u64_lo_mid hHoleY hBound64_y ?_
  rw [← hX8]
  sym_steps 1
  rw [hX8]
  refine reaches_unfocus_pod16_u64_lo_mid hHoleY ?_
  have hYsHoleFst : (ys[hole]'hHoleY).1 = v.1 := congrArg Prod.fst hYsHole
  have hYsHoleSnd : (ys[hole]'hHoleY).2 = v.2 := congrArg Prod.snd hYsHole
  rw [hYsHoleFst, hYsHoleSnd]
  -- +0x0f8: add x11, x0, x12, lsl #4; +0x0fc: cmp x9, #0
  sym_steps 2
  have hParAddr : rb.x0 + (BitVec.ofNat 64 par <<< 4) = rb0.x0 + BitVec.ofNat 64 (16 * par) := by
    rw [hX0]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : par < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * par < 2 ^ 64)]
    simp [Nat.shiftLeft_eq]
    omega
  rw [hParAddr]
  -- +0x100: ldr x15, [x11, #8] (reads parVal.2)
  have hHiAddr : rb0.x0 + BitVec.ofNat 64 (16 * par) + 8#64 =
      rb0.x0 + BitVec.ofNat 64 (16 * par + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 (16 * par)).toNat = 16 * par := by
      simp [Nat.mod_eq_of_lt (by omega : 16 * par < 2 ^ 64)]
    have h2 : (8#64).toNat = 8 := rfl
    rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * par + 8 < 2 ^ 64)]
  refine reaches_focus_pod16_u64_hi_mid hParY hBound64_y ?_
  rw [hHiAddr]
  sym_steps 1
  rw [← hHiAddr]
  refine reaches_unfocus_pod16_u64_hi_mid hParY ?_
  -- +0x104: cset w13, ne
  sym_steps 1
  rw [cset_ne_zero_eq]
  -- +0x108: mov w18, w13; +0x10c: cmp x15, #0; +0x110: ccmp x9, #0, #4, ne
  sym_steps 2
  sym_step
  -- Shared continuations for +0x204 (stop: ys already has v at hole!) and +0x11c (parVal < v)
  have hStop204 : ∀ rb',
      PopCsOk rb0 rb' →
      reader.lexLt parVal v = false →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x204#64)
        (ctx ∗ regsOwn rb' ∗ reader.mem ∗
          (ptsTo rb0.x0 .full (pod16ListBytes ys) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
        (popHeapPost reader xs₀ rb0) := by
    intro rb' hCs'' hGe
    have hFin := siftUp_finish_pop hlen2 hys_perm hSiftInv hys_last (Or.inr fun p hp hch => by
      have hpEq : p = par := by omega
      subst hpEq; exact hGe)
    have hYsSelf : ys.set hole v = ys := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      by_cases hk : k = hole
      · subst k; simp [hYsHole]
      · simp [List.getElem_set_ne (Ne.symm hk)]
    rw [hYsSelf] at hFin
    refine reaches_of_entails (by sep_perm)
      (epilogue_ok reader xs₀ ys rb0 rb' rootBs hCode hsp16 hRootLen hCs'' hFin.1 hFin.2.1 hFin.2.2)
  have hStep11c : ∀ rb',
      rb'.x0 = rb0.x0 →
      rb'.x8 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      rb'.x9 = v.2 → rb'.x10 = v.1 →
      rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * par) →
      rb'.x12 = BitVec.ofNat 64 par →
      rb'.x13 = (if v.2 = 0#64 then 0#64 else 1#64) →
      PopCsOk rb0 rb' →
      reader.lexLt parVal v = true →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x11c#64)
        (ctx ∗ regsOwn rb' ∗ reader.mem ∗
          (ptsTo rb0.x0 .full (pod16ListBytes ys) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
        (popHeapPost reader xs₀ rb0) := by
    intro rb' h0' h8' h9' h10' h11' h12' h13' hCs'' hLt
    refine reaches_rot345_inv ?_
    -- +0x11c: ldr q0, [x11] (reads ys[par] = parVal)
    refine reaches_focus_pod16_mid hParY hBound64_y ?_
    rw [← leBytes128_pod16ToU128, ← h11']
    sym_steps 1
    rw [h11', leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid_same hParY ?_
    -- +0x120: str q0, [x8] (writes ys[hole] := parVal)
    refine reaches_focus_pod16_mid hHoleY hBound64_y ?_
    rw [← leBytes128_pod16ToU128, ← h8']
    sym_steps 1
    rw [h8', leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid (v := parVal) ?_
    have hInv2 : SiftUpHoleInv reader.lexLt ys (ys.set hole parVal) (xs₀.length - 1) par v :=
      siftUpHoleInv_step (strictWeakOrder_lexLt reader) hSiftInv hHolePos hLt
    have hLast2 : (ys.set hole parVal)[xs₀.length - 1]'(by simp [hysLen]; omega) =
        xs₀[0]'(by omega) := by
      simp [List.getElem_set_ne (by omega : hole ≠ xs₀.length - 1), hys_last]
    have hValidCur2 : ∀ x ∈ ys.set hole parVal, reader.valid x := valid_set hValid hParValid
    -- +0x124: cbz x12, 0x1fc
    sym_branch hbrPar
    · -- par == 0: jump to +0x1fc -> store_epilogue_x11_ok
      have hParZero : par = 0 := by
        rw [h12'] at hbrPar
        have hz : BitVec.ofNat 64 par = 0#64 := by simpa using hbrPar
        have := congrArg BitVec.toNat hz
        simpa [Nat.mod_eq_of_lt (by omega : par < 2 ^ 64)] using this
      have hFin := siftUp_finish_pop hlen2 hys_perm hInv2 hLast2 (Or.inl hParZero)
      refine reaches_swap34
        (store_epilogue_x11_ok reader xs₀ (ys.set hole parVal) par v rb0 _ rootBs hCode hsp16
          (by simp [hBound64_y]) (by simp [hParY]) hRootLen rfl h10' h9' hCs''
          hFin.1 hFin.2.1 hFin.2.2)
    · -- par != 0: fall through to +0x128 -> sift_up_loop_ok!
      have hParPos : 0 < par := by
        rw [h12'] at hbrPar
        refine Classical.byContradiction fun h0 => ?_
        have hpz : par = 0 := by omega
        simp [hpz] at hbrPar
      exact sift_up_loop_ok reader xs₀ ys v rb0 rootBs hCode hsp16 hRootLen hlen2 hBound48
        hys_perm hvValid par par (ys.set hole parVal) _ (Nat.le_refl par) hParPos hInv2 hLast2
        hValidCur2 h0' h9' h10' rfl h12' h13' hCs''
  -- Evaluate ccmp + b.ne 0x1b4 at +0x114
  have hCondEq :
      (Arm64.ConditionHolds .NE
        (if (parVal.2 != 0#64) = true then subPState v.2 0#64 else Arm64.PState.ofBits4 4#4)) =
      (decide (parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64)) := by
    by_cases hp0 : parVal.2 = 0#64
    · simp [hp0, Arm64.ConditionHolds, Arm64.PState.ofBits4]
    · by_cases hv0 : v.2 = 0#64
      · simp [hp0, hv0]
      · simp [hp0, hv0]
  sym_branch hbrNe
  · have hBoth : parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64 := by
      rw [hCondEq] at hbrNe; exact of_decide_eq_true hbrNe
    -- +0x1b4: ldr x14, [x11]
    refine reaches_focus_pod16_u64_lo_mid hParY hBound64_y ?_
    sym_steps 1
    refine reaches_unfocus_pod16_u64_lo_mid hParY ?_
    -- +0x1b8..+0x1c0: sub x15, x15, #1; sub x16, x9, #1; mov x17, x10
    sym_steps 3
    have hPosA : 0 < parVal.2.toNat := by
      have : parVal.2.toNat ≠ 0 := fun hz => hBoth.1 (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    have hPosB : 0 < v.2.toNat := by
      have : v.2.toNat ≠ 0 := fun hz => hBoth.2 (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    refine reaches_rot345 ?_
    refine lex_loop_up1_ok reader parVal v hParValid hvValid hCode
      (parVal.2.toNat - 1) 0 _ rfl hPosA hPosB rfl
      (by dsimp only [parVal]; bv_omega)
      (by bv_omega)
      (bv64_sub_one_eq_ofNat hPosA)
      (bv64_sub_one_eq_ofNat hPosB)
      (fun rb' hPres hLt => hStep11c rb'
        (hPres.1.trans hX0)
        hPres.2.1
        hPres.2.2.1
        hPres.2.2.2.1
        hPres.2.2.2.2.1
        hPres.2.2.2.2.2.1
        hPres.2.2.2.2.2.2.1
        (popCsOk_of_upLexPres (by exact hCs) hPres) hLt)
      (fun rb' hPres hGe => hStop204 rb' (popCsOk_of_upLexPres (by exact hCs) hPres) hGe)
  · have hNotBoth : ¬ (parVal.2 ≠ 0#64 ∧ v.2 ≠ 0#64) := by
      rw [hCondEq] at hbrNe; exact of_decide_eq_false hbrNe
    by_cases hv0 : v.2 = 0#64
    · have hIteZ : (if v.2 = 0#64 then 0#64 else 1#64) = 0#64 :=
        ite_eq_left_iff.mpr (fun h => absurd hv0 h)
      rw [hIteZ]
      sym_steps 1
      refine reaches_rot345
        (hStop204 _ hCs (lexLt_of_lenB_zero hvValid hv0))
    · have hp0 : parVal.2 = 0#64 := Classical.byContradiction fun hne => hNotBoth ⟨hne, hv0⟩
      have hIteOne : (if v.2 = 0#64 then 0#64 else 1#64) = 1#64 :=
        ite_eq_right_iff.mpr (fun h => absurd h hv0)
      rw [hIteOne]
      sym_steps 1
      have hLt : reader.lexLt parVal v = true := by
        rw [lexLt_of_lenA_zero hParValid hvValid hp0]; simp [hv0]
      refine reaches_rot345
        (hStep11c _ hX0 rfl rfl rfl rfl rfl (by simp [hv0]) hCs hLt)

/-- Post-downward-pass join at `+0xc0`: places `xs₀[0]` at `len - 1` and, if `hole < len - 1`,
    hands off to `after_down_sift_first_ok` at `+0x0f0`. -/
private theorem after_down_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ cur : List Pod16) (hole : Nat)
    (rb0 rb : MachineRegs)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hlen2 : 2 ≤ xs₀.length)
    (hBound48 : 16 * xs₀.length ≤ 2 ^ 48)
    (hInv : FloydPopInv reader.lexLt xs₀ cur hole)
    (hHolePos : 1 ≤ hole)
    (hLeaf : xs₀.length ≤ 2 * hole + 1)
    (hValid : ∀ x ∈ cur, reader.valid x)
    (hValid0 : ∀ x ∈ xs₀, reader.valid x)
    (hX0 : rb.x0 = rb0.x0)
    (hX1 : rb.x1 = rb0.x0 + BitVec.ofNat 64 (16 * xs₀.length))
    (hX8 : rb.x8 = rb0.x0 + BitVec.ofNat 64 (16 * hole))
    (hCs : PopCsOk rb0 rb) :
    let rootBs := pod16Bytes (xs₀[0]'(by omega))
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0xc0#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
        ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
      (popHeapPost reader xs₀ rb0) := by
  intro rootBs
  have hcurLen : cur.length = xs₀.length := hInv.1
  have hBound64 : 16 * cur.length ≤ 2 ^ 64 := by omega
  have hHoleCur : hole < cur.length := hInv.2.1
  have hLastCur : xs₀.length - 1 < cur.length := by omega
  have hRootLen : rootBs.length = 16 := pod16Bytes_length _
  have hRootValid : reader.valid (xs₀[0]'(by omega)) := hValid0 _ (List.getElem_mem (by omega))
  have hRbSp : rb.sp = rb0.sp - 16#64 := hCs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRbSpAligned : rb.sp.toNat % 16 = 0 := by
    rw [hRbSp, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 < 2 ^ 64)]
    omega
  have hLastAddr : rb.x1 - 16#64 = rb0.x0 + BitVec.ofNat 64 (16 * (xs₀.length - 1)) := by
    rw [hX1]
    have hsub : BitVec.ofNat 64 (16 * xs₀.length) - 16#64 =
        BitVec.ofNat 64 (16 * (xs₀.length - 1)) := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    rw [← hsub]; bv_omega
  -- Step +0xc0: sub x9, x1, #0x10; +0xc4: cmp x8, x9; +0xc8: b.eq 0x1a8
  sym_steps 2
  sym_branch hbrEnd
  · -- hole = len - 1: b.eq 0x1a8 taken!
    have hAtEnd : hole = xs₀.length - 1 := by
      have hEqAddr : rb.x8 = rb.x1 - 16#64 := beq_iff_eq.mp hbrEnd
      rw [hX8, hLastAddr] at hEqAddr
      have h1 : BitVec.ofNat 64 (16 * hole) = BitVec.ofNat 64 (16 * (xs₀.length - 1)) := by
        bv_omega
      have h2 := congrArg BitVec.toNat h1
      simp [Nat.mod_eq_of_lt (by omega : 16 * hole < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * (xs₀.length - 1) < 2 ^ 64)] at h2
      omega
    -- +0x1a8: ldr q0, [sp]
    refine reaches_swap34 ?_
    dsimp only [rootBs]
    rw [← leBytes128_pod16ToU128, ← hRbSp]
    sym_steps 1
    rw [hRbSp, leBytes128_pod16ToU128]
    refine reaches_swap34 ?_
    -- +0x1ac: str q0, [x8]
    refine reaches_focus_pod16_mid hHoleCur hBound64 ?_
    rw [← leBytes128_pod16ToU128, ← hX8]
    sym_steps 1
    rw [hX8, leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid (v := xs₀[0]'(by omega)) ?_
    -- +0x1b0: b 0x204
    sym_steps 1
    subst hAtEnd
    have hFin := floydPopInv_leaf_at_end hlen2 hInv
    refine reaches_swap34
      (epilogue_ok reader xs₀ _ rb0 _ rootBs hCode hsp16 hRootLen
        (by simpa [PopCsOk, hRbSp] using hCs) hFin.1 hFin.2.1 hFin.2.2)
  · -- hole < len - 1: b.eq 0x1a8 NOT taken!
    have hHoleLt : hole < xs₀.length - 1 := by
      have hNeAddr : rb.x8 ≠ rb.x1 - 16#64 := by
        intro h; rw [beq_iff_eq.mpr h] at hbrEnd; cases hbrEnd
      refine Classical.byContradiction fun hge => ?_
      have heq : hole = xs₀.length - 1 := by omega
      exact hNeAddr (by rw [hX8, hLastAddr, heq])
    -- +0x0cc: ldr q0, [x9] (cur[xs₀.length - 1] = v)
    let v : Pod16 := cur[xs₀.length - 1]'hLastCur
    have hvValid : reader.valid v := hValid _ (List.getElem_mem hLastCur)
    refine reaches_focus_pod16_mid hLastCur hBound64 ?_
    rw [← leBytes128_pod16ToU128, ← hLastAddr]
    sym_steps 1
    rw [hLastAddr, leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid_same hLastCur ?_
    -- +0x0d0: sub x10, x8, x0; +0x0d4: add x10, x10, #0x10
    sym_steps 2
    -- +0x0d8: str q0, [x8] (cur[hole] := v)
    refine reaches_focus_pod16_mid hHoleCur hBound64 ?_
    rw [← leBytes128_pod16ToU128, ← hX8]
    sym_steps 1
    rw [hX8, leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid (v := v) ?_
    -- +0x0dc: asr x10, x10, #4
    sym_steps 1
    have hX10Asr :
        (if (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM) = true then
            (rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb.x0 + 16#64) >>> 4
          else if (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.SBFM) = true then
            (rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb.x0 + 16#64).sshiftRight 4
          else
            (rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb.x0 + 16#64) >>> 4 &&&
                BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1) |||
              (if (rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb.x0 + 16#64).getLsbD 63 = true then
                  18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
          BitVec.ofNat 64 (hole + 1) := by
      change (rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb.x0 + 16#64).sshiftRight 4 =
        BitVec.ofNat 64 (hole + 1)
      rw [hX0]
      have h1 : rb0.x0 + BitVec.ofNat 64 (16 * hole) - rb0.x0 + 16#64 =
          BitVec.ofNat 64 (16 * (hole + 1)) := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [h1, bv64_asr4_ofNat (by omega)]
      have hdiv : 16 * (hole + 1) / 16 = hole + 1 := by omega
      rw [hdiv]
    rw [hX10Asr]
    -- +0x0e0: ldr q0, [sp]
    refine reaches_swap34 ?_
    dsimp only [rootBs]
    rw [← leBytes128_pod16ToU128, ← hRbSp]
    sym_steps 1
    rw [hRbSp, leBytes128_pod16ToU128]
    refine reaches_swap34 ?_
    -- +0x0e4: subs x10, x10, #2
    sym_steps 1
    -- +0x0e8: str q0, [x9] (cur1[xs₀.length - 1] := xs₀[0])
    have hLastCur1 : xs₀.length - 1 < (cur.set hole v).length := by simp [hLastCur]
    have hBound64_1 : 16 * (cur.set hole v).length ≤ 2 ^ 64 := by simp [hBound64]
    refine reaches_focus_pod16_mid hLastCur1 hBound64_1 ?_
    rw [← leBytes128_pod16ToU128, ← hLastAddr]
    sym_steps 1
    rw [hLastAddr, leBytes128_pod16ToU128]
    refine reaches_unfocus_pod16_mid (v := xs₀[0]'(by omega)) ?_
    -- +0x0ec: b.lt 0x204 (NOT taken since hole + 1 ≥ 2 and hole + 1 < 2^44 < 2^63!)
    sym_branch hbrLt2
    · exfalso
      have hslt : (BitVec.ofNat 64 (hole + 1)).slt 2#64 = false := by
        rw [BitVec.slt_eq_decide]
        have h1 : (BitVec.ofNat 64 (hole + 1)).toInt = (hole + 1 : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          have ht : (BitVec.ofNat 64 (hole + 1)).toNat = hole + 1 := by
            simp [Nat.mod_eq_of_lt (by omega : hole + 1 < 2 ^ 64)]
          rw [ht]; simp [show 2 * (hole + 1) < 2 ^ 64 by omega]
        have h2 : (2#64).toInt = 2 := rfl
        rw [h1, h2]; exact decide_eq_false (by omega)
      rw [hslt] at hbrLt2; cases hbrLt2
    · have hLeafLt := floydPopInv_leaf_lt_end hlen2 hHoleLt hLeaf hInv
      have hYsHole : ((cur.set hole v).set (xs₀.length - 1) (xs₀[0]'(by omega)))[hole]'(by simp [hcurLen]; omega) = v := by
        simp [List.getElem_set_ne (by omega : xs₀.length - 1 ≠ hole)]
      have hValidY : ∀ x ∈ (cur.set hole v).set (xs₀.length - 1) (xs₀[0]'(by omega)), reader.valid x :=
        valid_set (valid_set hValid hvValid) hRootValid
      have hSub2 : BitVec.ofNat 64 (hole + 1) - 2#64 = BitVec.ofNat 64 (hole - 1) := by
        apply BitVec.eq_of_toNat_eq
        have ht1 : (BitVec.ofNat 64 (hole + 1)).toNat = hole + 1 := by
          simp [Nat.mod_eq_of_lt (by omega : hole + 1 < 2 ^ 64)]
        have ht2 : (2#64).toNat = 2 := rfl
        have hle2 : 2#64 ≤ BitVec.ofNat 64 (hole + 1) := by
          rw [BitVec.le_def, ht1, ht2]; omega
        rw [BitVec.toNat_sub_of_le hle2, ht1, ht2]
        simp [Nat.mod_eq_of_lt (by omega : hole - 1 < 2 ^ 64)]
      exact after_down_sift_first_ok reader xs₀ _ hole v rb0 _ rootBs hCode hsp16 hRootLen
        hlen2 hBound48 hLeafLt.1 hHolePos hLeafLt.2.2 hLeafLt.2.1 hYsHole hValidY hvValid
        hX0 rfl hSub2 (by simpa [PopCsOk, hRbSp] using hCs)

/-! ## 6. Floyd Downward Pass (`+0x38`), Entry (`+0x00`), & Exported Contracts -/

private theorem bv64_sgt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have ht : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    rw [ht]; simp [show 2 * a < 2 ^ 64 by omega]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have ht : (BitVec.ofNat 64 b).toNat = b := by simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    rw [ht]; simp [show 2 * b < 2 ^ 64 by omega]
  rw [h1, h2]
  by_cases hab : a < b <;> simp [hab]

private theorem bv64_sle_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).sle (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have ht : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
    rw [ht]; simp [show 2 * a < 2 ^ 64 by omega]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have ht : (BitVec.ofNat 64 b).toNat = b := by simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
    rw [ht]; simp [show 2 * b < 2 ^ 64 by omega]
  rw [h1, h2]
  by_cases hab : a ≤ b <;> simp [hab]

private theorem bv64_sub8_offset {base : BitVec 64} {a b : Nat} (heq : a = b + 16) :
    base + BitVec.ofNat 64 a + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 b + 8#64 := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b + 16#64 := by rw [heq, BitVec.ofNat_add]
  have h2 : (16#64 : BitVec 64) + 0xfffffffffffffff8#64 = 8#64 := by bv_omega
  rw [h1, ← BitVec.add_assoc, BitVec.add_assoc (base + BitVec.ofNat 64 b), h2]

private theorem bv64_sub16_offset {base : BitVec 64} {a b : Nat} (heq : a = b + 16) :
    base + BitVec.ofNat 64 a + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 b := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b + 16#64 := by rw [heq, BitVec.ofNat_add]
  have h2 : (16#64 : BitVec 64) + 0xfffffffffffffff0#64 = 0#64 := by bv_omega
  rw [h1, ← BitVec.add_assoc, BitVec.add_assoc (base + BitVec.ofNat 64 b), h2, BitVec.add_zero]

private theorem floyd_down_cmp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {Q : BitVec 64 → SepProp}
    (reader : SliceBytesReader) (len hole : Nat) (cur : List Pod16)
    (rb0 rb : MachineRegs) (rootBs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hBound48 : 16 * len ≤ 2 ^ 48)
    (hcurLen : cur.length = len)
    (hRightCur : 2 * hole + 2 < cur.length)
    (hValid : ∀ x ∈ cur, reader.valid x)
    (hX0 : rb.x0 = rb0.x0)
    (hX1 : rb.x1 = rb0.x0 + BitVec.ofNat 64 (16 * len))
    (hX3 : rb.x3 = BitVec.ofNat 64 len)
    (hX8 : rb.x8 = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 1)))
    (hX9 : rb.x9 = BitVec.ofNat 64 ((len - 2) / 2))
    (hX10 : rb.x10 = BitVec.ofNat 64 (2 * hole + 1))
    (hX11 : rb.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole))
    (hX12 : rb.x12 = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole)))
    (hX13 : rb.x13 = BitVec.ofNat 64 (2 * hole + 2))
    (hCs : PopCsOk rb0 rb)
    (hPromote28 : ∀ (best : Nat) (hBestCur : best < cur.length)
      (_hBestCh : best = 2 * hole + 1 ∨ best = 2 * hole + 2)
      (_hBestMax : ∀ sib (hsib : sib < cur.length),
        (sib = 2 * hole + 1 ∨ sib = 2 * hole + 2) → reader.lexLt (cur[best]'hBestCur) cur[sib] = false)
      (rb' : MachineRegs),
      rb'.x0 = rb0.x0 →
      rb'.x1 = rb0.x0 + BitVec.ofNat 64 (16 * len) →
      rb'.x3 = BitVec.ofNat 64 len →
      rb'.x8 = rb0.x0 + BitVec.ofNat 64 (16 * best) →
      rb'.x9 = BitVec.ofNat 64 ((len - 2) / 2) →
      rb'.x10 = BitVec.ofNat 64 best →
      rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      PopCsOk rb0 rb' →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x28#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
          ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
        Q) :
    Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x60#64)
      (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
        ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
      Q := by
  have hBound64 : 16 * cur.length ≤ 2 ^ 64 := by omega
  have hLeftCur : 2 * hole + 1 < cur.length := by omega
  have hLeftValid : reader.valid (cur[2 * hole + 1]'hLeftCur) := hValid _ (List.getElem_mem hLeftCur)
  have hRightValid : reader.valid (cur[2 * hole + 2]'hRightCur) := hValid _ (List.getElem_mem hRightCur)
  -- +0x60: ldp x14, x17, [x12, #0x20]!
  have hRightAddr : rb.x12 + 32#64 = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 2)) := by
    rw [hX12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
  refine reaches_focus_pod16_u64_lo_mid hRightCur hBound64 ?_
  rw [← hRightAddr]
  sym_steps 1
  rw [hRightAddr]
  refine reaches_unfocus_pod16_u64_lo_mid hRightCur ?_
  -- +0x64: ldur x16, [x12, #-8] (reads cur[2*hole+1].2)
  have hLeftHiAddr : rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 2)) + 0xfffffffffffffff8#64 =
      rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 1)) + 8#64 :=
    bv64_sub8_offset (by omega)
  refine reaches_focus_pod16_u64_hi_mid hLeftCur hBound64 ?_
  rw [← hLeftHiAddr]
  sym_steps 1
  rw [hLeftHiAddr]
  refine reaches_unfocus_pod16_u64_hi_mid hLeftCur ?_
  -- +0x68: cmp x17, #0; +0x6c: cset w18, ne
  sym_steps 2
  rw [cset_ne_zero_eq]
  have hPickRight20 : ∀ rb',
      rb'.x0 = rb0.x0 →
      rb'.x1 = rb0.x0 + BitVec.ofNat 64 (16 * len) →
      rb'.x3 = BitVec.ofNat 64 len →
      rb'.x9 = BitVec.ofNat 64 ((len - 2) / 2) →
      rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      rb'.x12 = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 2)) →
      rb'.x13 = BitVec.ofNat 64 (2 * hole + 2) →
      PopCsOk rb0 rb' →
      reader.lexLt (cur[2 * hole + 1]'hLeftCur) (cur[2 * hole + 2]'hRightCur) = true →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb' ∗ reader.mem ∗
          (ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
        Q := by
    intro rb' h0' h1' h3' h9' h11' h12' h13' hCs' hLt
    sym_steps 2
    refine reaches_rot345_inv ?_
    exact hPromote28 (2 * hole + 2) hRightCur (Or.inr rfl)
      (fun sib hsib hch => by
        rcases hch with rfl | rfl
        · exact (strictWeakOrder_lexLt reader).asymm _ _ hLt
        · exact (strictWeakOrder_lexLt reader).irrefl _)
      _ h0' h1' h3' h12' h9' h13' h11' hCs'
  have hPickLeft28 : ∀ rb',
      rb'.x0 = rb0.x0 →
      rb'.x1 = rb0.x0 + BitVec.ofNat 64 (16 * len) →
      rb'.x3 = BitVec.ofNat 64 len →
      rb'.x8 = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 1)) →
      rb'.x9 = BitVec.ofNat 64 ((len - 2) / 2) →
      rb'.x10 = BitVec.ofNat 64 (2 * hole + 1) →
      rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      PopCsOk rb0 rb' →
      reader.lexLt (cur[2 * hole + 1]'hLeftCur) (cur[2 * hole + 2]'hRightCur) = false →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x28#64)
        (ctx ∗ regsOwn rb' ∗ reader.mem ∗
          (ptsTo rb0.x0 .full (pod16ListBytes cur) ∗ ptsTo (rb0.sp - 16#64) .full rootBs))
        Q := by
    intro rb' h0' h1' h3' h8' h9' h10' h11' hCs' hGe
    refine reaches_rot345_inv ?_
    exact hPromote28 (2 * hole + 1) hLeftCur (Or.inl rfl)
      (fun sib hsib hch => by
        rcases hch with rfl | rfl
        · exact (strictWeakOrder_lexLt reader).irrefl _
        · exact hGe)
      rb' h0' h1' h3' h8' h9' h10' h11' hCs'
  -- +0x70: cbz x16, 0xb8
  sym_branch hbrL0
  · -- cur[2*hole+1].2 = 0#64 -> at +0xb8 (cbnz w18, 0x20; b 0x28)
    have hL0 : (cur[2 * hole + 1]'hLeftCur).2 = 0#64 := beq_iff_eq.mp hbrL0
    by_cases hR0 : (cur[2 * hole + 2]'hRightCur).2 = 0#64
    · have hIteZ : (if (cur[2 * hole + 2]'hRightCur).2 = 0#64 then 0#64 else 1#64) = 0#64 :=
        ite_eq_left_iff.mpr (fun h => absurd hR0 h)
      rw [hIteZ]
      sym_steps 2
      refine reaches_rot345
        (hPickLeft28 _ hX0 hX1 hX3 hX8 hX9 hX10 hX11 hCs (lexLt_of_lenB_zero hRightValid hR0))
    · have hIteOne : (if (cur[2 * hole + 2]'hRightCur).2 = 0#64 then 0#64 else 1#64) = 1#64 :=
        ite_eq_right_iff.mpr (fun h => absurd h hR0)
      rw [hIteOne]
      sym_steps 1
      have hLt : reader.lexLt (cur[2 * hole + 1]'hLeftCur) (cur[2 * hole + 2]'hRightCur) = true := by
        rw [lexLt_of_lenA_zero hLeftValid hRightValid hL0]; simp [hR0]
      refine reaches_rot345
        (hPickRight20 _ hX0 hX1 hX3 hX9 hX11 rfl hX13 hCs hLt)
  · -- cur[2*hole+1].2 ≠ 0#64 -> +0x74: cbz x17, 0xb8
    have hLNz : (cur[2 * hole + 1]'hLeftCur).2 ≠ 0#64 := by
      intro h; rw [beq_iff_eq.mpr h] at hbrL0; cases hbrL0
    sym_branch hbrR0
    · -- cur[2*hole+2].2 = 0#64 -> at +0xb8 with w18 = 0 -> b 0x28
      have hR0 : (cur[2 * hole + 2]'hRightCur).2 = 0#64 := beq_iff_eq.mp hbrR0
      have hIteZ : (if (cur[2 * hole + 2]'hRightCur).2 = 0#64 then 0#64 else 1#64) = 0#64 :=
        ite_eq_left_iff.mpr (fun h => absurd hR0 h)
      rw [hIteZ]
      sym_steps 2
      refine reaches_rot345
        (hPickLeft28 _ hX0 hX1 hX3 hX8 hX9 hX10 hX11 hCs (lexLt_of_lenB_zero hRightValid hR0))
    · -- Both lengths nonzero!
      have hRNz : (cur[2 * hole + 2]'hRightCur).2 ≠ 0#64 := by
        intro h; rw [beq_iff_eq.mpr h] at hbrR0; cases hbrR0
      -- +0x78: ldur x15, [x12, #-0x10] (reads cur[2*hole+1].1)
      have hLeftLoAddr : rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 2)) + 0xfffffffffffffff0#64 =
          rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole + 1)) :=
        bv64_sub16_offset (by omega)
      refine reaches_focus_pod16_u64_lo_mid hLeftCur hBound64 ?_
      rw [← hLeftLoAddr]
      sym_steps 1
      rw [hLeftLoAddr]
      refine reaches_unfocus_pod16_u64_lo_mid hLeftCur ?_
      -- +0x7c: sub x16, x16, #1; +0x80: sub x17, x17, #1
      sym_steps 2
      have hPosA : 0 < (cur[2 * hole + 1]'hLeftCur).2.toNat := by
        have : (cur[2 * hole + 1]'hLeftCur).2.toNat ≠ 0 :=
          fun hz => hLNz (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      have hPosB : 0 < (cur[2 * hole + 2]'hRightCur).2.toNat := by
        have : (cur[2 * hole + 2]'hRightCur).2.toNat ≠ 0 :=
          fun hz => hRNz (BitVec.eq_of_toNat_eq (by simpa using hz))
        omega
      refine reaches_rot345 ?_
      refine lex_loop_down_ok reader (cur[2 * hole + 1]'hLeftCur) (cur[2 * hole + 2]'hRightCur)
        hLeftValid hRightValid hCode
        ((cur[2 * hole + 1]'hLeftCur).2.toNat - 1) 0 _ rfl hPosA hPosB rfl
        (BitVec.add_zero _).symm
        (BitVec.add_zero _).symm
        (bv64_sub_one_eq_ofNat hPosA)
        (bv64_sub_one_eq_ofNat hPosB)
        (fun rb' hPres hLt => hPickRight20 rb'
          (hPres.1.trans hX0)
          (hPres.2.1.trans hX1)
          (hPres.2.2.1.trans hX3)
          (hPres.2.2.2.2.1.trans hX9)
          (hPres.2.2.2.2.2.2.1.trans hX11)
          hPres.2.2.2.2.2.2.2.1
          (hPres.2.2.2.2.2.2.2.2.1.trans hX13)
          (popCsOk_of_downLexPres (by exact hCs) hPres) hLt)
        (fun rb' hPres hGe => hPickLeft28 rb'
          (hPres.1.trans hX0)
          (hPres.2.1.trans hX1)
          (hPres.2.2.1.trans hX3)
          (hPres.2.2.2.1.trans hX8)
          (hPres.2.2.2.2.1.trans hX9)
          (hPres.2.2.2.2.2.1.trans hX10)
          (hPres.2.2.2.2.2.2.1.trans hX11)
          (popCsOk_of_downLexPres (by exact hCs) hPres) hGe)

private theorem floyd_down_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs₀ : List Pod16)
    (rb0 : MachineRegs)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl)
    (hsp : rb0.sp.toNat % 16 = 0)
    (hsp16 : 16 ≤ rb0.sp.toNat)
    (hlen2 : 2 ≤ xs₀.length)
    (hBound48 : 16 * xs₀.length ≤ 2 ^ 48)
    (hValid0 : ∀ x ∈ xs₀, reader.valid x) :
    let rootBs := pod16Bytes (xs₀[0]'(by omega))
    ∀ (bound hole : Nat) (cur : List Pod16) (rb : MachineRegs),
      xs₀.length - hole ≤ bound →
      2 * hole + 1 < xs₀.length →
      FloydPopInv reader.lexLt xs₀ cur hole →
      (∀ x ∈ cur, reader.valid x) →
      rb.x0 = rb0.x0 →
      rb.x1 = rb0.x0 + BitVec.ofNat 64 (16 * xs₀.length) →
      rb.x3 = BitVec.ofNat 64 xs₀.length →
      rb.x8 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
      rb.x9 = BitVec.ofNat 64 ((xs₀.length - 2) / 2) →
      rb.x10 = BitVec.ofNat 64 hole →
      PopCsOk rb0 rb →
      Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x38#64)
        (ctx ∗ regsOwn rb ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
          ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
        (popHeapPost reader xs₀ rb0) := by
  intro rootBs bound
  induction bound with
  | zero =>
      intro hole _ _ hle hCh; omega
  | succ bound' ih =>
      intro hole cur rb hle hCh hInv hValid hX0 hX1 hX3 hX8 hX9 hX10 hCs
      have hcurLen : cur.length = xs₀.length := hInv.1
      have hBound64 : 16 * cur.length ≤ 2 ^ 64 := by omega
      have hHoleCur : hole < cur.length := hInv.2.1
      let leftIdx : Nat := 2 * hole + 1
      let rightIdx : Nat := 2 * hole + 2
      have hLeftCur : leftIdx < cur.length := by omega
      -- Shared continuation at +0x28: promote `best` (`leftIdx` or `rightIdx`) into `hole`
      have hPromote28 : ∀ (best : Nat) (hBestCur : best < cur.length)
          (hBestCh : best = leftIdx ∨ best = rightIdx)
          (hBestMax : ∀ sib (hsib : sib < cur.length),
            (sib = leftIdx ∨ sib = rightIdx) → reader.lexLt (cur[best]'hBestCur) cur[sib] = false)
          (rb' : MachineRegs),
          rb'.x0 = rb0.x0 →
          rb'.x1 = rb0.x0 + BitVec.ofNat 64 (16 * xs₀.length) →
          rb'.x3 = BitVec.ofNat 64 xs₀.length →
          rb'.x8 = rb0.x0 + BitVec.ofNat 64 (16 * best) →
          rb'.x9 = BitVec.ofNat 64 ((xs₀.length - 2) / 2) →
          rb'.x10 = BitVec.ofNat 64 best →
          rb'.x11 = rb0.x0 + BitVec.ofNat 64 (16 * hole) →
          PopCsOk rb0 rb' →
          Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id + 0x28#64)
            (ctx ∗ regsOwn rb' ∗ ptsTo rb0.x0 .full (pod16ListBytes cur) ∗
              ptsTo (rb0.sp - 16#64) .full rootBs ∗ reader.mem)
            (popHeapPost reader xs₀ rb0) := by
        intro best hBestCur hBestCh hBestMax rb' h0' h1' h3' h8' h9' h10' h11' hCs'
        -- +0x28: ldr q0, [x8]
        refine reaches_focus_pod16_mid hBestCur hBound64 ?_
        rw [← leBytes128_pod16ToU128, ← h8']
        sym_steps 1
        rw [h8', leBytes128_pod16ToU128]
        refine reaches_unfocus_pod16_mid_same hBestCur ?_
        -- +0x2c: cmp x10, x9
        sym_steps 1
        -- +0x30: str q0, [x11]
        refine reaches_focus_pod16_mid hHoleCur hBound64 ?_
        rw [← leBytes128_pod16ToU128, ← h11']
        sym_steps 1
        rw [h11', leBytes128_pod16ToU128]
        refine reaches_unfocus_pod16_mid (v := cur[best]'hBestCur) ?_
        have hInv' : FloydPopInv reader.lexLt xs₀ (cur.set hole (cur[best]'hBestCur)) best :=
          floydPopInv_step hInv hBestCur hBestCh hBestMax
        have hValid' : ∀ x ∈ cur.set hole (cur[best]'hBestCur), reader.valid x :=
          valid_set hValid (hValid _ (List.getElem_mem hBestCur))
        -- +0x34: b.gt 0xc0
        sym_branch hbrGt
        · -- best > (len - 2) / 2 -> leaf! jump to +0xc0 -> after_down_ok
          have hLeaf : xs₀.length ≤ 2 * best + 1 := by
            rw [h10', h9'] at hbrGt
            have hGt : (BitVec.ofNat 64 ((xs₀.length - 2) / 2)).slt (BitVec.ofNat 64 best) =
                decide ((xs₀.length - 2) / 2 < best) :=
              bv64_sgt_ofNat (by omega) (by omega)
            have hlt : (xs₀.length - 2) / 2 < best := by
              rw [hGt] at hbrGt; exact of_decide_eq_true hbrGt
            omega
          exact after_down_ok reader xs₀ (cur.set hole (cur[best]'hBestCur)) best rb0 _ hCode hsp
            hsp16 hlen2 hBound48 hInv' (by omega) hLeaf hValid' hValid0 h0' h1' rfl hCs'
        · -- best ≤ (len - 2) / 2 -> has child, recurse at +0x38
          have hHasChild : 2 * best + 1 < xs₀.length := by
            rw [h10', h9'] at hbrGt
            have hGt : (BitVec.ofNat 64 ((xs₀.length - 2) / 2)).slt (BitVec.ofNat 64 best) =
                decide ((xs₀.length - 2) / 2 < best) :=
              bv64_sgt_ofNat (by omega) (by omega)
            have hle' : ¬ ((xs₀.length - 2) / 2 < best) := by
              rw [hGt] at hbrGt; exact of_decide_eq_false hbrGt
            omega
          exact ih best (cur.set hole (cur[best]'hBestCur)) _ (by omega) hHasChild hInv' hValid'
            h0' h1' h3' rfl h9' h10' hCs'
      -- Step +0x38..+0x58 (9 pure instructions before +0x5c b.ge 0x28):
      --   +0x38: lsl x13, x10, #1
      --   +0x3c: mov w14, #1
      --   +0x40: add x12, x8, x10, lsl #4
      --   +0x44: bfi x14, x10, #1, #63
      --   +0x48: mov x11, x8
      --   +0x4c: add x13, x13, #2
      --   +0x50: add x8, x12, #0x10
      --   +0x54: cmp x13, x3
      --   +0x58: mov x10, x14
      sym_steps 1
      have hLsl1 :
          (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true then rb.x10 <<< 1
            else (rb.x10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) =
            BitVec.ofNat 64 (2 * hole) := by
        change rb.x10 <<< 1 = BitVec.ofNat 64 (2 * hole)
        rw [hX10]; apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hLsl1]
      sym_steps 3
      have hBfi :
          (if (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM && decide True) = true then rb.x10 <<< 1
            else
              BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
                  ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1) <<< 1) |||
                (rb.x10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) =
            BitVec.ofNat 64 leftIdx := by
        have hCond : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM && decide True) = false := rfl
        have hMask : BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1) = BitVec.ofNat 64 (2 ^ 63 - 1) := by
          change BitVec.ofNat 64 ((1 <<< 63) - 1) = BitVec.ofNat 64 (2 ^ 63 - 1)
          rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hLow : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&&
            ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1) <<< 1) = 1#64 := by
          have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by bv_omega
          rw [hz, hMask]
          apply BitVec.eq_of_getLsbD_eq; intro i
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
          cases i with
          | zero => simp
          | succ k =>
            have h1 : (1#64).getLsbD (k + 1) = false := by
              simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
            simp [h1]
        rw [hCond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hLow, hMask, hX10]
        have hAnd : BitVec.ofNat 64 hole &&& BitVec.ofNat 64 (2 ^ 63 - 1) = BitVec.ofNat 64 hole := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show hole < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 2 ^ 63 - 1 < 2 ^ 64 by omega),
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show hole < 2 ^ 63 by omega)]
        have hShl : BitVec.ofNat 64 hole <<< 1 = BitVec.ofNat 64 (2 * hole) := by
          apply BitVec.eq_of_toNat_eq; bv_omega
        rw [hAnd, hShl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show 2 * hole < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show leftIdx < 2 ^ 64 by omega)]
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero =>
          simp only [Nat.testBit_zero]
          have h1 : (2 * hole) % 2 = 0 := by omega
          have h2 : leftIdx % 2 = 1 := by omega
          simp [h1, h2]
        | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show 1 / 2 = 0 by omega, show (2 * hole) / 2 = hole by omega,
            show leftIdx / 2 = hole by omega]
          simp
      rw [hBfi]
      have hX12Base : rb.x8 + (rb.x10 <<< 4) = rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole)) := by
        rw [hX8, hX10, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hX12Base]
      sym_steps 5
      have hRightIdxBv : BitVec.ofNat 64 (2 * hole) + 2#64 = BitVec.ofNat 64 rightIdx := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      have hLeftAddr : rb0.x0 + BitVec.ofNat 64 (16 * (2 * hole) + 16) =
          rb0.x0 + BitVec.ofNat 64 (16 * leftIdx) :=
        congrArg (rb0.x0 + BitVec.ofNat 64 ·) (by omega)
      rw [hRightIdxBv, hLeftAddr]
      -- +0x5c: b.ge 0x28
      sym_branch hbrGe
      · -- 2 * hole + 2 ≥ len: only left child exists!
        have hNoRight : xs₀.length ≤ rightIdx := by
          rw [hX3] at hbrGe
          rw [bv64_sle_ofNat (by omega) (by omega)] at hbrGe
          exact of_decide_eq_true hbrGe
        exact hPromote28 leftIdx hLeftCur (Or.inl rfl)
          (fun sib hsib hch => by
            rcases hch with rfl | rfl
            · exact (strictWeakOrder_lexLt reader).irrefl _
            · omega)
          _ hX0 hX1 hX3 rfl hX9 rfl hX8 hCs
      · -- 2 * hole + 2 < len: both children exist! Compare cur[leftIdx] vs cur[rightIdx]!
        have hRightCur : rightIdx < cur.length := by
          rw [hX3] at hbrGe
          rw [bv64_sle_ofNat (by omega) (by omega)] at hbrGe
          have hNotLe : ¬ (xs₀.length ≤ rightIdx) := of_decide_eq_false hbrGe
          omega
        exact floyd_down_cmp_ok reader xs₀.length hole cur rb0 _ rootBs hCode hBound48 hcurLen
          hRightCur hValid hX0 hX1 hX3 rfl hX9 rfl hX8 rfl rfl hCs hPromote28

private theorem ptsTo_pod16List_va_bound_keep (base : BitVec 64) (dq : Dfrac) (xs : List Pod16) :
    ptsTo base dq (pod16ListBytes xs) ⊢
      ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo base dq (pod16ListBytes xs) := by
  rw [← pers_and_eq_sepConj]
  exact sepAnd_intro (ptsTo_pod16List_va_bound base dq xs) (Entails.refl _)

private theorem canon_pop_heap_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    (hCode : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id) ctx
      (stdPopHeapPod16LexSpec reader xs).toAbiSpec .sysv := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  change Reaches onExit (pl.atomAddr stdPopHeapPod16LexCanonAtom.id)
    (ctx ∗ regsOwn rb0 ∗ (⌜16 ≤ rb0.sp.toNat⌝ ∗ ptsToUninit (rb0.sp - 16#64) 16) ∗
      (⌜rb0.x1 = rb0.x0 + BitVec.ofNat 64 (16 * xs.length) ∧
        rb0.x3 = BitVec.ofNat 64 xs.length ∧
        2 ≤ xs.length ∧
        IsMaxHeap reader.lexLt xs xs.length ∧
        (∀ x ∈ xs, reader.valid x)⌝ ∗
       ptsTo rb0.x0 .full (pod16ListBytes xs) ∗ reader.mem))
    (popHeapPost reader xs rb0)
  refine reaches_of_entails
    (P' := ⌜16 ≤ rb0.sp.toNat⌝ ∗
      ⌜rb0.x1 = rb0.x0 + BitVec.ofNat 64 (16 * xs.length) ∧
        rb0.x3 = BitVec.ofNat 64 xs.length ∧
        2 ≤ xs.length ∧
        IsMaxHeap reader.lexLt xs xs.length ∧
        (∀ x ∈ xs, reader.valid x)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ ptsTo rb0.x0 .full (pod16ListBytes xs) ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗ reader.mem))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hsp16 => Reaches.pure_left fun ⟨hX1, hX3, hlen2, hHeap, hValid⟩ => ?_
  -- Extract 48-bit VA bound 16 * xs.length ≤ 2^48
  refine reaches_of_entails
    (P' := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ ptsTo rb0.x0 .full (pod16ListBytes xs) ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗ reader.mem)) ?_
    (Reaches.pure_left fun hBound48 => ?_)
  · refine Entails.trans (Q := ptsTo rb0.x0 .full (pod16ListBytes xs) ∗
        (ctx ∗ regsOwn rb0 ∗ ptsToUninit (rb0.sp - 16#64) 16 ∗ reader.mem)) (by sep_perm) ?_
    refine Entails.trans
      (sepConj_mono (ptsTo_pod16List_va_bound_keep rb0.x0 .full xs) (Entails.refl _)) ?_
    sep_perm
  have hBound64 : 16 * xs.length ≤ 2 ^ 64 := by omega
  have h0Lt : 0 < xs.length := by omega
  -- +0x00: subs x8, x3, #2
  sym_steps 1
  -- +0x04: b.lt 0x208 (NOT taken since 2 ≤ xs.length ≤ 2^44 < 2^63!)
  sym_branch hbrLt
  · exfalso
    rw [hX3] at hbrLt
    have hslt : (BitVec.ofNat 64 xs.length).slt 2#64 = decide (xs.length < 2) :=
      bv64_sgt_ofNat (by omega) (by omega)
    rw [hslt] at hbrLt
    have : xs.length < 2 := of_decide_eq_true hbrLt
    omega
  · -- +0x08: ldr q0, [x0] (split head xs[0] from pod16ListBytes xs)
    have hHeadSplit : ptsTo rb0.x0 .full (pod16ListBytes xs) =
        ptsTo rb0.x0 .full (Arm64.leBytes128 (pod16ToU128 (xs[0]'h0Lt))) ∗
        ptsTo (rb0.x0 + 16#64) .full (pod16ListBytes (xs.drop 1)) := by
      have hcons : xs = (xs[0]'h0Lt) :: xs.drop 1 := by
        simpa using List.drop_eq_getElem_cons h0Lt
      have hlenDrop : (pod16ListBytes (xs.drop 1)).length = 16 * (xs.length - 1) := by
        rw [pod16ListBytes_length, List.length_drop]
      conv => lhs; rw [hcons, pod16ListBytes_cons]
      rw [ptsTo_append (by rw [pod16Bytes_length, hlenDrop]; omega), pod16Bytes_length,
        leBytes128_pod16ToU128]
    rw [hHeadSplit]
    refine reaches_of_entails
      (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl _) (by sep_perm))) ?_
    sym_steps 1
    refine reaches_of_entails
      (P' := ctx ∗ _ ∗ ptsTo rb0.x0 .full (pod16ListBytes xs) ∗
        ptsToUninit (rb0.sp - 16#64) 16 ∗ reader.mem)
      (sepConj_mono (Entails.refl ctx) (sepConj_mono (Entails.refl _)
        (by rw [hHeadSplit]; sep_perm))) ?_
    -- +0x0c: lsr x9, x8, #1; +0x10: mov x10, xzr
    sym_steps 2
    have hX9Half :
        (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then (rb0.x3 - 2#64) >>> 1
          else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
            (rb0.x3 - 2#64).sshiftRight 1
          else (rb0.x3 - 2#64) >>> 1 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) =
          BitVec.ofNat 64 ((xs.length - 2) / 2) := by
      change (rb0.x3 - 2#64) >>> 1 = BitVec.ofNat 64 ((xs.length - 2) / 2)
      rw [hX3]
      have hSub : BitVec.ofNat 64 xs.length - 2#64 = BitVec.ofNat 64 (xs.length - 2) := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hSub, bv64_lsr1_ofNat (by omega)]
    rw [hX9Half]
    -- +0x14: str q0, [sp, #-0x10]!
    have hSpSub : rb0.sp + 0xfffffffffffffff0#64 = rb0.sp - 16#64 := by bv_omega
    refine reaches_swap34 ?_
    rw [← hSpSub]
    sym_steps 1
    rw [hSpSub, leBytes128_pod16ToU128]
    refine reaches_swap34 ?_
    -- +0x18: mov x8, x0; +0x1c: b 0x38
    sym_steps 2
    have hCs0 : PopCsOk rb0 { rb0 with sp := rb0.sp - 16#64 } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact floyd_down_loop_ok reader xs rb0 hCode hsp hsp16 hlen2 hBound48 hValid
      xs.length 0 xs _ (Nat.le_refl _) (by omega)
      (floydPopInv_init hlen2 hHeap) hValid rfl hX1 hX3 (by bv_omega) rfl rfl (by exact hCs0)

/-! ## 7. Public Exported Contracts (`AbiCallOk` and `FnSpecAt`) -/

/-- Placement-generic `AbiCallOk` for `std::__1::__pop_heap<..., __less<void, void>&, Slice16*>`
    on an abstract `SliceBytesReader`. -/
public theorem libcxx_std_pop_heap_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPopHeapPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdPopHeapPod16LexSpec reader xs).toAbiSpec .sysv := by
  have hM : real.bytes = stdPopHeapPod16LexCanonAtom.bytes ∧
      real.relocs = [] ∧ Nat.max real.align 4 % 4 = 0 := by
    unfold isStdPopHeapPod16LexAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let pl' : LinkPlacement := pullPlacement0 pl (sortIdMap1 canonStdPopHeapPod16LexId real.id) id
  have hCanonId : stdPopHeapPod16LexCanonAtom.id = canonStdPopHeapPod16LexId := rfl
  have hCanonRel : stdPopHeapPod16LexCanonAtom.relocs = [] := rfl
  have hAddr : pl'.atomAddr stdPopHeapPod16LexCanonAtom.id = pl.atomAddr real.id := by
    rw [hCanonId, pullPlacement0_atomAddr]
    simp [sortIdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdPopHeapPod16LexCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (idMap := sortIdMap1 canonStdPopHeapPod16LexId real.id) (symMap := id)
      (by rw [hCanonId]; simp [sortIdMap1])
      rfl hM.2.2 hM.1 (by rw [hCanonRel, hM.2.1]; rfl) rfl)
  rw [← hAddr]
  exact canon_pop_heap_abi_ok reader xs hCodeCanon

/-- Placement-generic `FnSpecAt` for `std::__1::__pop_heap<..., __less<void, void>&, Slice16*>`
    on an abstract `SliceBytesReader`. -/
public theorem libcxx_std_pop_heap_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader) (xs : List Pod16)
    {real : CodeAtom}
    (hMatch : isStdPopHeapPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id) (stdPopHeapPod16LexSpec reader xs) :=
  fnSpecAt_of_abiCallOk (libcxx_std_pop_heap_pod16_lex_abi_ok reader xs hMatch hCode)

end VerifiedLibraries.Libcxx.Sort
