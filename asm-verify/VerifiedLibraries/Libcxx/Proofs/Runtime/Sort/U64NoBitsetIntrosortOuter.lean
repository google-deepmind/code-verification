/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortSmall
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortInsSort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortPivot
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortPart
import ProofLib.Arm64.Sep.Tactics

/-!
# Outer Dispatch, Tail-Recursion Loop, & Self-Recursion for `std::__1::__introsort<u64_struct*, false>`

Verifies blocks `B0`–`B10`, `B80`–`B82`, `B102`–`B103`, `B126`–`B127` of
`StdIntrosortU64NoBitsetDecomp` on ProofLib V5 Tier 0 (`MidProg`), exporting
`wpProgCallN_nbIntrosort`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

/-! ## 1. Pure BitVec & Sorting Join Helpers -/

private theorem nb_bv64_len_uge2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem nb_bv64_len_sgt2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).slt (BitVec.ofNat 64 n) = decide (3 ≤ n) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.slt, show (2#64 : BitVec 64).toInt = 2 by decide, h1]
  by_cases h : 3 ≤ n <;> simp [h] <;> omega

private theorem nb_bv64_len_sle23 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).sle 23#64 = decide (n ≤ 23) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.sle, show (23#64 : BitVec 64).toInt = 23 by decide, h1]
  by_cases h : n ≤ 23 <;> simp [h] <;> omega

private theorem nb_bv64_len_eq {n k : Nat} (hn : n < 2 ^ 48) (hk : k < 2 ^ 48) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = decide (n = k) := by
  by_cases h : n = k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at ht
    omega

private theorem nb_bv64_depth_eq0 {k : Nat} (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 k == 0#64) = decide (k = 0) := by
  by_cases h : k = 0
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at ht
    omega

private theorem nb_bv64_and1_ne0 (v : BitVec 64) :
    (v &&& 1#64 != 0#64) = v.getLsbD 0 := by
  rw [bne, nb_bv64_and1_getLsbD]
  cases v.getLsbD 0 <;> decide

private theorem nb_bv64_and1_eq0 (v : BitVec 64) :
    (v &&& 1#64 == 0#64) = !v.getLsbD 0 := by
  rw [nb_bv64_and1_getLsbD]
  cases v.getLsbD 0 <;> decide

private theorem nb_bv64_zext32_trunc32_lsb0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem nb_bv64_zext32_trunc32_and1_lsb0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v &&& 1#32)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

private theorem nb_pairwise_le_of_len_le1 {xs : List (BitVec 64)} (h : xs.length ≤ 1) :
    xs.Pairwise (· ≤ ·) := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons _ _ => simp at h

private theorem nb_isPartitionedAt_perm_lr {zs left1 right1 : List (BitVec 64)} {p : Nat}
    (hPart : IsPartitionedAt u64Lt zs p)
    (hPermL : left1.Perm (zs.take p)) (hPermR : right1.Perm (zs.drop (p + 1))) :
    let zs' := left1 ++ zs[p]'(hPart.1) :: right1
    zs'.Perm zs ∧ IsPartitionedAt u64Lt zs' p := by
  have hp : p < zs.length := hPart.1
  have hLenL : left1.length = p := by rw [hPermL.length_eq, List.length_take]; omega
  have hLenR : right1.length = zs.length - (p + 1) := by rw [hPermR.length_eq, List.length_drop]
  have hDecomp : zs = zs.take p ++ zs[p]'hp :: zs.drop (p + 1) := by
    have h1 := List.take_append_drop p zs
    rw [List.drop_eq_getElem_cons hp] at h1
    exact h1.symm
  have hPermZ : (left1 ++ zs[p]'hp :: right1).Perm zs := by
    have h1 := hPermL.append (List.Perm.cons (zs[p]'hp) hPermR)
    rwa [← hDecomp] at h1
  refine ⟨hPermZ, by rw [List.length_append, List.length_cons, hLenL]; omega, ?_, ?_⟩
  · intro hk idx hidx hlt
    have hAtP : (left1 ++ zs[p]'hp :: right1)[p]'hk = zs[p]'hp := by
      rw [List.getElem_append_right (by omega)]; simp [hLenL]
    have hAtI : (left1 ++ zs[p]'hp :: right1)[idx]'hidx = left1[idx]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hAtP, hAtI]
    have hMem : left1[idx]'(by omega) ∈ zs.take p := hPermL.subset (List.getElem_mem _)
    rw [List.mem_iff_getElem] at hMem
    rcases hMem with ⟨j, hj, hEq⟩
    have hjP : j < p := by rw [List.length_take] at hj; omega
    have hTakeEq : (zs.take p)[j]'hj = zs[j]'(by omega) := List.getElem_take
    rw [← hEq, hTakeEq]
    exact hPart.2.1 hp j (by omega) hjP
  · intro hk idx hidx hgt
    have hIdxR : idx - p - 1 < right1.length := by
      rw [List.length_append, List.length_cons, hLenL] at hidx; omega
    have hAtP : (left1 ++ zs[p]'hp :: right1)[p]'hk = zs[p]'hp := by
      rw [List.getElem_append_right (by omega)]; simp [hLenL]
    have hAtI : (left1 ++ zs[p]'hp :: right1)[idx]'hidx = right1[idx - p - 1]'hIdxR := by
      rw [List.getElem_append_right (by omega)]
      have hSub : idx - left1.length = (idx - p - 1) + 1 := by omega
      simp [hSub]
    rw [hAtP, hAtI]
    have hMem : right1[idx - p - 1]'hIdxR ∈ zs.drop (p + 1) :=
      hPermR.subset (List.getElem_mem _)
    rw [List.mem_iff_getElem] at hMem
    rcases hMem with ⟨j, hj, hEq⟩
    have hDropEq : (zs.drop (p + 1))[j]'hj = zs[p + 1 + j]'(by rw [List.length_drop] at hj; omega) :=
      List.getElem_drop
    rw [← hEq, hDropEq]
    exact hPart.2.2 hp (p + 1 + j) (by rw [List.length_drop] at hj; omega) (by omega)

private theorem nb_sorted_rec_join {orig zs leftS rightS : List (BitVec 64)} {p : Nat}
    (hPerm : zs.Perm orig) (hPart : IsPartitionedAt u64Lt zs p)
    (hLPerm : leftS.Perm (zs.take p)) (hLSort : leftS.Pairwise (· ≤ ·))
    (hRPerm : rightS.Perm (zs.drop (p + 1))) (hRSort : rightS.Pairwise (· ≤ ·)) :
    (leftS ++ zs[p]'(hPart.1) :: rightS).Perm orig ∧
      (leftS ++ zs[p]'(hPart.1) :: rightS).Pairwise (· ≤ ·) := by
  have hJoin := introsort_rec_join strictWeakOrder_u64 hPerm hPart
    hLPerm ((sortedBy_u64_iff_pairwise_le leftS).mpr hLSort)
    hRPerm ((sortedBy_u64_iff_pairwise_le rightS).mpr hRSort)
  exact ⟨hJoin.1, (sortedBy_u64_iff_pairwise_le _).mp hJoin.2⟩

private theorem nb_sorted_equal_pivot_join {orig zs rightS : List (BitVec 64)}
    {sentVal : BitVec 64} {kEq : Nat}
    (hPerm : zs.Perm orig) (hkN : kEq ≤ zs.length)
    (hEqL : ∀ t (ht : t < zs.length), t < kEq → zs[t]'ht = sentVal)
    (hGtR : ∀ t (ht : t < zs.length), kEq ≤ t → sentVal < zs[t]'ht)
    (hRPerm : rightS.Perm (zs.drop kEq)) (hRSort : rightS.Pairwise (· ≤ ·)) :
    (zs.take kEq ++ rightS).Perm orig ∧ (zs.take kEq ++ rightS).Pairwise (· ≤ ·) := by
  have hLenTake : (zs.take kEq).length = kEq := by rw [List.length_take]; omega
  have hPermOut : (zs.take kEq ++ rightS).Perm orig := by
    have h1 : (zs.take kEq ++ rightS).Perm (zs.take kEq ++ zs.drop kEq) :=
      List.Perm.append_left _ hRPerm
    rw [List.take_append_drop] at h1
    exact h1.trans hPerm
  have hSortOut : SortedBy u64Lt (zs.take kEq ++ rightS) := by
    refine sortedBy_of_equal_pivot_join strictWeakOrder_u64 (pivot := sentVal) (k := kEq)
      (by rw [List.length_append, hLenTake]; omega) ?_ ?_ ?_
    · intro i hi hlt
      have hEq : (zs.take kEq ++ rightS)[i]'hi = sentVal := by
        rw [List.getElem_append_left (by omega), List.getElem_take]
        exact hEqL i (by omega) hlt
      rw [hEq]
      exact ⟨(nb_u64Lt_false_iff_le _ _).mpr (BitVec.le_refl _),
        (nb_u64Lt_false_iff_le _ _).mpr (BitVec.le_refl _)⟩
    · intro j hj hge
      have hMem : (zs.take kEq ++ rightS)[j]'hj ∈ zs.drop kEq := by
        rw [List.getElem_append_right (by omega)]
        exact hRPerm.subset (List.getElem_mem _)
      rw [List.mem_iff_getElem] at hMem
      rcases hMem with ⟨idx, hidx, hEq⟩
      rw [List.getElem_drop] at hEq
      have hGt : sentVal < zs[kEq + idx]'(by rw [List.length_drop] at hidx; omega) :=
        hGtR (kEq + idx) (by rw [List.length_drop] at hidx; omega) (by omega)
      rw [← hEq]
      exact (nb_u64Lt_false_iff_le _ _).mpr (BitVec.le_of_lt hGt)
    · have hDrop : (zs.take kEq ++ rightS).drop kEq = rightS := by
        rw [List.drop_append_of_le_length (by omega)]
        simp []
      rw [hDrop]
      exact (sortedBy_u64_iff_pairwise_le rightS).mpr hRSort
  exact ⟨hPermOut, (sortedBy_u64_iff_pairwise_le _).mp hSortOut⟩

private theorem nb_part_right_ge_pivot {zs : List (BitVec 64)} {p : Nat}
    (hPart : IsPartitionedAt u64Lt zs p) :
    ∀ x ∈ zs.drop (p + 1), zs[p]'(hPart.1) ≤ x := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [List.getElem_drop]
  exact (nb_u64Lt_false_iff_le _ _).mp
    (hPart.2.2 hPart.1 (p + 1 + j) (by rw [List.length_drop] at hj; omega) (by omega))

private theorem nb_insSort_call_pre {first last : BitVec 64} {ys : List (BitVec 64)} {F : SepProp}
    (hLast : last = first + BitVec.ofNat 64 (8 * ys.length)) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      (V4CallSpec.ofCallSpecExact 1 2 1 (stdInsertionSortIncompleteU64Spec ys 0)).pre
        [.int .w64 first, .int .w64 last] ∗ F := by
  change (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
    (⌜last = first + BitVec.ofNat 64 (8 * ys.length)⌝ ∗ ptsTo first .full (u64ListBytes ys)) ∗ F
  exact sepConj_mono_left F (pure_sepConj_intro_left hLast (Entails.refl _))

private theorem nb_partialSort_call_pre {first last : BitVec 64} {ys : List (BitVec 64)}
    {F : SepProp} (hLast : last = first + BitVec.ofNat 64 (8 * ys.length)) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      (V4CallSpec.ofCallSpecExact 3 3 0 (stdPartialSortImplU64VoidSpec ys 0)).pre
        [.int .w64 first, .int .w64 last, .int .w64 last] ∗ F := by
  change (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
    (⌜last = last ∧ last = first + BitVec.ofNat 64 (8 * ys.length)⌝ ∗
      ptsTo first .full (u64ListBytes ys)) ∗ F
  exact sepConj_mono_left F (pure_sepConj_intro_left ⟨rfl, hLast⟩ (Entails.refl _))

/-! ## 2. Heapsort Fallback Tail Call (`B126`–`B127`) -/

/-- Blocks `B126`–`B127`: when `depth == 0` and `24 ≤ xs.length`, tail-calls
    `__partial_sort_impl(first, last, last)` via `NbIntrosortExtCalls.hPartial`. -/
private theorem wpNb_B126_partialSort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp : BitVec 64} {xs : List (BitVec 64)}
    (hExt : NbIntrosortExtCalls ext)
    (hLen : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hBound48 : 8 * xs.length ≤ 2 ^ 48)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post []) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 126
        [.int .w64 first, .int .w64 last, .int .w64 comp] := by
  have hNe : (first == last) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    rw [hLast] at heq
    have h0 : BitVec.ofNat 64 (8 * xs.length) = 0#64 := by bv_omega
    have ht := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * xs.length < 2 ^ 64 by omega)] at ht
    omega
  prog_enter; prog_steps_block
  refine nb_entails_ite_false (by simp [hNe]) ?_
  prog_enter; prog_steps_block
  refine wpProgTerm_tailCall_depth_ext (A := arm64V4Arch) (P := nbIntrosortProg) (sym := 2) (cc := 3)
    (spec := V4CallSpec.ofCallSpecExact 3 3 0 (stdPartialSortImplU64VoidSpec xs 0))
    (F := F) rfl (hExt.hPartial xs) ?_ ?_
  · simpa [envGetList, envGet] using nb_partialSort_call_pre (F := F) hLast
  · intro rets
    change (_ ∗ _ ⊢ _)
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, V4CallSpec.ofCallSpecExact,
      Bridges.mkV4GprSpec, Bridges.matchGprList]
    refine Bridges.matchGprList_sep_elim0 ?_
    change ((∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u64ListBytes sorted)) ∗ F) ⊢ post []
    refine nb_sepExists_sepConj_elim_left fun sorted => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hPerm, hSort⟩ => ?_)
    exact hPost sorted hPerm hSort

/-! ## 3. Main Tail-Recursive Dispatch Loop (`B2`) -/

/-- Strong-induction specification of the tail-recursive loop header `B2`. -/
private theorem wpNb_B2_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64}
    (hExt : NbIntrosortExtCalls ext)
    (hRec : ∀ (d' : Nat) (ys : List (BitVec 64)) (f l c lm : BitVec 64)
      (leftm : Bool) (dqS : Dfrac) (sv : BitVec 64),
      d' < d → d' < 2 ^ 64 →
      l = f + BitVec.ofNat 64 (8 * ys.length) →
      lm.getLsbD 0 = leftm →
      (leftm = false → ∀ x ∈ ys, sv ≤ x) →
      (ptsTo f .full (u64ListBytes ys) ∗
        (if leftm then emp else ptsTo (f - 8#64) dqS (Arm64.leBytes64 sv))) ⊢
        wpProgCallN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
          d 1 2
          [.int .w64 f, .int .w64 l, .int .w64 c,
           .int .w64 (BitVec.ofNat 64 d'), .int .w64 lm]
          (fun rets =>
            ⌜rets = []⌝ ∗
            (∃ₛ sorted : List (BitVec 64),
              ⌜sorted.Perm ys ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
              ptsTo f .full (u64ListBytes sorted) ∗
              (if leftm then emp else ptsTo (f - 8#64) dqS (Arm64.leBytes64 sv)))))
    (fuel : Nat) :
    ∀ (xs : List (BitVec 64)) (first last comp lmVal : BitVec 64)
      (depthCur : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : BitVec 64)
      (F : SepProp) (post : List Val → SepProp),
      xs.length ≤ fuel →
      depthCur ≤ d →
      depthCur < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (8 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (leftmost = false → ∀ x ∈ xs, sentVal ≤ x) →
      (∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
        (ptsTo first .full (u64ListBytes sorted) ∗
          (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
          post []) →
      (ptsTo first .full (u64ListBytes xs) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 2
          [.int .w64 last, .int .w64 comp, .int .w64 (BitVec.ofNat 64 depthCur),
           .int .w64 lmVal, .int .w64 first] := by
  refine Nat.strongRecOn fuel fun n ih => ?_
  intro xs first last comp lmVal depthCur leftmost dqSent sentVal F post
    hFuel hDepthLe hDepthLt hLast hLm hSentLe hPost
  let sentProp : SepProp :=
    if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)
  refine Entails.trans (sepConj_mono_left (sentProp ∗ F)
    (nb_ptsTo_u64List_len_bound first .full xs)) ?_
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hBound48 => ?_)
  have hBound64 : 8 * xs.length ≤ 2 ^ 64 := by omega
  have hLt48 : xs.length < 2 ^ 48 := by omega
  have hSubLen : (last - first).sshiftRight 3 = BitVec.ofNat 64 xs.length := by
    rw [hLast, show first + BitVec.ofNat 64 (8 * xs.length) - first =
      BitVec.ofNat 64 (8 * xs.length) by bv_omega]
    exact nb_bv64_asr3_eight_mul xs.length (by omega)
  prog_enter; prog_steps_block
  by_cases hGe3 : 3 ≤ xs.length
  · refine nb_entails_ite_true (by rw [hSubLen, nb_bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
    -- B6: len == 3?
    prog_enter; prog_steps_block
    by_cases hEq3 : xs.length = 3
    · refine nb_entails_ite_true (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq3]) ?_
      exact wpNb_B109_sort3 hEq3 hLast hPost
    · refine nb_entails_ite_false (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq3]) ?_
      -- B7: len == 4?
      prog_enter; prog_steps_block
      by_cases hEq4 : xs.length = 4
      · refine nb_entails_ite_true
          (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq4]) ?_
        exact wpNb_B112_sort4 hEq4 hLast hPost
      · refine nb_entails_ite_false
          (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq4]) ?_
        -- B8: len == 5?
        prog_enter; prog_steps_block
        by_cases hEq5 : xs.length = 5
        · refine nb_entails_ite_true
            (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq5]) ?_
          exact wpNb_B104_sort5 hEq5 hLast hPost
        · refine nb_entails_ite_false
            (by rw [hSubLen, nb_bv64_len_eq hLt48 (by omega)]; simp [hEq5]) ?_
          -- B9: len ≤ 23?
          prog_enter; prog_steps_block
          by_cases hLe23 : xs.length ≤ 23
          · refine nb_entails_ite_true
              (by rw [hSubLen, nb_bv64_len_sle23 hLt48]; simp [hLe23]) ?_
            exact wpNb_B115_insSort hLast hLm hSentLe hPost
          · refine nb_entails_ite_false
              (by rw [hSubLen, nb_bv64_len_sle23 hLt48]; simp [hLe23]) ?_
            have hGe24 : 24 ≤ xs.length := by omega
            -- B10: depth == 0?
            prog_enter; prog_steps_block
            cases depthCur with
            | zero =>
              refine nb_entails_ite_true (by simp) ?_
              exact wpNb_B126_partialSort hExt hGe24 hLast hBound48 hPost
            | succ depth' =>
              refine nb_entails_ite_false
                (by rw [nb_bv64_depth_eq0 hDepthLt]; simp) ?_
              rw [hSubLen]
              -- B11: pivot selection -> B59
              refine wpNb_B11_pivot hGe24 hLast fun ys hPermY hSentRight => ?_
              have hLenY : ys.length = xs.length := hPermY.length_eq
              have hLastY : last = first + BitVec.ofNat 64 (8 * ys.length) := by
                rw [hLenY]; exact hLast
              have hSentLeY : leftmost = false → ∀ x ∈ ys, sentVal ≤ x := by
                intro hlm x hx; exact hSentLe hlm x (hPermY.subset hx)
              -- Shared B82 handler: recurse on left [first, pivotPtr), tail-loop on right [pivotPtr+8, last)
              have hB82 : ∀ (zs : List (BitVec 64)) (p : Nat),
                  zs.Perm ys → IsPartitionedAt u64Lt zs p →
                  (ptsTo first .full (u64ListBytes zs) ∗ sentProp ∗ F) ⊢
                    wpNbBlk ext onExit d ab post 82
                      [.int .w64 first, .int .w64 last, .int .w64 comp,
                       .int .w64 (BitVec.ofNat 64 depth'), .int .w64 lmVal,
                       .int .w64 (first + BitVec.ofNat 64 (8 * p))] := by
                intro zs p hPermZ hPartZ
                have hLenZ : zs.length = xs.length := hPermZ.length_eq.trans hLenY
                have hp : p < zs.length := hPartZ.1
                have hLenL : (zs.take p).length = p := by rw [List.length_take]; omega
                have hLenR : (zs.drop (p + 1)).length = zs.length - (p + 1) := List.length_drop
                have hLastL : first + BitVec.ofNat 64 (8 * p) =
                    first + BitVec.ofNat 64 (8 * (zs.take p).length) := by rw [hLenL]
                have hLastR : last = (first + BitVec.ofNat 64 (8 * (p + 1))) +
                    BitVec.ofNat 64 (8 * (zs.drop (p + 1)).length) := by
                  rw [hLast, ← hLenZ, hLenR]
                  exact nb_bv64_last_sub_drop first (by omega)
                have hSentLeL : leftmost = false → ∀ x ∈ zs.take p, sentVal ≤ x := by
                  intro hlm x hx
                  exact hSentLeY hlm x (hPermZ.subset (List.mem_of_mem_take hx))
                have hSentLeR : ∀ x ∈ zs.drop (p + 1), zs[p]'hp ≤ x :=
                  nb_part_right_ge_pivot hPartZ
                have hSplit := u64Array_split3 first .full zs p hp (by rw [hLenZ]; exact hBound64)
                rw [hSplit]
                prog_enter; prog_steps_block
                -- Op.call 1 2 [first, pivotPtr, comp, depth', lmArg]
                refine wpProgOps_call_depth_lemma (A := arm64V4Arch) (P := nbIntrosortProg) (sym := 1) (cc := 2)
                  (F := ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                    ptsTo (first + BitVec.ofNat 64 (8 * (p + 1))) .full (u64ListBytes (zs.drop (p + 1))) ∗ F)
                  (hSpec := by
                    dsimp only [envGetList, envGet]
                    exact hRec depth' (zs.take p) first (first + BitVec.ofNat 64 (8 * p)) comp
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 lmVal &&& 1#32))
                      leftmost dqSent sentVal (by omega) (by omega) hLastL
                      (by rw [nb_bv64_zext32_trunc32_and1_lsb0, hLm]) hSentLeL)
                  (by change (_ ⊢ _ ∗ _); dsimp only [sentProp]; sep_perm) ?_
                intro rets
                change (_ ∗ _ ⊢ _)
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun hRets => ?_)
                subst hRets
                refine nb_sepExists_sepConj_elim_left fun leftS => ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun ⟨hLPerm, hLSort⟩ => ?_)
                have hLenLS : leftS.length = p := by rw [hLPerm.length_eq, hLenL]
                prog_steps_block
                rw [nb_bv64_eight_mul_add_eight]
                have hSub8 : (first + BitVec.ofNat 64 (8 * (p + 1))) - 8#64 =
                    first + BitVec.ofNat 64 (8 * p) := nb_bv64_eight_mul_sub_eight first (by omega)
                have hTail := ih (zs.drop (p + 1)).length (by rw [hLenR]; omega)
                  (zs.drop (p + 1)) (first + BitVec.ofNat 64 (8 * (p + 1))) last comp 0#64
                  depth' false .full (zs[p]'hp)
                  (ptsTo first .full (u64ListBytes leftS) ∗ sentProp ∗ F) post
                  (Nat.le_refl _) (by omega) (by omega) hLastR rfl
                  (fun _ => hSentLeR) ?_
                · simp only [Bool.false_eq_true, ite_false, hSub8] at hTail
                  exact Entails.trans (by sep_perm) hTail
                · intro rightS hRPerm hRSort
                  simp only [Bool.false_eq_true, ite_false, hSub8]
                  have hJoin := nb_sorted_rec_join (hPermZ.trans hPermY) hPartZ
                    hLPerm hLSort hRPerm hRSort
                  have hArr := nb_u64Array_join3 first .full leftS (zs[p]'hp) rightS
                    (by rw [hLenLS, hRPerm.length_eq, hLenR, hLenZ]; omega)
                  rw [hLenLS] at hArr
                  refine Entails.trans ?_ (hPost (leftS ++ zs[p]'hp :: rightS) hJoin.1 hJoin.2)
                  rw [← hArr]
                  sep_perm
              -- B59 dispatch -> B61 (B80/B82) or B83 (B101 -> B2)
              refine wpNb_B59_dispatch (depth := depth') (leftmost := leftmost) (dqSent := dqSent)
                (sentVal := sentVal) (by omega) hLastY hLm hSentLeY hSentRight ?_ hB82 ?_
              · -- B80: two __insertion_sort_incomplete calls on left & right
                intro zs p hPermZ hPartZ
                have hLenZ : zs.length = xs.length := hPermZ.length_eq.trans hLenY
                have hp : p < zs.length := hPartZ.1
                have hLenL : (zs.take p).length = p := by rw [List.length_take]; omega
                have hLenR : (zs.drop (p + 1)).length = zs.length - (p + 1) := List.length_drop
                have hLastL : first + BitVec.ofNat 64 (8 * p) =
                    first + BitVec.ofNat 64 (8 * (zs.take p).length) := by rw [hLenL]
                have hLastR : last = (first + BitVec.ofNat 64 (8 * (p + 1))) +
                    BitVec.ofNat 64 (8 * (zs.drop (p + 1)).length) := by
                  rw [hLast, ← hLenZ, hLenR]
                  exact nb_bv64_last_sub_drop first (by omega)
                have hSplit := u64Array_split3 first .full zs p hp (by rw [hLenZ]; exact hBound64)
                rw [hSplit]
                prog_enter; prog_steps_block
                -- First Op.call 0 1: __insertion_sort_incomplete(first, pivotPtr)
                refine wpProgOps_call_depth_ext (A := arm64V4Arch) (P := nbIntrosortProg) (sym := 0) (cc := 1)
                  (spec := V4CallSpec.ofCallSpecExact 1 2 1
                    (stdInsertionSortIncompleteU64Spec (zs.take p) 0))
                  rfl (hExt.hIns (zs.take p))
                  (F := ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                    ptsTo (first + BitVec.ofNat 64 (8 * (p + 1))) .full (u64ListBytes (zs.drop (p + 1))) ∗
                    sentProp ∗ F)
                  (by
                    refine Entails.trans (by sep_perm) ?_
                    simpa [envGetList, envGet, BitVec.or_zero, BitVec.zero_or] using
                      nb_insSort_call_pre (F := ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                        ptsTo (first + BitVec.ofNat 64 (8 * (p + 1))) .full (u64ListBytes (zs.drop (p + 1))) ∗
                        sentProp ∗ F) hLastL) ?_
                intro retsL
                change (_ ∗ _ ⊢ _)
                dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD_some, V4CallSpec.ofCallSpecExact,
                  Bridges.mkV4GprSpec, Bridges.matchGprList]
                refine Bridges.matchGprList_sep_elim1 (Q := fun rs => wpOps _ _ _ _ _ _ _ (rs.reverse ++ _) _) fun rL => ?_
                change ((∃ₛ ys : List (BitVec 64),
                    ⌜ys.Perm (zs.take p) ∧ (rL.getLsbD 0 = true → ys.Pairwise (· ≤ ·))⌝ ∗
                    ptsTo first .full (u64ListBytes ys)) ∗ _) ⊢ _
                refine nb_sepExists_sepConj_elim_left fun left1 => ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun ⟨hPermL1, hSortL1⟩ => ?_)
                have hLenL1 : left1.length = p := by rw [hPermL1.length_eq, hLenL]
                prog_steps_block
                -- Second Op.call 0 1: __insertion_sort_incomplete(pivotPtr + 8, last)
                refine wpProgOps_call_depth_ext (A := arm64V4Arch) (P := nbIntrosortProg) (sym := 0) (cc := 1)
                  (spec := V4CallSpec.ofCallSpecExact 1 2 1
                    (stdInsertionSortIncompleteU64Spec (zs.drop (p + 1)) 0))
                  rfl (hExt.hIns (zs.drop (p + 1)))
                  (F := ptsTo first .full (u64ListBytes left1) ∗
                    ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                    sentProp ∗ F)
                  (by
                    change (_ ⊢ _ ∗ _)
                    dsimp only [envGetList, List.map, envGet, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                    rw [nb_bv64_eight_mul_add_eight]
                    exact Entails.trans (by sep_perm)
                      (nb_insSort_call_pre (F := ptsTo first .full (u64ListBytes left1) ∗
                        ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                        sentProp ∗ F) hLastR)) ?_
                intro retsR
                change (_ ∗ _ ⊢ _)
                dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD_some, V4CallSpec.ofCallSpecExact,
                  Bridges.mkV4GprSpec, Bridges.matchGprList]
                refine Bridges.matchGprList_sep_elim1 (Q := fun rs => wpOps _ _ _ _ _ _ _ (rs.reverse ++ _) _) fun rR => ?_
                rw [nb_bv64_eight_mul_add_eight]
                change ((∃ₛ ys : List (BitVec 64),
                    ⌜ys.Perm (zs.drop (p + 1)) ∧ (rR.getLsbD 0 = true → ys.Pairwise (· ≤ ·))⌝ ∗
                    ptsTo (first + BitVec.ofNat 64 (8 * (p + 1))) .full (u64ListBytes ys)) ∗ _) ⊢ _
                refine nb_sepExists_sepConj_elim_left fun right1 => ?_
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
                  (pure_sepConj_elim_left fun ⟨hPermR1, hSortR1⟩ => ?_)
                have hLenR1 : right1.length = zs.length - (p + 1) := by rw [hPermR1.length_eq, hLenR]
                prog_steps_block
                cases hRBit : rR.getLsbD 0 with
                | true =>
                  refine nb_entails_ite_true (by rw [nb_bv64_and1_ne0, hRBit]) ?_
                  -- B102: right1 is sorted; check left1
                  have hRSorted : right1.Pairwise (· ≤ ·) := hSortR1 hRBit
                  prog_enter; prog_steps_block
                  cases hLBit : rL.getLsbD 0 with
                  | false =>
                    refine nb_entails_ite_true
                      (by rw [nb_bv64_and1_eq0, nb_bv64_zext32_trunc32_lsb0, hLBit]; rfl) ?_
                    -- B1 -> B2: tail-loop on left1 (preserving leftmost & sentVal)
                    prog_enter; prog_steps_block
                    have hSentLeL1 : leftmost = false → ∀ x ∈ left1, sentVal ≤ x := by
                      intro hlm x hx
                      exact hSentLeY hlm x (hPermZ.subset (List.mem_of_mem_take (hPermL1.subset hx)))
                    have hTail := ih left1.length (by rw [hLenL1]; omega)
                      left1 first (first + BitVec.ofNat 64 (8 * p)) comp lmVal
                      depth' leftmost dqSent sentVal
                      (ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗
                        ptsTo (first + BitVec.ofNat 64 (8 * (p + 1))) .full (u64ListBytes right1) ∗ F)
                      post (Nat.le_refl _) (by omega) (by omega) (by rw [hLenL1]) hLm hSentLeL1 ?_
                    · exact Entails.trans (by sep_perm) hTail
                    · intro leftS hLSPerm hLSSort
                      have hJoin := nb_sorted_rec_join (hPermZ.trans hPermY) hPartZ
                        (hLSPerm.trans hPermL1) hLSSort hPermR1 hRSorted
                      have hArr := nb_u64Array_join3 first .full leftS (zs[p]'hp) right1
                        (by rw [hLSPerm.length_eq, hLenL1, hLenR1, hLenZ]; omega)
                      rw [hLSPerm.length_eq, hLenL1] at hArr
                      refine Entails.trans ?_
                        (hPost (leftS ++ zs[p]'hp :: right1) hJoin.1 hJoin.2)
                      rw [← hArr]
                      sep_perm
                  | true =>
                    refine nb_entails_ite_false
                      (by rw [nb_bv64_and1_eq0, nb_bv64_zext32_trunc32_lsb0, hLBit]; rfl) ?_
                    -- B103 -> B171: both halves sorted!
                    prog_enter; prog_term; prog_term
                    refine wpNb_B171 ?_
                    have hJoin := nb_sorted_rec_join (hPermZ.trans hPermY) hPartZ
                      hPermL1 (hSortL1 hLBit) hPermR1 hRSorted
                    have hArr := nb_u64Array_join3 first .full left1 (zs[p]'hp) right1
                      (by rw [hLenL1, hLenR1, hLenZ]; omega)
                    rw [hLenL1] at hArr
                    refine Entails.trans ?_
                      (hPost (left1 ++ zs[p]'hp :: right1) hJoin.1 hJoin.2)
                    rw [← hArr]
                    sep_perm
                | false =>
                  refine nb_entails_ite_false (by rw [nb_bv64_and1_ne0, hRBit]) ?_
                  -- B81: right1 NOT sorted; check left1
                  prog_enter; prog_steps_block
                  cases hLBit : rL.getLsbD 0 with
                  | true =>
                    refine nb_entails_ite_true
                      (by rw [nb_bv64_and1_ne0, nb_bv64_zext32_trunc32_lsb0, hLBit]) ?_
                    -- Tail-loop on right1 keeping lmVal (sentinel at pivotPtr if leftmost = false)
                    have hLSorted : left1.Pairwise (· ≤ ·) := hSortL1 hLBit
                    have hSub8 : (first + BitVec.ofNat 64 (8 * (p + 1))) - 8#64 =
                        first + BitVec.ofNat 64 (8 * p) := nb_bv64_eight_mul_sub_eight first (by omega)
                    have hSentLeR1 : leftmost = false → ∀ x ∈ right1, zs[p]'hp ≤ x := by
                      intro _ x hx
                      exact nb_part_right_ge_pivot hPartZ x (hPermR1.subset hx)
                    cases leftmost with
                    | true =>
                      simp only [ite_true] at sentProp hPost ⊢
                      have hTail := ih right1.length (by rw [hLenR1]; omega)
                        right1 (first + BitVec.ofNat 64 (8 * (p + 1))) last comp lmVal
                        depth' true .full (zs[p]'hp)
                        (ptsTo first .full (u64ListBytes left1) ∗
                          ptsTo (first + BitVec.ofNat 64 (8 * p)) .full (Arm64.leBytes64 (zs[p]'hp)) ∗ F)
                        post (Nat.le_refl _) (by omega) (by omega)
                        (by rw [hLenR1, ← hLenR]; exact hLastR) hLm (fun h => by cases h) ?_
                      · simp only [ite_true] at hTail
                        dsimp only [sentProp]; simp only [ite_true]
                        exact Entails.trans (by sep_perm) hTail
                      · intro rightS hRSPerm hRSSort
                        simp only [ite_true]
                        have hJoin := nb_sorted_rec_join (hPermZ.trans hPermY) hPartZ
                          hPermL1 hLSorted (hRSPerm.trans hPermR1) hRSSort
                        have hArr := nb_u64Array_join3 first .full left1 (zs[p]'hp) rightS
                          (by rw [hLenL1, hRSPerm.length_eq, hLenR1, hLenZ]; omega)
                        rw [hLenL1] at hArr
                        refine Entails.trans ?_
                          (hPost (left1 ++ zs[p]'hp :: rightS) hJoin.1 hJoin.2)
                        rw [← hArr]
                        sep_perm
                    | false =>
                      simp only [Bool.false_eq_true, ite_false] at sentProp hPost ⊢
                      have hTail := ih right1.length (by rw [hLenR1]; omega)
                        right1 (first + BitVec.ofNat 64 (8 * (p + 1))) last comp lmVal
                        depth' false .full (zs[p]'hp)
                        (ptsTo first .full (u64ListBytes left1) ∗
                          ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F)
                        post (Nat.le_refl _) (by omega) (by omega)
                        (by rw [hLenR1, ← hLenR]; exact hLastR) hLm hSentLeR1 ?_
                      · simp only [Bool.false_eq_true, ite_false, hSub8] at hTail
                        dsimp only [sentProp]; simp only [Bool.false_eq_true, ite_false]
                        exact Entails.trans (by sep_perm) hTail
                      · intro rightS hRSPerm hRSSort
                        simp only [Bool.false_eq_true, ite_false, hSub8]
                        have hJoin := nb_sorted_rec_join (hPermZ.trans hPermY) hPartZ
                          hPermL1 hLSorted (hRSPerm.trans hPermR1) hRSSort
                        have hArr := nb_u64Array_join3 first .full left1 (zs[p]'hp) rightS
                          (by rw [hLenL1, hRSPerm.length_eq, hLenR1, hLenZ]; omega)
                        rw [hLenL1] at hArr
                        refine Entails.trans ?_
                          (hPost (left1 ++ zs[p]'hp :: rightS) hJoin.1 hJoin.2)
                        rw [← hArr]
                        sep_perm
                  | false =>
                    refine nb_entails_ite_false
                      (by rw [nb_bv64_and1_ne0, nb_bv64_zext32_trunc32_lsb0, hLBit]) ?_
                    -- Neither sorted -> B82 on rejoined partitioned array zs'
                    have hPart' := nb_isPartitionedAt_perm_lr hPartZ hPermL1 hPermR1
                    have hArr := nb_u64Array_join3 first .full left1 (zs[p]'hp) right1
                      (by rw [hLenL1, hLenR1, hLenZ]; omega)
                    rw [hLenL1] at hArr
                    refine Entails.trans ?_ (hB82 (left1 ++ zs[p]'hp :: right1) p
                      (hPart'.1.trans hPermZ) hPart'.2)
                    rw [← hArr]
                    sep_perm
              · -- B101 -> B2 (equal-to-sentinel partition on left)
                intro hlmF zs kEq hPermZ hk1 hkN hEqL hGtR
                subst hlmF
                simp only [Bool.false_eq_true, ite_false] at sentProp hPost ⊢
                have hLenZ : zs.length = xs.length := hPermZ.length_eq.trans hLenY
                have hLenDrop : (zs.drop kEq).length = zs.length - kEq := List.length_drop
                have hLastDrop : last = (first + BitVec.ofNat 64 (8 * kEq)) +
                    BitVec.ofNat 64 (8 * (zs.drop kEq).length) := by
                  rw [hLast, ← hLenZ, hLenDrop]
                  exact nb_bv64_last_sub_drop first hkN
                have hSub8 : (first + BitVec.ofNat 64 (8 * kEq)) - 8#64 =
                    first + BitVec.ofNat 64 (8 * (kEq - 1)) :=
                  nb_bv64_eight_mul_sub_eight first (by omega)
                have hSplit1 := u64Array_split_at first .full zs kEq hkN
                  (by rw [hLenZ]; exact hBound64)
                have hLenTake : (zs.take kEq).length = kEq := by rw [List.length_take]; omega
                have hSplit2 := u64Array_split_at first .full (zs.take kEq) (kEq - 1)
                  (by omega) (by rw [hLenTake]; omega)
                have hDropLast : (zs.take kEq).drop (kEq - 1) = [sentVal] := by
                  have h1 : (zs.take kEq).drop (kEq - 1) = [(zs.take kEq)[kEq - 1]'(by omega)] := by
                    rw [List.drop_eq_getElem_cons (by omega)]
                    have hNil : ((zs.take kEq).drop ((kEq - 1) + 1)).length = 0 := by
                      rw [List.length_drop, hLenTake]; omega
                    rw [List.eq_nil_of_length_eq_zero hNil]
                  rw [h1, List.getElem_take, hEqL (kEq - 1) (by omega) (by omega)]
                have hDropLastBytes : u64ListBytes ((zs.take kEq).drop (kEq - 1)) =
                    Arm64.leBytes64 sentVal := by
                  rw [hDropLast, u64ListBytes_cons, u64ListBytes_nil, List.append_nil]
                have hSentLeDrop : ∀ x ∈ zs.drop kEq, sentVal ≤ x := by
                  intro x hx
                  rw [List.mem_iff_getElem] at hx
                  rcases hx with ⟨j, hj, rfl⟩
                  rw [List.getElem_drop]
                  exact BitVec.le_of_lt (hGtR (kEq + j) (by rw [List.length_drop] at hj; omega) (by omega))
                rw [hSplit1, hSplit2, hDropLastBytes]
                have hTail := ih (zs.drop kEq).length (by rw [hLenDrop]; omega)
                  (zs.drop kEq) (first + BitVec.ofNat 64 (8 * kEq)) last comp 0#64
                  depth' false .full sentVal
                  (ptsTo first .full (u64ListBytes ((zs.take kEq).take (kEq - 1))) ∗
                    ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F)
                  post (Nat.le_refl _) (by omega) (by omega) hLastDrop rfl
                  (fun _ => hSentLeDrop) ?_
                · simp only [Bool.false_eq_true, ite_false, hSub8] at hTail
                  exact Entails.trans (by sep_perm) hTail
                · intro rightS hRPerm hRSort
                  simp only [Bool.false_eq_true, ite_false, hSub8]
                  have hJoin := nb_sorted_equal_pivot_join (hPermZ.trans hPermY) hkN
                    hEqL hGtR hRPerm hRSort
                  have hArr1 := nb_u64Array_join2 first .full (zs.take kEq) rightS
                    (by rw [hLenTake, hRPerm.length_eq, hLenDrop, hLenZ]; omega)
                  rw [hLenTake] at hArr1
                  refine Entails.trans ?_ (hPost (zs.take kEq ++ rightS) hJoin.1 hJoin.2)
                  rw [← hArr1, hSplit2, hDropLastBytes]
                  sep_perm
  · -- xs.length ≤ 2: B3 -> B171 (len ≤ 1) or B4 -> B5 -> B107 (len = 2)
    refine nb_entails_ite_false (by rw [hSubLen, nb_bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
    prog_enter; prog_steps_block
    by_cases hLe1 : xs.length ≤ 1
    · refine nb_entails_ite_false (by rw [hSubLen, nb_bv64_len_uge2 hLt48]; simp; omega) ?_
      exact wpNb_B171 (hPost xs (List.Perm.refl xs) (nb_pairwise_le_of_len_le1 hLe1))
    · have hEq2 : xs.length = 2 := by omega
      refine nb_entails_ite_true (by rw [hSubLen, nb_bv64_len_uge2 hLt48]; simp; omega) ?_
      prog_enter; prog_steps_block
      refine nb_entails_ite_false (by simp [bne, hSubLen, hEq2]) ?_
      prog_enter; prog_term; prog_term
      exact wpNb_B107_sort2 hEq2 hLast hPost

/-! ## 4. Depth-Indexed Self-Recursive `wpProgCallN` Specification -/

/-- Depth-indexed `MidProg` specification for `std::__1::__introsort<u64_struct*, false>`
    (`sym := 1, cc := 2`) at recursion depth budget `d + 1` (valid for all `depth ≤ d`). -/
theorem wpProgCallN_nbIntrosort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    (hExt : NbIntrosortExtCalls ext) (d : Nat) :
    ∀ (depth : Nat) (xs : List (BitVec 64)) (first last comp lmVal : BitVec 64)
      (leftmost : Bool) (dqSent : Dfrac) (sentVal : BitVec 64),
      depth ≤ d →
      depth < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (8 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (leftmost = false → ∀ x ∈ xs, sentVal ≤ x) →
      (ptsTo first .full (u64ListBytes xs) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal))) ⊢
        wpProgCallN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
          (d + 1) 1 2
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 depth), .int .w64 lmVal]
          (fun rets =>
            ⌜rets = []⌝ ∗
            (∃ₛ sorted : List (BitVec 64),
              ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
              ptsTo first .full (u64ListBytes sorted) ∗
              (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)))) := by
  refine Nat.strongRecOn d fun k ih => ?_
  intro depth xs first last comp lmVal leftmost dqSent sentVal hDepthLe hDepthLt hLast hLm hSentLe
  have hRec : ∀ (d' : Nat) (ys : List (BitVec 64)) (f l c lm : BitVec 64)
      (leftm : Bool) (dqS : Dfrac) (sv : BitVec 64),
      d' < k → d' < 2 ^ 64 →
      l = f + BitVec.ofNat 64 (8 * ys.length) →
      lm.getLsbD 0 = leftm →
      (leftm = false → ∀ x ∈ ys, sv ≤ x) →
      (ptsTo f .full (u64ListBytes ys) ∗
        (if leftm then emp else ptsTo (f - 8#64) dqS (Arm64.leBytes64 sv))) ⊢
        wpProgCallN arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
          k 1 2
          [.int .w64 f, .int .w64 l, .int .w64 c,
           .int .w64 (BitVec.ofNat 64 d'), .int .w64 lm]
          (fun rets =>
            ⌜rets = []⌝ ∗
            (∃ₛ sorted : List (BitVec 64),
              ⌜sorted.Perm ys ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
              ptsTo f .full (u64ListBytes sorted) ∗
              (if leftm then emp else ptsTo (f - 8#64) dqS (Arm64.leBytes64 sv)))) := by
    intro d' ys f l c lm leftm dqS sv hLt hLt64 hLY hLmY hSentY
    exact Entails.trans
      (ih d' hLt d' ys f l c lm leftm dqS sv (Nat.le_refl d') hLt64 hLY hLmY hSentY)
      (wpProgCallN_mono_depth arm64V4Arch .erased nbIntrosortProg ext { tlsBase := 0#64 } (fun o _ => onExit o)
        (Nat.succ_le_of_lt hLt) 1 2 _ _)
  refine wpProgCallN_enter_noAllocas (A := arm64V4Arch) (P := nbIntrosortProg) (sym := 1) (cc := 2)
    (mf := { fn := stdIntrosortU64NoBitset_l2, cc := 2 }) rfl rfl rfl ?_
  intro ab _
  prog_enter; prog_steps_block
  -- B0 -> B1 -> B2
  prog_enter; prog_steps_block
  have hTail := wpNb_B2_loop (d := k) (ab := ab) hExt hRec xs.length
    xs first last comp (BitVec.zeroExtend 64 (BitVec.truncate 32 lmVal))
    depth leftmost dqSent sentVal emp
    (fun rets =>
      ⌜rets = []⌝ ∗
      (∃ₛ sorted : List (BitVec 64),
        ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
        ptsTo first .full (u64ListBytes sorted) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal))))
    (Nat.le_refl _) hDepthLe hDepthLt hLast
    (by rw [nb_bv64_zext32_trunc32_lsb0, hLm]) hSentLe ?_
  · exact Entails.trans (by sep_perm) hTail
  · intro sorted hPerm hSort
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ sorted)
    refine pure_sepConj_intro_left ⟨hPerm, hSort⟩ ?_
    sep_perm

end VerifiedLibraries.Libcxx.SortU64

end
