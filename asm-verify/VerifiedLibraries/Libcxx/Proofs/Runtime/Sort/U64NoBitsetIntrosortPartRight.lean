/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortCommon
import ProofLib.Arm64.Sep.Tactics

/-!
# Partition With Equals on Right (`B61`–`B79`) for `std::__1::__introsort<u64_struct*, false>`

Verifies `wpNb_B61_partRight` (`B61`–`B79 → B80` or `B82`) on ProofLib V5 Tier 0 (`MidProg`),
producing `IsPartitionedAt u64Lt zs pIdx` at `B80` (already partitioned) or `B82` (otherwise).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

private theorem nb_part_eight_mul_add8 (i : Nat) :
    BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

private theorem nb_part_eight_mul_eq8 {i : Nat} (hi : 8 * i < 2 ^ 64) :
    (BitVec.ofNat 64 (8 * i) == 8#64) = decide (i = 1) := by
  by_cases h : i = 1
  · subst h; decide
  · have hne : BitVec.ofNat 64 (8 * i) ≠ 8#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

/-! ## 1. `__partition_with_equals_on_right` (`B61`–`B79 → B80` / `B82`) -/

/-- Shared pivot placement `B79 → B80` (if `j0 ≤ i0`) or `B82` (if `i0 < j0`), after `B78` has
    optionally moved `ys[pIdx]` into `ys[0]`. -/
private theorem wpNb_B79_place
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64}
    {orig ys : List (BitVec 64)} {i0 j0 pIdx : Nat}
    (hLen : ys.length = orig.length)
    (hpIdx : pIdx < ys.length)
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hi0 : i0 ≤ ys.length) (hj0 : j0 ≤ ys.length)
    (hPerm : (ys.set pIdx pivot).Perm orig)
    (hPart : IsPartitionedAt u64Lt (ys.set pIdx pivot) pIdx)
    (hB80 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 80
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB82 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 82
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 79
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
         .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
         .int .w64 pivot,
         .int .w64 (first + BitVec.ofNat 64 (8 * pIdx))] := by
  prog_enter
  refine wpNbOps_store_u64 (i := pIdx) (v := pivot) (by simp [envGet, Val.as64]) rfl
    hpIdx (by omega) ?_
  prog_steps_block
  rw [nb_bv64_ptr_ult_iff hVa hi0 hj0]
  by_cases hlt : i0 < j0
  · refine nb_entails_ite_true (by simp [hlt]) ?_
    exact hB82 _ pIdx hPerm hPart
  · refine nb_entails_ite_false (by simp [hlt]) ?_
    exact hB80 _ pIdx hPerm hPart

/-- Build `IsPartitionedAt` after swapping `ys[0] = pivot` with `ys[i - 1]` (or no-op if `i = 1`). -/
private theorem nb_partRight_final_inv
    {orig ys : List (BitVec 64)} {pivot : BitVec 64} {i : Nat}
    (hPerm : ys.Perm orig)
    (hi1 : 1 ≤ i) (hiN : i ≤ ys.length)
    (h0 : ys[0]'(by omega) = pivot)
    (hLt : ∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot)
    (hGe : ∀ t (ht : t < ys.length), i ≤ t → pivot ≤ ys[t]'ht) :
    let p := i - 1
    let zs := if p = 0 then ys.set 0 pivot else (ys.set 0 (ys[p]'(by omega))).set p pivot
    zs.Perm orig ∧ IsPartitionedAt u64Lt zs p := by
  intro p zs
  by_cases hp0 : p = 0
  · have hEq : zs = ys := by
      dsimp [zs]; simp only [hp0, ite_true, ← h0, List.set_getElem_self]
    rw [hEq]
    refine ⟨hPerm, by omega, ?_, ?_⟩
    · intro _ idx _ hlt; omega
    · intro hk idx hidx hgt
      have hp0' : ys[p]'hk = pivot := by simp only [hp0]; exact h0
      rw [hp0']
      exact (nb_u64Lt_false_iff_le _ _).mpr (hGe idx hidx (by omega))
  · have hEq : zs = (ys.set 0 (ys[p]'(by omega))).set p pivot := by
      dsimp [zs]; simp only [hp0, ite_false]
    rw [hEq]
    have hPermZ : ((ys.set 0 (ys[p]'(by omega))).set p pivot).Perm orig := by
      have hSw := nb_swap_set_perm (xs := ys) (i := 0) (j := p) (by omega) (by omega) (by omega)
      rw [h0] at hSw
      exact hSw.trans hPerm
    refine ⟨hPermZ, by simp; omega, ?_, ?_⟩
    · intro hk idx hidx hlt
      rw [List.getElem_set_self]
      by_cases h0idx : idx = 0
      · subst h0idx
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
        exact (nb_u64Lt_false_iff_le _ _).mpr (BitVec.le_of_lt (hLt p (by omega) (by omega) (by omega)))
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact (nb_u64Lt_false_iff_le _ _).mpr
          (BitVec.le_of_lt (hLt idx (by simp at hidx; exact hidx) (by omega) (by omega)))
    · intro hk idx hidx hgt
      rw [List.getElem_set_self, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact (nb_u64Lt_false_iff_le _ _).mpr (hGe idx (by simp at hidx; exact hidx) (by omega))

/-- Shared exit from `B78` (`pIdx ≠ 0`) into `B79`. -/
private theorem wpNb_B78_to_B79
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64}
    {orig ys : List (BitVec 64)} {i0 j0 i : Nat}
    (hPerm : ys.Perm orig)
    (hi2 : 2 ≤ i) (hiN : i ≤ ys.length)
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hi0 : i0 ≤ ys.length) (hj0 : j0 ≤ ys.length)
    (h0 : ys[0]'(by omega) = pivot)
    (hLt : ∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot)
    (hGe : ∀ t (ht : t < ys.length), i ≤ t → pivot ≤ ys[t]'ht)
    (hB80 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 80
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB82 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 82
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 78
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
         .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
         .int .w64 pivot,
         .int .w64 (first + BitVec.ofNat 64 (8 * (i - 1)))] := by
  have hFin := nb_partRight_final_inv hPerm (by omega) hiN h0 hLt hGe
  have hpNe0 : i - 1 ≠ 0 := by omega
  simp only [hpNe0, ite_false] at hFin
  prog_enter
  refine wpNbOps_load_u64 (i := i - 1) (by simp [envGet, Val.as64]) (by omega) ?_
  refine wpNbOps_store_u64 (i := 0) (v := ys[i - 1]'(by omega))
    (by simp [envGet, Val.as64]) rfl (by omega) (by omega) ?_
  prog_term; prog_term
  exact wpNb_B79_place (ys := ys.set 0 (ys[i - 1]'(by omega)))
    (by simp [hPerm.length_eq]) (by simp; omega) (by simp; exact hVa)
    (by simp; exact hi0) (by simp; exact hj0) hFin.1 hFin.2 hB80 hB82

/-- Inner forward scan `B72` (unguarded): `do { ++i; } while (a[i] < pivot)`. -/
private theorem wpNb_B72_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64}
    {ys : List (BitVec 64)} {i0 j0 j : Nat}
    (hjN : j < ys.length) (hGeJ : pivot ≤ ys[j]'hjN)
    (hCont : ∀ i' : Nat, ∀ hi' : i' < ys.length,
      1 ≤ i' → i' ≤ j →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i' → ys[t]'ht < pivot) →
      pivot ≤ ys[i']'hi' →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 73
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
           .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
           .int .w64 pivot,
           .int .w64 (ys[i']'hi'),
           .int .w64 (first + BitVec.ofNat 64 (8 * i')),
           .int .w64 (first + BitVec.ofNat 64 (8 * j))])
    (rem : Nat) :
    ∀ (i : Nat), j - i = rem → i < j →
      (∀ t (ht : t < ys.length), 1 ≤ t → t ≤ i → ys[t]'ht < pivot) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 72
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
           .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
           .int .w64 pivot,
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (first + BitVec.ofNat 64 (8 * j))] := by
  induction rem with
  | zero => intro i hrem hij; omega
  | succ rem' ih =>
    intro i hrem hij hLtI
    have hi1 : i + 1 < ys.length := by omega
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := i + 1)
      (by simp [envGet, Val.as64, nb_bv64_eight_mul_add_eight]) hi1 ?_
    prog_steps_block
    rw [nb_bv64_eight_mul_add_eight]
    cases hCmp : (ys[i + 1]'hi1).ult pivot with
    | true =>
      have hLt1 : ys[i + 1]'hi1 < pivot := (nb_bv64_ult_iff_lt _ _).mp hCmp
      have hij1 : i + 1 < j := by
        refine Classical.byContradiction fun h => ?_
        have hEq : i + 1 = j := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hGeJ) hLt1
      refine nb_entails_ite_true rfl ?_
      refine ih (i + 1) (by omega) hij1 ?_
      intro t ht ht1 htle
      by_cases hteq : t = i + 1
      · subst hteq; exact hLt1
      · exact hLtI t ht ht1 (by omega)
    | false =>
      have hGe1 : pivot ≤ ys[i + 1]'hi1 := (nb_bv64_ult_false_iff_le _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      refine hCont (i + 1) hi1 (by omega) (by omega) ?_ hGe1
      intro t ht ht1 htlt
      exact hLtI t ht ht1 (by omega)

/-- Inner backward scan `B73` (unguarded): `do { --j; } while (pivot ≤ a[j])`. -/
private theorem wpNb_B73_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot vi : BitVec 64}
    {ys : List (BitVec 64)} {i0 j0 i iPrev : Nat}
    (hPrevN : iPrev < ys.length) (hLtPrev : ys[iPrev]'hPrevN < pivot)
    (hCont : ∀ j' : Nat, ∀ hj' : j' < ys.length,
      iPrev ≤ j' →
      ys[j']'hj' < pivot →
      (∀ t (ht : t < ys.length), j' < t → pivot ≤ ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 74
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
           .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
           .int .w64 pivot, .int .w64 vi,
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (first + BitVec.ofNat 64 (8 * j')),
           .int .w64 (ys[j']'hj')])
    (j : Nat) :
    iPrev < j → j < ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot ≤ ys[t]'ht) →
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 73
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
         .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
         .int .w64 pivot, .int .w64 vi,
         .int .w64 (first + BitVec.ofNat 64 (8 * i)),
         .int .w64 (first + BitVec.ofNat 64 (8 * j))] := by
  induction j with
  | zero => intro h; omega
  | succ j' ih =>
    intro hgt hjN hGeJ
    have hj'N : j' < ys.length := by omega
    have hPtrSub : first + BitVec.ofNat 64 (8 * (j' + 1)) + 18446744073709551608#64 =
        first + BitVec.ofNat 64 (8 * j') := nb_bv64_ptr_add_neg8 first (by omega)
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64, hPtrSub]) hj'N ?_
    prog_steps_block
    rw [hPtrSub]
    cases hCmp : pivot.ule (ys[j']'hj'N) with
    | true =>
      have hGe1 : pivot ≤ ys[j']'hj'N := (nb_bv64_ule_iff_le _ _).mp hCmp
      have hgt' : iPrev < j' := by
        refine Classical.byContradiction fun h => ?_
        have hEq : j' = iPrev := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hGe1) hLtPrev
      refine nb_entails_ite_true rfl ?_
      refine ih hgt' hj'N ?_
      intro t ht hge
      by_cases hteq : t = j'
      · subst hteq; exact hGe1
      · exact hGeJ t ht (by omega)
    | false =>
      have hLt1 : ys[j']'hj'N < pivot := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      refine hCont j' hj'N (by omega) hLt1 ?_
      intro t ht hgtT
      exact hGeJ t ht (by omega)

/-- Main Hoare swap loop `B71`–`B76` → `B78`/`B79` (with `i0 < j0`, so `B79` exits to `B82`). -/
private theorem wpNb_B71_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64}
    {orig : List (BitVec 64)} {i0 j0 : Nat}
    (hVa : first.toNat + 8 * orig.length ≤ 2 ^ 48)
    (hi0 : i0 ≤ orig.length) (hj0 : j0 ≤ orig.length)
    (hB80 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 80
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB82 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm orig → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 82
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (rem : Nat) :
    ∀ (ys : List (BitVec 64)) (i j : Nat) (hi : i < ys.length) (hj : j < ys.length),
      j - i = rem → ys.Perm orig → 1 ≤ i → i < j →
      ys[0]'(by omega) = pivot →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot) →
      (∀ t (ht : t < ys.length), j < t → pivot ≤ ys[t]'ht) →
      pivot ≤ ys[i]'hi → ys[j]'hj < pivot →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 71
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j0)),
           .int .w64 (first + BitVec.ofNat 64 (8 * i0)),
           .int .w64 pivot,
           .int .w64 (ys[i]'hi),
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (first + BitVec.ofNat 64 (8 * j)),
           .int .w64 (ys[j]'hj)] := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ys i j hi hj hrem hPerm hi1 hij h0 hLtI hGeJ hGeI hLtJ
    have hLen : ys.length = orig.length := hPerm.length_eq
    have hVaY : first.toNat + 8 * ys.length ≤ 2 ^ 48 := by rw [hLen]; exact hVa
    prog_enter
    refine wpNbOps_store_u64 (i := i) (v := ys[j]'hj) (by simp [envGet, Val.as64]) rfl
      hi (by omega) ?_
    refine wpNbOps_store_u64 (i := j) (v := ys[i]'hi) (by simp [envGet, Val.as64]) rfl
      (by simp; exact hj) (by simp; omega) ?_
    prog_term; prog_term
    let ys1 := (ys.set i (ys[j]'hj)).set j (ys[i]'hi)
    have hPerm1 : ys1.Perm orig := (nb_swap_set_perm hi hj (by omega)).trans hPerm
    have hLen1 : ys1.length = ys.length := by simp [ys1]
    have h01 : ys1[0]'(by rw [hLen1]; omega) = pivot := by
      simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact h0
    have hI1 : ys1[i]'(by rw [hLen1]; exact hi) < pivot := by
      simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; exact hLtJ
    have hJ1 : pivot ≤ ys1[j]'(by rw [hLen1]; exact hj) := by
      simp only [ys1]; rw [List.getElem_set_self]; exact hGeI
    have hLtI1 : ∀ t (ht : t < ys1.length), 1 ≤ t → t ≤ i → ys1[t]'ht < pivot := by
      intro t ht ht1 htle
      by_cases hteq : t = i
      · subst hteq; exact hI1
      · simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hLtI t (by rw [← hLen1]; exact ht) ht1 (by omega)
    have hGeJ1 : ∀ t (ht : t < ys1.length), j ≤ t → pivot ≤ ys1[t]'ht := by
      intro t ht hge
      by_cases hteq : t = j
      · subst hteq; exact hJ1
      · simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hGeJ t (by rw [← hLen1]; exact ht) (by omega)
    -- B72 forward scan -> B73 backward scan -> B74 loop test
    refine wpNb_B72_scan (ys := ys1) (by rw [hLen1]; exact hj) hJ1 ?_ (j - i) i rfl hij hLtI1
    intro i' hi' hi'1 hi'le hLtI' hGeI'
    refine wpNb_B73_scan (ys := ys1) (iPrev := i) (by rw [hLen1]; exact hi) hI1 ?_ j hij
      (by rw [hLen1]; exact hj) hGeJ1
    intro j' hj' hiPrevLe hLtJ' hGeJ'
    prog_enter; prog_steps_block
    have hUlt := nb_bv64_ptr_ult_iff (base := first) (n := ys1.length) (i := i') (j := j')
      (by rw [hLen1]; exact hVaY) (by omega) (by omega)
    by_cases hContLoop : i' < j'
    · refine nb_entails_ite_true (by rw [hUlt]; simp [hContLoop]) ?_
      have hi'gt : i < i' := by
        refine Classical.byContradiction fun h => ?_
        have hlt := hLtI1 i' hi' (by omega) (by omega)
        exact (BitVec.not_lt.mpr hGeI') hlt
      have hj'lt : j' < j := by
        refine Classical.byContradiction fun h => ?_
        have hge := hGeJ1 j' hj' (by omega)
        exact (BitVec.not_lt.mpr hge) hLtJ'
      exact ih (j' - i') (by omega) ys1 i' j' hi' hj' rfl hPerm1 (by omega) hContLoop
        h01 hLtI' hGeJ' hGeI' hLtJ'
    · refine nb_entails_ite_false (by rw [hUlt]; simp [hContLoop]) ?_
      -- B75 -> B78 or B76 -> B79
      have hi'Ge2 : 2 ≤ i' := by
        refine Classical.byContradiction fun h => ?_
        have hlt := hLtI1 i' hi' (by omega) (by omega)
        exact (BitVec.not_lt.mpr hGeI') hlt
      have hGeAll : ∀ t (ht : t < ys1.length), i' ≤ t → pivot ≤ ys1[t]'ht := by
        intro t ht hge
        by_cases hteq : t = i'
        · subst hteq; exact hGeI'
        · exact hGeJ' t ht (by omega)
      prog_enter; prog_steps_block
      have hSub : first + BitVec.ofNat 64 (8 * i') - 8#64 =
          first + BitVec.ofNat 64 (8 * (i' - 1)) := nb_bv64_eight_mul_sub_eight first (by omega)
      rw [hSub]
      have hNeFirst : (first == first + BitVec.ofNat 64 (8 * (i' - 1))) = false := by
        have hEq := nb_bv64_ptr_eq_iff (i := 0) (j := i' - 1) (by rw [hLen1]; exact hVaY)
          (Nat.zero_le ys1.length) (by omega)
        simp only [Nat.mul_zero, BitVec.add_zero] at hEq
        rw [hEq]; simp [show 0 ≠ i' - 1 by omega]
      refine nb_entails_ite_true (by simp [bne, hNeFirst]) ?_
      exact wpNb_B78_to_B79 hPerm1 hi'Ge2 (by omega) (by rw [hLen1]; exact hVaY)
        (by rw [hLen1, hLen]; exact hi0) (by rw [hLen1, hLen]; exact hj0)
        h01 hLtI' hGeAll hB80 hB82

/-- Initial unguarded forward scan `B62` (stops because `∃ kSent, 1 ≤ kSent < ys.length ∧ pivot ≤ ys[kSent]`). -/
private theorem wpNb_B62_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64}
    {ys : List (BitVec 64)} {kSent : Nat}
    (hk1 : 1 ≤ kSent) (hkN : kSent < ys.length) (hGeSent : pivot ≤ ys[kSent]'hkN)
    (hCont : ∀ i : Nat, ∀ hi : i < ys.length,
      1 ≤ i →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot) →
      pivot ≤ ys[i]'hi →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 63
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot, .int .w64 (ys[i]'hi)])
    (rem : Nat) :
    ∀ (i : Nat), kSent - i = rem → 1 ≤ i → i ≤ kSent →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 62
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (BitVec.ofNat 64 (8 * (i - 1))),
           .int .w64 pivot] := by
  induction rem with
  | zero =>
    intro i hrem hi1 hik hLtI
    have hiEq : i = kSent := by omega
    subst i
    have hPtr : first + BitVec.ofNat 64 (8 * (kSent - 1)) + 8#64 =
        first + BitVec.ofNat 64 (8 * kSent) := by
      have h : kSent - 1 + 1 = kSent := by omega
      rw [nb_bv64_eight_mul_add_eight, h]
    have hOff : BitVec.ofNat 64 (8 * (kSent - 1)) + 8#64 = BitVec.ofNat 64 (8 * kSent) := by
      have h : kSent - 1 + 1 = kSent := by omega
      rw [nb_part_eight_mul_add8, h]
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := kSent) (by simp [envGet, Val.as64, hPtr]) hkN ?_
    prog_steps_block
    rw [hOff]
    have hCmp : (ys[kSent]'hkN).ult pivot = false := (nb_bv64_ult_false_iff_le _ _).mpr hGeSent
    refine nb_entails_ite_false hCmp ?_
    exact hCont kSent hkN hk1 hLtI hGeSent
  | succ rem' ih =>
    intro i hrem hi1 hik hLtI
    have hiN : i < ys.length := by omega
    have hPtr : first + BitVec.ofNat 64 (8 * (i - 1)) + 8#64 =
        first + BitVec.ofNat 64 (8 * i) := by
      have h : i - 1 + 1 = i := by omega
      rw [nb_bv64_eight_mul_add_eight, h]
    have hOff : BitVec.ofNat 64 (8 * (i - 1)) + 8#64 = BitVec.ofNat 64 (8 * i) := by
      have h : i - 1 + 1 = i := by omega
      rw [nb_part_eight_mul_add8, h]
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := i) (by simp [envGet, Val.as64, hPtr]) hiN ?_
    prog_steps_block
    rw [hOff]
    cases hCmp : (ys[i]'hiN).ult pivot with
    | true =>
      have hLt1 : ys[i]'hiN < pivot := (nb_bv64_ult_iff_lt _ _).mp hCmp
      refine nb_entails_ite_true rfl ?_
      have hSub : i + 1 - 1 = i := by omega
      have hCall := ih (i + 1) (by omega) (by omega) (by omega) (fun t ht ht1 htlt => by
        by_cases hteq : t = i
        · subst hteq; exact hLt1
        · exact hLtI t ht ht1 (by omega))
      simpa only [hSub] using hCall
    | false =>
      have hGe1 : pivot ≤ ys[i]'hiN := (nb_bv64_ult_false_iff_le _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      exact hCont i hiN hi1 hLtI hGe1

/-- Initial unguarded backward scan `B64 → B65 → B69` (when `2 ≤ i`, so `ys[1] < pivot`). -/
private theorem wpNb_B64_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot vi : BitVec 64}
    {ys : List (BitVec 64)} {i : Nat}
    (h1N : 1 < ys.length) (hLt1 : ys[1]'h1N < pivot)
    (hCont : ∀ j' : Nat, ∀ hj' : j' < ys.length,
      1 ≤ j' → ys[j']'hj' < pivot →
      (∀ t (ht : t < ys.length), j' < t → pivot ≤ ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 69
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j')),
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot, .int .w64 vi])
    (j : Nat) :
    2 ≤ j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot ≤ ys[t]'ht) →
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 64
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * j)),
         .int .w64 (first + BitVec.ofNat 64 (8 * i)),
         .int .w64 pivot, .int .w64 vi] := by
  induction j with
  | zero => intro h; omega
  | succ j' ih =>
    intro hj2 hjN hGeJ
    have hj'N : j' < ys.length := by omega
    have hPtrSub : first + BitVec.ofNat 64 (8 * (j' + 1)) + 18446744073709551608#64 =
        first + BitVec.ofNat 64 (8 * j') := nb_bv64_ptr_add_neg8 first (by omega)
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64, hPtrSub]) hj'N ?_
    prog_steps_block
    rw [hPtrSub]
    cases hCmp : pivot.ule (ys[j']'hj'N) with
    | true =>
      have hGe1 : pivot ≤ ys[j']'hj'N := (nb_bv64_ule_iff_le _ _).mp hCmp
      have hj'2 : 2 ≤ j' := by
        refine Classical.byContradiction fun h => ?_
        have hEq : j' = 1 := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hGe1) hLt1
      refine nb_entails_ite_true rfl ?_
      refine ih hj'2 (by omega) ?_
      intro t ht hge
      by_cases hteq : t = j'
      · subst hteq; exact hGe1
      · exact hGeJ t ht (by omega)
    | false =>
      have hLtJ' : ys[j']'hj'N < pivot := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      prog_enter; prog_term; prog_term
      refine hCont j' hj'N (by omega) hLtJ' ?_
      intro t ht hgt
      exact hGeJ t ht (by omega)

/-- Initial guarded backward scan `B67`–`B68 → B69` (when `i = 1`). -/
private theorem wpNb_B67_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot vi : BitVec 64}
    {ys : List (BitVec 64)}
    (hLen : 2 ≤ ys.length)
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hCont : ∀ j' : Nat, ∀ hj' : j' < ys.length,
      1 ≤ j' → (1 < j' → ys[j']'hj' < pivot) →
      (∀ t (ht : t < ys.length), j' < t → pivot ≤ ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 69
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j')),
           .int .w64 (first + BitVec.ofNat 64 (8 * 1)),
           .int .w64 pivot, .int .w64 vi])
    (j : Nat) :
    1 ≤ j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot ≤ ys[t]'ht) →
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 67
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * j)),
         .int .w64 (first + BitVec.ofNat 64 (8 * 1)),
         .int .w64 pivot, .int .w64 vi] := by
  induction j with
  | zero => intro h; omega
  | succ j' ih =>
    intro hj1 hjN hGeJ
    prog_enter; prog_steps_block
    rw [nb_bv64_ptr_ule_iff hVa hjN (by omega)]
    by_cases hDone : j' + 1 ≤ 1
    · have hj'0 : j' = 0 := by omega
      subst hj'0
      refine nb_entails_ite_true (by simp) ?_
      refine hCont 1 (by omega) (Nat.le_refl 1) (fun h => (by omega : False).elim) ?_
      intro t ht hgt
      exact hGeJ t ht (by omega)
    · refine nb_entails_ite_false (by simp [hDone]) ?_
      have hj'N : j' < ys.length := by omega
      have hPtrSub : first + BitVec.ofNat 64 (8 * (j' + 1)) + 18446744073709551608#64 =
          first + BitVec.ofNat 64 (8 * j') := nb_bv64_ptr_add_neg8 first (by omega)
      prog_enter; prog_steps_block
      refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64, hPtrSub]) hj'N ?_
      prog_steps_block
      rw [hPtrSub]
      cases hCmp : pivot.ule (ys[j']'hj'N) with
      | true =>
        have hGe1 : pivot ≤ ys[j']'hj'N := (nb_bv64_ule_iff_le _ _).mp hCmp
        refine nb_entails_ite_true rfl ?_
        refine ih (by omega) (by omega) ?_
        intro t ht hge
        by_cases hteq : t = j'
        · subst hteq; exact hGe1
        · exact hGeJ t ht (by omega)
      | false =>
        have hLtJ' : ys[j']'hj'N < pivot := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
        refine nb_entails_ite_false rfl ?_
        refine hCont j' hj'N (by omega) (fun _ => hLtJ') ?_
        intro t ht hgt
        exact hGeJ t ht (by omega)

/-- Full `__partition_with_equals_on_right` (`B61`–`B79 → B80` or `B82`). -/
theorem wpNb_B61_partRight
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' lmVal pivot : BitVec 64} {ys : List (BitVec 64)}
    (hLen : 24 ≤ ys.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * ys.length))
    (hPiv : ys[0]'(by omega) = pivot)
    (hSent : ∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, pivot ≤ ys[k]'hk)
    (hB80 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm ys → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 80
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB82 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm ys → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 82
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 61
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 lmVal, .int .w64 pivot] := by
  have hNeNil : ys ≠ [] := by intro h; simp [h] at hLen
  refine Entails.trans (sepConj_mono_left F (nb_ptsTo_u64List_va_bound_full first .full ys hNeNil)) ?_
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
  rcases hSent with ⟨kSent, hk1, hkN, hGeSent⟩
  -- Shared B69 handler
  have hB69 : ∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length),
      1 ≤ i → 1 ≤ j →
      (∀ t (ht : t < ys.length), 1 ≤ t → t < i → ys[t]'ht < pivot) →
      pivot ≤ ys[i]'hi →
      (i < j → ys[j]'hj < pivot) →
      (∀ t (ht : t < ys.length), j < t → pivot ≤ ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 69
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * j)),
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot, .int .w64 (ys[i]'hi)] := by
    intro i j hi hj hi1 hj1 hLtI hGeI hLtJ hGeJ
    prog_enter; prog_steps_block
    rw [nb_bv64_ptr_ule_iff hVa (by omega) (by omega)]
    by_cases hAlready : j ≤ i
    · refine nb_entails_ite_true (by simp [hAlready]) ?_
      -- B77 -> B78 or B79 (already partitioned)
      have hGeAll : ∀ t (ht : t < ys.length), i ≤ t → pivot ≤ ys[t]'ht := by
        intro t ht hge
        by_cases hteq : t = i
        · subst hteq; exact hGeI
        · exact hGeJ t ht (by omega)
      prog_enter; prog_steps_block
      have hSub : first + BitVec.ofNat 64 (8 * i) - 8#64 =
          first + BitVec.ofNat 64 (8 * (i - 1)) := nb_bv64_eight_mul_sub_eight first (by omega)
      rw [hSub]
      by_cases hiEq1 : i = 1
      · subst hiEq1
        have hEqFirst : (first == first + BitVec.ofNat 64 (8 * (1 - 1))) = true := by simp
        refine nb_entails_ite_true hEqFirst ?_
        have hFin := nb_partRight_final_inv (List.Perm.refl ys) (Nat.le_refl 1) (by omega)
          hPiv hLtI hGeAll
        simp only [Nat.sub_self, ite_true] at hFin
        exact wpNb_B79_place rfl (by omega) hVa (by omega) (by omega) hFin.1 hFin.2 hB80 hB82
      · have hNeFirst : (first == first + BitVec.ofNat 64 (8 * (i - 1))) = false := by
          have hEq := nb_bv64_ptr_eq_iff (i := 0) (j := i - 1) hVa (Nat.zero_le ys.length) (by omega)
          simp only [Nat.mul_zero, BitVec.add_zero] at hEq
          rw [hEq]; simp [show 0 ≠ i - 1 by omega]
        refine nb_entails_ite_false hNeFirst ?_
        exact wpNb_B78_to_B79 (List.Perm.refl ys) (by omega) (by omega) hVa
          (by omega) (by omega) hPiv hLtI hGeAll hB80 hB82
    · refine nb_entails_ite_false (by simp [hAlready]) ?_
      -- B70 -> B71 swap loop
      prog_enter
      refine wpNbOps_load_u64 (i := j) (by simp [envGet, Val.as64]) hj ?_
      prog_steps_block
      exact wpNb_B71_loop hVa (by omega) (by omega) hB80 hB82 (j - i) ys i j hi hj rfl
        (List.Perm.refl ys) hi1 (by omega) hPiv hLtI hGeJ hGeI (hLtJ (by omega))
  -- B61 -> B62 -> B63 -> (B66..B68 or B64..B65) -> B69
  prog_enter; prog_steps_block
  have hScan := wpNb_B62_scan hk1 hkN hGeSent (ext := ext) (onExit := onExit) (d := d)
    (ab := ab) (post := post) (F := F) (first := first) (last := last) (comp := comp)
    (depth' := depth') (lmVal := lmVal) (pivot := pivot) ?_ (kSent - 1) 1 (by omega)
    (Nat.le_refl 1) hk1 (fun _ _ h1 h2 => by omega)
  · simpa only [Nat.sub_self, Nat.mul_zero, BitVec.ofNat_eq_ofNat] using hScan
  · intro i hi hi1 hLtI hGeI
    prog_enter; prog_steps_block
    rw [nb_part_eight_mul_eq8 (by omega)]
    by_cases hiEq1 : i = 1
    · subst hiEq1
      refine nb_entails_ite_true (by simp) ?_
      prog_enter; prog_steps_block
      have hCall := wpNb_B67_scan (last := last) (comp := comp) (depth' := depth') (lmVal := lmVal)
        (pivot := pivot) (vi := ys[1]'hi) (by omega) hVa (fun j' hj' hj'1 hLtJ' hGeJ' =>
          hB69 1 j' hi hj' (Nat.le_refl 1) hj'1 hLtI hGeI hLtJ' hGeJ')
        ys.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
      simpa only [← hLast] using hCall
    · refine nb_entails_ite_false (by simp [hiEq1]) ?_
      have hLt1 : ys[1]'(by omega) < pivot := hLtI 1 (by omega) (Nat.le_refl 1) (by omega)
      have hCall := wpNb_B64_scan (last := last) (comp := comp) (depth' := depth') (lmVal := lmVal)
        (pivot := pivot) (vi := ys[i]'hi) (i := i) (by omega) hLt1
        (fun j' hj' hj'1 hLtJ' hGeJ' => hB69 i j' hi hj' hi1 hj'1 hLtI hGeI (fun _ => hLtJ') hGeJ')
        ys.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
      simpa only [← hLast] using hCall


end VerifiedLibraries.Libcxx.SortU64

end
