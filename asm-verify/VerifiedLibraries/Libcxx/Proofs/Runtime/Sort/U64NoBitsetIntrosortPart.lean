/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64NoBitsetIntrosortPartRight
import ProofLib.Arm64.Sep.Tactics

/-!
# Partition With Equals on Left & Dispatch (`B59`–`B60`, `B83`–`B101`) for `std::__1::__introsort<u64_struct*, false>`

Verifies on ProofLib V5 Tier 0 (`MidProg`):
1. `wpNb_B83_partLeft` (`B83`–`B101 → B2`): Hoare partition with equals on left when
   `leftmost = false` and `pivot = sentVal`.
2. `wpNb_B59_dispatch` (`B59`–`B60 → B61` or `B83`): loads `pivot = ys[0]`, decrements `depth`,
   and dispatches to `wpNb_B61_partRight` or `wpNb_B83_partLeft`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

/-! ## 2. `__partition_with_equals_on_left` (`B83`–`B101 → B2`) -/

/-- Unguarded forward scan `B85 → B86 → B90` (`pivot < ys[len - 1]`). -/
private theorem wpNb_B85_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot : BitVec 64} {ys : List (BitVec 64)}
    (hLen : 2 ≤ ys.length) (hGtLast : pivot < ys[ys.length - 1]'(by omega))
    (hCont : ∀ i : Nat, 1 ≤ i → i < ys.length →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot) →
      (∀ hi : i < ys.length, pivot < ys[i]'hi) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 90
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot])
    (rem : Nat) :
    ∀ (i : Nat), ys.length - 1 - i = rem → i < ys.length - 1 →
      (∀ t (ht : t < ys.length), t ≤ i → ys[t]'ht ≤ pivot) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 85
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot] := by
  induction rem with
  | zero => intro i hrem hi; omega
  | succ rem' ih =>
    intro i hrem hi hLeI
    have hi1 : i + 1 < ys.length := by omega
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := i + 1)
      (by simp [envGet, Val.as64, nb_bv64_eight_mul_add_eight]) hi1 ?_
    prog_steps_block
    rw [nb_bv64_eight_mul_add_eight]
    cases hCmp : (ys[i + 1]'hi1).ule pivot with
    | true =>
      have hLe1 : ys[i + 1]'hi1 ≤ pivot := (nb_bv64_ule_iff_le _ _).mp hCmp
      have hi1Lt : i + 1 < ys.length - 1 := by
        refine Classical.byContradiction fun h => ?_
        have hEq : i + 1 = ys.length - 1 := by omega
        have hGt : pivot < ys[i + 1]'hi1 := by simpa only [hEq] using hGtLast
        exact (BitVec.not_lt.mpr hLe1) hGt
      refine nb_entails_ite_true rfl ?_
      refine ih (i + 1) (by omega) hi1Lt ?_
      intro t ht htle
      by_cases hteq : t = i + 1
      · subst hteq; exact hLe1
      · exact hLeI t ht (by omega)
    | false =>
      have hGt1 : pivot < ys[i + 1]'hi1 := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      prog_enter; prog_term; prog_term
      refine hCont (i + 1) (by omega) hi1 (fun t ht htlt => hLeI t ht (by omega)) (fun _ => hGt1)

/-- Guarded forward scan `B88`–`B89 → B90` (`ys[len - 1] ≤ pivot`). -/
private theorem wpNb_B88_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot : BitVec 64} {ys : List (BitVec 64)}
    (hLast : last = first + BitVec.ofNat 64 (8 * ys.length))
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hCont : ∀ i : Nat, 1 ≤ i → i ≤ ys.length →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot) →
      (∀ hi : i < ys.length, pivot < ys[i]'hi) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 90
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot])
    (rem : Nat) :
    ∀ (i : Nat), ys.length - i = rem → 1 ≤ i → i ≤ ys.length →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 88
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 pivot] := by
  induction rem with
  | zero =>
    intro i hrem hi1 hiN hLeI
    have hiEq : i = ys.length := by omega
    subst hiEq
    prog_enter; prog_steps_block
    have hUle : last.ule (first + BitVec.ofNat 64 (8 * ys.length)) = true := by
      rw [hLast, nb_bv64_ptr_ule_iff hVa (Nat.le_refl _) (Nat.le_refl _)]; simp
    refine nb_entails_ite_true hUle ?_
    exact hCont ys.length hi1 (Nat.le_refl _) hLeI (by omega)
  | succ rem' ih =>
    intro i hrem hi1 hiN hLeI
    have hiLt : i < ys.length := by omega
    prog_enter; prog_steps_block
    have hUle : last.ule (first + BitVec.ofNat 64 (8 * i)) = false := by
      rw [hLast, nb_bv64_ptr_ule_iff hVa (Nat.le_refl _) (by omega)]
      simp [show ¬ ys.length ≤ i by omega]
    refine nb_entails_ite_false hUle ?_
    -- B89: load ys[i], check ys[i] ≤ pivot
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := i) (by simp [envGet, Val.as64]) hiLt ?_
    prog_steps_block
    cases hCmp : (ys[i]'hiLt).ule pivot with
    | true =>
      have hLe1 : ys[i]'hiLt ≤ pivot := (nb_bv64_ule_iff_le _ _).mp hCmp
      refine nb_entails_ite_true rfl ?_
      rw [nb_bv64_eight_mul_add_eight]
      refine ih (i + 1) (by omega) (by omega) (by omega) ?_
      intro t ht htlt
      by_cases hteq : t = i
      · subst hteq; exact hLe1
      · exact hLeI t ht (by omega)
    | false =>
      have hGt1 : pivot < ys[i]'hiLt := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      exact hCont i hi1 (by omega) hLeI (fun _ => hGt1)

/-- Unguarded backward scan `B92 → B93` (stops because `ys[0] = pivot ≤ pivot`). -/
private theorem wpNb_B92_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot : BitVec 64} {ys : List (BitVec 64)} {i : Nat}
    (h0N : 0 < ys.length) (hLe0 : ys[0]'h0N ≤ pivot)
    (hCont : ∀ j' : Nat, ∀ hj' : j' < ys.length,
      ys[j']'hj' ≤ pivot →
      (∀ t (ht : t < ys.length), j' < t → pivot < ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 93
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (first + BitVec.ofNat 64 (8 * j')),
           .int .w64 pivot])
    (j : Nat) :
    1 ≤ j → j ≤ ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot < ys[t]'ht) →
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 92
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
         .int .w64 (first + BitVec.ofNat 64 (8 * j)),
         .int .w64 pivot] := by
  induction j with
  | zero => intro h; omega
  | succ j' ih =>
    intro hj1 hjN hGtJ
    have hj'N : j' < ys.length := by omega
    have hPtrSub : first + BitVec.ofNat 64 (8 * (j' + 1)) + 18446744073709551608#64 =
        first + BitVec.ofNat 64 (8 * j') := nb_bv64_ptr_add_neg8 first (by omega)
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64, hPtrSub]) hj'N ?_
    prog_steps_block
    rw [hPtrSub]
    cases hCmp : pivot.ult (ys[j']'hj'N) with
    | true =>
      have hGt1 : pivot < ys[j']'hj'N := (nb_bv64_ult_iff_lt _ _).mp hCmp
      have hj'1 : 1 ≤ j' := by
        refine Classical.byContradiction fun h => ?_
        have hEq : j' = 0 := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hLe0) hGt1
      refine nb_entails_ite_true rfl ?_
      refine ih hj'1 (by omega) ?_
      intro t ht hge
      by_cases hteq : t = j'
      · subst hteq; exact hGt1
      · exact hGtJ t ht (by omega)
    | false =>
      have hLe1 : ys[j']'hj'N ≤ pivot := (nb_bv64_ult_false_iff_le _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      refine hCont j' hj'N hLe1 ?_
      intro t ht hgt
      exact hGtJ t ht (by omega)

/-- Inner forward scan `B96 → B97` (`do { ++i; } while (a[i] ≤ pivot)`). -/
private theorem wpNb_B96_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot : BitVec 64} {ys : List (BitVec 64)} {j : Nat}
    (hjN : j < ys.length) (hGtJ : pivot < ys[j]'hjN)
    (hCont : ∀ i' : Nat, ∀ hi' : i' < ys.length,
      i' ≤ j →
      (∀ t (ht : t < ys.length), t < i' → ys[t]'ht ≤ pivot) →
      pivot < ys[i']'hi' →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 97
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i')),
           .int .w64 (ys[i']'hi'),
           .int .w64 (first + BitVec.ofNat 64 (8 * j)),
           .int .w64 pivot])
    (rem : Nat) :
    ∀ (i : Nat), j - i = rem → i < j →
      (∀ t (ht : t < ys.length), t ≤ i → ys[t]'ht ≤ pivot) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 96
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (first + BitVec.ofNat 64 (8 * j)),
           .int .w64 pivot] := by
  induction rem with
  | zero => intro i hrem hij; omega
  | succ rem' ih =>
    intro i hrem hij hLeI
    have hi1 : i + 1 < ys.length := by omega
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := i + 1)
      (by simp [envGet, Val.as64, nb_bv64_eight_mul_add_eight]) hi1 ?_
    prog_steps_block
    rw [nb_bv64_eight_mul_add_eight]
    cases hCmp : (ys[i + 1]'hi1).ule pivot with
    | true =>
      have hLe1 : ys[i + 1]'hi1 ≤ pivot := (nb_bv64_ule_iff_le _ _).mp hCmp
      have hij1 : i + 1 < j := by
        refine Classical.byContradiction fun h => ?_
        have hEq : i + 1 = j := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hLe1) hGtJ
      refine nb_entails_ite_true rfl ?_
      refine ih (i + 1) (by omega) hij1 ?_
      intro t ht htle
      by_cases hteq : t = i + 1
      · subst hteq; exact hLe1
      · exact hLeI t ht (by omega)
    | false =>
      have hGt1 : pivot < ys[i + 1]'hi1 := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      refine hCont (i + 1) hi1 (by omega) (fun t ht htlt => hLeI t ht (by omega)) hGt1

/-- Inner backward scan `B97 → B98` (`do { --j; } while (pivot < a[j])`). -/
private theorem wpNb_B97_scan
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot vi : BitVec 64} {ys : List (BitVec 64)} {i : Nat}
    (h0N : 0 < ys.length) (hLe0 : ys[0]'h0N ≤ pivot)
    (hCont : ∀ j' : Nat, ∀ hj' : j' < ys.length,
      ys[j']'hj' ≤ pivot →
      (∀ t (ht : t < ys.length), j' < t → pivot < ys[t]'ht) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 98
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 vi, .int .w64 (first + BitVec.ofNat 64 (8 * j')),
           .int .w64 pivot, .int .w64 (ys[j']'hj')])
    (j : Nat) :
    1 ≤ j → j < ys.length →
    (∀ t (ht : t < ys.length), j ≤ t → pivot < ys[t]'ht) →
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 97
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
         .int .w64 vi, .int .w64 (first + BitVec.ofNat 64 (8 * j)),
         .int .w64 pivot] := by
  induction j with
  | zero => intro h; omega
  | succ j' ih =>
    intro hj1 hjN hGtJ
    have hj'N : j' < ys.length := by omega
    have hPtrSub : first + BitVec.ofNat 64 (8 * (j' + 1)) + 18446744073709551608#64 =
        first + BitVec.ofNat 64 (8 * j') := nb_bv64_ptr_add_neg8 first (by omega)
    prog_enter; prog_steps_block
    refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64, hPtrSub]) hj'N ?_
    prog_steps_block
    rw [hPtrSub]
    cases hCmp : pivot.ult (ys[j']'hj'N) with
    | true =>
      have hGt1 : pivot < ys[j']'hj'N := (nb_bv64_ult_iff_lt _ _).mp hCmp
      have hj'1 : 1 ≤ j' := by
        refine Classical.byContradiction fun h => ?_
        have hEq : j' = 0 := by omega
        subst hEq
        exact (BitVec.not_lt.mpr hLe0) hGt1
      refine nb_entails_ite_true rfl ?_
      refine ih hj'1 hj'N ?_
      intro t ht hge
      by_cases hteq : t = j'
      · subst hteq; exact hGt1
      · exact hGtJ t ht (by omega)
    | false =>
      have hLe1 : ys[j']'hj'N ≤ pivot := (nb_bv64_ult_false_iff_le _ _).mp hCmp
      refine nb_entails_ite_false rfl ?_
      refine hCont j' hj'N hLe1 ?_
      intro t ht hgt
      exact hGtJ t ht (by omega)

/-- Swap loop `B95`–`B98 → B99` for `__partition_with_equals_on_left`. -/
private theorem wpNb_B95_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' pivot : BitVec 64} {orig : List (BitVec 64)}
    (hVa : first.toNat + 8 * orig.length ≤ 2 ^ 48)
    (hB99 : ∀ zs : List (BitVec 64), ∀ k : Nat,
      zs.Perm orig → (hk1 : 1 ≤ k) → (hkN : k ≤ zs.length) →
      zs[0]'(by omega) = pivot →
      (∀ t (ht : t < zs.length), t < k → zs[t]'ht ≤ pivot) →
      (∀ t (ht : t < zs.length), k ≤ t → pivot < zs[t]'ht) →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 99
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * k)),
           .int .w64 pivot])
    (rem : Nat) :
    ∀ (ys : List (BitVec 64)) (i j : Nat) (hi : i < ys.length) (hj : j < ys.length),
      j - i = rem → ys.Perm orig → 1 ≤ i → i < j →
      ys[0]'(by omega) = pivot →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ pivot) →
      (∀ t (ht : t < ys.length), j < t → pivot < ys[t]'ht) →
      pivot < ys[i]'hi → ys[j]'hj ≤ pivot →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 95
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (ys[i]'hi), .int .w64 (first + BitVec.ofNat 64 (8 * j)),
           .int .w64 pivot, .int .w64 (ys[j]'hj)] := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro ys i j hi hj hrem hPerm hi1 hij h0 hLeI hGtJ hGtI hLeJ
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
    have hI1 : ys1[i]'(by rw [hLen1]; exact hi) ≤ pivot := by
      simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; exact hLeJ
    have hJ1 : pivot < ys1[j]'(by rw [hLen1]; exact hj) := by
      simp only [ys1]; rw [List.getElem_set_self]; exact hGtI
    have hLeI1 : ∀ t (ht : t < ys1.length), t ≤ i → ys1[t]'ht ≤ pivot := by
      intro t ht htle
      by_cases hteq : t = i
      · subst hteq; exact hI1
      · simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hLeI t (by rw [← hLen1]; exact ht) (by omega)
    have hGtJ1 : ∀ t (ht : t < ys1.length), j ≤ t → pivot < ys1[t]'ht := by
      intro t ht hge
      by_cases hteq : t = j
      · subst hteq; exact hJ1
      · simp only [ys1]; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        exact hGtJ t (by rw [← hLen1]; exact ht) (by omega)
    refine wpNb_B96_scan (ys := ys1) (by rw [hLen1]; exact hj) hJ1 ?_ (j - i) i rfl hij hLeI1
    intro i' hi' hi'le hLeI' hGtI'
    refine wpNb_B97_scan (ys := ys1) (by rw [hLen1]; omega) (by rw [h01]; exact BitVec.le_refl _)
      ?_ j (by omega) (by rw [hLen1]; exact hj) hGtJ1
    intro j' hj' hLeJ' hGtJ'
    prog_enter; prog_steps_block
    have hUlt := nb_bv64_ptr_ult_iff (base := first) (n := ys1.length) (i := i') (j := j')
      (by rw [hLen1]; exact hVaY) (by omega) (by omega)
    by_cases hContLoop : i' < j'
    · refine nb_entails_ite_true (by rw [hUlt]; simp [hContLoop]) ?_
      have hi'gt : i < i' := by
        refine Classical.byContradiction fun h => ?_
        have hle := hLeI1 i' hi' (by omega)
        exact (BitVec.not_lt.mpr hle) hGtI'
      have hj'lt : j' < j := by
        refine Classical.byContradiction fun h => ?_
        have hgt := hGtJ1 j' hj' (by omega)
        exact (BitVec.not_lt.mpr hLeJ') hgt
      exact ih (j' - i') (by omega) ys1 i' j' hi' hj' rfl hPerm1 (by omega) hContLoop
        h01 hLeI' hGtJ' hGtI' hLeJ'
    · refine nb_entails_ite_false (by rw [hUlt]; simp [hContLoop]) ?_
      have hi'1 : 1 ≤ i' := by
        refine Classical.byContradiction fun h => ?_
        have h0 : i' = 0 := by omega
        subst h0
        exact (BitVec.not_lt.mpr (by rw [h01]; exact BitVec.le_refl _)) hGtI'
      refine hB99 ys1 i' hPerm1 hi'1 (by omega) h01 hLeI' ?_
      intro t ht hge
      by_cases hteq : t = i'
      · subst hteq; exact hGtI'
      · exact hGtJ' t ht (by omega)

/-- Full `__partition_with_equals_on_left` (`B83`–`B101 → B2`). -/
theorem wpNb_B83_partLeft
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth' sentVal : BitVec 64} {ys : List (BitVec 64)}
    (hLen : 24 ≤ ys.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * ys.length))
    (hPiv : ys[0]'(by omega) = sentVal)
    (hSentLe : ∀ x ∈ ys, sentVal ≤ x)
    (hB2 : ∀ zs : List (BitVec 64), ∀ kEq : Nat,
      zs.Perm ys → 1 ≤ kEq → kEq ≤ zs.length →
      (∀ t (ht : t < zs.length), t < kEq → zs[t]'ht = sentVal) →
      (∀ t (ht : t < zs.length), kEq ≤ t → sentVal < zs[t]'ht) →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 2
          [.int .w64 last, .int .w64 comp, .int .w64 depth',
           .int .w64 0#64, .int .w64 (first + BitVec.ofNat 64 (8 * kEq))]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 83
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth', .int .w64 sentVal] := by
  have hNeNil : ys ≠ [] := by intro h; simp [h] at hLen
  refine Entails.trans (sepConj_mono_left F (nb_ptsTo_u64List_va_bound_full first .full ys hNeNil)) ?_
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
  -- Shared B99 -> B100/B101 -> B2 handler
  have hB99 : ∀ zs : List (BitVec 64), ∀ kEq : Nat,
      zs.Perm ys → (hk1 : 1 ≤ kEq) → (hkN : kEq ≤ zs.length) →
      zs[0]'(by omega) = sentVal →
      (∀ t (ht : t < zs.length), t < kEq → zs[t]'ht ≤ sentVal) →
      (∀ t (ht : t < zs.length), kEq ≤ t → sentVal < zs[t]'ht) →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 99
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * kEq)),
           .int .w64 sentVal] := by
    intro zs kEq hPermZ hk1 hkN hZ0 hLeL hGtR
    have hLenZ : zs.length = ys.length := hPermZ.length_eq
    have hVaZ : first.toNat + 8 * zs.length ≤ 2 ^ 48 := by rw [hLenZ]; exact hVa
    have hEqL : ∀ t (ht : t < zs.length), t < kEq → zs[t]'ht = sentVal := by
      intro t ht hlt
      have h1 := hLeL t ht hlt
      have h2 := hSentLe _ (hPermZ.subset (List.getElem_mem ht))
      exact BitVec.le_antisymm h1 h2
    prog_enter; prog_steps_block
    have hSub : first + BitVec.ofNat 64 (8 * kEq) - 8#64 =
        first + BitVec.ofNat 64 (8 * (kEq - 1)) := nb_bv64_eight_mul_sub_eight first (by omega)
    rw [hSub]
    by_cases hkEq1 : kEq = 1
    · subst hkEq1
      have hEqFirst : (first == first + BitVec.ofNat 64 (8 * (1 - 1))) = true := by simp
      refine nb_entails_ite_true hEqFirst ?_
      -- B101: store sentVal at 0 (no-op since zs[0] = sentVal) -> B2
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 0) (v := sentVal) (by simp [envGet, Val.as64]) rfl
        (by omega) (by omega) ?_
      prog_term; prog_term
      have hNoOp : zs.set 0 sentVal = zs := by rw [← hZ0, List.set_getElem_self]
      rw [hNoOp]
      exact hB2 zs 1 hPermZ (Nat.le_refl 1) hkN hEqL hGtR
    · have hNeFirst : (first == first + BitVec.ofNat 64 (8 * (kEq - 1))) = false := by
        have hEq := nb_bv64_ptr_eq_iff (i := 0) (j := kEq - 1) hVaZ (Nat.zero_le zs.length) (by omega)
        simp only [Nat.mul_zero, BitVec.add_zero] at hEq
        rw [hEq]; simp [show 0 ≠ kEq - 1 by omega]
      refine nb_entails_ite_false hNeFirst ?_
      -- B100 -> B101 -> B2 (both zs[0] and zs[kEq - 1] equal sentVal, so swap is a no-op!)
      prog_enter
      refine wpNbOps_load_u64 (i := kEq - 1) (by simp [envGet, Val.as64]) (by omega) ?_
      refine wpNbOps_store_u64 (i := 0) (v := zs[kEq - 1]'(by omega))
        (by simp [envGet, Val.as64]) rfl (by omega) (by omega) ?_
      prog_term; prog_term
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := kEq - 1) (v := sentVal) (by simp [envGet, Val.as64]) rfl
        (by simp; omega) (by simp; omega) ?_
      prog_term; prog_term
      have hPrevEq : zs[kEq - 1]'(by omega) = sentVal := hEqL (kEq - 1) (by omega) (by omega)
      have hNoOp : (zs.set 0 (zs[kEq - 1]'(by omega))).set (kEq - 1) sentVal = zs := by
        rw [hPrevEq, ← hZ0, List.set_getElem_self, hZ0, ← hPrevEq, List.set_getElem_self]
      rw [hNoOp]
      exact hB2 zs kEq hPermZ hk1 hkN hEqL hGtR
  -- Shared B90 -> (B93 directly if i == len, else B91 -> B92 -> B93) -> B94..B98 -> B99
  have hB90 : ∀ i : Nat, 1 ≤ i → i ≤ ys.length →
      (∀ t (ht : t < ys.length), t < i → ys[t]'ht ≤ sentVal) →
      (∀ hi : i < ys.length, sentVal < ys[i]'hi) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 90
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth', .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 sentVal] := by
    intro i hi1 hiN hLeI hGtI
    prog_enter; prog_steps_block
    have hUleLast : last.ule (first + BitVec.ofNat 64 (8 * i)) = decide (ys.length ≤ i) := by
      rw [hLast]; exact nb_bv64_ptr_ule_iff hVa (Nat.le_refl _) hiN
    by_cases hAll : i = ys.length
    · subst hAll
      refine nb_entails_ite_true (by rw [hUleLast]; simp) ?_
      -- B93 with i = j = len -> B99
      prog_enter; prog_steps_block
      have hUleRefl : last.ule (first + BitVec.ofNat 64 (8 * ys.length)) = true := by
        rw [hLast]; exact (nb_bv64_ptr_ule_iff hVa (Nat.le_refl _) (Nat.le_refl _)).trans (by simp)
      refine nb_entails_ite_true hUleRefl ?_
      exact hB99 ys ys.length (List.Perm.refl ys) hi1 (Nat.le_refl _) hPiv hLeI (fun t ht hge => by omega)
    · refine nb_entails_ite_false (by rw [hUleLast]; simp [show ¬ ys.length ≤ i by omega]) ?_
      -- B91 -> B92 -> B93
      prog_enter; prog_steps_block
      have hScan92 := wpNb_B92_scan (last := last) (comp := comp) (depth' := depth') (pivot := sentVal)
        (i := i) (by omega) (by rw [hPiv]; exact BitVec.le_refl _) (fun j' hj' hLeJ' hGtJ' => by
          prog_enter; prog_steps_block
          rw [nb_bv64_ptr_ule_iff (i := j') (j := i) hVa (by omega) hiN]
          by_cases hDone : j' ≤ i
          · refine nb_entails_ite_true (by simp [hDone]) ?_
            refine hB99 ys i (List.Perm.refl ys) hi1 hiN hPiv hLeI ?_
            intro t ht hge
            by_cases hteq : t = i
            · subst hteq; exact hGtI (by omega)
            · exact hGtJ' t ht (by omega)
          · refine nb_entails_ite_false (by simp [hDone]) ?_
            -- B94 -> B95 loop
            prog_enter
            refine wpNbOps_load_u64 (i := i) (by simp [envGet, Val.as64]) (by omega) ?_
            refine wpNbOps_load_u64 (i := j') (by simp [envGet, Val.as64]) hj' ?_
            prog_term; prog_term
            exact wpNb_B95_loop hVa hB99 (j' - i) ys i j' (by omega) hj' rfl
              (List.Perm.refl ys) hi1 (by omega) hPiv hLeI hGtJ' (hGtI (by omega)) hLeJ')
        ys.length (by omega) (Nat.le_refl _) (fun t ht hge => by omega)
      simpa only [← hLast] using hScan92
  -- B83: load ys[len - 1], dispatch to B87..B89 (guarded) or B84..B86 (unguarded)
  have hLastM1 : last + 18446744073709551608#64 = first + BitVec.ofNat 64 (8 * (ys.length - 1)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg8 first (by omega)
  prog_enter; prog_steps_block
  refine wpNbOps_load_u64 (i := ys.length - 1)
    (by simp [envGet, Val.as64, hLastM1]) (by omega) ?_
  prog_steps_block
  cases hCmp : (ys[ys.length - 1]'(by omega)).ule sentVal with
  | true =>
    refine nb_entails_ite_true rfl ?_
    -- B87 -> B88 guarded scan
    prog_enter; prog_steps_block
    have hScan := wpNb_B88_scan hLast hVa hB90 (ys.length - 1) 1 (by omega)
      (Nat.le_refl 1) (by omega) (fun t ht htlt => by
        have ht0 : t = 0 := by omega
        subst ht0; rw [hPiv]; exact BitVec.le_refl _)
    simpa only [Nat.mul_one] using hScan
  | false =>
    have hGtLast : sentVal < ys[ys.length - 1]'(by omega) := (nb_bv64_ule_false_iff_lt _ _).mp hCmp
    refine nb_entails_ite_false rfl ?_
    -- B84 -> B85 unguarded scan
    prog_enter; prog_steps_block
    have hScan := wpNb_B85_scan (by omega) hGtLast
      (fun i hi1 hiN hLeI hGtI => hB90 i hi1 (by omega) hLeI hGtI)
      (ys.length - 1) 0 (by omega) (by omega) (fun t ht htle => by
        have ht0 : t = 0 := by omega
        subst ht0; rw [hPiv]; exact BitVec.le_refl _)
    simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hScan

/-! ## 3. Sentinel Check & Partition Dispatch (`B59`–`B60 → B61` or `B83`) -/

/-- Blocks `B59`–`B60`: loads `pivot = ys[0]`, decrements `depth` to `depth - 1`, and dispatches
    to `wpNb_B83_partLeft` (when `leftmost = false` and `ys[0] = sentVal`) or
    `wpNb_B61_partRight` (otherwise). -/
theorem wpNb_B59_dispatch
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp lmVal : BitVec 64} {ys : List (BitVec 64)}
    {depth : Nat} {leftmost : Bool} {dqSent : Dfrac} {sentVal : BitVec 64}
    (hLen : 24 ≤ ys.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * ys.length))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hSentLe : leftmost = false → ∀ x ∈ ys, sentVal ≤ x)
    (hSentRight : ∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, ys[0]'(by omega) ≤ ys[k]'hk)
    (hB80 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm ys → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 80
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 depth), .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB82 : ∀ zs : List (BitVec 64), ∀ p : Nat,
      zs.Perm ys → IsPartitionedAt u64Lt zs p →
      (ptsTo first .full (u64ListBytes zs) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 82
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 depth), .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * p))])
    (hB2Eq : leftmost = false →
      ∀ zs : List (BitVec 64), ∀ kEq : Nat,
      zs.Perm ys → 1 ≤ kEq → kEq ≤ zs.length →
      (∀ t (ht : t < zs.length), t < kEq → zs[t]'ht = sentVal) →
      (∀ t (ht : t < zs.length), kEq ≤ t → sentVal < zs[t]'ht) →
      (ptsTo first .full (u64ListBytes zs) ∗
        ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 2
          [.int .w64 last, .int .w64 comp, .int .w64 (BitVec.ofNat 64 depth),
           .int .w64 0#64, .int .w64 (first + BitVec.ofNat 64 (8 * kEq))]) :
    (ptsTo first .full (u64ListBytes ys) ∗
      (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 59
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 (BitVec.ofNat 64 (depth + 1)), .int .w64 lmVal] := by
  have hSub1 : BitVec.ofNat 64 (depth + 1) - 1#64 = BitVec.ofNat 64 depth := by
    rw [BitVec.ofNat_add]; bv_omega
  have hAnd : lmVal &&& 1#64 = if leftmost then 1#64 else 0#64 := by
    rw [nb_bv64_and1_getLsbD, hLm]
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by omega) ?_
  prog_steps_block
  rw [hSub1]
  cases leftmost with
  | true =>
    simp only [ite_true] at hAnd hB80 hB82 ⊢
    refine nb_entails_ite_true (by simp [hAnd]) ?_
    exact wpNb_B61_partRight hLen hLast rfl hSentRight hB80 hB82
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hAnd hB80 hB82 ⊢
    refine nb_entails_ite_false (by simp [hAnd]) ?_
    -- B60: load sentVal at first - 8, compare pivot ≤ sentVal
    prog_enter; prog_steps_block
    cases hCmp : (ys[0]'(by omega)).ule sentVal with
    | true =>
      have hLeSent : ys[0]'(by omega) ≤ sentVal := (nb_bv64_ule_iff_le _ _).mp hCmp
      have hGeSent : sentVal ≤ ys[0]'(by omega) := hSentLe rfl _ (List.getElem_mem _)
      have hEqSent : ys[0]'(by omega) = sentVal := BitVec.le_antisymm hLeSent hGeSent
      refine nb_entails_ite_true rfl ?_
      rw [hEqSent]
      exact wpNb_B83_partLeft hLen hLast hEqSent (hSentLe rfl) (hB2Eq rfl)
    | false =>
      refine nb_entails_ite_false rfl ?_
      exact wpNb_B61_partRight hLen hLast rfl hSentRight hB80 hB82

end VerifiedLibraries.Libcxx.SortU64

end
