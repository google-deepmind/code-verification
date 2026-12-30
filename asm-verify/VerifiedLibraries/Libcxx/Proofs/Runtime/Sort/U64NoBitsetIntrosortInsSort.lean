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
# Guarded & Unguarded Insertion Sort (`B115`–`B125`, `B137`–`B143`) for `std::__1::__introsort<u64_struct*, false>`

Proves `wpNb_B115_insSort` on ProofLib V5 Tier 0 (`MidProg`) covering both paths of `B115`:
- `leftmost = true`: guarded insertion sort (`B116 → B117 → B121/B120` outer loop,
  `B122 → B123/B124/B118/B125/B119` inner hole-shift loop)
- `leftmost = false`: unguarded insertion sort (`B137 → B140/B139` outer loop,
  `B141 → B142/B143` inner sentinel-guarded hole-shift loop)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

private theorem nb_ins_eight_mul_eq_eight_iff {j : Nat} (hj : 8 * (j + 1) < 2 ^ 64) :
    (BitVec.ofNat 64 (8 * (j + 1)) == 8#64) = decide (j = 0) := by
  by_cases h : j = 0
  · subst h; decide
  · have hne : BitVec.ofNat 64 (8 * (j + 1)) ≠ 8#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at ht
      omega
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem nb_ins_eight_mul_add_eight (i : Nat) :
    BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add]

private theorem nb_ins_eight_mul_succ_sub_eight (j : Nat) :
    BitVec.ofNat 64 (8 * (j + 1)) - 8#64 = BitVec.ofNat 64 (8 * j) := by
  rw [← nb_ins_eight_mul_add_eight j]; bv_omega

private theorem nb_ins_ptr_succ_sub_eight (first : BitVec 64) (j : Nat) :
    first + BitVec.ofNat 64 (8 * (j + 1)) - 8#64 = first + BitVec.ofNat 64 (8 * j) := by
  rw [← nb_ins_eight_mul_add_eight j]; bv_omega

private theorem nb_ins_ptr_succ2_add_neg16 (first : BitVec 64) (k : Nat) :
    first + BitVec.ofNat 64 (8 * (k + 2)) + 0xfffffffffffffff0#64 =
      first + BitVec.ofNat 64 (8 * k) := by
  have h16 : BitVec.ofNat 64 (8 * (k + 2)) = BitVec.ofNat 64 (8 * k) + 16#64 := by
    rw [show 8 * (k + 2) = 8 * k + 16 by omega, BitVec.ofNat_add]
  rw [h16]; bv_omega

private theorem nb_ins_ptr_add_eight (first : BitVec 64) (i : Nat) :
    first + BitVec.ofNat 64 (8 * i) + 8#64 = first + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [← nb_ins_eight_mul_add_eight i]; bv_omega

/-! ## 1. Guarded Insertion Sort (`B116`–`B125`) -/

/-- Inner hole-shifting loop `B123` (guarded, `leftmost = true`), terminating at `B120`. -/
private theorem wpNb_B123_guarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (j : Nat) (ys : List (BitVec 64))
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hInv : InsHoleInv u64Lt xs ys i (j + 1) v)
    (hLt : u64Lt v (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)) = true)
    (hCont : ∀ ys' : List (BitVec 64),
      ys'.Perm xs → PrefixSorted u64Lt ys' (i + 1) →
      (ptsTo first .full (u64ListBytes ys') ∗ F) ⊢
        wpNbBlk ext onExit d ab post 120
          [.int .w64 first, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (BitVec.ofNat 64 (8 * i))]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 123
        [.int .w64 first, .int .w64 last,
         .int .w64 (first + BitVec.ofNat 64 (8 * i)),
         .int .w64 (BitVec.ofNat 64 (8 * i)),
         .int .w64 v,
         .int .w64 (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)),
         .int .w64 (BitVec.ofNat 64 (8 * (j + 1)))] := by
  induction j generalizing ys with
  | zero =>
    have hi : i < ys.length := hInv.2.2.1
    have h1 : 1 < ys.length := by have := hInv.2.1; omega
    have h0 : 0 < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpNbOps_store_u64 (i := 1) (v := ys[0]'h0)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      h1 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set 1 (ys[0]'h0)).length = ys.length := List.length_set
    -- condBr: (8#64 == 8#64) = true -> B118 -> B119 -> B120
    prog_term; prog_term
    prog_enter; prog_steps_block
    prog_enter
    refine wpNbOps_store_u64 (i := 0) (v := v)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      (by rw [hLen1]; omega) (by rw [hLen1]; omega) ?_
    prog_term; prog_term
    have hFin := insHoleInv_finish_zero strictWeakOrder_u64 hInv'
    exact hCont _ hFin.1 hFin.2
  | succ k ih =>
    have hi : i < ys.length := hInv.2.2.1
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hk : k < ys.length := by omega
    prog_enter
    prog_steps_block
    refine wpNbOps_store_u64 (i := k + 2) (v := ys[k + 1]'hk1)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      hk2 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set (k + 2) (ys[k + 1]'hk1)).length = ys.length := List.length_set
    generalize hys1 : ys.set (k + 2) (ys[k + 1]'hk1) = ys1 at hInv' hLen1 ⊢
    have hVa1 : first.toNat + 8 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    have hNotEq : (BitVec.ofNat 64 (8 * (k + 2)) == 8#64) = false := by
      have h8 := nb_ins_eight_mul_eq_eight_iff (j := k + 1) (by omega)
      simpa using h8
    prog_term; prog_term
    refine nb_entails_ite_false hNotEq ?_
    -- B124: load ys1[k] at (first + 8*(k+2)) + (-16) = first + 8*k
    prog_enter
    prog_steps_block
    refine wpNbOps_load_u64 (i := k)
      (by simp [envGet, Val.as64, nb_ins_ptr_succ2_add_neg16])
      (by rw [hLen1]; exact hk) ?_
    prog_steps_block
    cases hCmp : u64Lt v (ys1[k]'(by rw [hLen1]; exact hk)) with
    | true =>
      refine nb_entails_ite_true (by rw [nb_bv64_ult_eq_u64Lt, hCmp]) ?_
      have hSub : BitVec.ofNat 64 (8 * (k + 2)) - 8#64 = BitVec.ofNat 64 (8 * (k + 1)) :=
        nb_ins_eight_mul_succ_sub_eight (k + 1)
      simpa only [hSub] using ih ys1 hVa1 hInv' hCmp
    | false =>
      refine nb_entails_ite_false (by rw [nb_bv64_ult_eq_u64Lt, hCmp]) ?_
      -- B125 -> B119 -> store v at k + 1 -> B120
      prog_enter; prog_steps_block
      prog_enter
      have hSub : BitVec.ofNat 64 (8 * (k + 2)) - 8#64 = BitVec.ofNat 64 (8 * (k + 1)) :=
        nb_ins_eight_mul_succ_sub_eight (k + 1)
      refine wpNbOps_store_u64 (i := k + 1) (v := v)
        (by simp [envGet, Val.as64, hSub])
        (by simp [envGet])
        (by rw [hLen1]; exact hk1) (by rw [hLen1]; omega) ?_
      prog_term; prog_term
      have hFin := insHoleInv_finish_ge strictWeakOrder_u64 hInv' hCmp
      exact hCont _ hFin.1 hFin.2

/-- Outer loop `B121` (guarded, `leftmost = true`), terminating at `B171`. -/
private theorem wpNb_B121_guarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : first.toNat + 8 * xs.length ≤ 2 ^ 48)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗ F) ⊢ post [])
    (rem : Nat) :
    ∀ (i : Nat) (ys : List (BitVec 64)),
      ys.length - i = rem → 1 ≤ i → i < ys.length →
      ys.Perm xs → PrefixSorted u64Lt ys i →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 121
          [.int .w64 first, .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (8 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (8 * i)),
           .int .w64 (BitVec.ofNat 64 (8 * i))] := by
  induction rem with
  | zero => intro i ys hrem _ hi; omega
  | succ rem' ih =>
    intro i ys hrem hi1 hi hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hVaY : first.toNat + 8 * ys.length ≤ 2 ^ 48 := by rw [hLen]; exact hVa
    have hContB120 : ∀ ys' : List (BitVec 64),
        ys'.Perm xs → PrefixSorted u64Lt ys' (i + 1) →
        (ptsTo first .full (u64ListBytes ys') ∗ F) ⊢
          wpNbBlk ext onExit d ab post 120
            [.int .w64 first, .int .w64 last,
             .int .w64 (first + BitVec.ofNat 64 (8 * i)),
             .int .w64 (BitVec.ofNat 64 (8 * i))] := by
      intro ys' hPerm' hPref'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_enter
      prog_steps_block
      by_cases hDone : i + 1 = xs.length
      · have hEq : (first + BitVec.ofNat 64 (8 * i) + 8#64 == last) = true := by
          rw [hLast, nb_ins_ptr_add_eight, hDone]; simp
        refine nb_entails_ite_true hEq ?_
        have hSorted : SortedBy u64Lt ys' :=
          sortedBy_of_prefixSorted_ge (by omega) hPref'
        exact wpNb_B171 (hPost ys' hPerm' ((sortedBy_u64_iff_pairwise_le ys').mp hSorted))
      · have hNe : (first + BitVec.ofNat 64 (8 * i) + 8#64 == last) = false := by
          rw [hLast, nb_ins_ptr_add_eight, nb_bv64_ptr_eq_iff hVa (by omega) (Nat.le_refl _)]
          simp [show i + 1 ≠ xs.length from hDone]
        refine nb_entails_ite_false hNe ?_
        rw [nb_ins_ptr_add_eight, nb_ins_eight_mul_add_eight]
        have hSub : i + 1 - 1 = i := by omega
        simpa only [hSub] using ih (i + 1) ys' (by omega) (by omega) (by omega) hPerm' hPref'
    have hPrevPtr : first + BitVec.ofNat 64 (8 * (i - 1)) + 8#64 =
        first + BitVec.ofNat 64 (8 * i) := by
      have : i - 1 + 1 = i := by omega
      rw [nb_ins_ptr_add_eight, this]
    prog_enter
    refine wpNbOps_load_u64 (i := i - 1)
      (by simp [envGet, Val.as64]) (by omega) ?_
    prog_steps_block
    refine wpNbOps_load_u64 (i := i)
      (by simp [envGet, Val.as64, hPrevPtr]) hi ?_
    prog_steps_block
    cases hCmp : (ys[i - 1]'(by omega)).ule (ys[i]'hi) with
    | true =>
      refine nb_entails_ite_true rfl ?_
      have hGe : u64Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = false := by
        simpa [nb_bv64_ule_eq_not_u64Lt] using hCmp
      exact hContB120 ys hPerm (prefixSorted_step_no_shift strictWeakOrder_u64 hi (by omega) hPref hGe)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B122 -> B123 with j = i - 1
      prog_enter; prog_steps_block
      have hLt : u64Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = true := by
        simpa [nb_bv64_ule_eq_not_u64Lt] using hCmp
      have hInv0 : InsHoleInv u64Lt xs ys i (i - 1 + 1) (ys[i]'hi) := by
        have hEq : i - 1 + 1 = i := by omega
        simpa only [hEq] using insHoleInv_init hPerm hi hPref
      have hEqI : i - 1 + 1 = i := by omega
      have hCall := wpNb_B123_guarded_inner (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (i := i) (v := ys[i]'hi) (i - 1) ys hVaY hInv0 hLt hContB120
      simpa only [hEqI] using hCall

/-! ## 2. Unguarded Insertion Sort (`B137`–`B143`) -/

/-- Inner hole-shifting loop `B142` (unguarded, `leftmost = false`), guarded by sentinel at
    `first - 8#64`, terminating at `B139`. -/
private theorem wpNb_B142_unguarded_inner
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {dqSent : Dfrac} {sentVal v : BitVec 64}
    (hSentStop : u64Lt v sentVal = false)
    (j : Nat) (ys : List (BitVec 64))
    (hVa : first.toNat + 8 * ys.length ≤ 2 ^ 48)
    (hInv : InsHoleInv u64Lt xs ys i (j + 1) v)
    (hLt : u64Lt v (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)) = true)
    (hCont : ∀ ys' : List (BitVec 64),
      ys'.Perm xs → PrefixSorted u64Lt ys' (i + 1) →
      (ptsTo first .full (u64ListBytes ys') ∗
        ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 139
          [.int .w64 (first + BitVec.ofNat 64 (8 * i)), .int .w64 last]) :
    (ptsTo first .full (u64ListBytes ys) ∗
      ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 142
        [.int .w64 (first + BitVec.ofNat 64 (8 * i)), .int .w64 last,
         .int .w64 (ys[j]'(by have := hInv.2.1; have := hInv.2.2.1; omega)),
         .int .w64 (first + BitVec.ofNat 64 (8 * (j + 1))),
         .int .w64 v] := by
  induction j generalizing ys with
  | zero =>
    have h1 : 1 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have h0 : 0 < ys.length := by omega
    prog_enter
    refine wpNbOps_store_u64 (i := 1) (v := ys[0]'h0)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      h1 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set 1 (ys[0]'h0)).length = ys.length := List.length_set
    generalize hys1 : ys.set 1 (ys[0]'h0) = ys1 at hInv' hLen1 ⊢
    prog_steps_block
    -- Load sentinel at first + 8 - 16 = first - 8
    refine Entails.trans
      (Q := ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗
        (ptsTo first .full (u64ListBytes ys1) ∗ F)) (by sep_perm) ?_
    refine wpNbOps_load_u64_elem (v := sentVal)
      (by simp [envGet, Val.as64]; bv_omega) ?_
    refine Entails.trans
      (Q := ptsTo first .full (u64ListBytes ys1) ∗
        ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) (by sep_perm) ?_
    prog_steps_block
    refine nb_entails_ite_false (by rw [nb_bv64_ult_eq_u64Lt, hSentStop]) ?_
    -- B143: store v at first + 8 - 8 = first (index 0) -> B139
    prog_enter
    refine wpNbOps_store_u64 (i := 0) (v := v)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      (by rw [hLen1]; omega) (by rw [hLen1]; omega) ?_
    prog_term; prog_term
    have hFin := insHoleInv_finish_zero strictWeakOrder_u64 hInv'
    exact hCont _ hFin.1 hFin.2
  | succ k ih =>
    have hk2 : k + 2 < ys.length := by have := hInv.2.1; have := hInv.2.2.1; omega
    have hk1 : k + 1 < ys.length := by omega
    have hk : k < ys.length := by omega
    prog_enter
    refine wpNbOps_store_u64 (i := k + 2) (v := ys[k + 1]'hk1)
      (by simp [envGet, Val.as64])
      (by simp [envGet])
      hk2 (by omega) ?_
    have hInv' := insHoleInv_step_shift hInv hLt
    have hLen1 : (ys.set (k + 2) (ys[k + 1]'hk1)).length = ys.length := List.length_set
    generalize hys1 : ys.set (k + 2) (ys[k + 1]'hk1) = ys1 at hInv' hLen1 ⊢
    have hVa1 : first.toNat + 8 * ys1.length ≤ 2 ^ 48 := by rw [hLen1]; exact hVa
    prog_steps_block
    refine wpNbOps_load_u64 (i := k)
      (by simp [envGet, Val.as64, nb_ins_ptr_succ2_add_neg16])
      (by rw [hLen1]; exact hk) ?_
    prog_steps_block
    cases hCmp : u64Lt v (ys1[k]'(by rw [hLen1]; exact hk)) with
    | true =>
      refine nb_entails_ite_true (by rw [nb_bv64_ult_eq_u64Lt, hCmp]) ?_
      rw [nb_ins_ptr_succ_sub_eight]
      exact ih ys1 hVa1 hInv' hCmp
    | false =>
      refine nb_entails_ite_false (by rw [nb_bv64_ult_eq_u64Lt, hCmp]) ?_
      -- B143: store v at first + 8*(k+1) -> B139
      prog_enter
      refine wpNbOps_store_u64 (i := k + 1) (v := v)
        (by simp [envGet, Val.as64, nb_ins_ptr_succ_sub_eight])
        (by simp [envGet])
        (by rw [hLen1]; exact hk1) (by rw [hLen1]; omega) ?_
      prog_term; prog_term
      have hFin := insHoleInv_finish_ge strictWeakOrder_u64 hInv' hCmp
      exact hCont _ hFin.1 hFin.2

/-- Outer loop `B140` (unguarded, `leftmost = false`), terminating at `B171`. -/
private theorem wpNb_B140_unguarded_outer
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last : BitVec 64} {xs : List (BitVec 64)}
    {dqSent : Dfrac} {sentVal : BitVec 64}
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : first.toNat + 8 * xs.length ≤ 2 ^ 48)
    (hSentLe : ∀ x ∈ xs, sentVal ≤ x)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗
        ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢ post [])
    (rem : Nat) :
    ∀ (i : Nat) (ys : List (BitVec 64)),
      ys.length - i = rem → 1 ≤ i → i < ys.length →
      ys.Perm xs → PrefixSorted u64Lt ys i →
      (ptsTo first .full (u64ListBytes ys) ∗
        ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 140
          [.int .w64 (first + BitVec.ofNat 64 (8 * (i - 1))),
           .int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (8 * i))] := by
  induction rem with
  | zero => intro i ys hrem _ hi; omega
  | succ rem' ih =>
    intro i ys hrem hi1 hi hPerm hPref
    have hLen : ys.length = xs.length := hPerm.length_eq
    have hVaY : first.toNat + 8 * ys.length ≤ 2 ^ 48 := by rw [hLen]; exact hVa
    have hContB139 : ∀ ys' : List (BitVec 64),
        ys'.Perm xs → PrefixSorted u64Lt ys' (i + 1) →
        (ptsTo first .full (u64ListBytes ys') ∗
          ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal) ∗ F) ⊢
          wpNbBlk ext onExit d ab post 139
            [.int .w64 (first + BitVec.ofNat 64 (8 * i)), .int .w64 last] := by
      intro ys' hPerm' hPref'
      have hLen' : ys'.length = xs.length := hPerm'.length_eq
      prog_enter
      prog_steps_block
      by_cases hDone : i + 1 = xs.length
      · have hEq : (first + BitVec.ofNat 64 (8 * i) + 8#64 == last) = true := by
          rw [hLast, nb_ins_ptr_add_eight, hDone]; simp
        refine nb_entails_ite_true hEq ?_
        have hSorted : SortedBy u64Lt ys' :=
          sortedBy_of_prefixSorted_ge (by omega) hPref'
        exact wpNb_B171 (hPost ys' hPerm' ((sortedBy_u64_iff_pairwise_le ys').mp hSorted))
      · have hNe : (first + BitVec.ofNat 64 (8 * i) + 8#64 == last) = false := by
          rw [hLast, nb_ins_ptr_add_eight, nb_bv64_ptr_eq_iff hVa (by omega) (Nat.le_refl _)]
          simp [show i + 1 ≠ xs.length from hDone]
        refine nb_entails_ite_false hNe ?_
        rw [nb_ins_ptr_add_eight]
        have hSub : i + 1 - 1 = i := by omega
        simpa only [hSub] using ih (i + 1) ys' (by omega) (by omega) (by omega) hPerm' hPref'
    have hPrevPtr : first + BitVec.ofNat 64 (8 * (i - 1)) + 8#64 =
        first + BitVec.ofNat 64 (8 * i) := by
      have : i - 1 + 1 = i := by omega
      rw [nb_ins_ptr_add_eight, this]
    prog_enter
    refine wpNbOps_load_u64 (i := i - 1)
      (by simp [envGet, Val.as64]) (by omega) ?_
    prog_steps_block
    refine wpNbOps_load_u64 (i := i)
      (by simp [envGet, Val.as64, hPrevPtr]) hi ?_
    prog_steps_block
    cases hCmp : (ys[i - 1]'(by omega)).ule (ys[i]'hi) with
    | true =>
      refine nb_entails_ite_true rfl ?_
      have hGe : u64Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = false := by
        simpa [nb_bv64_ule_eq_not_u64Lt] using hCmp
      exact hContB139 ys hPerm (prefixSorted_step_no_shift strictWeakOrder_u64 hi (by omega) hPref hGe)
    | false =>
      refine nb_entails_ite_false rfl ?_
      prog_enter; prog_steps_block
      have hLt : u64Lt (ys[i]'hi) (ys[i - 1]'(by omega)) = true := by
        simpa [nb_bv64_ule_eq_not_u64Lt] using hCmp
      have hSentStop : u64Lt (ys[i]'hi) sentVal = false := by
        have hMem : ys[i]'hi ∈ xs := hPerm.subset (List.getElem_mem hi)
        exact (u64Lt_eq_false_iff_le sentVal (ys[i]'hi)).mpr (hSentLe _ hMem)
      have hInv0 : InsHoleInv u64Lt xs ys i (i - 1 + 1) (ys[i]'hi) := by
        have hEq : i - 1 + 1 = i := by omega
        simpa only [hEq] using insHoleInv_init hPerm hi hPref
      have hEqI : i - 1 + 1 = i := by omega
      have hCall := wpNb_B142_unguarded_inner (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (i := i) (dqSent := dqSent) (sentVal := sentVal) (v := ys[i]'hi)
        hSentStop (i - 1) ys hVaY hInv0 hLt hContB139
      simpa only [hEqI] using hCall

/-! ## 3. Dispatch Entry `B115` -/

/-- Block `B115`: dispatches on `leftmost` to guarded (`B116`–`B125`) or unguarded (`B137`–`B143`)
    insertion sort, terminating at `B171` with `sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)`. -/
theorem wpNb_B115_insSort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal : BitVec 64} {xs : List (BitVec 64)}
    {leftmost : Bool} {dqSent : Dfrac} {sentVal : BitVec 64}
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hSentLe : leftmost = false → ∀ x ∈ xs, sentVal ≤ x)
    (hPost : ∀ sorted : List (BitVec 64), sorted.Perm xs → sorted.Pairwise (· ≤ ·) →
      (ptsTo first .full (u64ListBytes sorted) ∗
        (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
        post []) :
    (ptsTo first .full (u64ListBytes xs) ∗
      (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 115
        [.int .w64 first, .int .w64 last, .int .w64 lmVal] := by
  have hAnd : lmVal &&& 1#64 = if leftmost then 1#64 else 0#64 := by
    rw [nb_bv64_and1_getLsbD, hLm]
  have hPref1 : PrefixSorted u64Lt xs 1 := by
    intro p q _ _ hpq hq1; omega
  by_cases hLen2 : 2 ≤ xs.length
  · have hNeNil : xs ≠ [] := by intro h; simp [h] at hLen2
    refine Entails.trans
      (sepConj_mono_left _ (nb_ptsTo_u64List_va_bound_full first .full xs hNeNil)) ?_
    refine Entails.trans
      (Q := ⌜first.toNat + 8 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (u64ListBytes xs) ∗
          (if leftmost then emp else ptsTo (first - 8#64) dqSent (Arm64.leBytes64 sentVal)) ∗ F))
      (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
    have hNe0 : (first != last) = true := by
      rw [hLast]
      have hne := nb_bv64_ptr_eq_iff hVa (Nat.zero_le _) (Nat.le_refl xs.length)
      simp only [Nat.mul_zero, BitVec.add_zero] at hne
      simp [bne, hne, show 0 ≠ xs.length by omega]
    have hNe1 : (first + 8#64 == last) = false := by
      rw [hLast]
      have hne := nb_bv64_ptr_eq_iff hVa (show 1 ≤ xs.length by omega) (Nat.le_refl _)
      simpa [show 1 ≠ xs.length by omega] using hne
    prog_enter
    prog_steps_block
    cases leftmost with
    | true =>
      simp only [ite_true] at hAnd hPost ⊢
      refine nb_entails_ite_false (by simp [hAnd]) ?_
      prog_enter; prog_steps_block
      refine nb_entails_ite_false (by simp [hNe0, hNe1]) ?_
      prog_enter; prog_steps_block
      have hCall := wpNb_B121_guarded_outer (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := emp ∗ F) (first := first) (last := last)
        (xs := xs) hLast hVa hPost (xs.length - 1) 1 xs rfl (Nat.le_refl 1) (by omega)
        (List.Perm.refl xs) hPref1
      simpa only [Nat.sub_self, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        Nat.mul_one] using hCall
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hAnd hPost ⊢
      refine nb_entails_ite_true (by simp [hAnd]) ?_
      prog_enter; prog_steps_block
      refine nb_entails_ite_true (by simp [hNe0, hNe1]) ?_
      have hCall := wpNb_B140_unguarded_outer (ext := ext) (onExit := onExit) (d := d)
        (ab := ab) (post := post) (F := F) (first := first) (last := last)
        (xs := xs) (dqSent := dqSent) (sentVal := sentVal)
        hLast hVa (hSentLe rfl) hPost (xs.length - 1) 1 xs rfl (Nat.le_refl 1) (by omega)
        (List.Perm.refl xs) hPref1
      simpa only [Nat.sub_self, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        Nat.mul_one] using hCall
  · have hSmall : xs.length ≤ 1 := by omega
    have hDone : (if (first != last) = true then first + 8#64 == last else true) = true := by
      rcases xs with _ | ⟨a, _ | _⟩
      · simp [hLast]
      · simp [hLast]
      · simp at hSmall
    have hPW : xs.Pairwise (· ≤ ·) := by
      rcases xs with _ | ⟨a, _ | _⟩ <;> simp at hSmall ⊢
    prog_enter
    prog_steps_block
    cases leftmost with
    | true =>
      simp only [ite_true] at hAnd hPost ⊢
      refine nb_entails_ite_false (by simp [hAnd]) ?_
      prog_enter; prog_steps_block
      refine nb_entails_ite_true (by rw [hDone]; decide) ?_
      exact wpNb_B171 (hPost xs (List.Perm.refl xs) hPW)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hAnd hPost ⊢
      refine nb_entails_ite_true (by simp [hAnd]) ?_
      prog_enter; prog_steps_block
      refine nb_entails_ite_false (by rw [hDone]; decide) ?_
      prog_enter; prog_steps_block
      exact hPost xs (List.Perm.refl xs) hPW

end VerifiedLibraries.Libcxx.SortU64

end
