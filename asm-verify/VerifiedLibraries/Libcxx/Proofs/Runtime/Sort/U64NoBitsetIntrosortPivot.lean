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
# Median-of-3 & Tukey's Ninther Pivot Selection (`B11`–`B58 → B59`) for `std::__1::__introsort<u64_struct*, false>`

Verifies `wpNb_B11_pivot` on ProofLib V5 Tier 0 (`MidProg`):
- For `24 ≤ xs.length ≤ 128` (`B15`–`B17`, `B21`–`B23`, `B33`–`B35 → B59`): inlined `__sort3(m, 0, len - 1)`,
  establishing `ys.Perm xs` and `ys[0] ≤ ys[len - 1]`.
- For `129 ≤ xs.length` (`B12`–`B14`, `B18`–`B20`, `B24`–`B32`, `B36`–`B58 → B59`): Tukey's ninther
  (three `__sort3` stages `B12 → B27 → B39 → B48` preserving `Perm`, followed by `B48`–`B58 → B59`
  sorting `(m - 1, m, m + 1)` and swapping `0 ↔ m`), establishing `ys.Perm xs` and `ys[0] ≤ ys[m + 1]`.

Unified postcondition at `B59`: `ys.Perm xs ∧ ∃ k, 1 ≤ k ∧ k < ys.length ∧ ys[0] ≤ ys[k]`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64NoBitsetDecomp

private theorem nb_piv_lshr1_shl3 {n : Nat} (hn : n < 2 ^ 48) :
    ((BitVec.ofNat 64 n >>> 1) <<< 3) = BitVec.ofNat 64 (8 * (n / 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (n / 2) < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h1 : n / 2 * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1]
  omega

private theorem nb_piv_len_ult_129 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).ult 129#64 = decide (n < 129) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  have h129 : (129#64 : BitVec 64).toNat = 129 := rfl
  rw [h129]

private theorem nb_piv_perm3 {a b c x y z : BitVec 64}
    (h : ∀ w, [x, y, z].count w = [a, b, c].count w) : [x, y, z].Perm [a, b, c] :=
  List.perm_iff_count.mpr h

private theorem nb_piv_count_set (l : List (BitVec 64)) (idx : Nat) (hidx : idx < l.length)
    (v a : BitVec 64) :
    (l.set idx v).count a + (if l[idx]'hidx == a then 1 else 0) =
      l.count a + (if v == a then 1 else 0) := by
  have hdecomp := congrArg (List.count a) (u64List_decompose l idx hidx)
  have hset := congrArg (List.count a) (u64List_set_decompose l idx v hidx)
  simp only [List.count_append, List.count_singleton] at hdecomp hset
  omega

/-- Overwriting index `m` after setting `{0, m - 1, m, m + 1}` with a permutation yields a
    permutation of `xs`. -/
private theorem nb_piv_set4_perm {xs : List (BitVec 64)} {m : Nat}
    (hm : 2 ≤ m) (hm1 : m + 1 < xs.length)
    {vL med vR : BitVec 64}
    (h3 : [vL, med, vR].Perm [xs[m - 1]'(by omega), xs[m]'(by omega), xs[m + 1]'hm1]) :
    ((((xs.set (m - 1) vL).set (m + 1) vR).set 0 med).set m (xs[0]'(by omega))).Perm xs := by
  rw [List.perm_iff_count]
  intro a
  have h1 := nb_piv_count_set (((xs.set (m - 1) vL).set (m + 1) vR).set 0 med) m
    (by simp; omega) (xs[0]'(by omega)) a
  have h2 := nb_piv_count_set ((xs.set (m - 1) vL).set (m + 1) vR) 0
    (by simp; omega) med a
  have h3c := nb_piv_count_set (xs.set (m - 1) vL) (m + 1)
    (by simp; omega) vR a
  have h4 := nb_piv_count_set xs (m - 1) (by omega) vL a
  have hg1 : (((xs.set (m - 1) vL).set (m + 1) vR).set 0 med)[m]'(by simp; omega) =
      xs[m]'(by omega) := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)]
  have hg2 : ((xs.set (m - 1) vL).set (m + 1) vR)[0]'(by simp; omega) =
      xs[0]'(by omega) := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hg3 : (xs.set (m - 1) vL)[m + 1]'(by simp; omega) = xs[m + 1]'hm1 := by
    rw [List.getElem_set_ne (by omega)]
  rw [hg1] at h1; rw [hg2] at h2; rw [hg3] at h3c
  have hp := (List.perm_iff_count.mp h3) a
  simp only [List.count_cons, List.count_nil] at hp
  omega

/-- Generic `List.set` cancellation: overwriting the same index drops the earlier write. -/
private theorem nb_piv_set_overwrite {l : List (BitVec 64)} {i : Nat} (v1 v2 : BitVec 64) :
    (l.set i v1).set i v2 = l.set i v2 := by
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    by_cases h : idx = i
    · subst h; simp
    · simp [List.getElem_set_ne (Ne.symm h)]

private theorem nb_piv_set_comm {l : List (BitVec 64)} {i j : Nat} (hij : i ≠ j)
    (v1 v2 : BitVec 64) :
    (l.set i v1).set j v2 = (l.set j v2).set i v1 :=
  List.set_comm v1 v2 hij

/-! ## 1. Short Median-of-3 (`B15`–`B17`, `B21`–`B23`, `B33`–`B35 → B59`, `24 ≤ len ≤ 128`) -/

private theorem wpNb_B15_med3
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)} {m : Nat}
    (hLen : 24 ≤ xs.length) (hm : m = xs.length / 2)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, ys[0]'(by omega) ≤ ys[k]'hk) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 59
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 15
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (xs[xs.length - 1]'(by omega)),
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  have h0 : 0 < xs.length := by omega
  have hmLt : m < xs.length := by omega
  have heLt : xs.length - 1 < xs.length := by omega
  have hm0 : m ≠ 0 := by omega
  have hme : m ≠ xs.length - 1 := by omega
  have h0e : (0 : Nat) ≠ xs.length - 1 := by omega
  have hLastM1 : last + 18446744073709551608#64 = first + BitVec.ofNat 64 (8 * (xs.length - 1)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg8 first (by omega)
  let a := xs[m]'hmLt
  let b := xs[0]'h0
  let c := xs[xs.length - 1]'heLt
  prog_enter
  refine wpNbOps_load_u64 (i := m) (by simp [envGet, Val.as64]) hmLt ?_
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) h0 ?_
  prog_steps_block
  cases hBA : a.ule b with
  | true =>
    have hab : a ≤ b := (nb_bv64_ule_iff_le a b).mp hBA
    refine nb_entails_ite_true rfl ?_
    -- B21
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      exact hCont xs (List.Perm.refl xs) ⟨xs.length - 1, by omega, heLt, hbc⟩
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B22: store c at 0, store b at len - 1, load a (m) and c (0)
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
        rfl h0 hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 1) (v := b)
        (by simp [envGet, Val.as64, hLastM1]) rfl
        (by simp; exact heLt) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set 0 c).set (xs.length - 1) b).Perm xs :=
        nb_swap_set_perm h0 heLt h0e
      refine wpNbOps_load_u64 (i := m) (by simp [envGet, Val.as64]) (by simp; exact hmLt) ?_
      refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp; exact h0) ?_
      prog_steps_block
      have hgetM : ((xs.set 0 c).set (xs.length - 1) b)[m]'(by simp; exact hmLt) = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hget0 : ((xs.set 0 c).set (xs.length - 1) b)[0]'(by simp; exact h0) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      rw [hgetM, hget0]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        refine hCont _ hPerm1 ⟨xs.length - 1, by omega, by simp; exact heLt, ?_⟩
        rw [hget0, List.getElem_set_self]
        exact BitVec.le_of_lt hcb
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B23: store c at m, store a at 0 -> B59
        prog_enter
        refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
        refine wpNbOps_store_u64 (i := 0) (v := a) (by simp [envGet, Val.as64])
          rfl (by simp; exact h0) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hPerm2 : ((((xs.set 0 c).set (xs.length - 1) b).set m c).set 0 a).Perm xs := by
          have hStep : ((((xs.set 0 c).set (xs.length - 1) b).set m c).set 0 a).Perm
              ((xs.set 0 c).set (xs.length - 1) b) := by
            simpa only [hget0, hgetM] using
              nb_swap_set_perm (xs := (xs.set 0 c).set (xs.length - 1) b)
                (by simp; exact hmLt) (by simp; exact h0) hm0
          exact hStep.trans hPerm1
        refine hCont _ hPerm2 ⟨xs.length - 1, by omega, by simp; exact heLt, ?_⟩
        rw [List.getElem_set_self, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self]
        exact hab
  | false =>
    have hba : b < a := (nb_bv64_ule_false_iff_lt a b).mp hBA
    refine nb_entails_ite_false rfl ?_
    -- B16
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B33: store b at m, store a at 0, load c at len - 1
      prog_enter
      refine wpNbOps_store_u64 (i := m) (v := b) (by simp [envGet, Val.as64])
        rfl hmLt hBound ?_
      refine wpNbOps_store_u64 (i := 0) (v := a) (by simp [envGet, Val.as64])
        rfl (by simp; exact h0) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set m b).set 0 a).Perm xs := nb_swap_set_perm hmLt h0 hm0
      prog_steps_block
      refine wpNbOps_load_u64 (i := xs.length - 1)
        (by simp [envGet, Val.as64, hLastM1]) (by simp; exact heLt) ?_
      prog_steps_block
      have hgetE : ((xs.set m b).set 0 a)[xs.length - 1]'(by simp; exact heLt) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [hgetE]
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        refine hCont _ hPerm1 ⟨xs.length - 1, by omega, by simp; exact heLt, ?_⟩
        rw [List.getElem_set_self, hgetE]
        exact hac
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B34 -> B35 -> B59: store c at 0, store a at len - 1
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact h0) (by simp; exact hBound) ?_
        prog_term; prog_term
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := xs.length - 1) (v := a)
          (by simp [envGet, Val.as64, hLastM1]) rfl
          (by simp; exact heLt) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hPerm2 : ((((xs.set m b).set 0 a).set 0 c).set (xs.length - 1) a).Perm xs := by
          have h0Eq : ((xs.set m b).set 0 a)[0]'(by simp; exact h0) = a := by simp
          have hStep : ((((xs.set m b).set 0 a).set 0 c).set (xs.length - 1) a).Perm
              ((xs.set m b).set 0 a) := by
            simpa only [hgetE, h0Eq] using
              nb_swap_set_perm (xs := (xs.set m b).set 0 a)
                (by simp; exact h0) (by simp; exact heLt) h0e
          exact hStep.trans hPerm1
        refine hCont _ hPerm2 ⟨xs.length - 1, by omega, by simp; exact heLt, ?_⟩
        rw [List.getElem_set_ne (by omega), List.getElem_set_self, List.getElem_set_self]
        exact BitVec.le_of_lt hca
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B17 -> B35 -> B59: store c at m, store a at len - 1
      prog_enter
      refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
        rfl hmLt hBound ?_
      prog_term; prog_term
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 1) (v := a)
        (by simp [envGet, Val.as64, hLastM1]) rfl
        (by simp; exact heLt) (by simp; exact hBound) ?_
      prog_term; prog_term
      have hPerm1 : ((xs.set m c).set (xs.length - 1) a).Perm xs :=
        nb_swap_set_perm hmLt heLt hme
      refine hCont _ hPerm1 ⟨xs.length - 1, by omega, by simp; exact heLt, ?_⟩
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega), List.getElem_set_self]
      exact BitVec.le_of_lt hba

/-! ## 2. Tukey's Ninther Stages 1–3 (`B12 → B27 → B39 → B48`, `129 ≤ len`, `Perm` only) -/

/-- Stage 1 (`B12`–`B14`, `B18`–`B20`, `B24`–`B26 → B27`): `__sort3(0, m, len - 1)` preserves `Perm`. -/
private theorem wpNb_B12_ninther1
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)} {m : Nat}
    (hLen : 129 ≤ xs.length) (hm : m = xs.length / 2)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 27
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * m))]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 12
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (xs[xs.length - 1]'(by omega)),
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  have h0 : 0 < xs.length := by omega
  have hmLt : m < xs.length := by omega
  have heLt : xs.length - 1 < xs.length := by omega
  have h0m : (0 : Nat) ≠ m := by omega
  have h0e : (0 : Nat) ≠ xs.length - 1 := by omega
  have hme : m ≠ xs.length - 1 := by omega
  have hLastM1 : last + 18446744073709551608#64 = first + BitVec.ofNat 64 (8 * (xs.length - 1)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg8 first (by omega)
  let a := xs[0]'h0
  let b := xs[m]'hmLt
  let c := xs[xs.length - 1]'heLt
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) h0 ?_
  refine wpNbOps_load_u64 (i := m) (by simp [envGet, Val.as64]) hmLt ?_
  prog_steps_block
  cases hBA : a.ule b with
  | true =>
    refine nb_entails_ite_true rfl ?_
    -- B18
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      exact hCont xs (List.Perm.refl xs)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B19
      prog_enter
      refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
        rfl hmLt hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 1) (v := b)
        (by simp [envGet, Val.as64, hLastM1]) rfl
        (by simp; exact heLt) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set m c).set (xs.length - 1) b).Perm xs :=
        nb_swap_set_perm hmLt heLt hme
      refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp; exact h0) ?_
      refine wpNbOps_load_u64 (i := m) (by simp [envGet, Val.as64]) (by simp; exact hmLt) ?_
      prog_steps_block
      have hget0 : ((xs.set m c).set (xs.length - 1) b)[0]'(by simp; exact h0) = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hgetM : ((xs.set m c).set (xs.length - 1) b)[m]'(by simp; exact hmLt) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      rw [hget0, hgetM]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B20 -> B27
        prog_enter
        refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact h0) (by simp; exact hBound) ?_
        refine wpNbOps_store_u64 (i := m) (v := a) (by simp [envGet, Val.as64])
          rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hStep : ((((xs.set m c).set (xs.length - 1) b).set 0 c).set m a).Perm
            ((xs.set m c).set (xs.length - 1) b) := by
          simpa only [hgetM, hget0] using
            nb_swap_set_perm (xs := (xs.set m c).set (xs.length - 1) b)
              (by simp; exact h0) (by simp; exact hmLt) h0m
        exact hCont _ (hStep.trans hPerm1)
  | false =>
    refine nb_entails_ite_false rfl ?_
    -- B13
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      -- B24
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := b) (by simp [envGet, Val.as64])
        rfl h0 hBound ?_
      refine wpNbOps_store_u64 (i := m) (v := a) (by simp [envGet, Val.as64])
        rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set 0 b).set m a).Perm xs := nb_swap_set_perm h0 hmLt h0m
      prog_steps_block
      refine wpNbOps_load_u64 (i := xs.length - 1)
        (by simp [envGet, Val.as64, hLastM1]) (by simp; exact heLt) ?_
      prog_steps_block
      have hgetE : ((xs.set 0 b).set m a)[xs.length - 1]'(by simp; exact heLt) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [hgetE]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B25 -> B26 -> B27
        prog_enter
        refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
        prog_term; prog_term
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := xs.length - 1) (v := a)
          (by simp [envGet, Val.as64, hLastM1]) rfl
          (by simp; exact heLt) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hMEq : ((xs.set 0 b).set m a)[m]'(by simp; exact hmLt) = a := by simp
        have hStep : ((((xs.set 0 b).set m a).set m c).set (xs.length - 1) a).Perm
            ((xs.set 0 b).set m a) := by
          simpa only [hgetE, hMEq] using
            nb_swap_set_perm (xs := (xs.set 0 b).set m a)
              (by simp; exact hmLt) (by simp; exact heLt) hme
        exact hCont _ (hStep.trans hPerm1)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B14 -> B26 -> B27
      prog_enter
      refine wpNbOps_store_u64 (i := 0) (v := c) (by simp [envGet, Val.as64])
        rfl h0 hBound ?_
      prog_term; prog_term
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 1) (v := a)
        (by simp [envGet, Val.as64, hLastM1]) rfl
        (by simp; exact heLt) (by simp; exact hBound) ?_
      prog_term; prog_term
      exact hCont _ (nb_swap_set_perm h0 heLt h0e)

/-- Stage 2 (`B27`–`B32`, `B36`–`B38 → B39`): `__sort3(1, m - 1, len - 2)` preserves `Perm`. -/
private theorem wpNb_B27_ninther2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)} {m : Nat}
    (hLen : 129 ≤ xs.length) (hm : m = xs.length / 2)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 39
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * m))]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 27
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  have hi : 1 < xs.length := by omega
  have hj : m - 1 < xs.length := by omega
  have hk : xs.length - 2 < xs.length := by omega
  have hij : (1 : Nat) ≠ m - 1 := by omega
  have hik : (1 : Nat) ≠ xs.length - 2 := by omega
  have hjk : m - 1 ≠ xs.length - 2 := by omega
  have hPtrM1 : first + BitVec.ofNat 64 (8 * m) + 18446744073709551608#64 =
      first + BitVec.ofNat 64 (8 * (m - 1)) := nb_bv64_ptr_add_neg8 first (by omega)
  have hLastM2 : last + 18446744073709551600#64 = first + BitVec.ofNat 64 (8 * (xs.length - 2)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg16 first (by omega)
  let a := xs[1]'hi
  let b := xs[m - 1]'hj
  let c := xs[xs.length - 2]'hk
  prog_enter; prog_steps_block
  refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) hi ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hPtrM1]) hj ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := xs.length - 2) (by simp [envGet, Val.as64, hLastM2]) hk ?_
  prog_steps_block
  cases hBA : a.ule b with
  | true =>
    refine nb_entails_ite_true rfl ?_
    -- B30
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      exact hCont xs (List.Perm.refl xs)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B31
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := m - 1) (v := c) (by simp [envGet, Val.as64, hPtrM1])
        rfl hj hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 2) (v := b)
        (by simp [envGet, Val.as64, hLastM2]) rfl
        (by simp; exact hk) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set (m - 1) c).set (xs.length - 2) b).Perm xs :=
        nb_swap_set_perm hj hk hjk
      prog_steps_block
      refine wpNbOps_load_u64 (i := 1) (by simp [envGet, Val.as64]) (by simp; exact hi) ?_
      prog_steps_block
      refine wpNbOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hPtrM1])
        (by simp; exact hj) ?_
      prog_steps_block
      have hgetI : ((xs.set (m - 1) c).set (xs.length - 2) b)[1]'(by simp; exact hi) = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hgetJ : ((xs.set (m - 1) c).set (xs.length - 2) b)[m - 1]'(by simp; exact hj) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      rw [hgetI, hgetJ]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B32 -> B39
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact hi) (by simp; exact hBound) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := m - 1) (v := a) (by simp [envGet, Val.as64, hPtrM1])
          rfl (by simp; exact hj) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hStep : ((((xs.set (m - 1) c).set (xs.length - 2) b).set 1 c).set (m - 1) a).Perm
            ((xs.set (m - 1) c).set (xs.length - 2) b) := by
          simpa only [hgetJ, hgetI] using
            nb_swap_set_perm (xs := (xs.set (m - 1) c).set (xs.length - 2) b)
              (by simp; exact hi) (by simp; exact hj) hij
        exact hCont _ (hStep.trans hPerm1)
  | false =>
    refine nb_entails_ite_false rfl ?_
    -- B28
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      -- B36
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 1) (v := b) (by simp [envGet, Val.as64])
        rfl hi hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := m - 1) (v := a) (by simp [envGet, Val.as64, hPtrM1])
        rfl (by simp; exact hj) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set 1 b).set (m - 1) a).Perm xs := nb_swap_set_perm hi hj hij
      prog_steps_block
      refine wpNbOps_load_u64 (i := xs.length - 2)
        (by simp [envGet, Val.as64, hLastM2]) (by simp; exact hk) ?_
      prog_steps_block
      have hgetK : ((xs.set 1 b).set (m - 1) a)[xs.length - 2]'(by simp; exact hk) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [hgetK]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B37 -> B38 -> B39
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := m - 1) (v := c) (by simp [envGet, Val.as64, hPtrM1])
          rfl (by simp; exact hj) (by simp; exact hBound) ?_
        prog_term; prog_term
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := xs.length - 2) (v := a)
          (by simp [envGet, Val.as64, hLastM2]) rfl
          (by simp; exact hk) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hJEq : ((xs.set 1 b).set (m - 1) a)[m - 1]'(by simp; exact hj) = a := by simp
        have hStep : ((((xs.set 1 b).set (m - 1) a).set (m - 1) c).set (xs.length - 2) a).Perm
            ((xs.set 1 b).set (m - 1) a) := by
          simpa only [hgetK, hJEq] using
            nb_swap_set_perm (xs := (xs.set 1 b).set (m - 1) a)
              (by simp; exact hj) (by simp; exact hk) hjk
        exact hCont _ (hStep.trans hPerm1)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B29 -> B38 -> B39
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 1) (v := c) (by simp [envGet, Val.as64])
        rfl hi hBound ?_
      prog_term; prog_term
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 2) (v := a)
        (by simp [envGet, Val.as64, hLastM2]) rfl
        (by simp; exact hk) (by simp; exact hBound) ?_
      prog_term; prog_term
      exact hCont _ (nb_swap_set_perm hi hk hik)

/-- Stage 3 (`B39`–`B47 → B48`): `__sort3(2, m + 1, len - 3)` preserves `Perm`. -/
private theorem wpNb_B39_ninther3
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)} {m : Nat}
    (hLen : 129 ≤ xs.length) (hm : m = xs.length / 2)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 48
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal,
           .int .w64 (first + BitVec.ofNat 64 (8 * m))]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 39
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  have hi : 2 < xs.length := by omega
  have hj : m + 1 < xs.length := by omega
  have hk : xs.length - 3 < xs.length := by omega
  have hij : (2 : Nat) ≠ m + 1 := by omega
  have hik : (2 : Nat) ≠ xs.length - 3 := by omega
  have hjk : m + 1 ≠ xs.length - 3 := by omega
  have hPtrP1 : first + BitVec.ofNat 64 (8 * m) + 8#64 =
      first + BitVec.ofNat 64 (8 * (m + 1)) := nb_bv64_eight_mul_add_eight first m
  have hLastM3 : last + 18446744073709551592#64 = first + BitVec.ofNat 64 (8 * (xs.length - 3)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg24 first (by omega)
  let a := xs[2]'hi
  let b := xs[m + 1]'hj
  let c := xs[xs.length - 3]'hk
  prog_enter; prog_steps_block
  refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]) hi ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hPtrP1]) hj ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := xs.length - 3) (by simp [envGet, Val.as64, hLastM3]) hk ?_
  prog_steps_block
  cases hBA : a.ule b with
  | true =>
    refine nb_entails_ite_true rfl ?_
    -- B42
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      exact hCont xs (List.Perm.refl xs)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B43
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := m + 1) (v := c) (by simp [envGet, Val.as64, hPtrP1])
        rfl hj hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 3) (v := b)
        (by simp [envGet, Val.as64, hLastM3]) rfl
        (by simp; exact hk) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set (m + 1) c).set (xs.length - 3) b).Perm xs :=
        nb_swap_set_perm hj hk hjk
      prog_steps_block
      refine wpNbOps_load_u64 (i := 2) (by simp [envGet, Val.as64]) (by simp; exact hi) ?_
      prog_steps_block
      refine wpNbOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hPtrP1])
        (by simp; exact hj) ?_
      prog_steps_block
      have hgetI : ((xs.set (m + 1) c).set (xs.length - 3) b)[2]'(by simp; exact hi) = a := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      have hgetJ : ((xs.set (m + 1) c).set (xs.length - 3) b)[m + 1]'(by simp; exact hj) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      rw [hgetI, hgetJ]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B44 -> B48
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := 2) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact hi) (by simp; exact hBound) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := m + 1) (v := a) (by simp [envGet, Val.as64, hPtrP1])
          rfl (by simp; exact hj) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hStep : ((((xs.set (m + 1) c).set (xs.length - 3) b).set 2 c).set (m + 1) a).Perm
            ((xs.set (m + 1) c).set (xs.length - 3) b) := by
          simpa only [hgetJ, hgetI] using
            nb_swap_set_perm (xs := (xs.set (m + 1) c).set (xs.length - 3) b)
              (by simp; exact hi) (by simp; exact hj) hij
        exact hCont _ (hStep.trans hPerm1)
  | false =>
    refine nb_entails_ite_false rfl ?_
    -- B40
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      -- B45
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 2) (v := b) (by simp [envGet, Val.as64])
        rfl hi hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := m + 1) (v := a) (by simp [envGet, Val.as64, hPtrP1])
        rfl (by simp; exact hj) (by simp; exact hBound) ?_
      have hPerm1 : ((xs.set 2 b).set (m + 1) a).Perm xs := nb_swap_set_perm hi hj hij
      prog_steps_block
      refine wpNbOps_load_u64 (i := xs.length - 3)
        (by simp [envGet, Val.as64, hLastM3]) (by simp; exact hk) ?_
      prog_steps_block
      have hgetK : ((xs.set 2 b).set (m + 1) a)[xs.length - 3]'(by simp; exact hk) = c := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [hgetK]
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        exact hCont _ hPerm1
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B46 -> B47 -> B48
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := m + 1) (v := c) (by simp [envGet, Val.as64, hPtrP1])
          rfl (by simp; exact hj) (by simp; exact hBound) ?_
        prog_term; prog_term
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := xs.length - 3) (v := a)
          (by simp [envGet, Val.as64, hLastM3]) rfl
          (by simp; exact hk) (by simp; exact hBound) ?_
        prog_term; prog_term
        have hJEq : ((xs.set 2 b).set (m + 1) a)[m + 1]'(by simp; exact hj) = a := by simp
        have hStep : ((((xs.set 2 b).set (m + 1) a).set (m + 1) c).set (xs.length - 3) a).Perm
            ((xs.set 2 b).set (m + 1) a) := by
          simpa only [hgetK, hJEq] using
            nb_swap_set_perm (xs := (xs.set 2 b).set (m + 1) a)
              (by simp; exact hj) (by simp; exact hk) hjk
        exact hCont _ (hStep.trans hPerm1)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B41 -> B47 -> B48
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := 2) (v := c) (by simp [envGet, Val.as64])
        rfl hi hBound ?_
      prog_term; prog_term
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := xs.length - 3) (v := a)
        (by simp [envGet, Val.as64, hLastM3]) rfl
        (by simp; exact hk) (by simp; exact hBound) ?_
      prog_term; prog_term
      exact hCont _ (nb_swap_set_perm hi hk hik)

/-! ## 3. Tukey's Ninther Final Stage (`B48`–`B58 → B59`) -/

/-- Shared final swap `B58 → B59`: loads `zs[0]`, stores `med` at `0`, stores `zs[0]` at `m`. -/
private theorem wpNb_B58_swap
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal med : BitVec 64} {orig zs : List (BitVec 64)} {m : Nat}
    (hm : 2 ≤ m) (hm1 : m + 1 < zs.length) (hBound : 8 * zs.length ≤ 2 ^ 64)
    (hPerm : ((zs.set 0 med).set m (zs[0]'(by omega))).Perm orig)
    (hSent : med ≤ zs[m + 1]'hm1)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm orig →
      (∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, ys[0]'(by omega) ≤ ys[k]'hk) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 59
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal]) :
    (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 58
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 med,
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  prog_enter
  refine wpNbOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by omega) ?_
  refine wpNbOps_store_u64 (i := 0) (v := med) (by simp [envGet, Val.as64])
    rfl (by omega) hBound ?_
  refine wpNbOps_store_u64 (i := m) (v := zs[0]'(by omega)) (by simp [envGet, Val.as64])
    rfl (by simp; omega) (by simp; exact hBound) ?_
  prog_term; prog_term
  refine hCont _ hPerm ⟨m + 1, by omega, by simp; exact hm1, ?_⟩
  rw [List.getElem_set_ne (by omega), List.getElem_set_self,
    List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  exact hSent

/-- Stage 4 (`B48`–`B58 → B59`): sorts `(m - 1, m, m + 1)` and swaps `0 ↔ m`, giving
    `ys.Perm xs` and `ys[0] ≤ ys[m + 1]`. -/
private theorem wpNb_B48_ninther4
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)} {m : Nat}
    (hLen : 129 ≤ xs.length) (hm : m = xs.length / 2)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, ys[0]'(by omega) ≤ ys[k]'hk) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 59
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 48
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (first + BitVec.ofNat 64 (8 * m))] := by
  have hm2 : 2 ≤ m := by omega
  have hmM1 : m - 1 < xs.length := by omega
  have hmLt : m < xs.length := by omega
  have hmP1 : m + 1 < xs.length := by omega
  have hPtrM1 : first + BitVec.ofNat 64 (8 * m) + 18446744073709551608#64 =
      first + BitVec.ofNat 64 (8 * (m - 1)) := nb_bv64_ptr_add_neg8 first (by omega)
  have hPtrP1 : first + BitVec.ofNat 64 (8 * m) + 8#64 =
      first + BitVec.ofNat 64 (8 * (m + 1)) := nb_bv64_eight_mul_add_eight first m
  have hPtrM1P1 : first + BitVec.ofNat 64 (8 * (m - 1)) + 8#64 =
      first + BitVec.ofNat 64 (8 * m) := by
    have : m - 1 + 1 = m := by omega
    rw [nb_bv64_eight_mul_add_eight, this]
  let a := xs[m - 1]'hmM1
  let b := xs[m]'hmLt
  let c := xs[m + 1]'hmP1
  prog_enter; prog_steps_block
  refine wpNbOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hPtrM1]) hmM1 ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := m) (by simp [envGet, Val.as64]; bv_omega) hmLt ?_
  prog_steps_block
  refine wpNbOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hPtrP1]) hmP1 ?_
  prog_steps_block
  cases hBA : a.ule b with
  | true =>
    have hab : a ≤ b := (nb_bv64_ule_iff_le a b).mp hBA
    refine nb_entails_ite_true rfl ?_
    -- B51
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      have hbc : b ≤ c := (nb_bv64_ule_iff_le b c).mp hCB
      refine nb_entails_ite_true rfl ?_
      -- B57 -> B58 (no writes; med = b, vR = c)
      prog_enter; prog_steps_block
      refine wpNb_B58_swap hm2 hmP1 hBound ?_ hbc hCont
      exact nb_swap_set_perm (by omega) hmLt (by omega)
    | false =>
      have hcb : c < b := (nb_bv64_ule_false_iff_lt b c).mp hCB
      refine nb_entails_ite_false rfl ?_
      -- B52: store c at m, store b at m + 1; branch on a ≤ c
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
        rfl hmLt hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := m + 1) (v := b) (by simp [envGet, Val.as64, hPtrP1])
        rfl (by simp; exact hmP1) (by simp; exact hBound) ?_
      prog_steps_block
      cases hCA : a.ule c with
      | true =>
        refine nb_entails_ite_true rfl ?_
        -- B56 -> B58 (med = c, vR = b)
        prog_enter; prog_steps_block
        refine wpNb_B58_swap hm2 (by simp; exact hmP1) (by simp; exact hBound) ?_
          (by rw [List.getElem_set_self]; exact BitVec.le_of_lt hcb) hCont
        have h0eq : ((xs.set m c).set (m + 1) b)[0]'(by simp; omega) = xs[0]'(by omega) := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [h0eq]
        have hNorm : (((xs.set m c).set (m + 1) b).set 0 c).set m (xs[0]'(by omega)) =
            ((((xs.set (m - 1) a).set (m + 1) b).set 0 c).set m (xs[0]'(by omega))) := by
          rw [List.set_getElem_self, nb_piv_set_comm (by omega) c b,
            nb_piv_set_comm (by omega) c c, nb_piv_set_overwrite]
        rw [hNorm]
        exact nb_piv_set4_perm hm2 hmP1 (nb_piv_perm3 fun w => by simp [List.count_cons, a, b, c]; omega)
      | false =>
        refine nb_entails_ite_false rfl ?_
        -- B53 -> B58: store c at m - 1, store a at m (med = a, vR = b)
        prog_enter; prog_steps_block
        refine wpNbOps_store_u64 (i := m - 1) (v := c) (by simp [envGet, Val.as64, hPtrM1])
          rfl (by simp; exact hmM1) (by simp; exact hBound) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := m) (v := a) (by simp [envGet, Val.as64]; bv_omega)
          rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
        prog_term; prog_term
        refine wpNb_B58_swap hm2 (by simp; exact hmP1) (by simp; exact hBound) ?_
          (by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_set_self]; exact hab) hCont
        have h0eq : ((((xs.set m c).set (m + 1) b).set (m - 1) c).set m a)[0]'(by simp; omega) =
            xs[0]'(by omega) := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [h0eq]
        have hNorm : (((((xs.set m c).set (m + 1) b).set (m - 1) c).set m a).set 0 a).set m
            (xs[0]'(by omega)) =
            ((((xs.set (m - 1) c).set (m + 1) b).set 0 a).set m (xs[0]'(by omega))) := by
          rw [nb_piv_set_comm (by omega) a a, nb_piv_set_overwrite,
            nb_piv_set_comm (by omega) c b, nb_piv_set_comm (by omega) c c,
            nb_piv_set_comm (by omega) c a, nb_piv_set_overwrite,
            nb_piv_set_comm (by omega) b c]
        rw [hNorm]
        exact nb_piv_set4_perm hm2 hmP1 (nb_piv_perm3 fun w => by simp [List.count_cons, a, b, c]; omega)
  | false =>
    have hba : b < a := (nb_bv64_ule_false_iff_lt a b).mp hBA
    refine nb_entails_ite_false rfl ?_
    -- B49
    prog_enter; prog_steps_block
    cases hCB : b.ule c with
    | true =>
      refine nb_entails_ite_true rfl ?_
      -- B54: store b at m - 1, store a at m; branch on a ≤ c
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := m - 1) (v := b) (by simp [envGet, Val.as64, hPtrM1])
        rfl hmM1 hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := m) (v := a) (by simp [envGet, Val.as64]; bv_omega)
        rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
      prog_steps_block
      cases hCA : a.ule c with
      | true =>
        have hac : a ≤ c := (nb_bv64_ule_iff_le a c).mp hCA
        refine nb_entails_ite_true rfl ?_
        -- B58 directly (med = a, vR = c)
        refine wpNb_B58_swap hm2 (by simp; exact hmP1) (by simp; exact hBound) ?_
          (by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hac) hCont
        have h0eq : ((xs.set (m - 1) b).set m a)[0]'(by simp; omega) = xs[0]'(by omega) := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [h0eq]
        have hNorm : (((xs.set (m - 1) b).set m a).set 0 a).set m (xs[0]'(by omega)) =
            ((((xs.set (m - 1) b).set (m + 1) c).set 0 a).set m (xs[0]'(by omega))) := by
          have hcSet : (xs.set (m - 1) b).set (m + 1) c = xs.set (m - 1) b := by
            have hget : (xs.set (m - 1) b)[m + 1]'(by simp; exact hmP1) = c := by
              rw [List.getElem_set_ne (by omega)]
            rw [← hget, List.set_getElem_self]
          rw [hcSet, nb_piv_set_comm (by omega) a a, nb_piv_set_overwrite]
        rw [hNorm]
        exact nb_piv_set4_perm hm2 hmP1 (nb_piv_perm3 fun w => by simp [List.count_cons, a, b, c]; omega)
      | false =>
        have hca : c < a := (nb_bv64_ule_false_iff_lt a c).mp hCA
        refine nb_entails_ite_false rfl ?_
        -- B55 -> B56 -> B58: store c at m, store a at m + 1 (med = c, vR = a)
        prog_enter
        refine wpNbOps_store_u64 (i := m) (v := c) (by simp [envGet, Val.as64])
          rfl (by simp; exact hmLt) (by simp; exact hBound) ?_
        prog_steps_block
        refine wpNbOps_store_u64 (i := m + 1) (v := a) (by simp [envGet, Val.as64, hPtrP1])
          rfl (by simp; exact hmP1) (by simp; exact hBound) ?_
        prog_term; prog_term
        prog_enter; prog_steps_block
        refine wpNb_B58_swap hm2 (by simp; exact hmP1) (by simp; exact hBound) ?_
          (by rw [List.getElem_set_self]; exact BitVec.le_of_lt hca) hCont
        have h0eq : ((((xs.set (m - 1) b).set m a).set m c).set (m + 1) a)[0]'(by simp; omega) =
            xs[0]'(by omega) := by
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
            List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
        rw [h0eq]
        have hNorm : (((((xs.set (m - 1) b).set m a).set m c).set (m + 1) a).set 0 c).set m
            (xs[0]'(by omega)) =
            ((((xs.set (m - 1) b).set (m + 1) a).set 0 c).set m (xs[0]'(by omega))) := by
          rw [nb_piv_set_overwrite, nb_piv_set_comm (by omega) c a,
            nb_piv_set_comm (by omega) c c, nb_piv_set_overwrite]
        rw [hNorm]
        exact nb_piv_set4_perm hm2 hmP1 (nb_piv_perm3 fun w => by simp [List.count_cons, a, b, c]; omega)
    | false =>
      refine nb_entails_ite_false rfl ?_
      -- B50 -> B58: store a at m + 1, store c at m - 1 (med = b, vR = a)
      prog_enter; prog_steps_block
      refine wpNbOps_store_u64 (i := m + 1) (v := a) (by simp [envGet, Val.as64, hPtrP1])
        rfl hmP1 hBound ?_
      prog_steps_block
      refine wpNbOps_store_u64 (i := m - 1) (v := c) (by simp [envGet, Val.as64, hPtrM1])
        rfl (by simp; exact hmM1) (by simp; exact hBound) ?_
      prog_term; prog_term
      refine wpNb_B58_swap hm2 (by simp; exact hmP1) (by simp; exact hBound) ?_
        (by rw [List.getElem_set_ne (by omega), List.getElem_set_self]; exact BitVec.le_of_lt hba)
        hCont
      have h0eq : ((xs.set (m + 1) a).set (m - 1) c)[0]'(by simp; omega) = xs[0]'(by omega) := by
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      rw [h0eq]
      rw [nb_piv_set_comm (by omega) a c]
      exact nb_piv_set4_perm hm2 hmP1 (nb_piv_perm3 fun w => by simp [List.count_cons, a, c]; omega)

/-! ## 4. Unified Pivot Selection Entry (`B11 → B59`) -/

/-- Block `B11`: selects pivot into `ys[0]` via median-of-3 (`24 ≤ len ≤ 128`) or Tukey's
    ninther (`129 ≤ len`), transitioning to `B59` with `ys.Perm xs` and a right sentinel
    `k ∈ [1, ys.length)` satisfying `ys[0] ≤ ys[k]`. -/
theorem wpNb_B11_pivot
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last comp depth lmVal : BitVec 64} {xs : List (BitVec 64)}
    (hLen : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (∃ k : Nat, 1 ≤ k ∧ ∃ hk : k < ys.length, ys[0]'(by omega) ≤ ys[k]'hk) →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpNbBlk ext onExit d ab post 59
          [.int .w64 first, .int .w64 last, .int .w64 comp,
           .int .w64 depth, .int .w64 lmVal]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpNbBlk ext onExit d ab post 11
        [.int .w64 first, .int .w64 last, .int .w64 comp,
         .int .w64 depth, .int .w64 lmVal,
         .int .w64 (BitVec.ofNat 64 xs.length)] := by
  refine Entails.trans (sepConj_mono_left F (nb_ptsTo_u64List_len_bound first .full xs)) ?_
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun hBound48 => ?_)
  have hBound64 : 8 * xs.length ≤ 2 ^ 64 := by omega
  have hLt48 : xs.length < 2 ^ 48 := by omega
  have hLastM1 : last + 18446744073709551608#64 = first + BitVec.ofNat 64 (8 * (xs.length - 1)) := by
    rw [hLast]; exact nb_bv64_ptr_add_neg8 first (by omega)
  prog_enter; prog_steps_block
  refine wpNbOps_load_u64 (i := xs.length - 1)
    (by simp [envGet, Val.as64, hLastM1]) (by omega) ?_
  prog_steps_block
  rw [nb_piv_lshr1_shl3 hLt48, nb_piv_len_ult_129 hLt48]
  by_cases h129 : xs.length < 129
  · refine nb_entails_ite_true (by simp [h129]) ?_
    exact wpNb_B15_med3 hLen rfl hLast hBound64 hCont
  · refine nb_entails_ite_false (by simp [h129]) ?_
    have hGe129 : 129 ≤ xs.length := by omega
    refine wpNb_B12_ninther1 hGe129 rfl hLast hBound64 fun ys1 hP1 => ?_
    have hL1 : ys1.length = xs.length := hP1.length_eq
    refine wpNb_B27_ninther2 (by omega) (by omega) (by rw [hL1]; exact hLast)
      (by omega) fun ys2 hP2 => ?_
    have hL2 : ys2.length = xs.length := hP2.length_eq.trans hL1
    refine wpNb_B39_ninther3 (by omega) (by omega) (by rw [hL2]; exact hLast)
      (by omega) fun ys3 hP3 => ?_
    have hL3 : ys3.length = xs.length := hP3.length_eq.trans hL2
    refine wpNb_B48_ninther4 (by omega) (by omega) (by omega) fun ys4 hP4 hSent => ?_
    exact hCont ys4 ((hP4.trans hP3).trans (hP2.trans hP1)) hSent

end VerifiedLibraries.Libcxx.SortU64

end
