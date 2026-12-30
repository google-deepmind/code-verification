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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64Defs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdInsertionSortU64NoBitsetDecomp

/-!
# LLVM 22 `libc++` `std::__1::__insertion_sort_incomplete` (`_UseBitsetPartition = false`, 8-byte `uint64_t`-struct)

Proves placement-generic `FnSpecAt` and `AbiCallOk` contracts for LLVM 22 `libc++`'s
`std::__1::__insertion_sort_incomplete` specialized to 8-byte `uint64_t`-wrapper structs
(`210` insns, `0` allocas, `0` calls) over `stdInsertionSortU64NoBitset_l2` using ProofLib V5
Tier 1 (`Mem2RegPlan.empty`, `checkMem2Reg_empty`, `BufReaches.of_cfgTable_blocks`, `v5_cfg_cases`).

The small-`n` branching decision trees (`n = 3`, `n = 4`, `n = 5`, and the `n ≥ 6` 3-element
prefix sort) are acyclic DAGs proved in standalone helper lemmas factored at their natural join
blocks (`B57` for `n = 4`; `B65` and `B70` for `n = 5`), keeping the main CFG table to `23` blocks.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdInsertionSortU64NoBitsetDecomp

/-! ## 1. Private `u64ListBytes` `BufCell` & Arithmetic Helpers -/

private theorem u64ListBytes_drop_take_eight (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    ((u64ListBytes xs).drop (8 * i)).take 8 = Arm64.leBytes64 xs[i] := by
  have hdecomp := u64List_decompose xs i hi
  have hlenTake : (u64ListBytes (xs.take i)).length = 8 * i := by
    rw [u64ListBytes_length, List.length_take]; omega
  conv => lhs; rw [hdecomp]
  rw [u64ListBytes_append, u64ListBytes_append, u64ListBytes_cons, u64ListBytes_nil,
    List.append_nil, List.append_assoc]
  rw [← hlenTake, List.drop_left]
  have hlen8 : (Arm64.leBytes64 xs[i]).length = 8 := rfl
  exact List.take_left' hlen8

private theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v := rfl

private theorem updateBytes_u64ListBytes (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length)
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

private theorem bv64_sub_base_eight_mul (base : BitVec 64) {i : Nat} (hi : 8 * i < 2 ^ 64) :
    ((base + BitVec.ofNat 64 (8 * i)) - base).toNat = 8 * i := by
  have heq : (base + BitVec.ofNat 64 (8 * i)) - base = BitVec.ofNat 64 (8 * i) := by bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

private theorem bufCell_read_u64List (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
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
  rw [u64ListBytes_drop_take_eight xs hi]
  exact congrArg some (val_decodeLE_leBytes64 xs[i])

private theorem bufCell_read_u64List_addr (base addr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base dq (u64ListBytes xs)).read addr .w64 =
      some (.int .w64 xs[i]) := by
  rw [hAddr]; exact bufCell_read_u64List base dq xs hi hBound

private theorem bufCell_write_u64List (base : BitVec 64) (xs : List (BitVec 64))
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

private theorem bufCell_write_u64List_addr (base addr : BitVec 64) (xs : List (BitVec 64))
    {i : Nat} (hAddr : addr = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (v : BitVec 64) (hBound : 8 * xs.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u64ListBytes xs)).write addr .w64 (.int .w64 v) =
      some [.init base .full (u64ListBytes (xs.set i v))] := by
  rw [hAddr]; exact bufCell_write_u64List base xs hi v hBound

private theorem bv64_asr3_eight_mul (n : Nat) (hBound : 8 * n < 2 ^ 63) :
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

private theorem bv64_eight_mul_add_eight (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (8 * i) + 8#64 = base + BitVec.ofNat 64 (8 * (i + 1)) := by
  bv_omega

private theorem ptsTo_u64List_va_bound (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 64)) :
    ptsTo base dq (u64ListBytes xs) ⊢ ⌜8 * xs.length ≤ 2 ^ 48⌝ := by
  cases xs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by simp))
  | cons x tl =>
    have hne : u64ListBytes (x :: tl) ≠ [] := by simp [u64ListBytes_cons, Arm64.leBytes64]
    refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun hva => pure_intro ?_)
    rw [u64ListBytes_length] at hva
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

/-! ## 2. Pure Order, Permutation & Comparison Helpers -/

private theorem le_of_ule_true {a b : BitVec 64} (h : a.ule b = true) : a ≤ b := by
  simp only [BitVec.ule, decide_eq_true_eq] at h
  exact BitVec.le_def.mpr h

private theorem le_of_ule_false {a b : BitVec 64} (h : ¬a.ule b = true) : b ≤ a := by
  simp only [BitVec.ule, decide_eq_true_eq] at h
  exact BitVec.le_def.mpr (by omega)

private theorem bv64_le_trans {a b c : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  BitVec.le_def.mpr (Nat.le_trans (BitVec.le_def.mp h1) (BitVec.le_def.mp h2))

private theorem bv64_ult_eq_u64Lt (a b : BitVec 64) : a.ult b = u64Lt a b := rfl

private theorem bv64_ule_eq_not_u64Lt (a b : BitVec 64) : a.ule b = !u64Lt b a := by
  unfold u64Lt; bv_solve

private theorem bv64_two_slt_ofNat {m : Nat} (hm : m < 2 ^ 63) :
    (2#64).slt (BitVec.ofNat 64 m) = decide (2 < m) := by
  have h1 : (2#64).toInt = 2 := rfl
  have h2 : (BitVec.ofNat 64 m).toInt = Int.ofNat m := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]
    omega
  simp only [BitVec.slt, h1, h2]
  exact decide_eq_decide.mpr Int.ofNat_lt

private theorem bv64_two_ule_ofNat {m : Nat} (hm : m < 2 ^ 64) :
    (2#64).ule (BitVec.ofNat 64 m) = decide (2 ≤ m) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

private theorem bv64_ofNat_eq_iff {m k : Nat} (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 m == BitVec.ofNat 64 k) = decide (m = k) := by
  by_cases h : m = k
  · subst h; simp
  · have hne : BitVec.ofNat 64 m ≠ BitVec.ofNat 64 k := by
      intro heq; have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk] at this; exact h this
    simp [beq_eq_false_iff_ne.mpr hne, h]

private theorem bv64_add_eight_mul_eq_iff (first : BitVec 64) {i m : Nat}
    (hi : 8 * i < 2 ^ 64) (hm : 8 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (8 * i) == first + BitVec.ofNat 64 (8 * m)) = decide (i = m) := by
  by_cases h : i = m
  · subst h; simp
  · have hne : first + BitVec.ofNat 64 (8 * i) ≠ first + BitVec.ofNat 64 (8 * m) := by
      intro heq
      have hsub : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * m) := by bv_omega
      have := congrArg BitVec.toNat hsub
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at this; omega
    simp [beq_eq_false_iff_ne.mpr hne, h]

private theorem pairwise3 {a b c : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) :
    [a, b, c].Pairwise (· ≤ ·) := by
  simp [h1, h2, bv64_le_trans h1 h2]

private theorem pairwise4 {a b c d : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    [a, b, c, d].Pairwise (· ≤ ·) := by
  simp [h1, h2, h3, bv64_le_trans h1 h2, bv64_le_trans h2 h3,
    bv64_le_trans h1 (bv64_le_trans h2 h3)]

private theorem pairwise5 {a b c d e : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) :
    [a, b, c, d, e].Pairwise (· ≤ ·) := by
  have h13 := bv64_le_trans h1 h2
  have h24 := bv64_le_trans h2 h3
  have h35 := bv64_le_trans h3 h4
  simp [h1, h2, h3, h4, h13, h24, h35, bv64_le_trans h13 h3, bv64_le_trans h24 h4,
    bv64_le_trans h13 h35]

private theorem perm3_acb (a b c : BitVec 64) : [a, c, b].Perm [a, b, c] :=
  List.Perm.cons a (List.Perm.swap b c [])

private theorem perm3_cab (a b c : BitVec 64) : [c, a, b].Perm [a, b, c] :=
  (List.Perm.swap a c [b]).trans (perm3_acb a b c)

private theorem perm3_bac (a b c : BitVec 64) : [b, a, c].Perm [a, b, c] :=
  List.Perm.swap a b [c]

private theorem perm3_bca (a b c : BitVec 64) : [b, c, a].Perm [a, b, c] :=
  (List.Perm.cons b (List.Perm.swap a c [])).trans (perm3_bac a b c)

private theorem perm3_cba (a b c : BitVec 64) : [c, b, a].Perm [a, b, c] :=
  (List.Perm.swap b c [a]).trans (perm3_bca a b c)

private theorem prefixSorted3_cons {x0 x1 x2 : BitVec 64} (rest : List (BitVec 64))
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) :
    PrefixSorted u64Lt (x0 :: x1 :: x2 :: rest) 3 := by
  unfold PrefixSorted
  intro i j hi hj hij hj3
  have hcases : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (u64Lt_eq_false_iff_le x0 x1).mpr h01
  · exact (u64Lt_eq_false_iff_le x0 x2).mpr (bv64_le_trans h01 h12)
  · exact (u64Lt_eq_false_iff_le x1 x2).mpr h12

/-! ## 3. Acyclic Small-N Branching Decision-Tree Helpers (`n = 3`, `n = 4`, `n = 5`, `n ≥ 6` Prefix) -/

private abbrev insSortNbPfn : PromotedFn := promoteFn stdInsertionSortU64NoBitset_l2 Mem2RegPlan.empty

private def insSortNbStop (first : BitVec 64) (xs : List (BitVec 64)) :
    StepOutcome → BufMem → Prop
  | .ret [.int .w64 ret] _, m' =>
      ∃ ys : List (BitVec 64),
        m' = [.init first .full (u64ListBytes ys)] ∧
        ys.Perm xs ∧
        (ret.getLsbD 0 = true → ys.Pairwise (· ≤ ·))
  | _, _ => False

local macro "ld64 " idx:term : tactic =>
  `(tactic| (buf_load 0; · exact bufCell_read_u64List_addr _ _ .full _ (i := $idx) (by bv_omega) (by simp) (by simp)))

local macro "st64 " idx:term : tactic =>
  `(tactic| (buf_store 0; · exact bufCell_write_u64List_addr _ _ _ (i := $idx) (by bv_omega) (by simp) _ (by simp)))

/-- `n = 3`: branching `__sort3` (`B12` → `{B21, B22, B23, B13, B33, B34, B14}` → `{B2, B35}`). -/
private theorem blk12_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c : BitVec 64) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first [a, b, c]) 12
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 3))] []
      [.init first .full (u64ListBytes [a, b, c])] := by
  buf_enter; ld64 0; buf_pure; ld64 1; buf_pure; ld64 2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- a ≤ b → B21
    rename_i hab; have hab := le_of_ule_true hab
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B2
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; buf_pure
      exact ⟨[a, b, c], rfl, List.Perm.refl _, fun _ => pairwise3 hab hbc⟩
    · -- c < b → B22
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; buf_pure; st64 1; buf_pure; st64 2
      simp only [List.set_cons_zero, List.set_cons_succ]
      ld64 0; buf_pure; ld64 1
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
      buf_branch
      · -- a ≤ c → B2
        rename_i hac; have hac := le_of_ule_true hac
        buf_enter; buf_pure
        exact ⟨[a, c, b], rfl, perm3_acb a b c, fun _ => pairwise3 hac hcb⟩
      · -- c < a → B23
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; st64 0; buf_pure; st64 1
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
        exact ⟨[c, a, b], rfl, perm3_cab a b c, fun _ => pairwise3 hca hab⟩
  · -- b < a → B13
    rename_i hba; have hba := le_of_ule_false hba
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B33
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; st64 0; buf_pure; st64 1
      simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
      ld64 2; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
      buf_branch
      · -- a ≤ c → B2
        rename_i hac; have hac := le_of_ule_true hac
        buf_enter; buf_pure
        exact ⟨[b, a, c], rfl, perm3_bac a b c, fun _ => pairwise3 hba hac⟩
      · -- c < a → B34 → B35
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_ret
        exact ⟨[b, c, a], rfl, perm3_bca a b c, fun _ => pairwise3 hbc hca⟩
    · -- c < b → B14 → B35
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; st64 0; simp only [List.set_cons_zero]; buf_br
      buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_ret
      exact ⟨[c, b, a], rfl, perm3_cba a b c, fun _ => pairwise3 hcb hba⟩

/-- `n = 4` join (`B57` → `B58` → `B59` → `B60`): insert `d` into sorted `[x0, x1, x2]`. -/
private theorem blk57_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64)) (x0 x1 x2 d : BitVec 64)
    (hPerm : [x0, x1, x2, d].Perm orig) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first orig) 57
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 4)), .int .w64 x2] []
      [.init first .full (u64ListBytes [x0, x1, x2, d])] := by
  buf_enter; buf_pure; ld64 3
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- x2 ≤ d → B2
    rename_i h2d; have h2d := le_of_ule_true h2d
    buf_enter; buf_pure
    exact ⟨[x0, x1, x2, d], rfl, hPerm, fun _ => pairwise4 h01 h12 h2d⟩
  · -- d < x2 → B58
    rename_i hd2; have hd2 := le_of_ule_false hd2
    buf_enter; buf_pure; st64 2; buf_pure; st64 3
    simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
    ld64 1; buf_pure; ld64 2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
    buf_branch
    · -- x1 ≤ d → B2
      rename_i h1d; have h1d := le_of_ule_true h1d
      buf_enter; buf_pure
      have hp : [x0, x1, d, x2].Perm orig :=
        (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.swap x2 d []))).trans hPerm
      exact ⟨[x0, x1, d, x2], rfl, hp, fun _ => pairwise4 h01 h1d hd2⟩
    · -- d < x1 → B59
      rename_i hd1; have hd1 := le_of_ule_false hd1
      buf_enter; ld64 0; buf_pure; st64 1; buf_pure; st64 2
      simp only [List.getElem_cons_zero, List.set_cons_zero, List.set_cons_succ]; buf_pure
      buf_branch
      · -- x0 ≤ d → B2
        rename_i h0d; have h0d := le_of_ule_true h0d
        buf_enter; buf_pure
        have hp : [x0, d, x1, x2].Perm orig :=
          (List.Perm.cons x0 ((List.Perm.swap x1 d [x2]).trans
            (List.Perm.cons x1 (List.Perm.swap x2 d [])))).trans hPerm
        exact ⟨[x0, d, x1, x2], rfl, hp, fun _ => pairwise4 h0d hd1 h12⟩
      · -- d < x0 → B60
        rename_i hd0; have hd0 := le_of_ule_false hd0
        buf_enter; st64 0; buf_pure; st64 1
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
        have hp : [d, x0, x1, x2].Perm orig :=
          ((List.Perm.swap x0 d [x1, x2]).trans
            (List.Perm.cons x0 ((List.Perm.swap x1 d [x2]).trans
              (List.Perm.cons x1 (List.Perm.swap x2 d []))))).trans hPerm
        exact ⟨[d, x0, x1, x2], rfl, hp, fun _ => pairwise4 hd0 h01 h12⟩

/-- `n = 4` entry (`B18` → `__sort3` on `[a, b, c]` → `blk57_step`). -/
private theorem blk18_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c d : BitVec 64) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first [a, b, c, d]) 18
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 4))] []
      [.init first .full (u64ListBytes [a, b, c, d])] := by
  buf_enter; ld64 0; buf_pure; ld64 1; buf_pure; ld64 2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- a ≤ b → B30
    rename_i hab; have hab := le_of_ule_true hab
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B56 → B57
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; buf_pure
      exact blk57_step symAddr ab tls first [a, b, c, d] a b c d (List.Perm.refl _) hab hbc
    · -- c < b → B31
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; buf_pure; st64 1; buf_pure; st64 2
      simp only [List.set_cons_zero, List.set_cons_succ]
      buf_branch
      · -- a ≤ c → B57
        rename_i hac; have hac := le_of_ule_true hac
        exact blk57_step symAddr ab tls first [a, b, c, d] a c b d
          ((perm3_acb a b c).append_right [d]) hac hcb
      · -- c < a → B32 → B57
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; st64 0; buf_pure; st64 1
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        exact blk57_step symAddr ab tls first [a, b, c, d] c a b d
          ((perm3_cab a b c).append_right [d]) hca hab
  · -- b < a → B19
    rename_i hba; have hba := le_of_ule_false hba
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B53
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; buf_pure; st64 0; buf_pure; st64 1
      simp only [List.set_cons_zero, List.set_cons_succ]
      buf_branch
      · -- a ≤ c → B56 → B57
        rename_i hac; have hac := le_of_ule_true hac
        buf_enter; buf_pure
        exact blk57_step symAddr ab tls first [a, b, c, d] b a c d
          ((perm3_bac a b c).append_right [d]) hba hac
      · -- c < a → B54 → B55 → B57
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        exact blk57_step symAddr ab tls first [a, b, c, d] b c a d
          ((perm3_bca a b c).append_right [d]) hbc hca
    · -- c < b → B20 → B55 → B57
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; st64 0; simp only [List.set_cons_zero]; buf_br
      buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
      exact blk57_step symAddr ab tls first [a, b, c, d] c b a d
        ((perm3_cba a b c).append_right [d]) hcb hba

/-- `n = 5` second join (`B70` → `B71` → `B72` → `B73` → `B74`): insert `e` into sorted `[x0, x1, x2, x3]`. -/
private theorem blk70_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64)) (x0 x1 x2 x3 e : BitVec 64)
    (hPerm : [x0, x1, x2, x3, e].Perm orig) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first orig) 70
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5)), .int .w64 x3] []
      [.init first .full (u64ListBytes [x0, x1, x2, x3, e])] := by
  buf_enter; buf_pure; ld64 4
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- x3 ≤ e → B2
    rename_i h3e; have h3e := le_of_ule_true h3e
    buf_enter; buf_pure
    exact ⟨[x0, x1, x2, x3, e], rfl, hPerm, fun _ => pairwise5 h01 h12 h23 h3e⟩
  · -- e < x3 → B71
    rename_i he3; have he3 := le_of_ule_false he3
    buf_enter; buf_pure; st64 3; buf_pure; st64 4
    simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
    ld64 2; buf_pure; ld64 3
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
    buf_branch
    · -- x2 ≤ e → B2
      rename_i h2e; have h2e := le_of_ule_true h2e
      buf_enter; buf_pure
      have hp : [x0, x1, x2, e, x3].Perm orig :=
        (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.cons x2 (List.Perm.swap x3 e [])))).trans hPerm
      exact ⟨[x0, x1, x2, e, x3], rfl, hp, fun _ => pairwise5 h01 h12 h2e he3⟩
    · -- e < x2 → B72
      rename_i he2; have he2 := le_of_ule_false he2
      buf_enter; buf_pure; ld64 1; buf_pure; st64 2; buf_pure; st64 3
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ]; buf_pure
      buf_branch
      · -- x1 ≤ e → B2
        rename_i h1e; have h1e := le_of_ule_true h1e
        buf_enter; buf_pure
        have hp : [x0, x1, e, x2, x3].Perm orig :=
          (List.Perm.cons x0 (List.Perm.cons x1
            ((List.Perm.swap x2 e [x3]).trans (List.Perm.cons x2 (List.Perm.swap x3 e []))))).trans hPerm
        exact ⟨[x0, x1, e, x2, x3], rfl, hp, fun _ => pairwise5 h01 h1e he2 h23⟩
      · -- e < x1 → B73
        rename_i he1; have he1 := le_of_ule_false he1
        buf_enter; ld64 0; buf_pure; st64 1; buf_pure; st64 2
        simp only [List.getElem_cons_zero, List.set_cons_zero, List.set_cons_succ]; buf_pure
        buf_branch
        · -- x0 ≤ e → B2
          rename_i h0e; have h0e := le_of_ule_true h0e
          buf_enter; buf_pure
          have hp : [x0, e, x1, x2, x3].Perm orig :=
            (List.Perm.cons x0 ((List.Perm.swap x1 e [x2, x3]).trans
              (List.Perm.cons x1 ((List.Perm.swap x2 e [x3]).trans
                (List.Perm.cons x2 (List.Perm.swap x3 e [])))))).trans hPerm
          exact ⟨[x0, e, x1, x2, x3], rfl, hp, fun _ => pairwise5 h0e he1 h12 h23⟩
        · -- e < x0 → B74
          rename_i he0; have he0 := le_of_ule_false he0
          buf_enter; st64 0; buf_pure; st64 1
          simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
          have hp : [e, x0, x1, x2, x3].Perm orig :=
            ((List.Perm.swap x0 e [x1, x2, x3]).trans
              (List.Perm.cons x0 ((List.Perm.swap x1 e [x2, x3]).trans
                (List.Perm.cons x1 ((List.Perm.swap x2 e [x3]).trans
                  (List.Perm.cons x2 (List.Perm.swap x3 e []))))))).trans hPerm
          exact ⟨[e, x0, x1, x2, x3], rfl, hp, fun _ => pairwise5 he0 h01 h12 h23⟩

/-- `n = 5` first join (`B65` → `{B69, B66 → B67 → B68}` → `blk70_step`): insert `d` into sorted `[x0, x1, x2]`. -/
private theorem blk65_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (orig : List (BitVec 64)) (x0 x1 x2 d e : BitVec 64)
    (hPerm : [x0, x1, x2, d, e].Perm orig) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first orig) 65
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5)),
       .int .w64 x2, .int .w64 x0, .int .w64 x1] []
      [.init first .full (u64ListBytes [x0, x1, x2, d, e])] := by
  buf_enter; buf_pure; ld64 3
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- x2 ≤ d → B69 → B70
    rename_i h2d; have h2d := le_of_ule_true h2d
    buf_enter; buf_pure
    exact blk70_step symAddr ab tls first orig x0 x1 x2 d e hPerm h01 h12 h2d
  · -- d < x2 → B66
    rename_i hd2; have hd2 := le_of_ule_false hd2
    buf_enter; buf_pure; st64 2; buf_pure; st64 3
    simp only [List.set_cons_zero, List.set_cons_succ]
    buf_branch
    · -- x1 ≤ d → B70
      rename_i h1d; have h1d := le_of_ule_true h1d
      have hp : [x0, x1, d, x2, e].Perm orig :=
        (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.swap x2 d [e]))).trans hPerm
      exact blk70_step symAddr ab tls first orig x0 x1 d x2 e hp h01 h1d hd2
    · -- d < x1 → B67
      rename_i hd1; have hd1 := le_of_ule_false hd1
      buf_enter; buf_pure; st64 1; buf_pure; st64 2
      simp only [List.set_cons_zero, List.set_cons_succ]
      buf_branch
      · -- x0 ≤ d → B70
        rename_i h0d; have h0d := le_of_ule_true h0d
        have hp : [x0, d, x1, x2, e].Perm orig :=
          (List.Perm.cons x0 ((List.Perm.swap x1 d [x2, e]).trans
            (List.Perm.cons x1 (List.Perm.swap x2 d [e])))).trans hPerm
        exact blk70_step symAddr ab tls first orig x0 d x1 x2 e hp h0d hd1 h12
      · -- d < x0 → B68 → B70
        rename_i hd0; have hd0 := le_of_ule_false hd0
        buf_enter; st64 0; buf_pure; st64 1
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        have hp : [d, x0, x1, x2, e].Perm orig :=
          ((List.Perm.swap x0 d [x1, x2, e]).trans
            (List.Perm.cons x0 ((List.Perm.swap x1 d [x2, e]).trans
              (List.Perm.cons x1 (List.Perm.swap x2 d [e]))))).trans hPerm
        exact blk70_step symAddr ab tls first orig d x0 x1 x2 e hp hd0 h01 h12

/-- `n = 5` entry (`B6` → `__sort3` on `[a, b, c]` → `blk65_step`). -/
private theorem blk6_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c d e : BitVec 64) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first [a, b, c, d, e]) 6
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5))] []
      [.init first .full (u64ListBytes [a, b, c, d, e])] := by
  buf_enter; ld64 0; buf_pure; ld64 1; buf_pure; ld64 2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  buf_branch
  · -- a ≤ b → B27
    rename_i hab; have hab := le_of_ule_true hab
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B52 → B64 → B65
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; buf_pure; buf_enter; buf_pure
      exact blk65_step symAddr ab tls first [a, b, c, d, e] a b c d e (List.Perm.refl _) hab hbc
    · -- c < b → B28
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; buf_pure; st64 1; buf_pure; st64 2
      simp only [List.set_cons_zero, List.set_cons_succ]
      buf_branch
      · -- a ≤ c → B62 → B65
        rename_i hac; have hac := le_of_ule_true hac
        buf_enter; buf_pure
        exact blk65_step symAddr ab tls first [a, b, c, d, e] a c b d e
          ((perm3_acb a b c).append_right [d, e]) hac hcb
      · -- c < a → B29 → B65
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; st64 0; buf_pure; st64 1
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
        exact blk65_step symAddr ab tls first [a, b, c, d, e] c a b d e
          ((perm3_cab a b c).append_right [d, e]) hca hab
  · -- b < a → B7
    rename_i hba; have hba := le_of_ule_false hba
    buf_enter; buf_pure; buf_branch
    · -- b ≤ c → B49
      rename_i hbc; have hbc := le_of_ule_true hbc
      buf_enter; buf_pure; st64 0; buf_pure; st64 1
      simp only [List.set_cons_zero, List.set_cons_succ]
      buf_branch
      · -- a ≤ c → B63 → B64 → B65
        rename_i hac; have hac := le_of_ule_true hac
        buf_enter; buf_pure; buf_enter; buf_pure
        exact blk65_step symAddr ab tls first [a, b, c, d, e] b a c d e
          ((perm3_bac a b c).append_right [d, e]) hba hac
      · -- c < a → B50 → B51 → B65
        rename_i hca; have hca := le_of_ule_false hca
        buf_enter; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        exact blk65_step symAddr ab tls first [a, b, c, d, e] b c a d e
          ((perm3_bca a b c).append_right [d, e]) hbc hca
    · -- c < b → B8 → B51 → B65
      rename_i hcb; have hcb := le_of_ule_false hcb
      buf_enter; st64 0; simp only [List.set_cons_zero]; buf_pure
      buf_enter; buf_pure; st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
      exact blk65_step symAddr ab tls first [a, b, c, d, e] c b a d e
        ((perm3_cba a b c).append_right [d, e]) hcb hba

/-- `6 ≤ n` prefix sort (`B15` → branching `__sort3` on `xs[0..2]` → `B39`). -/
private theorem blk15_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first last : BitVec 64) (xs : List (BitVec 64))
    (hLen : 6 ≤ xs.length) (hVa : 8 * xs.length ≤ 2 ^ 48)
    (hCont : ∀ ys : List (BitVec 64),
      ys.Perm xs → PrefixSorted u64Lt ys 3 →
      BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first xs) 39
        [.int .w64 first, .int .w64 last, .int .w64 (first + 16#64)] []
        [.init first .full (u64ListBytes ys)]) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first xs) 15
      [.int .w64 first, .int .w64 last] []
      [.init first .full (u64ListBytes xs)] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hBound : 8 * (a :: b :: c :: rest).length ≤ 2 ^ 64 := by omega
    have hBound' : ∀ x0 x1 x2 : BitVec 64, 8 * (x0 :: x1 :: x2 :: rest).length ≤ 2 ^ 64 := by
      intro x0 x1 x2; simp at hBound ⊢; omega
    buf_enter
    buf_load 0; · exact bufCell_read_u64List_addr first _ .full _ (i := 0) (by bv_omega) (by simp) hBound
    buf_pure
    buf_load 0; · exact bufCell_read_u64List_addr first _ .full _ (i := 1) (by bv_omega) (by simp) hBound
    buf_pure
    buf_load 0; · exact bufCell_read_u64List_addr first _ .full _ (i := 2) (by bv_omega) (by simp) hBound
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
    buf_branch
    · -- a ≤ b → B24
      rename_i hab; have hab := le_of_ule_true hab
      buf_enter; buf_pure; buf_branch
      · -- b ≤ c → B39
        rename_i hbc; have hbc := le_of_ule_true hbc
        exact hCont (a :: b :: c :: rest) (List.Perm.refl _) (prefixSorted3_cons rest hab hbc)
      · -- c < b → B25
        rename_i hcb; have hcb := le_of_ule_false hcb
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by bv_omega) (by simp) _ (hBound' _ _ _)
        buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 2) (by bv_omega) (by simp) _ (by simp; have := hBound' a b c; simp at this; omega)
        simp only [List.set_cons_zero, List.set_cons_succ]
        buf_branch
        · -- a ≤ c → B39
          rename_i hac; have hac := le_of_ule_true hac
          exact hCont (a :: c :: b :: rest)
            ((perm3_acb a b c).append_right rest) (prefixSorted3_cons rest hac hcb)
        · -- c < a → B26 → B39
          rename_i hca; have hca := le_of_ule_false hca
          buf_enter
          buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 0) (by bv_omega) (by simp) _ (hBound' _ _ _)
          buf_pure
          buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by bv_omega) (by simp) _ (by simp; have := hBound' a b c; simp at this; omega)
          simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
          exact hCont (c :: a :: b :: rest)
            ((perm3_cab a b c).append_right rest) (prefixSorted3_cons rest hca hab)
    · -- b < a → B16
      rename_i hba; have hba := le_of_ule_false hba
      buf_enter; buf_pure; buf_branch
      · -- b ≤ c → B36
        rename_i hbc; have hbc := le_of_ule_true hbc
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 0) (by bv_omega) (by simp) _ (hBound' _ _ _)
        buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by bv_omega) (by simp) _ (by simp; have := hBound' a b c; simp at this; omega)
        simp only [List.set_cons_zero, List.set_cons_succ]
        buf_branch
        · -- a ≤ c → B39
          rename_i hac; have hac := le_of_ule_true hac
          exact hCont (b :: a :: c :: rest)
            ((perm3_bac a b c).append_right rest) (prefixSorted3_cons rest hba hac)
        · -- c < a → B37 → B38 → B39
          rename_i hca; have hca := le_of_ule_false hca
          buf_enter; buf_pure
          buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by bv_omega) (by simp) _ (hBound' _ _ _)
          simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
          buf_enter; buf_pure
          buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 2) (by bv_omega) (by simp) _ (hBound' _ _ _)
          simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
          exact hCont (b :: c :: a :: rest)
            ((perm3_bca a b c).append_right rest) (prefixSorted3_cons rest hbc hca)
      · -- c < b → B17 → B38 → B39
        rename_i hcb; have hcb := le_of_ule_false hcb
        buf_enter
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 0) (by bv_omega) (by simp) _ (hBound' _ _ _)
        simp only [List.set_cons_zero]; buf_br
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 2) (by bv_omega) (by simp) _ (hBound' _ _ _)
        simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
        exact hCont (c :: b :: a :: rest)
          ((perm3_cba a b c).append_right rest) (prefixSorted3_cons rest hcb hba)

/-! ## 4. Main 23-Block CFG Proof (`BufReaches.of_cfgTable_blocks`) -/

private theorem insertionSortNb_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first last : BitVec 64) (xs : List (BitVec 64))
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : 8 * xs.length ≤ 2 ^ 48) :
    BufReaches insSortNbPfn symAddr ab tls (insSortNbStop first xs)
      stdInsertionSortU64NoBitset_l2.entry [.int .w64 first, .int .w64 last] (initRegs Mem2RegPlan.empty)
      [.init first .full (u64ListBytes xs)] := by
  let n := xs.length
  let S := 2 * n + 10
  have hnVa : 8 * n ≤ 2 ^ 48 := hVa
  have hBoundN : 8 * n ≤ 2 ^ 64 := by omega
  have hLenShift : (last - first).sshiftRight 3 = BitVec.ofNat 64 n := by
    have hDiff : last - first = BitVec.ofNat 64 (8 * n) := by rw [hLast]; bv_omega
    rw [hDiff]; exact bv64_asr3_eight_mul n (by omega)
  let mkM (l : List (BitVec 64)) : BufMem := [.init first .full (u64ListBytes l)]
  let vF : Val := .int .w64 first
  let vL : Val := .int .w64 last
  let p (idx : Nat) : Val := .int .w64 (first + BitVec.ofNat 64 (8 * idx))
  let w (val : Nat) : Val := .int .w64 (BitVec.ofNat 64 val)
  let v64 (val : BitVec 64) : Val := .int .w64 val
  let Inv : BlockId → List Val → RegEnv → BufMem → Nat → Prop
    | 0, vs, rs, m, k => vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 7
    | 1, vs, rs, m, k => n ≤ 2 ∧ vs = [vF, vL, w n, .bool ((2#64).ule (BitVec.ofNat 64 n))] ∧ rs = [] ∧ m = mkM xs ∧ k = 4
    | 2, vs, rs, m, k => ∃ ys, vs = [] ∧ rs = [] ∧ m = mkM ys ∧ ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧ k = 0
    | 3, vs, rs, m, k => 3 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 6
    | 4, vs, rs, m, k => 4 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 5
    | 5, vs, rs, m, k => 5 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 4
    | 6, vs, rs, m, k => n = 5 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 1
    | 9, vs, rs, m, k => n = 2 ∧ vs = [vF, vL, w 2] ∧ rs = [] ∧ m = mkM xs ∧ k = 3
    | 10, vs, rs, m, k => n = 2 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 2
    | 12, vs, rs, m, k => n = 3 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 1
    | 15, vs, rs, m, k => 6 ≤ n ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 3
    | 18, vs, rs, m, k => n = 4 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 1
    | 39, vs, rs, m, k => ∃ cur, 6 ≤ n ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur 3 ∧
        vs = [vF, vL, .int .w64 (first + 16#64)] ∧ rs = [] ∧ m = mkM cur ∧ k = n * S + 2
    | 40, vs, rs, m, k => ∃ cur, 6 ≤ n ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur 3 ∧
        vs = [vF, vL, .int .w64 (first + 24#64), .int .w64 (first + 16#64)] ∧ rs = [] ∧ m = mkM cur ∧ k = n * S + 1
    | 41, vs, rs, m, k => ∃ cur i count v, 3 ≤ i ∧ i < n ∧ count < 8 ∧ InsHoleInv u64Lt xs cur i 0 v ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 3
    | 42, vs, rs, m, k => ∃ cur i hole count v, 3 ≤ i ∧ i < n ∧ hole ≤ i ∧ cur.length = n ∧ count < 8 ∧
        (cur.set hole v).Perm xs ∧ PrefixSorted u64Lt (cur.set hole v) (i + 1) ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, p hole] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2
    | 43, vs, rs, m, k => ∃ cur i count, 3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur (i + 1) ∧
        vs = [vF, vL, p i, w count, w (8 * i)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 1
    | 44, vs, rs, m, k => ∃ cur i count, 3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur i ∧
        vs = [vF, vL, p i, w count, w (8 * i), p (i - 1)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * i + 5
    | 45, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i count : Nat) (hi : i < cur.length),
        3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧
        PrefixSorted u64Lt cur i ∧ u64Lt (cur[i]'hi) (cur[i - 1]'(by omega)) = true ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 (cur[i]'hi), v64 (cur[i - 1]'(by omega))] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * i + 4
    | 46, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i j count : Nat) (v : BitVec 64) (hj : j - 1 < cur.length),
        3 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i j v ∧ u64Lt v (cur[j - 1]'hj) = true ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, v64 (cur[j - 1]'hj), w (8 * j)] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * j + 3
    | 47, vs, rs, m, k => ∃ cur i j count v, 3 ≤ i ∧ i < n ∧ 2 ≤ j ∧ j ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i (j - 1) v ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, w (8 * j), w (8 * (j - 1))] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * j + 2
    | 48, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i hole count : Nat) (v : BitVec 64) (hh : hole - 1 < cur.length),
        3 ≤ i ∧ i < n ∧ 1 ≤ hole ∧ hole ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i hole v ∧ u64Lt v (cur[hole - 1]'hh) = false ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, w (8 * hole)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 3
    | 61, vs, rs, m, k => ∃ cur i, i < n ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur (i + 1) ∧
        vs = [vL, p i] ∧ rs = [] ∧ m = mkM cur ∧ k = 0
    | _, _, _, _, _ => False
  refine BufReaches.of_cfgTable_blocks
    [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 61] Inv
    (fun b hb => by
      revert b hb
      v5_cfg_cases
      · -- B0: dispatch on `(last - first) >>>s 3 >s 2`
        rcases hInv with ⟨rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        rw [hLenShift]
        buf_branch
        · rename_i hGt
          rw [bv64_two_slt_ofNat (by omega)] at hGt
          have hGe3 : 3 ≤ n := by simp at hGt; omega
          exact hJump 3 (by decide) _ [] _ (n * S + 6) (by omega) ⟨hGe3, rfl, rfl, rfl, rfl⟩
        · rename_i hLe
          rw [bv64_two_slt_ofNat (by omega)] at hLe
          have hLe2 : n ≤ 2 := by simp at hLe; omega
          exact hJump 1 (by decide) _ [] _ 4 (by omega) ⟨hLe2, rfl, rfl, rfl, rfl⟩
      · -- B1: `n ≤ 2`, check `2 ≤u n`
        rcases hInv with ⟨hLe2, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_branch
        · rename_i hGe2
          rw [bv64_two_ule_ofNat (by omega)] at hGe2
          have hEq2 : n = 2 := by simp at hGe2; omega
          have hWN2 : w n = w 2 := by rw [hEq2]
          rw [hWN2]
          exact hJump 9 (by decide) _ [] _ 3 (by omega) ⟨hEq2, rfl, rfl, rfl, rfl⟩
        · rename_i hLt2
          rw [bv64_two_ule_ofNat (by omega)] at hLt2
          have hLe1 : n ≤ 1 := by simp at hLt2; omega
          have hPw : xs.Pairwise (· ≤ ·) := by
            rcases xs with _ | ⟨a, _ | _⟩
            · exact List.Pairwise.nil
            · exact List.pairwise_singleton _ a
            · simp [n] at hLe1
          exact hJump 2 (by decide) [] [] _ 0 (by omega) ⟨xs, rfl, rfl, rfl, List.Perm.refl xs, hPw, rfl⟩
      · -- B2: return `1#64` (sorted!)
        rcases hInv with ⟨ys, rfl, rfl, rfl, hPerm, hPw, rfl⟩
        buf_enter; buf_pure
        exact ⟨ys, rfl, hPerm, fun _ => hPw⟩
      · -- B3: `3 ≤ n`, check `n == 3`
        rcases hInv with ⟨hGe3, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · rename_i hEq
          rw [bv64_ofNat_eq_iff (k := 3) (by omega) (by omega)] at hEq
          have hEq3 : n = 3 := by simp at hEq; omega
          exact hJump 12 (by decide) _ [] _ 1 (by omega) ⟨hEq3, rfl, rfl, rfl, rfl⟩
        · rename_i hNe
          rw [bv64_ofNat_eq_iff (k := 3) (by omega) (by omega)] at hNe
          have hGe4 : 4 ≤ n := by simp at hNe; omega
          exact hJump 4 (by decide) _ [] _ (n * S + 5) (by omega) ⟨hGe4, rfl, rfl, rfl, rfl⟩
      · -- B4: `4 ≤ n`, check `n == 4`
        rcases hInv with ⟨hGe4, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · rename_i hEq
          rw [bv64_ofNat_eq_iff (k := 4) (by omega) (by omega)] at hEq
          have hEq4 : n = 4 := by simp at hEq; omega
          exact hJump 18 (by decide) _ [] _ 1 (by omega) ⟨hEq4, rfl, rfl, rfl, rfl⟩
        · rename_i hNe
          rw [bv64_ofNat_eq_iff (k := 4) (by omega) (by omega)] at hNe
          have hGe5 : 5 ≤ n := by simp at hNe; omega
          exact hJump 5 (by decide) _ [] _ (n * S + 4) (by omega) ⟨hGe5, rfl, rfl, rfl, rfl⟩
      · -- B5: `5 ≤ n`, check `n != 5`
        rcases hInv with ⟨hGe5, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · rename_i hNe
          have hEq := bv64_ofNat_eq_iff (m := n) (k := 5) (by omega) (by omega)
          have hGe6 : 6 ≤ n := by
            simp only [bne, hEq, Bool.not_eq_true', decide_eq_false_iff_not] at hNe; omega
          exact hJump 15 (by decide) _ [] _ (n * S + 3) (by omega) ⟨hGe6, rfl, rfl, rfl, rfl⟩
        · rename_i hEqF
          have hEq := bv64_ofNat_eq_iff (m := n) (k := 5) (by omega) (by omega)
          have hEq5 : n = 5 := by
            by_cases h5 : n = 5
            · exact h5
            · simp [bne, hEq, h5] at hEqF
          exact hJump 6 (by decide) _ [] _ 1 (by omega) ⟨hEq5, rfl, rfl, rfl, rfl⟩
      · -- B6: `n = 5`, branching `__sort5`
        rcases hInv with ⟨hEq5, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
        all_goals (try simp [n] at hEq5)
        dsimp only [vF, vL, mkM]; rw [hLast]; exact blk6_step symAddr ab tls first a b c d e
      · -- B9: `n = 2`, check `2 != 2` (dead true arm)
        rcases hInv with ⟨hEq2, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · exfalso; simp at *
        · exact hJump 10 (by decide) _ [] _ 2 (by omega) ⟨hEq2, rfl, rfl, rfl, rfl⟩
      · -- B10: `n = 2`, compare `xs[1] ≥u xs[0]`, else swap via B11 → B35
        rcases hInv with ⟨hEq2, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals (try simp [n] at hEq2)
        buf_enter
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full [a, b] (i := 0) (by bv_omega) (by simp) (by simp)
        buf_pure
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full [a, b] (i := 1) (by rw [hLast]; simp; bv_omega) (by simp) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
        buf_branch
        · rename_i hab
          have hab := le_of_ule_true hab
          have hPw : [a, b].Pairwise (· ≤ ·) := by simp [hab]
          exact hJump 2 (by decide) [] [] _ 0 (by omega) ⟨[a, b], rfl, rfl, rfl, List.Perm.refl _, hPw, rfl⟩
        · rename_i hba
          have hba := le_of_ule_false hba
          buf_enter
          buf_store 0; · exact bufCell_write_u64List_addr first _ [a, b] (i := 0) (by bv_omega) (by simp) _ (by simp)
          simp only [List.set_cons_zero]; buf_br
          buf_enter; buf_pure
          buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by rw [hLast]; simp; bv_omega) (by simp) _ (by simp)
          simp only [List.set_cons_zero, List.set_cons_succ]; buf_ret
          exact ⟨[b, a], rfl, List.Perm.swap a b [], fun _ => by simp [hba]⟩
      · -- B12: `n = 3`, branching `__sort3`
        rcases hInv with ⟨hEq3, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
        all_goals (try simp [n] at hEq3)
        dsimp only [vF, vL, mkM]; rw [hLast]; exact blk12_step symAddr ab tls first a b c
      · -- B15: `6 ≤ n`, branching prefix sort of first 3 elements → B39
        rcases hInv with ⟨hGe6, rfl, rfl, rfl, rfl⟩
        exact blk15_step symAddr ab tls first last xs hGe6 hVa fun ys hPerm hPref =>
          hJump 39 (by decide) _ [] _ (n * S + 2) (by omega) ⟨ys, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B18: `n = 4`, branching `__sort4`
        rcases hInv with ⟨hEq4, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
        all_goals (try simp [n] at hEq4)
        dsimp only [vF, vL, mkM]; rw [hLast]; exact blk18_step symAddr ab tls first a b c d
      · -- B39: check `first + 24 == last` (dead since `6 ≤ n`) → B40
        rcases hInv with ⟨cur, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hNe : (first + 24#64 == last) = false := by
          rw [beq_eq_false_iff_ne, hLast]; bv_omega
        buf_branch
        · exfalso; rw [hNe] at *; simp at *
        · exact hJump 40 (by decide) _ [] _ (n * S + 1) (by omega)
            ⟨cur, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B40: initialize outer loop `count = 0`, `off = 24` (`i = 3`) → B44
        rcases hInv with ⟨cur, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hMeas40 : (n - 1 - 3) * S + 2 * 3 + 5 < n * S + 1 := by
          have hS : 11 < 4 * S := by dsimp only [S]; omega
          have hN : n * S = (n - 1 - 3) * S + 4 * S := by rw [← Nat.add_mul]; congr 1; omega
          omega
        exact hJump 44 (by decide) _ [] _ ((n - 1 - 3) * S + 2 * 3 + 5) hMeas40
          ⟨cur, 3, 0, by omega, by omega, by omega, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B41: inner hole reached `0` → `B42` (`hole = 0`)
        rcases hInv with ⟨cur, i, count, v, hi3, hin, hcnt, hHole, rfl, rfl, rfl, rfl⟩
        have hFin := insHoleInv_finish_zero strictWeakOrder_u64 hHole
        have hLenCur : cur.length = n := hHole.1
        buf_enter; buf_pure
        exact hJump 42 (by decide) _ [] _ ((n - 1 - i) * S + 2) (by omega)
          ⟨cur, i, 0, count, v, hi3, hin, by omega, hLenCur, hcnt, hFin.1, hFin.2, by simp [vF, vL, p, w, v64], rfl, rfl, rfl⟩
      · -- B42: store `v` at `first + 8*hole`, increment `count`, check `count + 1 == 8`
        rcases hInv with ⟨cur, i, hole, count, v, hi3, hin, hhole, hLenCur, hcnt, hPerm', hPref', rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ cur (i := hole) rfl (by omega) v (by omega)
        buf_pure
        have hCntEq : ((BitVec.ofNat 64 count).truncate 32 + 1#32) = BitVec.ofNat 32 (count + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show count < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show count < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show count + 1 < 2 ^ 32 by omega)]
        have hCntZext : ((BitVec.ofNat 64 count).truncate 32 + 1#32).zeroExtend 64 = BitVec.ofNat 64 (count + 1) := by
          rw [hCntEq]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show count + 1 < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show count + 1 < 2 ^ 64 by omega)]
        buf_branch
        · exact hJump 61 (by decide) _ [] _ 0 (by omega)
            ⟨cur.set hole v, i, hin, hPerm', hPref', rfl, rfl, rfl, rfl⟩
        · rename_i hNe8
          have hLt8 : count + 1 < 8 := by
            rw [hCntEq] at hNe8
            by_cases h8 : count + 1 = 8
            · rw [h8] at hNe8; simp at hNe8
            · omega
          rw [hCntZext]
          exact hJump 43 (by decide) _ [] _ ((n - 1 - i) * S + 1) (by omega)
            ⟨cur.set hole v, i, count + 1, hi3, hin, hLt8, hPerm', hPref', rfl, rfl, rfl, rfl⟩
      · -- B43: advance `i → i + 1`, check `first + 8*(i+1) == last`
        rcases hInv with ⟨cur, i, count, hi3, hin, hcnt, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hP8 : first + BitVec.ofNat 64 (8 * i) + 8#64 = first + BitVec.ofNat 64 (8 * (i + 1)) :=
          bv64_eight_mul_add_eight first i
        have hOff : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by bv_omega
        buf_branch
        · rename_i hDone
          rw [hP8, hLast, bv64_add_eight_mul_eq_iff first (by omega) (by omega)] at hDone
          have hEnd : i + 1 = n := by simp at hDone; exact hDone
          have hSort : SortedBy u64Lt cur :=
            sortedBy_of_prefixSorted_ge (by rw [hPerm.length_eq]; omega) hPref
          have hPw : cur.Pairwise (· ≤ ·) := (sortedBy_u64_iff_pairwise_le cur).mp hSort
          exact hJump 2 (by decide) [] [] _ 0 (by omega) ⟨cur, rfl, rfl, rfl, hPerm, hPw, rfl⟩
        · rename_i hMore
          rw [hP8, hLast, bv64_add_eight_mul_eq_iff first (by omega) (by omega)] at hMore
          have hLtN : i + 1 < n := by simp at hMore; omega
          rw [hP8, hOff]
          have hMeas : (n - 1 - (i + 1)) * S + 2 * (i + 1) + 5 < (n - 1 - i) * S + 1 := by
            have hSub : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
            rw [hSub, Nat.add_mul, Nat.one_mul]; dsimp only [S]; omega
          exact hJump 44 (by decide) _ [] _ ((n - 1 - (i + 1)) * S + 2 * (i + 1) + 5) hMeas
            ⟨cur, i + 1, count, by omega, hLtN, hcnt, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B44: outer loop header — compare `cur[i]` vs `cur[i - 1]`
        rcases hInv with ⟨cur, i, count, hi3, hin, hcnt, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hPerm.length_eq
        buf_enter
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full cur (i := i - 1) rfl (by omega) (by omega)
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full cur (i := i) rfl (by omega) (by omega)
        buf_pure
        rw [bv64_ule_eq_not_u64Lt]
        buf_branch
        · rename_i hGe
          have hNotLt : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) = false := by
            cases h : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) <;> simp_all
          have hPref' := prefixSorted_step_no_shift strictWeakOrder_u64 (by omega) (by omega) hPref hNotLt
          exact hJump 43 (by decide) _ [] _ ((n - 1 - i) * S + 1) (by omega)
            ⟨cur, i, count, hi3, hin, hcnt, hPerm, hPref', rfl, rfl, rfl, rfl⟩
        · rename_i hLt
          have hIsLt : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) = true := by
            cases h : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) <;> simp_all
          exact hJump 45 (by decide) _ [] _ ((n - 1 - i) * S + 2 * i + 4) (by omega)
            ⟨cur, i, count, by omega, hi3, hin, hcnt, hPerm, hPref, hIsLt, rfl, rfl, rfl, rfl⟩
      · -- B45: inner shift loop entry trampoline → B46
        rcases hInv with ⟨cur, i, count, hi, hi3, hin, hcnt, hPerm, hPref, hLt, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hHole := insHoleInv_init hPerm hi hPref
        exact hJump 46 (by decide) _ [] _ ((n - 1 - i) * S + 2 * i + 3) (by omega)
          ⟨cur, i, i, count, cur[i]'hi, by omega, hi3, hin, by omega, Nat.le_refl i, hcnt, hHole, hLt,
           rfl, rfl, rfl, rfl⟩
      · -- B46: shift `cur[j - 1]` right into slot `j`, check `j == 1`
        rcases hInv with ⟨cur, i, j, count, v, hj, hi3, hin, hj1, hji, hcnt, hHole, hLt, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hHole.1
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ cur (i := j) rfl (by omega) _ (by omega)
        have hHole' : InsHoleInv u64Lt xs (cur.set j (cur[j - 1]'hj)) i (j - 1) v := by
          obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact insHoleInv_step_shift hHole hLt
        buf_branch
        · rename_i hEq8
          rw [bv64_ofNat_eq_iff (k := 8) (by omega) (by omega)] at hEq8
          have hjEq1 : j = 1 := by simp at hEq8; omega
          subst hjEq1
          exact hJump 41 (by decide) _ [] _ ((n - 1 - i) * S + 3) (by omega)
            ⟨cur.set 1 (cur[0]'hj), i, count, v, hi3, hin, hcnt, hHole', rfl, rfl, rfl, rfl⟩
        · rename_i hNe8
          rw [bv64_ofNat_eq_iff (k := 8) (by omega) (by omega)] at hNe8
          have hjGe2 : 2 ≤ j := by simp at hNe8; omega
          have hSub8 : BitVec.ofNat 64 (8 * j) - 8#64 = BitVec.ofNat 64 (8 * (j - 1)) := by
            have h8j : 8 * j = 8 * (j - 1) + 8 := by omega
            rw [h8j, BitVec.ofNat_add]; bv_omega
          rw [hSub8]
          exact hJump 47 (by decide) _ [] _ ((n - 1 - i) * S + 2 * j + 2) (by omega)
            ⟨cur.set j (cur[j - 1]'hj), i, j, count, v, hi3, hin, hjGe2, hji, hcnt, hHole',
             rfl, rfl, rfl, rfl⟩
      · -- B47: load `cur[j - 2]` and compare `v < cur[j - 2]`
        rcases hInv with ⟨cur, i, j, count, v, hi3, hin, hj2, hji, hcnt, hHole, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hHole.1
        buf_enter; buf_pure
        buf_load 0
        · refine bufCell_read_u64List_addr first _ .full cur (i := j - 2) ?_ (by omega) (by omega)
          have h8j : 8 * j = 8 * (j - 2) + 16 := by omega
          rw [h8j, BitVec.ofNat_add]; bv_omega
        buf_pure
        rw [bv64_ult_eq_u64Lt]
        buf_branch
        · rename_i hLt
          have hSub : j - 1 - 1 = j - 2 := by omega
          exact hJump 46 (by decide) _ [] _ ((n - 1 - i) * S + 2 * (j - 1) + 3) (by omega)
            ⟨cur, i, j - 1, count, v, by omega, hi3, hin, by omega, by omega, hcnt, hHole,
             by simpa only [hSub] using hLt, by simp only [vF, vL, p, w, v64, hSub], rfl, rfl, rfl⟩
        · rename_i hGe
          have hNotLt : u64Lt v (cur[j - 2]'(by omega)) = false := by
            cases h : u64Lt v (cur[j - 2]'(by omega)) <;> simp_all
          have hSub : j - 1 - 1 = j - 2 := by omega
          exact hJump 48 (by decide) _ [] _ ((n - 1 - i) * S + 3) (by omega)
            ⟨cur, i, j - 1, count, v, by omega, hi3, hin, by omega, by omega, hcnt, hHole,
             by simpa only [hSub] using hNotLt, rfl, rfl, rfl, rfl⟩
      · -- B48: inner hole stopped at `hole ≥ 1` with `cur[hole - 1] ≤ v` → B42
        rcases hInv with ⟨cur, i, hole, count, v, hh, hi3, hin, hhole1, hholei, hcnt, hHole, hNotLt, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hHole.1
        have hFin : (cur.set hole v).Perm xs ∧ PrefixSorted u64Lt (cur.set hole v) (i + 1) := by
          obtain ⟨h0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : hole ≠ 0)
          exact insHoleInv_finish_ge strictWeakOrder_u64 hHole hNotLt
        buf_enter; buf_pure
        exact hJump 42 (by decide) _ [] _ ((n - 1 - i) * S + 2) (by omega)
          ⟨cur, i, hole, count, v, hi3, hin, hholei, hLenCur, hcnt, hFin.1, hFin.2, rfl, rfl, rfl, rfl⟩
      · -- B61: limit reached (`count + 1 == 8`), return `if first + 8*(i+1) != last then 0 else 1`
        rcases hInv with ⟨cur, i, hin, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        refine ⟨cur, rfl, hPerm, fun hBit => ?_⟩
        have hP8 : first + BitVec.ofNat 64 (8 * i) + 8#64 = first + BitVec.ofNat 64 (8 * (i + 1)) :=
          bv64_eight_mul_add_eight first i
        by_cases hNe : (first + BitVec.ofNat 64 (8 * i) + 8#64 != last) = true
        · simp [hNe] at hBit
        · have hEq := bv64_add_eight_mul_eq_iff first (i := i + 1) (m := xs.length) (by omega) (by omega)
          have hEnd : i + 1 = xs.length := by
            rw [hP8, hLast] at hNe
            by_cases hE : i + 1 = xs.length
            · exact hE
            · simp [bne, hEq, hE] at hNe
          have hSort : SortedBy u64Lt cur :=
            sortedBy_of_prefixSorted_ge (by rw [hPerm.length_eq]; omega) hPref
          exact (sortedBy_u64_iff_pairwise_le cur).mp hSort)
    0 (by decide) [.int .w64 first, .int .w64 last] [] [.init first .full (u64ListBytes xs)]
    (n * S + 7) ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Public `FnSpecAt` & `AbiCallOk` Exports -/

public section

/-- Placement-generic `FnSpecAt` specification for LLVM 22 `libc++`
    `std::__1::__insertion_sort_incomplete` (`_UseBitsetPartition = false`, 8-byte `uint64_t`-struct). -/
theorem libcxx_std_insertion_sort_incomplete_u64_nobitset_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdInsertionSortU64NoBitsetAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdInsertionSortIncompleteU64Spec xs mcs) := by
  have hM : atom.bytes = stdInsertionSortU64NoBitsetCanonAtom.bytes ∧
      atom.relocs.isEmpty = true ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isStdInsertionSortU64NoBitsetAtom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := sortU64IdMap1 canonStdInsertionSortU64NoBitsetId atom.id
  let pl' := pullPlacement0 pl idMap id
  have hEntry : pl'.atomAddr stdInsertionSortU64NoBitsetCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (sortU64IdMap1 canonStdInsertionSortU64NoBitsetId atom.id
      canonStdInsertionSortU64NoBitsetId) = _
    simp [sortU64IdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdInsertionSortU64NoBitsetCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_u64_leaf_match rfl rfl hM.2.2 hM.1
      (List.isEmpty_iff.mp hM.2.1))
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdInsertionSortU64NoBitsetCanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) stdInsertionSortU64NoBitset_ccTable
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      (aapcs64CallConv 2 1 0 0 false) 0 .sysv stdInsertionSortU64NoBitset_l2 := by
    rw [← hEntry]
    exact stdInsertionSortU64NoBitset_lowerSound onExit pl' ctx envCtx hCodeCanon hVenCanon
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 2) (nRets := 1)
    (sn := mcs) (stackNeed := 0) rfl (Nat.zero_le mcs) ?_
  refine abiCallOk_of_funcIR_promoted_noKept_noTpidr
    (checkMem2Reg_empty stdInsertionSortU64NoBitset_l2) rfl hLower _ fun args ab _ => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · exact pure_elim False.elim
  · cases a0 <;> (try cases ‹W›) <;> exact pure_elim False.elim
  · cases a0 with
    | int w0 first =>
      cases w0 with
      | w64 =>
        cases a1 with
        | int w1 last =>
          cases w1 with
          | w64 =>
            dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdInsertionSortIncompleteU64Spec,
              CallSpec.fn2, CallSpec.a64, List.map, matchGprList, Val.as64]
            refine pure_sepConj_elim_left fun hLast => ?_
            by_cases hVa : 8 * xs.length ≤ 2 ^ 48
            · have hReach := insertionSortNb_bufReaches envCtx.symAddr ab 0#64 first last xs hLast hVa
              have hBuf := arm64WpPromotedBlock_of_bufReaches
                (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := onExit)
                (fn := stdInsertionSortU64NoBitset_l2) (plan := Mem2RegPlan.empty)
                (post := (V4CallSpec.ofCallSpecExact 0 2 1 (stdInsertionSortIncompleteU64Spec xs mcs)).post
                  [.int .w64 first, .int .w64 last])
                (tailPost := (V4CallSpec.ofCallSpecExact 0 2 1 (stdInsertionSortIncompleteU64Spec xs mcs)).post
                  [.int .w64 first, .int .w64 last])
                (checkMem2Reg_empty stdInsertionSortU64NoBitset_l2) (F := emp) hReach
                (fun _ _ _ _ hJ => False.elim hJ)
                (fun vals nrs m' hRet => by
                  cases vals with
                  | nil => exact False.elim hRet
                  | cons v0 rest =>
                    cases v0 with
                    | int w ret =>
                      cases w with
                      | w64 =>
                        cases rest with
                        | cons _ _ => exact False.elim hRet
                        | nil =>
                          rcases hRet with ⟨ys, rfl, hPerm, hSorted⟩
                          have hKept : planKeptRes arm64V4Arch.logic stdInsertionSortU64NoBitset_l2.allocas
                              Mem2RegPlan.empty ab = emp := rfl
                          rw [hKept]
                          dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                            stdInsertionSortIncompleteU64Spec, CallSpec.fn2, CallSpec.a64, List.map,
                            matchGprList, Val.as64, interpBufMem, interpBufCell, arm64V4Arch]
                          change ((ptsTo first .full (u64ListBytes ys) ∗ emp) ∗ emp) ⊢ _
                          refine Entails.trans ?_ (bupd_intro _)
                          refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ ys))
                          refine Entails.trans ?_ (sepConj_mono_right _
                            (pure_sepConj_intro_left ⟨hPerm, hSorted⟩ (Entails.refl _)))
                          sep_perm
                      | _ => exact False.elim hRet
                    | _ => exact False.elim hRet)
              refine Entails.trans ?_ hBuf
              change ptsTo first .full (u64ListBytes xs) ⊢ (ptsTo first .full (u64ListBytes xs) ∗ emp) ∗ emp
              sep_perm
            · exact Entails.trans (ptsTo_u64List_va_bound first .full xs) (pure_elim fun h => absurd h hVa)
          | _ => exact pure_elim False.elim
        | _ => exact pure_elim False.elim
      | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim
  · cases a0 <;> (try cases ‹W›) <;> (try cases a1) <;> (try cases ‹W›) <;> exact pure_elim False.elim

/-- Placement-generic `AbiCallOk` export for LLVM 22 `libc++`
    `std::__1::__insertion_sort_incomplete` (`_UseBitsetPartition = false`, 8-byte `uint64_t`-struct). -/
theorem libcxx_std_insertion_sort_incomplete_u64_nobitset_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdInsertionSortU64NoBitsetAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdInsertionSortIncompleteU64Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_insertion_sort_incomplete_u64_nobitset_fnSpecAt onExit pl ctx atom xs mcs hMatch hCode)

end

end VerifiedLibraries.Libcxx.SortU64
