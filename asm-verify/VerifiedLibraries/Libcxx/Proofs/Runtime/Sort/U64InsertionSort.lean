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
import VerifiedLibraries.Libcxx.Generated.StdInsertionSortU64Decomp

/-!
# LLVM 22 `libc++` `std::__1::__insertion_sort_incomplete<uint64_t*>` (ProofLib V5 Tier 1)

Proves placement-generic `FnSpecAt` and `AbiCallOk` contracts for LLVM 22 `libc++`'s
`std::__1::__insertion_sort_incomplete<uint64_t*>` (`170` insns, `0` allocas, `0` calls)
over `stdInsertionSortU64_l2` using ProofLib V5 Tier 1 (`Mem2RegPlan.empty`, `checkMem2Reg_empty`,
`BufReaches.of_cfgTable_blocks`, `v5_cfg_cases`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdInsertionSortU64Decomp

/-! ## 1. Private `u64ListBytes` `BufCell` & Pointer Arithmetic Helpers -/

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

/-! ## 2. Pure `BitVec 64` Compare-and-Swap & Sorting-Network Helpers -/

private def bvMin64 (a b : BitVec 64) : BitVec 64 := if a ≤ b then a else b
private def bvMax64 (a b : BitVec 64) : BitVec 64 := if a ≤ b then b else a

private theorem bvMin64_toNat (a b : BitVec 64) : (bvMin64 a b).toNat = min a.toNat b.toNat := by
  unfold bvMin64; split
  · rename_i h; have := BitVec.le_def.mp h; omega
  · rename_i h; have : ¬(a.toNat ≤ b.toNat) := fun h' => h (BitVec.le_def.mpr h'); omega

private theorem bvMax64_toNat (a b : BitVec 64) : (bvMax64 a b).toNat = max a.toNat b.toNat := by
  unfold bvMax64; split
  · rename_i h; have := BitVec.le_def.mp h; omega
  · rename_i h; have : ¬(a.toNat ≤ b.toNat) := fun h' => h (BitVec.le_def.mpr h'); omega

private theorem bvMin64_le_left (a b : BitVec 64) : bvMin64 a b ≤ a := by rw [BitVec.le_def, bvMin64_toNat]; omega
private theorem bvMin64_le_right (a b : BitVec 64) : bvMin64 a b ≤ b := by rw [BitVec.le_def, bvMin64_toNat]; omega
private theorem le_bvMax64_left (a b : BitVec 64) : a ≤ bvMax64 a b := by rw [BitVec.le_def, bvMax64_toNat]; omega
private theorem le_bvMax64_right (a b : BitVec 64) : b ≤ bvMax64 a b := by rw [BitVec.le_def, bvMax64_toNat]; omega
private theorem bvMin64_le_bvMax64 (a b : BitVec 64) : bvMin64 a b ≤ bvMax64 a b := by
  rw [BitVec.le_def, bvMin64_toNat, bvMax64_toNat]; omega
private theorem le_bvMin64 {x a b : BitVec 64} (ha : x ≤ a) (hb : x ≤ b) : x ≤ bvMin64 a b := by
  rw [BitVec.le_def, bvMin64_toNat]; have := BitVec.le_def.mp ha; have := BitVec.le_def.mp hb; omega
private theorem bvMax64_le {a b x : BitVec 64} (ha : a ≤ x) (hb : b ≤ x) : bvMax64 a b ≤ x := by
  rw [BitVec.le_def, bvMax64_toNat]; have := BitVec.le_def.mp ha; have := BitVec.le_def.mp hb; omega
private theorem bv64_le_trans {a b c : BitVec 64} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  BitVec.le_def.mpr (Nat.le_trans (BitVec.le_def.mp h1) (BitVec.le_def.mp h2))
private theorem csw_perm (a b : BitVec 64) : [bvMin64 a b, bvMax64 a b].Perm [a, b] := by
  unfold bvMin64 bvMax64; split; exact List.Perm.refl _; exact List.Perm.swap a b []

private theorem csw_max64 (a b : BitVec 64) :
    (if b.ult a = true then a else b) = bvMax64 a b := by unfold bvMax64; bv_solve

private theorem csw_min64 (a b : BitVec 64) :
    (if a.ult b = true then a else b) = bvMin64 a b := by unfold bvMin64; bv_solve

private theorem csw_opt_min64 {a c d : BitVec 64} (hcd : c ≤ d) :
    (if (bvMin64 d a).ult c = true then a else c) = bvMin64 (bvMin64 d a) c := by
  unfold bvMin64; bv_solve

private theorem csw_b11_mid64 (a b c : BitVec 64) :
    (if a.ult (bvMin64 b c) = true then bvMin64 b c else bvMin64 (bvMax64 b c) a) =
    bvMax64 (bvMin64 (bvMax64 b c) a) (bvMin64 b c) := by unfold bvMin64 bvMax64; bv_solve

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

/-- 3-element branchless network (`B10`+`B22` and `B11` prefix sort): `(a, b, c) ↦ [r0, r1, r2]`. -/
private theorem sort3Net_ok (a b c : BitVec 64) :
    let m1 := bvMin64 b c
    let M1 := bvMax64 b c
    let m2 := bvMin64 M1 a
    let M2 := bvMax64 M1 a
    let r0 := bvMin64 m2 m1
    let r1 := bvMax64 m2 m1
    [r0, r1, M2].Perm [a, b, c] ∧ [r0, r1, M2].Pairwise (· ≤ ·) := by
  intro m1 M1 m2 M2 r0 r1
  constructor
  · have p1 : [r0, r1, M2].Perm [m2, m1, M2] := (csw_perm m2 m1).append_right [M2]
    have p2 : [m2, m1, M2].Perm [m2, M2, m1] := List.Perm.cons m2 (List.Perm.swap M2 m1 [])
    have p3 : [m2, M2, m1].Perm [M1, a, m1] := (csw_perm M1 a).append_right [m1]
    have p4 : [M1, a, m1].Perm [a, m1, M1] :=
      (List.Perm.swap a M1 [m1]).trans (List.Perm.cons a (List.Perm.swap m1 M1 []))
    have p5 : [a, m1, M1].Perm [a, b, c] := List.Perm.cons a (csw_perm b c)
    exact p1.trans (p2.trans (p3.trans (p4.trans p5)))
  · have h01 : r0 ≤ r1 := bvMin64_le_bvMax64 m2 m1
    have h12 : r1 ≤ M2 := bvMax64_le (bvMin64_le_bvMax64 M1 a)
      (bv64_le_trans (bvMin64_le_bvMax64 b c) (le_bvMax64_left M1 a))
    simp -zetaDelta only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const]
    exact ⟨⟨h01, bv64_le_trans h01 h12⟩, h12⟩

/-- 4-element branchless network (`B21`+`B22`): `(a, b, c, d) ↦ [r0, r1, r2, r3]`. -/
private theorem sort4Net_ok (a b c d : BitVec 64) :
    let a1 := bvMin64 a c; let c1 := bvMax64 a c
    let b1 := bvMin64 b d; let d1 := bvMax64 b d
    let r0 := bvMin64 a1 b1; let b2 := bvMax64 a1 b1
    let c2 := bvMin64 c1 d1; let r3 := bvMax64 c1 d1
    let r1 := bvMin64 b2 c2; let r2 := bvMax64 b2 c2
    [r0, r1, r2, r3].Perm [a, b, c, d] ∧ [r0, r1, r2, r3].Pairwise (· ≤ ·) := by
  intro a1 c1 b1 d1 r0 b2 c2 r3 r1 r2
  constructor
  · have p1 : [r0, r1, r2, r3].Perm [r0, b2, c2, r3] :=
      List.Perm.cons r0 ((csw_perm b2 c2).append_right [r3])
    have p2 : [r0, b2, c2, r3].Perm [a1, b1, c1, d1] :=
      (csw_perm a1 b1).append (csw_perm c1 d1)
    have p3 : [a1, b1, c1, d1].Perm [a1, c1, b1, d1] :=
      List.Perm.cons a1 (List.Perm.swap c1 b1 [d1])
    have p4 : [a1, c1, b1, d1].Perm [a, c, b, d] :=
      (csw_perm a c).append (csw_perm b d)
    have p5 : [a, c, b, d].Perm [a, b, c, d] :=
      List.Perm.cons a (List.Perm.swap b c [d])
    exact p1.trans (p2.trans (p3.trans (p4.trans p5)))
  · have hr0_c2 : r0 ≤ c2 := le_bvMin64
      (bv64_le_trans (bvMin64_le_left a1 b1) (bvMin64_le_bvMax64 a c))
      (bv64_le_trans (bvMin64_le_right a1 b1) (bvMin64_le_bvMax64 b d))
    have h01 : r0 ≤ r1 := le_bvMin64 (bvMin64_le_bvMax64 a1 b1) hr0_c2
    have h12 : r1 ≤ r2 := bvMin64_le_bvMax64 b2 c2
    have hb2_r3 : b2 ≤ r3 := bvMax64_le
      (bv64_le_trans (bvMin64_le_bvMax64 a c) (le_bvMax64_left c1 d1))
      (bv64_le_trans (bvMin64_le_bvMax64 b d) (le_bvMax64_right c1 d1))
    have h23 : r2 ≤ r3 := bvMax64_le hb2_r3 (bvMin64_le_bvMax64 c1 d1)
    simp -zetaDelta only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const]
    exact ⟨⟨h01, bv64_le_trans h01 h12, bv64_le_trans h01 (bv64_le_trans h12 h23)⟩,
      ⟨h12, bv64_le_trans h12 h23⟩, h23⟩

/-- 5-element branchless network (`B6`): `(a, b, c, d, e) ↦ [r0, r1, r2, r3, r4]`. -/
private theorem sort5Net_ok (a b c d e : BitVec 64) :
    let a1 := bvMin64 a b; let b1 := bvMax64 a b
    let d1 := bvMin64 d e; let e1 := bvMax64 d e
    let c1 := bvMin64 e1 c; let e2 := bvMax64 e1 c
    let c2 := bvMin64 c1 d1; let d2 := bvMax64 c1 d1
    let b2 := bvMin64 b1 e2; let r4 := bvMax64 b1 e2
    let x := bvMin64 d2 a1; let y := bvMax64 d2 a1
    let r0 := bvMin64 x c2; let z := bvMax64 x c2
    let u := bvMin64 y b2; let r3 := bvMax64 y b2
    let r1 := bvMin64 u z; let r2 := bvMax64 u z
    [r0, r1, r2, r3, r4].Perm [a, b, c, d, e] ∧ [r0, r1, r2, r3, r4].Pairwise (· ≤ ·) := by
  intro a1 b1 d1 e1 c1 e2 c2 d2 b2 r4 x y r0 z u r3 r1 r2
  constructor
  · have p1 : [r0, r1, r2, r3, r4].Perm [r0, u, z, r3, r4] :=
      List.Perm.cons r0 ((csw_perm u z).append_right [r3, r4])
    have p2 : [r0, u, z, r3, r4].Perm [r0, z, u, r3, r4] :=
      List.Perm.cons r0 (List.Perm.swap z u [r3, r4])
    have p3 : [r0, z, u, r3, r4].Perm [x, c2, y, b2, r4] :=
      ((csw_perm x c2).append (csw_perm y b2)).append_right [r4]
    have p4 : [x, c2, y, b2, r4].Perm [x, y, c2, b2, r4] :=
      List.Perm.cons x (List.Perm.swap y c2 [b2, r4])
    have p5 : [x, y, c2, b2, r4].Perm [d2, a1, c2, b2, r4] :=
      (csw_perm d2 a1).append_right [c2, b2, r4]
    have p6 : [d2, a1, c2, b2, r4].Perm [a1, c2, d2, b2, r4] :=
      (List.Perm.swap a1 d2 [c2, b2, r4]).trans (List.Perm.cons a1 (List.Perm.swap c2 d2 [b2, r4]))
    have p7 : [a1, c2, d2, b2, r4].Perm [a1, c1, d1, b1, e2] :=
      List.Perm.cons a1 ((csw_perm c1 d1).append (csw_perm b1 e2))
    have p8 : [a1, c1, d1, b1, e2].Perm [a1, b1, d1, c1, e2] :=
      List.Perm.cons a1 ((List.Perm.swap d1 c1 [b1, e2]).trans
        ((List.Perm.cons d1 (List.Perm.swap b1 c1 [e2])).trans (List.Perm.swap b1 d1 [c1, e2])))
    have p9 : [a1, b1, d1, c1, e2].Perm [a1, b1, d1, e1, c] :=
      List.Perm.cons a1 (List.Perm.cons b1 (List.Perm.cons d1 (csw_perm e1 c)))
    have p10 : [a1, b1, d1, e1, c].Perm [a, b, d, e, c] :=
      ((csw_perm a b).append (csw_perm d e)).append_right [c]
    have p11 : [a, b, d, e, c].Perm [a, b, c, d, e] :=
      List.Perm.cons a (List.Perm.cons b
        ((List.Perm.cons d (List.Perm.swap c e [])).trans (List.Perm.swap c d [e])))
    exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans
      (p7.trans (p8.trans (p9.trans (p10.trans p11)))))))))
  · have hd2_e2 : d2 ≤ e2 := bvMax64_le (bvMin64_le_bvMax64 e1 c)
      (bv64_le_trans (bvMin64_le_bvMax64 d e) (le_bvMax64_left e1 c))
    have hr0_b2 : r0 ≤ b2 := le_bvMin64
      (bv64_le_trans (bvMin64_le_left x c2) (bv64_le_trans (bvMin64_le_right d2 a1) (bvMin64_le_bvMax64 a b)))
      (bv64_le_trans (bvMin64_le_right x c2) (bv64_le_trans (bvMin64_le_bvMax64 c1 d1) hd2_e2))
    have hr0_u : r0 ≤ u := le_bvMin64 (bv64_le_trans (bvMin64_le_left x c2) (bvMin64_le_bvMax64 d2 a1)) hr0_b2
    have h01 : r0 ≤ r1 := le_bvMin64 hr0_u (bvMin64_le_bvMax64 x c2)
    have h12 : r1 ≤ r2 := bvMin64_le_bvMax64 u z
    have hz_y : z ≤ y := bvMax64_le (bvMin64_le_bvMax64 d2 a1)
      (bv64_le_trans (bvMin64_le_bvMax64 c1 d1) (le_bvMax64_left d2 a1))
    have h23 : r2 ≤ r3 := bvMax64_le (bvMin64_le_bvMax64 y b2) (bv64_le_trans hz_y (le_bvMax64_left y b2))
    have hy_r4 : y ≤ r4 := bvMax64_le (bv64_le_trans hd2_e2 (le_bvMax64_right b1 e2))
      (bv64_le_trans (bvMin64_le_bvMax64 a b) (le_bvMax64_left b1 e2))
    have h34 : r3 ≤ r4 := bvMax64_le hy_r4 (bvMin64_le_bvMax64 b1 e2)
    simp -zetaDelta only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const]
    exact ⟨⟨h01, bv64_le_trans h01 h12, bv64_le_trans h01 (bv64_le_trans h12 h23),
        bv64_le_trans h01 (bv64_le_trans h12 (bv64_le_trans h23 h34))⟩,
      ⟨h12, bv64_le_trans h12 h23, bv64_le_trans h12 (bv64_le_trans h23 h34)⟩,
      ⟨h23, bv64_le_trans h23 h34⟩, h34⟩

/-- Replacing the first 3 slots of `xs` (`3 ≤ xs.length`) with `sort3Net` gives a sorted 3-prefix. -/
private theorem sort3_prefix_ok (xs : List (BitVec 64)) (hLen : 3 ≤ xs.length) :
    let a := xs[0]'(by omega); let b := xs[1]'(by omega); let c := xs[2]'(by omega)
    let m1 := bvMin64 b c; let M1 := bvMax64 b c
    let m2 := bvMin64 M1 a; let M2 := bvMax64 M1 a
    let r0 := bvMin64 m2 m1; let r1 := bvMax64 m2 m1
    let ys := ((xs.set 2 M2).set 0 r0).set 1 r1
    ys.Perm xs ∧ PrefixSorted u64Lt ys 3 := by
  intro a b c m1 M1 m2 M2 r0 r1 ys
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hNet := sort3Net_ok x0 x1 x2
    have hYs : ys = [r0, r1, M2] ++ rest := rfl
    have hOrig : x0 :: x1 :: x2 :: rest = [x0, x1, x2] ++ rest := rfl
    refine ⟨?_, ?_⟩
    · rw [hYs, hOrig]; exact hNet.1.append_right rest
    · unfold PrefixSorted
      have hPw := hNet.2
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const] at hPw
      intro i j hi hj hij hj3
      have h01 : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 := by omega
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (u64Lt_eq_false_iff_le _ _).mpr hPw.1.1
      · exact (u64Lt_eq_false_iff_le _ _).mpr hPw.1.2
      · exact (u64Lt_eq_false_iff_le _ _).mpr hPw.2

/-! ## 3. Straight-Line Small-N Sorting Network Block Helpers (`B10`, `B21`, `B6`, `B11`) -/

private abbrev insSortPfn : PromotedFn := promoteFn stdInsertionSortU64_l2 Mem2RegPlan.empty

private def insSortStop (first : BitVec 64) (xs : List (BitVec 64)) :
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

private theorem blk10_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c : BitVec 64)
    (hCont : ∀ (ys : List (BitVec 64)) (val : BitVec 64),
      1 < ys.length → (ys.set 1 val).Perm [a, b, c] → (ys.set 1 val).Pairwise (· ≤ ·) →
      BufReaches insSortPfn symAddr ab tls (insSortStop first [a, b, c]) 22
        [.int .w64 first, .int .w64 val] [] [.init first .full (u64ListBytes ys)]) :
    BufReaches insSortPfn symAddr ab tls (insSortStop first [a, b, c]) 10
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 3))] []
      [.init first .full (u64ListBytes [a, b, c])] := by
  buf_enter; buf_pure; ld64 1; buf_pure; ld64 2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 2; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]
  ld64 0; buf_pure; ld64 2; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 2; simp only [List.set_cons_zero, List.set_cons_succ]
  ld64 0; buf_pure; ld64 1; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_opt_min64 (bvMin64_le_bvMax64 b c), csw_max64]
  st64 0; simp only [List.set_cons_zero]; buf_br
  have hNet := sort3Net_ok a b c
  exact hCont _ _ (by simp) hNet.1 hNet.2

private theorem blk21_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c d : BitVec 64)
    (hCont : ∀ (ys : List (BitVec 64)) (val : BitVec 64),
      1 < ys.length → (ys.set 1 val).Perm [a, b, c, d] → (ys.set 1 val).Pairwise (· ≤ ·) →
      BufReaches insSortPfn symAddr ab tls (insSortStop first [a, b, c, d]) 22
        [.int .w64 first, .int .w64 val] [] [.init first .full (u64ListBytes ys)]) :
    BufReaches insSortPfn symAddr ab tls (insSortStop first [a, b, c, d]) 21
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 4))] []
      [.init first .full (u64ListBytes [a, b, c, d])] := by
  buf_enter; buf_pure; ld64 1; buf_pure; ld64 2; ld64 0
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 2; st64 0; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 3; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 3; simp only [List.set_cons_zero, List.set_cons_succ]
  ld64 0; simp only [List.getElem_cons_zero]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 0; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 2; buf_pure; ld64 3; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 3; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 1; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 2; simp only [List.set_cons_zero, List.set_cons_succ]; buf_br
  have hNet := sort4Net_ok a b c d
  exact hCont _ _ (by simp) hNet.1 hNet.2

private theorem blk6_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first : BitVec 64) (a b c d e : BitVec 64) :
    BufReaches insSortPfn symAddr ab tls (insSortStop first [a, b, c, d, e]) 6
      [.int .w64 first, .int .w64 (first + BitVec.ofNat 64 (8 * 5))] []
      [.init first .full (u64ListBytes [a, b, c, d, e])] := by
  have hc2_d2 : bvMin64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e) ≤
      bvMax64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e) :=
    bvMin64_le_bvMax64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e)
  have hz_y : bvMax64 (bvMin64 (bvMax64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e)) (bvMin64 a b))
        (bvMin64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e)) ≤
      bvMax64 (bvMax64 (bvMin64 (bvMax64 d e) c) (bvMin64 d e)) (bvMin64 a b) :=
    bvMax64_le (bvMin64_le_bvMax64 _ _) (bv64_le_trans hc2_d2 (le_bvMax64_left _ _))
  buf_enter; ld64 0; buf_pure; ld64 1; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 0; buf_pure; st64 1; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 3; buf_pure; ld64 4; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 4; buf_pure; st64 3; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 2; buf_pure; ld64 4; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 4; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 2; buf_pure; ld64 3; buf_pure; ld64 1; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_opt_min64 (bvMin64_le_bvMax64 d e), csw_max64]
  st64 2; buf_pure; st64 3; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 4; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; buf_pure
  simp only [csw_max64, csw_min64]
  st64 4; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  ld64 2; buf_pure; ld64 3; ld64 0; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  buf_pure 10; simp only [csw_max64, csw_min64]
  buf_pure 10; simp only [csw_opt_min64 hc2_d2, csw_max64]
  simp only [csw_opt_min64 hz_y]
  st64 0; buf_pure; st64 1; buf_pure; simp only [csw_max64]
  st64 2; buf_pure; st64 3; simp only [List.set_cons_zero, List.set_cons_succ]; buf_pure
  have hNet := sort5Net_ok a b c d e
  exact ⟨_, rfl, hNet.1, fun _ => hNet.2⟩

private theorem blk11_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first last : BitVec 64) (xs : List (BitVec 64))
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hLen : 6 ≤ xs.length) (hVa : 8 * xs.length ≤ 2 ^ 48)
    (hCont : ∀ ys : List (BitVec 64),
      ys.Perm xs → PrefixSorted u64Lt ys 3 →
      BufReaches insSortPfn symAddr ab tls (insSortStop first xs) 12
        [.int .w64 first, .int .w64 last,
         .int .w64 (first + 24#64), .int .w64 (first + 16#64)] []
        [.init first .full (u64ListBytes ys)]) :
    BufReaches insSortPfn symAddr ab tls (insSortStop first xs) 11
      [.int .w64 first, .int .w64 last] []
      [.init first .full (u64ListBytes xs)] := by
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  buf_enter; buf_pure
  buf_load 0; · exact bufCell_read_u64List_addr first _ .full xs (i := 0) (by bv_omega) (by omega) hBound
  buf_pure
  buf_load 0; · exact bufCell_read_u64List_addr first _ .full xs (i := 1) (by bv_omega) (by omega) hBound
  buf_pure
  buf_load 0; · exact bufCell_read_u64List_addr first _ .full xs (i := 2) (by bv_omega) (by omega) hBound
  buf_pure 12
  simp only [csw_max64, csw_min64]
  buf_store 0; · exact bufCell_write_u64List_addr first _ xs (i := 2) (by bv_omega) (by omega) _ hBound
  buf_pure
  simp only [csw_min64, csw_b11_mid64]
  buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 0) (by bv_omega) (by simp; omega) _ (by simp; omega)
  buf_pure
  buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by bv_omega) (by simp; omega) _ (by simp; omega)
  have hNe : (first + 24#64 == last) = false := by
    rw [beq_eq_false_iff_ne, hLast]; bv_omega
  buf_branch
  · exfalso; rw [hNe] at *; simp at *
  · have hP := sort3_prefix_ok xs (by omega)
    have hMinEq : bvMin64 (xs[0]'(by omega)) (bvMin64 (xs[1]'(by omega)) (xs[2]'(by omega))) =
        bvMin64 (bvMin64 (bvMax64 (xs[1]'(by omega)) (xs[2]'(by omega))) (xs[0]'(by omega)))
                (bvMin64 (xs[1]'(by omega)) (xs[2]'(by omega))) := by
      unfold bvMin64 bvMax64; bv_solve
    rw [hMinEq]
    exact hCont _ hP.1 hP.2

/-! ## 4. Full 24-Block CFG Proof (`BufReaches.of_cfgTable_blocks`) -/

private theorem insertionSort_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (first last : BitVec 64) (xs : List (BitVec 64))
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : 8 * xs.length ≤ 2 ^ 48) :
    BufReaches insSortPfn symAddr ab tls (insSortStop first xs)
      stdInsertionSortU64_l2.entry [.int .w64 first, .int .w64 last] (initRegs Mem2RegPlan.empty)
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
    | 0, vs, rs, m, k => vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 6
    | 1, vs, rs, m, k => n ≤ 2 ∧ vs = [vF, vL, w n, .bool ((2#64).ule (BitVec.ofNat 64 n))] ∧ rs = [] ∧ m = mkM xs ∧ k = 4
    | 2, vs, rs, m, k => ∃ ys, vs = [] ∧ rs = [] ∧ m = mkM ys ∧ ys.Perm xs ∧ ys.Pairwise (· ≤ ·) ∧ k = 0
    | 3, vs, rs, m, k => 3 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 5
    | 4, vs, rs, m, k => 4 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 4
    | 5, vs, rs, m, k => 5 ≤ n ∧ vs = [vF, vL, w n] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 3
    | 6, vs, rs, m, k => n = 5 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 1
    | 7, vs, rs, m, k => n = 2 ∧ vs = [vF, vL, w 2] ∧ rs = [] ∧ m = mkM xs ∧ k = 3
    | 8, vs, rs, m, k => n = 2 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 2
    | 9, vs, rs, m, k => ∃ a b, xs = [a, b] ∧ b ≤ a ∧ vs = [vF, vL, v64 a, v64 b] ∧ rs = [] ∧ m = mkM [a, b] ∧ k = 1
    | 10, vs, rs, m, k => n = 3 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 2
    | 11, vs, rs, m, k => 6 ≤ n ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = n * S + 2
    | 12, vs, rs, m, k => ∃ cur, 6 ≤ n ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur 3 ∧
        vs = [vF, vL, .int .w64 (first + 24#64), .int .w64 (first + 16#64)] ∧ rs = [] ∧ m = mkM cur ∧ k = n * S + 1
    | 13, vs, rs, m, k => ∃ cur i count v, 3 ≤ i ∧ i < n ∧ count < 8 ∧ InsHoleInv u64Lt xs cur i 0 v ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 3
    | 14, vs, rs, m, k => ∃ cur i hole count v, 3 ≤ i ∧ i < n ∧ hole ≤ i ∧ cur.length = n ∧ count < 8 ∧
        (cur.set hole v).Perm xs ∧ PrefixSorted u64Lt (cur.set hole v) (i + 1) ∧
        vs = [vF, vL, p i, p hole, w count, w (8 * i), v64 v] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2
    | 15, vs, rs, m, k => ∃ cur i count, 3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur (i + 1) ∧
        vs = [vF, vL, p i, w count, w (8 * i)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 1
    | 16, vs, rs, m, k => ∃ cur i count, 3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur i ∧
        vs = [vF, vL, p i, p (i - 1), w count, w (8 * i)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * i + 5
    | 17, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i count : Nat) (hi : i < cur.length),
        3 ≤ i ∧ i < n ∧ count < 8 ∧ cur.Perm xs ∧
        PrefixSorted u64Lt cur i ∧ u64Lt (cur[i]'hi) (cur[i - 1]'(by omega)) = true ∧
        vs = [vF, vL, p i, v64 (cur[i - 1]'(by omega)), w count, w (8 * i), v64 (cur[i]'hi)] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * i + 4
    | 18, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i j count : Nat) (v : BitVec 64) (hj : j - 1 < cur.length),
        3 ≤ i ∧ i < n ∧ 1 ≤ j ∧ j ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i j v ∧ u64Lt v (cur[j - 1]'hj) = true ∧
        vs = [vF, vL, p i, v64 (cur[j - 1]'hj), w count, w (8 * i), v64 v, w (8 * j)] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * j + 3
    | 19, vs, rs, m, k => ∃ cur i j count v, 3 ≤ i ∧ i < n ∧ 2 ≤ j ∧ j ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i (j - 1) v ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, w (8 * j), w (8 * (j - 1))] ∧
        rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 2 * j + 2
    | 20, vs, rs, m, k => ∃ (cur : List (BitVec 64)) (i hole count : Nat) (v : BitVec 64) (hh : hole - 1 < cur.length),
        3 ≤ i ∧ i < n ∧ 1 ≤ hole ∧ hole ≤ i ∧ count < 8 ∧
        InsHoleInv u64Lt xs cur i hole v ∧ u64Lt v (cur[hole - 1]'hh) = false ∧
        vs = [vF, vL, p i, w count, w (8 * i), v64 v, w (8 * hole)] ∧ rs = [] ∧ m = mkM cur ∧ k = (n - 1 - i) * S + 3
    | 21, vs, rs, m, k => n = 4 ∧ vs = [vF, vL] ∧ rs = [] ∧ m = mkM xs ∧ k = 2
    | 22, vs, rs, m, k => ∃ ys val, 1 < ys.length ∧ ys.length = n ∧ (ys.set 1 val).Perm xs ∧
        (ys.set 1 val).Pairwise (· ≤ ·) ∧ vs = [vF, v64 val] ∧ rs = [] ∧ m = mkM ys ∧ k = 1
    | 23, vs, rs, m, k => ∃ cur i, i < n ∧ cur.Perm xs ∧ PrefixSorted u64Lt cur (i + 1) ∧
        vs = [vL, p i] ∧ rs = [] ∧ m = mkM cur ∧ k = 0
    | _, _, _, _, _ => False
  refine BufReaches.of_cfgTable_blocks
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] Inv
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
          exact hJump 3 (by decide) _ [] _ (n * S + 5) (by omega) ⟨hGe3, rfl, rfl, rfl, rfl⟩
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
          exact hJump 7 (by decide) _ [] _ 3 (by omega) ⟨hEq2, rfl, rfl, rfl, rfl⟩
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
          exact hJump 10 (by decide) _ [] _ 2 (by omega) ⟨hEq3, rfl, rfl, rfl, rfl⟩
        · rename_i hNe
          rw [bv64_ofNat_eq_iff (k := 3) (by omega) (by omega)] at hNe
          have hGe4 : 4 ≤ n := by simp at hNe; omega
          exact hJump 4 (by decide) _ [] _ (n * S + 4) (by omega) ⟨hGe4, rfl, rfl, rfl, rfl⟩
      · -- B4: `4 ≤ n`, check `n == 4`
        rcases hInv with ⟨hGe4, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · rename_i hEq
          rw [bv64_ofNat_eq_iff (k := 4) (by omega) (by omega)] at hEq
          have hEq4 : n = 4 := by simp at hEq; omega
          exact hJump 21 (by decide) _ [] _ 2 (by omega) ⟨hEq4, rfl, rfl, rfl, rfl⟩
        · rename_i hNe
          rw [bv64_ofNat_eq_iff (k := 4) (by omega) (by omega)] at hNe
          have hGe5 : 5 ≤ n := by simp at hNe; omega
          exact hJump 5 (by decide) _ [] _ (n * S + 3) (by omega) ⟨hGe5, rfl, rfl, rfl, rfl⟩
      · -- B5: `5 ≤ n`, check `n != 5`
        rcases hInv with ⟨hGe5, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · rename_i hNe
          have hEq := bv64_ofNat_eq_iff (m := n) (k := 5) (by omega) (by omega)
          have hGe6 : 6 ≤ n := by
            simp only [bne, hEq, Bool.not_eq_true', decide_eq_false_iff_not] at hNe; omega
          exact hJump 11 (by decide) _ [] _ (n * S + 2) (by omega) ⟨hGe6, rfl, rfl, rfl, rfl⟩
        · rename_i hEqF
          have hEq := bv64_ofNat_eq_iff (m := n) (k := 5) (by omega) (by omega)
          have hEq5 : n = 5 := by
            by_cases h5 : n = 5
            · exact h5
            · simp [bne, hEq, h5] at hEqF
          exact hJump 6 (by decide) _ [] _ 1 (by omega) ⟨hEq5, rfl, rfl, rfl, rfl⟩
      · -- B6: `n = 5`, branchless 5-element sort
        rcases hInv with ⟨hEq5, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩⟩
        all_goals (try simp [n] at hEq5)
        dsimp only [vF, vL, mkM]; rw [hLast]; exact blk6_step symAddr ab tls first a b c d e
      · -- B7: `n = 2`, check `2 != 2` (dead true arm)
        rcases hInv with ⟨hEq2, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure; buf_branch
        · exfalso; simp at *
        · exact hJump 8 (by decide) _ [] _ 2 (by omega) ⟨hEq2, rfl, rfl, rfl, rfl⟩
      · -- B8: `n = 2`, compare `xs[1] >=u xs[0]`
        rcases hInv with ⟨hEq2, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals (try simp [n] at hEq2)
        buf_enter; buf_pure
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full [a, b] (i := 1) (by rw [hLast]; simp; bv_omega) (by simp) (by simp)
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full [a, b] (i := 0) (by bv_omega) (by simp) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        buf_pure
        rw [bv64_ule_eq_not_u64Lt]
        buf_branch
        · rename_i hGe
          have hab : a ≤ b := (u64Lt_eq_false_iff_le a b).mp (by cases h : u64Lt b a <;> simp_all)
          have hPw : [a, b].Pairwise (· ≤ ·) := by simp [hab]
          exact hJump 2 (by decide) [] [] _ 0 (by omega) ⟨[a, b], rfl, rfl, rfl, List.Perm.refl _, hPw, rfl⟩
        · rename_i hLt
          have hba : b ≤ a := BitVec.le_of_lt ((u64Lt_eq_true_iff_lt b a).mp (by cases h : u64Lt b a <;> simp_all))
          exact hJump 9 (by decide) _ [] _ 1 (by omega) ⟨a, b, rfl, hba, rfl, rfl, rfl, rfl⟩
      · -- B9: `n = 2`, swap `[a, b]` to `[b, a]` and return `1#64`
        rcases hInv with ⟨a, b, hXs, hba, rfl, rfl, rfl, rfl⟩
        buf_enter
        buf_store 0; · exact bufCell_write_u64List_addr first _ [a, b] (i := 0) (by bv_omega) (by simp) _ (by simp)
        buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ _ (i := 1) (by rw [hLast, hXs]; simp; bv_omega) (by simp) _ (by simp)
        simp only [List.set_cons_zero, List.set_cons_succ]
        buf_ret
        exact ⟨[b, a], rfl, by rw [hXs]; exact List.Perm.swap a b [], fun _ => by simp [hba]⟩
      · -- B10: `n = 3`, branchless 3-element sort → B22
        rcases hInv with ⟨hEq3, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
        all_goals (try simp [n] at hEq3)
        dsimp only [vF, vL, mkM]; rw [hLast]
        exact blk10_step symAddr ab tls first a b c fun ys val h1 hPerm hPw =>
          hJump 22 (by decide) _ [] _ 1 (by omega)
            ⟨ys, val, h1, by have := hPerm.length_eq; simp at this ⊢; omega, hPerm, hPw, rfl, rfl, rfl, rfl⟩
      · -- B11: `6 ≤ n`, prefix sort first 3 elements → B12
        rcases hInv with ⟨hGe6, rfl, rfl, rfl, rfl⟩
        exact blk11_step symAddr ab tls first last xs hLast hGe6 hVa fun ys hPerm hPref =>
          hJump 12 (by decide) _ [] _ (n * S + 1) (by omega) ⟨ys, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B12: initialize outer loop `count = 0`, `off = 24` (`i = 3`) → B16
        rcases hInv with ⟨cur, hGe6, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hMeas12 : (n - 1 - 3) * S + 2 * 3 + 5 < n * S + 1 := by
          have hS : 11 < 4 * S := by dsimp only [S]; omega
          have hN : n * S = (n - 1 - 3) * S + 4 * S := by rw [← Nat.add_mul]; congr 1; omega
          omega
        exact hJump 16 (by decide) _ [] _ ((n - 1 - 3) * S + 2 * 3 + 5) hMeas12
          ⟨cur, 3, 0, by omega, by omega, by omega, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B13: inner hole reached `0` → `B14` (`hole = 0`)
        rcases hInv with ⟨cur, i, count, v, hi3, hin, hcnt, hHole, rfl, rfl, rfl, rfl⟩
        have hFin := insHoleInv_finish_zero strictWeakOrder_u64 hHole
        have hLenCur : cur.length = n := hHole.1
        buf_enter; buf_pure
        exact hJump 14 (by decide) _ [] _ ((n - 1 - i) * S + 2) (by omega)
          ⟨cur, i, 0, count, v, hi3, hin, by omega, hLenCur, hcnt, hFin.1, hFin.2, by simp [vF, vL, p, w, v64], rfl, rfl, rfl⟩
      · -- B14: store `v` at `first + 8*hole`, increment `count`, check `count + 1 == 8`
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
        · exact hJump 23 (by decide) _ [] _ 0 (by omega)
            ⟨cur.set hole v, i, hin, hPerm', hPref', rfl, rfl, rfl, rfl⟩
        · rename_i hNe8
          have hLt8 : count + 1 < 8 := by
            rw [hCntEq] at hNe8
            by_cases h8 : count + 1 = 8
            · rw [h8] at hNe8; simp at hNe8
            · omega
          rw [hCntZext]
          exact hJump 15 (by decide) _ [] _ ((n - 1 - i) * S + 1) (by omega)
            ⟨cur.set hole v, i, count + 1, hi3, hin, hLt8, hPerm', hPref', rfl, rfl, rfl, rfl⟩
      · -- B15: advance `i → i + 1`, check `first + 8*(i+1) == last`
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
          exact hJump 16 (by decide) _ [] _ ((n - 1 - (i + 1)) * S + 2 * (i + 1) + 5) hMeas
            ⟨cur, i + 1, count, by omega, hLtN, hcnt, hPerm, hPref, rfl, rfl, rfl, rfl⟩
      · -- B16: outer loop header — compare `cur[i]` vs `cur[i - 1]`
        rcases hInv with ⟨cur, i, count, hi3, hin, hcnt, hPerm, hPref, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hPerm.length_eq
        buf_enter
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full cur (i := i) rfl (by omega) (by omega)
        buf_load 0; · exact bufCell_read_u64List_addr first _ .full cur (i := i - 1) rfl (by omega) (by omega)
        buf_pure
        rw [bv64_ule_eq_not_u64Lt]
        buf_branch
        · rename_i hGe
          have hNotLt : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) = false := by
            cases h : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) <;> simp_all
          have hPref' := prefixSorted_step_no_shift strictWeakOrder_u64 (by omega) (by omega) hPref hNotLt
          exact hJump 15 (by decide) _ [] _ ((n - 1 - i) * S + 1) (by omega)
            ⟨cur, i, count, hi3, hin, hcnt, hPerm, hPref', rfl, rfl, rfl, rfl⟩
        · rename_i hLt
          have hIsLt : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) = true := by
            cases h : u64Lt (cur[i]'(by omega)) (cur[i - 1]'(by omega)) <;> simp_all
          exact hJump 17 (by decide) _ [] _ ((n - 1 - i) * S + 2 * i + 4) (by omega)
            ⟨cur, i, count, by omega, hi3, hin, hcnt, hPerm, hPref, hIsLt, rfl, rfl, rfl, rfl⟩
      · -- B17: inner shift loop entry trampoline → B18
        rcases hInv with ⟨cur, i, count, hi, hi3, hin, hcnt, hPerm, hPref, hLt, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        have hHole := insHoleInv_init hPerm hi hPref
        exact hJump 18 (by decide) _ [] _ ((n - 1 - i) * S + 2 * i + 3) (by omega)
          ⟨cur, i, i, count, cur[i]'hi, by omega, hi3, hin, by omega, Nat.le_refl i, hcnt, hHole, hLt,
           rfl, rfl, rfl, rfl⟩
      · -- B18: shift `cur[j - 1]` right into slot `j`, check `j == 1`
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
          exact hJump 13 (by decide) _ [] _ ((n - 1 - i) * S + 3) (by omega)
            ⟨cur.set 1 (cur[0]'hj), i, count, v, hi3, hin, hcnt, hHole', rfl, rfl, rfl, rfl⟩
        · rename_i hNe8
          rw [bv64_ofNat_eq_iff (k := 8) (by omega) (by omega)] at hNe8
          have hjGe2 : 2 ≤ j := by simp at hNe8; omega
          have hSub8 : BitVec.ofNat 64 (8 * j) - 8#64 = BitVec.ofNat 64 (8 * (j - 1)) := by
            have h8j : 8 * j = 8 * (j - 1) + 8 := by omega
            rw [h8j, BitVec.ofNat_add]; bv_omega
          rw [hSub8]
          exact hJump 19 (by decide) _ [] _ ((n - 1 - i) * S + 2 * j + 2) (by omega)
            ⟨cur.set j (cur[j - 1]'hj), i, j, count, v, hi3, hin, hjGe2, hji, hcnt, hHole',
             rfl, rfl, rfl, rfl⟩
      · -- B19: load `cur[j - 2]` and compare `v < cur[j - 2]`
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
          exact hJump 18 (by decide) _ [] _ ((n - 1 - i) * S + 2 * (j - 1) + 3) (by omega)
            ⟨cur, i, j - 1, count, v, by omega, hi3, hin, by omega, by omega, hcnt, hHole,
             by simpa only [hSub] using hLt, by simp only [vF, vL, p, w, v64, hSub], rfl, rfl, rfl⟩
        · rename_i hGe
          have hNotLt : u64Lt v (cur[j - 2]'(by omega)) = false := by
            cases h : u64Lt v (cur[j - 2]'(by omega)) <;> simp_all
          have hSub : j - 1 - 1 = j - 2 := by omega
          exact hJump 20 (by decide) _ [] _ ((n - 1 - i) * S + 3) (by omega)
            ⟨cur, i, j - 1, count, v, by omega, hi3, hin, by omega, by omega, hcnt, hHole,
             by simpa only [hSub] using hNotLt, rfl, rfl, rfl, rfl⟩
      · -- B20: inner hole stopped at `hole ≥ 1` with `cur[hole - 1] ≤ v` → B14
        rcases hInv with ⟨cur, i, hole, count, v, hh, hi3, hin, hhole1, hholei, hcnt, hHole, hNotLt, rfl, rfl, rfl, rfl⟩
        have hLenCur : cur.length = n := hHole.1
        have hFin : (cur.set hole v).Perm xs ∧ PrefixSorted u64Lt (cur.set hole v) (i + 1) := by
          obtain ⟨h0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : hole ≠ 0)
          exact insHoleInv_finish_ge strictWeakOrder_u64 hHole hNotLt
        buf_enter; buf_pure
        exact hJump 14 (by decide) _ [] _ ((n - 1 - i) * S + 2) (by omega)
          ⟨cur, i, hole, count, v, hi3, hin, hholei, hLenCur, hcnt, hFin.1, hFin.2, rfl, rfl, rfl, rfl⟩
      · -- B21: `n = 4`, branchless 4-element sort → B22
        rcases hInv with ⟨hEq4, rfl, rfl, rfl, rfl⟩
        rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
        all_goals (try simp [n] at hEq4)
        dsimp only [vF, vL, mkM]; rw [hLast]
        exact blk21_step symAddr ab tls first a b c d fun ys val h1 hPerm hPw =>
          hJump 22 (by decide) _ [] _ 1 (by omega)
            ⟨ys, val, h1, by have := hPerm.length_eq; simp at this ⊢; omega, hPerm, hPw, rfl, rfl, rfl, rfl⟩
      · -- B22: store final `val` at `first + 8#64` and return `1#64`
        rcases hInv with ⟨ys, val, h1, hLen, hPerm, hPw, rfl, rfl, rfl, rfl⟩
        buf_enter; buf_pure
        buf_store 0; · exact bufCell_write_u64List_addr first _ ys (i := 1) (by bv_omega) h1 val (by omega)
        buf_pure
        exact ⟨ys.set 1 val, rfl, hPerm, fun _ => hPw⟩
      · -- B23: limit reached (`count + 1 == 8`), return `if first + 8*(i+1) != last then 0 else 1`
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
    (n * S + 6) ⟨rfl, rfl, rfl, rfl⟩

/-! ## 5. Public `FnSpecAt` & `AbiCallOk` Exports -/

public section

/-- Placement-generic `FnSpecAt` specification for LLVM 22 `libc++`
    `std::__1::__insertion_sort_incomplete<uint64_t*>`. -/
theorem libcxx_std_insertion_sort_incomplete_u64_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdInsertionSortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdInsertionSortIncompleteU64Spec xs mcs) := by
  have hM : atom.bytes = stdInsertionSortU64CanonAtom.bytes ∧
      atom.relocs.isEmpty = true ∧ Nat.max atom.align 4 % 4 = 0 := by
    unfold isStdInsertionSortU64Atom at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩
  let idMap := sortU64IdMap1 canonStdInsertionSortU64Id atom.id
  let pl' := pullPlacement0 pl idMap id
  have hEntry : pl'.atomAddr stdInsertionSortU64CanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (sortU64IdMap1 canonStdInsertionSortU64Id atom.id canonStdInsertionSortU64Id) = _
    simp [sortU64IdMap1]
  have hCodeCanon : ctx ⊢ CodeAtomLoaded stdInsertionSortU64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_u64_leaf_match rfl rfl hM.2.2 hM.1
      (List.isEmpty_iff.mp hM.2.1))
  have hVenCanon : ctx ⊢ AtomVeneersLoaded stdInsertionSortU64CanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) stdInsertionSortU64_ccTable
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      (aapcs64CallConv 2 1 0 0 false) 0 .sysv stdInsertionSortU64_l2 := by
    rw [← hEntry]
    exact stdInsertionSortU64_lowerSound onExit pl' ctx envCtx hCodeCanon hVenCanon
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 2) (nRets := 1)
    (sn := mcs) (stackNeed := 0) rfl (Nat.zero_le mcs) ?_
  refine abiCallOk_of_funcIR_promoted_noKept_noTpidr
    (checkMem2Reg_empty stdInsertionSortU64_l2) rfl hLower _ fun args ab _ => ?_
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
            · have hReach := insertionSort_bufReaches envCtx.symAddr ab 0#64 first last xs hLast hVa
              have hBuf := arm64WpPromotedBlock_of_bufReaches
                (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := onExit)
                (fn := stdInsertionSortU64_l2) (plan := Mem2RegPlan.empty)
                (post := (V4CallSpec.ofCallSpecExact 0 2 1 (stdInsertionSortIncompleteU64Spec xs mcs)).post
                  [.int .w64 first, .int .w64 last])
                (tailPost := (V4CallSpec.ofCallSpecExact 0 2 1 (stdInsertionSortIncompleteU64Spec xs mcs)).post
                  [.int .w64 first, .int .w64 last])
                (checkMem2Reg_empty stdInsertionSortU64_l2) (F := emp) hReach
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
                          have hKept : planKeptRes arm64V4Arch.logic stdInsertionSortU64_l2.allocas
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

/-- Placement-generic `AbiCallOk` export for `std::__1::__insertion_sort_incomplete<uint64_t*>`. -/
theorem libcxx_std_insertion_sort_incomplete_u64_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 64)) (mcs : Nat := 0)
    (hMatch : isStdInsertionSortU64Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdInsertionSortIncompleteU64Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_insertion_sort_incomplete_u64_fnSpecAt onExit pl ctx atom xs mcs hMatch hCode)

end

end VerifiedLibraries.Libcxx.SortU64
