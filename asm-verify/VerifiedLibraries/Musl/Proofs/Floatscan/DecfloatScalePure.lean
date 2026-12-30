/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv

/-!
# Pure Invariants, Bitvector Lemmas, & Termination for Phase 2 (`DecfloatScalePure`)

Pure lemmas supporting the ProofLib V5 verification of `__floatscan` Phase 2
(`decfloatStripZeros`, `decfloatAlign9`, `decfloatShiftLeftFuel`, `decfloatShiftRightFuel`):

1. Bitvector arithmetic lemmas (`0x38e38e39` signed `/ 9` magic constant, `0x0044b82fa09b5a53`
   unsigned `umulh` `/ 10^9` magic constant, ring index & address algebra, `2^30` OR closure).
2. Stage-1 (`decfloatStripZeros`) and Stage-2 (`decfloatAlign9`) invariant preservation.
3. Stage-3 (`decfloatShiftLeftOnce` / `decfloatShiftLeftFuel`) invariant preservation,
   termination measure (`shiftLeftMeasure < 6000`), and `e2` bounds.
4. Stage-4 (`decfloatShiftRightOnce` / `decfloatShiftRightFuel`) invariant preservation,
   termination measure (`shiftRightMeasure < 60000`), `Ring2047Inv`, and `DecfloatPhase3Pre`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Ring-Buffer & Bitvector Arithmetic Helpers -/

@[expose] def ringLen (a z : Nat) : Nat :=
  (z + 2048 - a % 2048) % 2048

theorem ringGet_mod (arr : List (BitVec 32)) (i : Nat) :
    ringGet arr (i % 2048) = ringGet arr i := by
  simp [ringGet]

theorem ringGet_lt (arr : List (BitVec 32)) {i : Nat} (hi : i < 2048) :
    ringGet arr i = arr.getD i 0#32 := by
  simp [ringGet, Nat.mod_eq_of_lt hi]

theorem ringGet_ringSet_eq (arr : List (BitVec 32)) (hlen : arr.length = 2048)
    (i j : Nat) (v : BitVec 32) (h : i % 2048 = j % 2048) :
    ringGet (ringSet arr i v) j = v := by
  unfold ringGet ringSet
  rw [← h]
  have hi : i % 2048 < arr.length := by omega
  simp [List.getD_eq_getElem?_getD, hi]

theorem ringGet_ringSet_ne (arr : List (BitVec 32)) (i j : Nat) (v : BitVec 32)
    (h : i % 2048 ≠ j % 2048) :
    ringGet (ringSet arr i v) j = ringGet arr j := by
  unfold ringGet ringSet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_eq (arr : List (BitVec 32)) {i : Nat} (hi : i < arr.length) (v : BitVec 32) :
    (arr.set i v).getD i 0#32 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne (arr : List (BitVec 32)) {i j : Nat} (hne : i ≠ j) (v : BitVec 32) :
    (arr.set i v).getD j 0#32 = arr.getD j 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

theorem bv32_or_lt_pow30 {a b : BitVec 32} (ha : a.toNat < 2 ^ 30) (hb : b.toNat < 2 ^ 30) :
    (a ||| b).toNat < 2 ^ 30 := by
  rw [BitVec.toNat_or]
  exact Nat.or_lt_two_pow ha hb

theorem bv32_or_one_lt_pow30 {a : BitVec 32} (ha : a.toNat < 2 ^ 30) :
    (a ||| 1#32).toNat < 2 ^ 30 :=
  bv32_or_lt_pow30 ha (by decide)

theorem bv64_add_scale4 (base : BitVec 64) (k : Nat) :
    base + (BitVec.ofNat 64 k <<< 2) = base + BitVec.ofNat 64 (4 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem bv64_zext32_ofNat {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem bv64_sext32_ofNat {k : Nat} (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]

theorem bv32_and_0x7ff (k : Nat) :
    BitVec.ofNat 32 k &&& 0x000007ff#32 = BitVec.ofNat 32 (k % 2048) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (2047 : Nat) % 2 ^ 32 = 2 ^ 11 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bv32_sub_one_and_0x7ff {k : Nat} (hk : k < 2048) :
    (BitVec.ofNat 32 k - 1#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((k + 2047) % 2048) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (2047 : Nat) % 2 ^ 32 = 2 ^ 11 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bv32_add_0x7ff_and_0x7ff (k : Nat) :
    (BitVec.ofNat 32 k + 0x000007ff#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((k + 2047) % 2048) := by
  rw [show (BitVec.ofNat 32 k + 0x000007ff#32) = BitVec.ofNat 32 (k + 2047) from by
    apply BitVec.eq_of_toNat_eq; simp]
  exact bv32_and_0x7ff (k + 2047)

theorem bv32_add_0x7fe_and_0x7ff (k : Nat) :
    (BitVec.ofNat 32 k + 0x000007fe#32) &&& 0x000007ff#32 = BitVec.ofNat 32 ((k + 2046) % 2048) := by
  rw [show (BitVec.ofNat 32 k + 0x000007fe#32) = BitVec.ofNat 32 (k + 2046) from by
    apply BitVec.eq_of_toNat_eq; simp]
  exact bv32_and_0x7ff (k + 2046)

private theorem nat_div1e9_magic_aux (q r : Nat) (hq : q < 2 ^ 31) (hr : r ≤ 1953124) :
    ((q * 1953125 + r) * 19342813113834067) / (2 ^ 64 * 2048) = q := by
  have hM : 1953125 * 19342813113834067 = 2 ^ 64 * 2048 + 399807 := by decide
  have h1953 : 1953124 * 19342813113834067 + 19342813113834067 = 2 ^ 64 * 2048 + 399807 := by decide
  have hlo : q * (2 ^ 64 * 2048) ≤ (q * 1953125 + r) * 19342813113834067 := by
    rw [Nat.add_mul, Nat.mul_assoc, hM, Nat.mul_add]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hhi : (q * 1953125 + r) * 19342813113834067 < (q + 1) * (2 ^ 64 * 2048) := by
    rw [Nat.add_mul, Nat.mul_assoc, hM, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    apply Nat.add_lt_add_left
    have hrM : r * 19342813113834067 ≤ 1953124 * 19342813113834067 := Nat.mul_le_mul_right _ hr
    have hqerr : q * 399807 + 399807 < 19342813113834067 := by
      have hq1 : q * 399807 ≤ 2 ^ 31 * 399807 := Nat.mul_le_mul_right _ (Nat.le_of_lt hq)
      have hq2 : 2 ^ 31 * 399807 + 399807 < 19342813113834067 := by decide
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hq1 _) hq2
    have hsum : q * 399807 + r * 19342813113834067 + 19342813113834067 <
        (2 ^ 64 * 2048) + 19342813113834067 := by
      have hstep1 : q * 399807 + r * 19342813113834067 + 19342813113834067 ≤
          q * 399807 + (1953124 * 19342813113834067 + 19342813113834067) := by
        rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_right hrM _) _
      rw [h1953] at hstep1
      have hstep2 : q * 399807 + (2 ^ 64 * 2048 + 399807) =
          (2 ^ 64 * 2048) + (q * 399807 + 399807) := by
        rw [Nat.add_comm (2 ^ 64 * 2048) 399807, ← Nat.add_assoc, Nat.add_comm]
      rw [hstep2] at hstep1
      exact Nat.lt_of_le_of_lt hstep1 (Nat.add_lt_add_left hqerr _)
    exact Nat.lt_of_add_lt_add_right hsum
  exact Nat.div_eq_of_lt_le hlo hhi

private theorem nat_div1e9_magic {n : Nat} (hn : n < 2 ^ 60) :
    ((n / 512) * 19342813113834067 / 2 ^ 64) / 2048 = n / 1000000000 := by
  have h1 : n / 1000000000 = (n / 512) / 1953125 := by
    rw [Nat.div_div_eq_div_mul]
  rw [h1, Nat.div_div_eq_div_mul]
  have hu : n / 512 < 2 ^ 51 := (Nat.div_lt_iff_lt_mul (by decide)).2 hn
  have hq : (n / 512) / 1953125 < 2 ^ 31 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (Nat.lt_trans hu (by decide))
  have hr : (n / 512) % 1953125 ≤ 1953124 := by
    have := Nat.mod_lt (n / 512) (by decide : 0 < 1953125); omega
  have hqr : n / 512 = ((n / 512) / 1953125) * 1953125 + (n / 512) % 1953125 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (n / 512) 1953125).symm
  have haux := nat_div1e9_magic_aux ((n / 512) / 1953125) ((n / 512) % 1953125) hq hr
  rw [← hqr] at haux
  exact haux

theorem bv64_div1e9_umulh {tmp : BitVec 64} (ht : tmp.toNat < 2 ^ 60) :
    BitVec.ofNat 64 (((tmp >>> 9).toNat * (0x0044b82fa09b5a53#64 : BitVec 64).toNat) / 2 ^ 64) >>> 11 =
      BitVec.ofNat 64 (tmp.toNat / 1000000000) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (19342813113834067 : Nat) % 2 ^ 64 = 19342813113834067 from by decide]
  have hdiv : tmp.toNat / 2 ^ 9 * 19342813113834067 / 2 ^ 64 < 2 ^ 64 := by
    have h1 : tmp.toNat / 2 ^ 9 < 2 ^ 51 := (Nat.div_lt_iff_lt_mul (by decide)).2 ht
    have h2 : tmp.toNat / 2 ^ 9 * 19342813113834067 < 2 ^ 51 * 19342813113834067 :=
      Nat.mul_lt_mul_of_pos_right h1 (by decide)
    have h3 : 2 ^ 51 * 19342813113834067 < 2 ^ 64 * 2 ^ 64 := by decide
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 (Nat.lt_trans h2 h3)
  have hlt : tmp.toNat / 1000000000 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2 (Nat.lt_trans ht (by decide))
  rw [Nat.mod_eq_of_lt hdiv, Nat.mod_eq_of_lt hlt]
  have hp9 : (2 : Nat) ^ 9 = 512 := by decide
  have hp11 : (2 : Nat) ^ 11 = 2048 := by decide
  rw [hp9, hp11]
  exact nat_div1e9_magic ht

private theorem nat_div9_magic {n : Nat} (hn : n ≤ 100000) :
    (n * 954437177) / 8589934592 = n / 9 := by
  have hq : n / 9 ≤ 11111 := by omega
  have hr : n % 9 ≤ 8 := by omega
  have hqr : n = (n / 9) * 9 + n % 9 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n 9).symm
  have h9 : 9 * 954437177 = 8589934592 + 1 := by decide
  have hlo : (n / 9) * 8589934592 ≤ n * 954437177 := by
    have h1 : n * 954437177 = (n / 9) * 8589934592 + (n / 9 + (n % 9) * 954437177) := by
      have h2 := congrArg (· * 954437177) hqr
      rw [Nat.add_mul, Nat.mul_assoc, h9, Nat.mul_add, Nat.mul_one, Nat.add_assoc] at h2
      exact h2
    rw [h1]; exact Nat.le_add_right _ _
  have hhi : n * 954437177 < (n / 9 + 1) * 8589934592 := by
    have h1 : n * 954437177 = (n / 9) * 8589934592 + (n / 9 + (n % 9) * 954437177) := by
      have h2 := congrArg (· * 954437177) hqr
      rw [Nat.add_mul, Nat.mul_assoc, h9, Nat.mul_add, Nat.mul_one, Nat.add_assoc] at h2
      exact h2
    rw [h1, Nat.add_mul, Nat.one_mul]
    apply Nat.add_lt_add_left
    have hr9 : n % 9 * 954437177 ≤ 8 * 954437177 := Nat.mul_le_mul_right _ hr
    have hsum : 11111 + 8 * 954437177 < 8589934592 := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hq hr9) hsum
  exact Nat.div_eq_of_lt_le hlo hhi

private theorem int_div9_magic_neg (Q R : Int) (hR1 : 1 ≤ R) (hR2 : R < 8589934592) :
    (-(Q * 8589934592 + R)) / (8589934592 : Int) = -(Q + 1) := by
  have hdecomp : -(Q * 8589934592 + R) = (-(Q + 1)) * 8589934592 + (8589934592 - R) := by omega
  rw [hdecomp, Int.mul_add_ediv_right _ _ (by decide : (8589934592 : Int) ≠ 0)]
  have h0 : (8589934592 - R) / (8589934592 : Int) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [h0, Int.add_zero]

private theorem int_div9_magic {x : Int} (hlo : -100000 ≤ x) (hhi : x ≤ 100000) :
    (x * 954437177) / 8589934592 + (if x * 954437177 < 0 then 1 else 0) = x.tdiv 9 := by
  cases x with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hlo hhi ⊢
    have hn : n ≤ 100000 := by omega
    have hmul : ¬ ((n : Int) * 954437177 < 0) := by omega
    rw [ite_eq_right_iff.2 (fun h => absurd h hmul), Int.add_zero]
    change Int.ofNat ((n * 954437177) / 8589934592) = Int.ofNat (n / 9)
    exact congrArg Int.ofNat (nat_div9_magic hn)
  | negSucc n =>
    have hn : n + 1 ≤ 100000 := by omega
    have hneg : (Int.negSucc n) * 954437177 = -((n + 1) * 954437177 : Nat) := by
      rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_mul]; rfl
    have hmul : (Int.negSucc n) * 954437177 < 0 := by
      rw [hneg]
      have : 1 ≤ (n + 1) * 954437177 := Nat.mul_pos (Nat.succ_pos n) (by decide)
      omega
    rw [ite_eq_left_iff.2 (fun h => absurd hmul h)]
    have hqr : n + 1 = ((n + 1) / 9) * 9 + (n + 1) % 9 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod (n + 1) 9).symm
    have hndiv : (n + 1) * 954437177 = ((n + 1) / 9) * 8589934592 +
        ((n + 1) / 9 + ((n + 1) % 9) * 954437177) := by
      calc (n + 1) * 954437177
          = (((n + 1) / 9) * 9 + (n + 1) % 9) * 954437177 := congrArg (· * 954437177) hqr
        _ = ((n + 1) / 9) * (9 * 954437177) + ((n + 1) % 9) * 954437177 := by
            rw [Nat.add_mul, Nat.mul_assoc]
        _ = ((n + 1) / 9) * (8589934592 + 1) + ((n + 1) % 9) * 954437177 := by
            rw [show 9 * 954437177 = 8589934592 + 1 from by decide]
        _ = ((n + 1) / 9) * 8589934592 + ((n + 1) / 9 + ((n + 1) % 9) * 954437177) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hrem_pos : 1 ≤ (n + 1) / 9 + ((n + 1) % 9) * 954437177 := by
      by_cases hq0 : (n + 1) / 9 = 0
      · have h1 : (n + 1) % 9 ≥ 1 := by omega
        have h2 : ((n + 1) % 9) * 954437177 ≥ 1 * 954437177 := Nat.mul_le_mul_right _ h1
        omega
      · omega
    have hrem_lt : (n + 1) / 9 + ((n + 1) % 9) * 954437177 < 8589934592 := by
      have hq : (n + 1) / 9 ≤ 11111 := by omega
      have hr : (n + 1) % 9 ≤ 8 := by omega
      have hr9 : (n + 1) % 9 * 954437177 ≤ 8 * 954437177 := Nat.mul_le_mul_right _ hr
      have hsum : 11111 + 8 * 954437177 < 8589934592 := by decide
      exact Nat.lt_of_le_of_lt (Nat.add_le_add hq hr9) hsum
    rw [hneg, hndiv]
    have hcast : (-((((n + 1) / 9) * 8589934592 +
        ((n + 1) / 9 + ((n + 1) % 9) * 954437177) : Nat) : Int)) =
        -((((n + 1) / 9 : Nat) : Int) * 8589934592 +
          (((n + 1) / 9 + ((n + 1) % 9) * 954437177 : Nat) : Int)) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [hcast, int_div9_magic_neg _ _ (by omega) (by omega)]
    have ht : (Int.negSucc n).tdiv 9 = -(((n + 1) / 9 : Nat) : Int) := rfl
    rw [ht]; omega

private theorem int_bmod64_small {x : Int} (h1 : -1000000000000000 ≤ x) (h2 : x ≤ 1000000000000000) :
    x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le (by omega) (by omega)

private theorem int_bmod32_small {x : Int} (h1 : -1000000 ≤ x) (h2 : x ≤ 1000000) :
    x.bmod (2 ^ 32) = x :=
  Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_trunc32_ofInt (k : Int) :
    (BitVec.ofInt 64 k).truncate 32 = BitVec.ofInt 32 k := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 32 (BitVec.ofInt 64 k)).toNat = (BitVec.ofInt 32 k).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdiv : ((2 ^ 32 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := by decide
  have h1 : (k % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 32 =
      ((k % ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int)).toNat := by
    have hnn : 0 ≤ k % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg k (by decide)
    omega
  rw [h1, Int.emod_emod_of_dvd k hdiv]

private theorem bv32_prod9_and_rem (rp q : BitVec 32)
    (hlo : -100000 ≤ rp.toInt) (hhi : rp.toInt ≤ 100000)
    (htdiv : -20000 ≤ rp.toInt.tdiv 9 ∧ rp.toInt.tdiv 9 ≤ 20000)
    (hq : q.toInt = rp.toInt.tdiv 9) :
    q + (q <<< 3) = BitVec.ofInt 32 (9 * (rp.toInt.tdiv 9)) ∧
    rp - (q + (q <<< 3)) = BitVec.ofInt 32 (rp.toInt.tmod 9) := by
  have hprod : q + (q <<< 3) = BitVec.ofInt 32 (9 * (rp.toInt.tdiv 9)) := by
    apply BitVec.eq_of_toInt_eq
    have hsh3eq : q <<< 3 = q * 8#32 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul]
    have hsh3 : (q <<< 3).toInt = 8 * q.toInt := by
      rw [hsh3eq, BitVec.toInt_mul, show (8#32 : BitVec 32).toInt = 8 from by decide]
      rw [int_bmod32_small (by omega) (by omega)]; omega
    rw [BitVec.toInt_add, hsh3, hq, BitVec.toInt_ofInt]
    rw [int_bmod32_small (by omega) (by omega), int_bmod32_small (by omega) (by omega)]
    omega
  refine ⟨hprod, ?_⟩
  rw [hprod]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have hb9 : (9 * rp.toInt.tdiv 9).bmod (2 ^ 32) = 9 * rp.toInt.tdiv 9 :=
    int_bmod32_small (by omega) (by omega)
  have htmod : rp.toInt.tmod 9 = rp.toInt - 9 * (rp.toInt.tdiv 9) := by
    have h := Int.mul_tdiv_add_tmod rp.toInt 9
    omega
  rw [hb9, htmod, int_bmod32_small (by omega) (by omega)]

theorem bv32_div9_magic {rp : BitVec 32} (hlo : -100000 ≤ rp.toInt) (hhi : rp.toInt ≤ 100000) :
    let p : BitVec 64 := rp.signExtend 64 * (0x38e38e39#32 : BitVec 32).signExtend 64
    let q : BitVec 32 := (p.sshiftRight 33 + (p >>> 63)).truncate 32
    let prod : BitVec 32 := q + (q <<< 3)
    prod = BitVec.ofInt 32 (9 * (rp.toInt.tdiv 9)) ∧
    rp - prod = BitVec.ofInt 32 (rp.toInt.tmod 9) := by
  dsimp only
  have hm : ((0x38e38e39#32 : BitVec 32).signExtend 64).toInt = 954437177 := by decide
  have hrp : (rp.signExtend 64).toInt = rp.toInt := by
    rw [BitVec.toInt_signExtend_of_le (by omega)]
  generalize hpDef : rp.signExtend 64 * (0x38e38e39#32 : BitVec 32).signExtend 64 = p
  have hpInt : p.toInt = rp.toInt * 954437177 := by
    rw [← hpDef, BitVec.toInt_mul, hrp, hm]
    exact int_bmod64_small (by omega) (by omega)
  have hshr33 : (p.sshiftRight 33).toInt = p.toInt / 8589934592 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have hshr63 : (p >>> 63).toInt = if p.toInt < 0 then 1 else 0 := by
    have hmsb : p >>> 63 = if p.msb then 1#64 else 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow]
      have hp := p.isLt
      by_cases hb : 2 ^ 63 ≤ p.toNat <;> simp [hb] <;> omega
    rw [hmsb, BitVec.msb_eq_toInt]
    by_cases hneg : p.toInt < 0 <;> simp [hneg]
  have htdivBnd : -20000 ≤ rp.toInt.tdiv 9 ∧ rp.toInt.tdiv 9 ≤ 20000 := by
    cases hx : rp.toInt with
    | ofNat n =>
      rw [hx, Int.ofNat_eq_natCast] at hlo hhi
      have : (Int.ofNat n).tdiv 9 = ((n / 9 : Nat) : Int) := rfl
      rw [this]; omega
    | negSucc n =>
      rw [hx] at hlo hhi
      have : (Int.negSucc n).tdiv 9 = -(((n + 1) / 9 : Nat) : Int) := rfl
      rw [this]; omega
  have hqInt : (p.sshiftRight 33 + (p >>> 63)).toInt = rp.toInt.tdiv 9 := by
    rw [BitVec.toInt_add, hshr33, hshr63, hpInt, int_div9_magic hlo hhi]
    exact int_bmod64_small (by omega) (by omega)
  clear hpInt hshr33 hshr63 hpDef hm hrp
  have hq64eq : p.sshiftRight 33 + (p >>> 63) = BitVec.ofInt 64 (rp.toInt.tdiv 9) := by
    apply BitVec.eq_of_toInt_eq
    rw [hqInt, BitVec.toInt_ofInt, int_bmod64_small (by omega) (by omega)]
  have hq32 : ((p.sshiftRight 33 + (p >>> 63)).truncate 32).toInt = rp.toInt.tdiv 9 := by
    rw [hq64eq, bv64_trunc32_ofInt, BitVec.toInt_ofInt, int_bmod32_small (by omega) (by omega)]
  exact bv32_prod9_and_rem rp _ hlo hhi htdivBnd hq32

theorem decfloatP10s_props {i : Nat} (hi : i < 8) :
    decfloatP10s i ≠ 0#32 ∧
    10 ≤ (decfloatP10s i).toNat ∧ (decfloatP10s i).toNat ≤ 100000000 ∧
    (BitVec.sdiv 1000000000#32 (decfloatP10s i)).toNat * (decfloatP10s i).toNat = 1000000000 ∧
    (BitVec.sdiv 1000000000#32 (decfloatP10s i)).toNat ≥ 10 := by
  revert i hi; decide

theorem hexfloatArgsValid_emin_bounds {bits emin sign : BitVec 32}
    (h : HexfloatArgsValid bits emin sign) :
    -16494 ≤ emin.toInt ∧ emin.toInt ≤ -149 := by
  rcases h with ⟨⟨prec, hlt, _, hemin⟩, _⟩
  subst hemin
  have : prec = 0 ∨ prec = 1 ∨ prec = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-! ## 2. Stage 1 (`decfloatStripZeros`) & Stage 2 (`decfloatAlign9`) -/

theorem decfloatStripZeros_props (arr : List (BitVec 32)) :
    ∀ kP, 1 ≤ kP → arr.getD 0 0#32 ≠ 0#32 →
      1 ≤ decfloatStripZeros arr kP ∧
      decfloatStripZeros arr kP ≤ kP ∧
      arr.getD (decfloatStripZeros arr kP - 1) 0#32 ≠ 0#32
  | 0, hk, _ => by omega
  | k + 1, _, h0 => by
    unfold decfloatStripZeros
    by_cases hzk : arr.getD k 0#32 = 0#32
    · simp only [hzk, ↓reduceIte]
      have hk1 : 1 ≤ k := by
        by_cases hk0 : k = 0
        · subst hk0; exact absurd hzk h0
        · omega
      have ih := decfloatStripZeros_props arr k hk1 h0
      exact ⟨ih.1, by omega, ih.2.2⟩
    · simp only [hzk, ↓reduceIte]
      exact ⟨by omega, Nat.le_refl _, by simpa using hzk⟩

theorem decfloatAlign9Loop_props (p10 : BitVec 32) (z : Nat)
    (hp10_pos : 10 ≤ p10.toNat) (hp10_le : p10.toNat ≤ 100000000)
    (hmul_eq : (BitVec.sdiv 1000000000#32 p10).toNat * p10.toNat = 1000000000)
    (hmul_pos : (BitVec.sdiv 1000000000#32 p10).toNat ≥ 10)
    (hz : z ≤ 2045) :
    ∀ (steps : Nat) (arr : List (BitVec 32)) (idx a : Nat) (rp carry : BitVec 32),
      arr.length = 2048 →
      idx + steps = z →
      a ≤ idx →
      (a = 0 ∨ (a = 1 ∧ (a < idx ∨ carry ≠ 0#32))) →
      (∀ i < z, (arr.getD i 0#32).toNat < 1000000000) →
      carry.toNat ≤ 1000000000 - (BitVec.sdiv 1000000000#32 p10).toNat →
      (a = idx → (arr.getD idx 0#32 ≠ 0#32 ∧ steps ≥ 1) ∨ carry ≠ 0#32) →
      (a < idx → arr.getD a 0#32 ≠ 0#32) →
      let (arr', a', z', rp') := decfloatAlign9Loop arr p10 z steps idx a rp carry
      arr'.length = 2048 ∧
      a' ≤ 1 ∧ a' < z' ∧ z' ≤ z + 1 ∧
      arr'.getD a' 0#32 ≠ 0#32 ∧
      (∀ i, a' ≤ i → i < z' → (arr'.getD i 0#32).toNat < 1000000000) ∧
      (rp' = rp ∨ (a = 0 ∧ rp' = rp - 9#32)) := by
  intro steps
  induction steps with
  | zero =>
    intro arr idx a rp carry hlen hsum ha_le ha_st hlt hc hnz_eq hnz_lt
    rw [decfloatAlign9Loop.eq_1]
    have hidx : idx = z := by omega
    have ha1 : a ≤ 1 := by omega
    by_cases hc0 : carry = 0#32
    · simp only [hc0, ↓reduceIte]
      have halt : a < z := by
        by_cases hge : z ≤ a
        · have haeq : a = idx := by omega
          rcases hnz_eq haeq with ⟨_, h1⟩ | hcn
          · omega
          · exact absurd hc0 hcn
        · omega
      exact ⟨hlen, ha1, halt, by omega, hnz_lt (by omega), fun i _ hi => hlt i hi, Or.inl trivial⟩
    · simp only [hc0, ↓reduceIte]
      refine ⟨by simp [hlen], ha1, by omega, Nat.le_refl _, ?_, ?_, Or.inl trivial⟩
      · by_cases haz : a = z
        · subst haz; rw [getD_set_eq arr (by omega)]; exact hc0
        · rw [getD_set_ne arr (by omega)]; exact hnz_lt (by omega)
      · intro i _ hi
        by_cases hiz : i = z
        · subst hiz; rw [getD_set_eq arr (by omega)]; omega
        · rw [getD_set_ne arr (by omega)]; exact hlt i (by omega)
  | succ s ih =>
    intro arr idx a rp carry hlen hsum ha_le ha_st hlt hc hnz_eq hnz_lt
    let cur := arr.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let rem := cur - q * p10
    let nv := q + carry
    let arr' := arr.set idx nv
    let carry' := mul * rem
    have hmul_eq' : mul.toNat * p10.toNat = 1000000000 := hmul_eq
    have hmul_pos' : mul.toNat ≥ 10 := hmul_pos
    have hmul_le' : mul.toNat ≤ 1000000000 := by
      have := Nat.le_mul_of_pos_right mul.toNat (by omega : 0 < p10.toNat); omega
    have hc' : carry.toNat ≤ 1000000000 - mul.toNat := hc
    have hcur_lt : cur.toNat < 1000000000 := hlt idx (by omega)
    have hq_nat : q.toNat = cur.toNat / p10.toNat := by simp [q, BitVec.toNat_udiv]
    have hq_lt : q.toNat < mul.toNat := by
      have : cur.toNat < mul.toNat * p10.toNat := by omega
      have hdiv := (Nat.div_lt_iff_lt_mul (by omega : 0 < p10.toNat)).2 this
      omega
    have hnv_nat : nv.toNat = q.toNat + carry.toNat := by
      show (q + carry).toNat = q.toNat + carry.toNat
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hnv_lt : nv.toNat < 1000000000 := by omega
    have hrem_nat : rem.toNat = cur.toNat % p10.toNat := by
      have hmul_le : q.toNat * p10.toNat ≤ cur.toNat := by
        rw [hq_nat]; exact Nat.div_mul_le_self _ _
      have hqp : (q * p10).toNat = q.toNat * p10.toNat := by
        rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
      have hsub : (cur - q * p10).toNat = cur.toNat - (q * p10).toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      rw [show rem = cur - q * p10 from rfl, hsub, hqp, hq_nat]
      have hdm := Nat.div_add_mod cur.toNat p10.toNat
      have hmul_comm : cur.toNat / p10.toNat * p10.toNat = p10.toNat * (cur.toNat / p10.toNat) :=
        Nat.mul_comm _ _
      omega
    have hrem_lt : rem.toNat < p10.toNat := by
      rw [hrem_nat]; exact Nat.mod_lt _ (by omega)
    have hc'_nat : carry'.toNat = mul.toNat * rem.toNat := by
      rw [BitVec.toNat_mul]
      have h1 : mul.toNat * rem.toNat ≤ mul.toNat * (p10.toNat - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : mul.toNat * (p10.toNat - 1) = 1000000000 - mul.toNat := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul_eq']
      exact Nat.mod_eq_of_lt (by omega)
    have hc'_le : carry'.toNat ≤ 1000000000 - mul.toNat := by
      have h1 : mul.toNat * rem.toNat ≤ mul.toNat * (p10.toNat - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : mul.toNat * (p10.toNat - 1) = 1000000000 - mul.toNat := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmul_eq']
      omega
    have hlen' : arr'.length = 2048 := by simp [arr', hlen]
    have hlt' : ∀ i < z, (arr'.getD i 0#32).toNat < 1000000000 := by
      intro i hi
      by_cases hiidx : i = idx
      · subst hiidx; rw [getD_set_eq arr (by omega)]; exact hnv_lt
      · rw [getD_set_ne arr (by omega)]; exact hlt i hi
    by_cases hstep : nv = 0#32 ∧ idx = a
    · rcases hstep with ⟨hnv0, hidxa⟩
      have hnv0_nat : nv.toNat = 0 := by rw [hnv0]; rfl
      have hc0 : carry = 0#32 := by apply BitVec.eq_of_toNat_eq; simp; omega
      have ha0 : a = 0 := by
        rcases ha_st with h | ⟨_, h | h⟩
        · exact h
        · omega
        · exact absurd hc0 h
      have hcur_ne : cur ≠ 0#32 := by
        rcases hnz_eq hidxa.symm with ⟨h, _⟩ | h
        · exact h
        · exact absurd hc0 h
      have hrem_pos : rem.toNat ≠ 0 := by
        have hdm := Nat.div_add_mod cur.toNat p10.toNat
        have hcur_pos : cur.toNat ≠ 0 := fun h => hcur_ne (by apply BitVec.eq_of_toNat_eq; simpa using h)
        have hq0 : cur.toNat / p10.toNat = 0 := by omega
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      have hc'_ne : carry' ≠ 0#32 := by
        intro h
        have : carry'.toNat = 0 := by rw [h]; rfl
        have : mul.toNat * rem.toNat > 0 := Nat.mul_pos (by omega) (by omega)
        omega
      have hite : (if nv = 0#32 ∧ idx = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)) =
          (1, rp - 9#32) := by
        rw [ite_eq_left_iff.2 (fun h => absurd ⟨hnv0, hidxa⟩ h)]; congr 1; omega
      have hstepEq : decfloatAlign9Loop arr p10 z (s + 1) idx a rp carry =
          decfloatAlign9Loop arr' p10 z s (idx + 1) 1 (rp - 9#32) carry' := by
        rw [decfloatAlign9Loop.eq_2]; dsimp only; rw [hite]
      rw [hstepEq]
      have hrec := ih arr' (idx + 1) 1 (rp - 9#32) carry' hlen' (by omega) (by omega)
        (Or.inr ⟨rfl, Or.inr hc'_ne⟩) hlt' hc'_le (fun _ => Or.inr hc'_ne) (fun h => by omega)
      rcases hrec with ⟨hl, ha1', haz', hz', hnz', hlt_res, hrp_res⟩
      refine ⟨hl, ha1', haz', hz', hnz', hlt_res, ?_⟩
      rcases hrp_res with h1 | ⟨hbad, _⟩
      · exact Or.inr ⟨ha0, h1⟩
      · omega
    · have hite : (if nv = 0#32 ∧ idx = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)) = (a, rp) :=
        ite_eq_right_iff.2 (fun h => absurd h hstep)
      have hstepEq : decfloatAlign9Loop arr p10 z (s + 1) idx a rp carry =
          decfloatAlign9Loop arr' p10 z s (idx + 1) a rp carry' := by
        rw [decfloatAlign9Loop.eq_2]; dsimp only; rw [hite]
      rw [hstepEq]
      have ha_st' : a = 0 ∨ (a = 1 ∧ (a < idx + 1 ∨ carry' ≠ 0#32)) := by
        rcases ha_st with h | ⟨h1, _⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inl (by omega)⟩
      have hnz_lt' : a < idx + 1 → arr'.getD a 0#32 ≠ 0#32 := by
        intro _
        by_cases hia : idx = a
        · subst hia; rw [getD_set_eq arr (by omega)]
          intro h0; exact hstep ⟨h0, rfl⟩
        · rw [getD_set_ne arr (by omega)]; exact hnz_lt (by omega)
      exact ih arr' (idx + 1) a rp carry' hlen' (by omega) (by omega) ha_st'
        hlt' hc'_le (fun h => by omega) hnz_lt'

theorem decfloatAlign9_props {arr : List (BitVec 32)} {z : Nat} {rp32 : BitVec 32}
    (hlen : arr.length = 2048) (hz1 : 1 ≤ z) (hz2 : z ≤ 2045)
    (h0 : arr.getD 0 0#32 ≠ 0#32)
    (hlt : ∀ i < z, (arr.getD i 0#32).toNat < 1000000000)
    (hrplo : -16720 ≤ rp32.toInt) (hrphi : rp32.toInt ≤ 8247) :
    let (arrA, aA, zA, rpA) := decfloatAlign9 arr z rp32
    arrA.length = 2048 ∧
    aA ≤ 1 ∧ aA < zA ∧ zA ≤ 2046 ∧
    ringGet arrA aA ≠ 0#32 ∧
    (∀ k < ringLen aA zA, (ringGet arrA (aA + k)).toNat < 2 ^ 30) ∧
    rpA.toInt % 9 = 0 ∧ -16731 ≤ rpA.toInt ∧ rpA.toInt ≤ 8256 := by
  unfold decfloatAlign9
  dsimp only
  have htmod_range : -8 ≤ rp32.toInt.tmod 9 ∧ rp32.toInt.tmod 9 ≤ 8 ∧
      (rp32.toInt < 0 → rp32.toInt.tmod 9 ≤ 0) ∧
      (0 ≤ rp32.toInt → 0 ≤ rp32.toInt.tmod 9) ∧
      (rp32.toInt - rp32.toInt.tmod 9) % 9 = 0 := by
    have hdiv := Int.mul_tdiv_add_tmod rp32.toInt 9
    cases hx : rp32.toInt with
    | ofNat n =>
      have ht : (Int.ofNat n).tmod 9 = ((n % 9 : Nat) : Int) := rfl
      rw [hx] at hdiv; rw [ht, Int.ofNat_eq_natCast] at *; omega
    | negSucc n =>
      have ht : (Int.negSucc n).tmod 9 = -(((n + 1) % 9 : Nat) : Int) := rfl
      rw [hx] at hdiv; rw [ht]; omega
  by_cases hrem0 : rp32.toInt.tmod 9 = 0
  · simp only [hrem0, ↓reduceIte]
    refine ⟨hlen, Nat.zero_le _, by omega, by omega, ?_, ?_, by omega, by omega, by omega⟩
    · rw [ringGet_lt _ (by omega)]; exact h0
    · intro k hk
      have hk' : k < z := by unfold ringLen at hk; omega
      rw [Nat.zero_add, ringGet_lt _ (by omega)]
      have := hlt k hk'; omega
  · simp only [hrem0, ↓reduceIte]
    let rpm9 : Int := if rp32.toInt < 0 then rp32.toInt.tmod 9 + 9 else rp32.toInt.tmod 9
    have hrpm9 : 1 ≤ rpm9 ∧ rpm9 ≤ 8 ∧ (rp32.toInt - rpm9) % 9 = 0 := by
      dsimp only [rpm9]
      by_cases hneg : rp32.toInt < 0 <;> simp [hneg] <;> omega
    have hi8 : (8 - rpm9).toNat < 8 := by omega
    have hp := decfloatP10s_props hi8
    have hloop := decfloatAlign9Loop_props (decfloatP10s (8 - rpm9).toNat) z
      hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hz2 z arr 0 0 rp32 0#32
      hlen (by omega) (Nat.le_refl _) (Or.inl rfl) hlt (by simp)
      (fun _ => Or.inl ⟨h0, hz1⟩) (fun h => by omega)
    generalize hres : decfloatAlign9Loop arr (decfloatP10s (8 - rpm9).toNat) z z 0 0 rp32 0#32 = res
    rw [hres] at hloop
    rcases res with ⟨arr', a', z', rp'⟩
    rcases hloop with ⟨hl, ha1, haz, hz', hnz, hlt', hrp'⟩
    dsimp only
    have hrp'_int : (rp' + BitVec.ofInt 32 (9 - rpm9)).toInt =
        (if rp' = rp32 then rp32.toInt else rp32.toInt - 9) + (9 - rpm9) := by
      have h9m : (BitVec.ofInt 32 (9 - rpm9)).toInt = 9 - rpm9 := by
        rw [BitVec.toInt_ofInt, int_bmod32_small (by omega) (by omega)]
      rcases hrp' with rfl | ⟨_, rfl⟩
      · simp only [↓reduceIte]
        rw [BitVec.toInt_add, h9m, int_bmod32_small (by omega) (by omega)]
      · have hne : rp32 - 9#32 ≠ rp32 := by
          intro h; have := congrArg BitVec.toInt h
          rw [BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
              int_bmod32_small (by omega) (by omega)] at this; omega
        simp only [hne, ↓reduceIte]
        have hsub : (rp32 - 9#32).toInt = rp32.toInt - 9 := by
          rw [BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
              int_bmod32_small (by omega) (by omega)]
        rw [BitVec.toInt_add, hsub, h9m, int_bmod32_small (by omega) (by omega)]
    refine ⟨hl, ha1, haz, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ringGet_lt _ (by omega)]; exact hnz
    · intro k hk
      have hrl : ringLen a' z' = z' - a' := by unfold ringLen; omega
      have hlt_k : a' + k < z' := by omega
      rw [ringGet_lt _ (by omega)]
      have := hlt' (a' + k) (by omega) hlt_k; omega
    · rw [hrp'_int]; split <;> omega
    · rw [hrp'_int]; split <;> omega
    · rw [hrp'_int]; split <;> omega

/-! ## 3. Stage 3 (`decfloatShiftLeftOnce` / `decfloatShiftLeftFuel`) -/

@[expose] def shiftLeftMeasure (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Nat :=
  if 36 < rp.toInt then 0
  else 2 * ((36 - rp.toInt) / 9).toNat + (if (ringGet arr a).toNat < 2 then 2 else 1)

@[expose] def LeftInv (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32) : Prop :=
  arr.length = 2048 ∧ a < 2048 ∧ z < 2048 ∧ a ≠ z ∧
  ringGet arr a ≠ 0#32 ∧
  (∀ k < ringLen a z, (ringGet arr (a + k)).toNat < 2 ^ 30) ∧
  ((2 ≤ a ∧ a ≤ z ∧ z ≤ 2047) → arr.getD 2047 0#32 = 0#32) ∧
  rp.toInt % 9 = 0 ∧ -16731 ≤ rp.toInt ∧ rp.toInt ≤ 8256 ∧
  (2 ≤ a → rp.toInt ≤ 45) ∧
  -29 * (3730 - (shiftLeftMeasure arr a rp : Int)) ≤ e2.toInt ∧ e2.toInt ≤ 0

theorem decfloatMul29Step_props {x carry : BitVec 32}
    (hx : x.toNat < 2 ^ 30) (hc : carry.toNat < 1000000000) :
    let (r, q) := decfloatMul29Step x carry
    r.toNat < 2 ^ 30 ∧ q.toNat < 1000000000 ∧
    (x ≠ 0#32 → r ≠ 0#32 ∨ q ≠ 0#32) ∧
    (x.toNat ≥ 2 → q ≠ 0#32) ∧
    (x.toNat = 1 → q = 0#32 → r.toNat ≥ 2) := by
  unfold decfloatMul29Step
  dsimp only
  generalize htmpDef : (BitVec.zeroExtend 64 x <<< 29) + BitVec.zeroExtend 64 carry = tmp
  have htmp_nat : tmp.toNat = x.toNat * 536870912 + carry.toNat := by
    rw [← htmpDef, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hx64 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
    have hc64 : carry.toNat % 2 ^ 64 = carry.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hx64, hc64, Nat.shiftLeft_eq]
    have hsh : x.toNat * 2 ^ 29 < 2 ^ 64 := by
      have : x.toNat * 2 ^ 29 < 2 ^ 30 * 2 ^ 29 := Nat.mul_lt_mul_of_pos_right hx (by decide)
      exact Nat.lt_trans this (by decide)
    rw [Nat.mod_eq_of_lt hsh]
    have hsum : x.toNat * 536870912 + carry.toNat < 2 ^ 64 := by
      have h1 : x.toNat * 536870912 < 2 ^ 30 * 536870912 := Nat.mul_lt_mul_of_pos_right hx (by decide)
      have h2 : 2 ^ 30 * 536870912 + 1000000000 < 2 ^ 64 := by decide
      exact Nat.lt_trans (Nat.add_lt_add h1 hc) h2
    exact Nat.mod_eq_of_lt hsum
  by_cases hle : tmp ≤ 1000000000#64
  · simp only [hle, ↓reduceIte]
    have htle : tmp.toNat ≤ 1000000000 := by
      rw [BitVec.le_def] at hle; simpa using hle
    have htr : (BitVec.truncate 32 tmp).toNat = tmp.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by decide, ?_, ?_, ?_⟩
    · intro hne
      left; intro h0
      have : tmp.toNat = 0 := by rw [← htr, h0]; rfl
      have hxpos : x.toNat ≥ 1 := by
        have : x.toNat ≠ 0 := fun h => hne (by apply BitVec.eq_of_toNat_eq; simpa using h)
        omega
      omega
    · intro hx2; exfalso; omega
    · intro hx1 _; omega
  · simp only [hle, ↓reduceIte]
    have htgt : 1000000000 < tmp.toNat := by
      rw [BitVec.le_def] at hle; simp only [BitVec.toNat_ofNat] at hle; omega
    have hq_lt : tmp.toNat / 1000000000 < 1000000000 := by
      have h1 : tmp.toNat < 1000000000 * 1000000000 := by
        have hb1 : x.toNat * 536870912 < 2 ^ 30 * 536870912 := Nat.mul_lt_mul_of_pos_right hx (by decide)
        have hb2 : 2 ^ 30 * 536870912 + 1000000000 < 1000000000 * 1000000000 := by decide
        omega
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 h1
    have hq_nat : (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).toNat =
        tmp.toNat / 1000000000 := by
      show (BitVec.setWidth 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).toNat = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : tmp.toNat / 1000000000 < 2 ^ 64 := Nat.lt_trans hq_lt (by decide)
      have h2 : tmp.toNat / 1000000000 < 2 ^ 32 := Nat.lt_trans hq_lt (by decide)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have hq_pos : 1 ≤ tmp.toNat / 1000000000 := by
      exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    have hq_ne : BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h; rw [hq_nat] at this; simp at this; omega
    have hmod_lt : tmp.toNat % 1000000000 < 1000000000 := Nat.mod_lt _ (by decide)
    have hr_nat : (BitVec.truncate 32 tmp -
        BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).toNat =
        tmp.toNat % 1000000000 := by
      have hdm : tmp.toNat = (tmp.toNat / 1000000000) * 1000000000 + tmp.toNat % 1000000000 := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod tmp.toNat 1000000000).symm
      have heq : BitVec.truncate 32 tmp =
          BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32 +
          BitVec.ofNat 32 (tmp.toNat % 1000000000) := by
        apply BitVec.eq_of_toNat_eq
        show (BitVec.setWidth 32 tmp).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, hq_nat,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by decide : 1000000000 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : tmp.toNat % 1000000000 < 2 ^ 32),
            Nat.mod_add_mod]
        exact congrArg (· % 2 ^ 32) hdm
      have hsub : BitVec.truncate 32 tmp -
          BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32 =
          BitVec.ofNat 32 (tmp.toNat % 1000000000) := by
        rw [heq]; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, fun _ => Or.inr hq_ne, fun _ => hq_ne, fun _ h0 => absurd h0 hq_ne⟩

theorem decfloatShiftLeftInner_props (a : Nat) (ha : a < 2048) :
    ∀ (steps : Nat) (arr : List (BitVec 32)) (z cur : Nat) (carry : BitVec 32),
      arr.length = 2048 →
      z < 2048 → cur < 2048 → a ≠ z →
      1 ≤ steps → steps ≤ ringLen a z →
      cur = (a + steps - 1) % 2048 →
      carry.toNat < 1000000000 →
      (∀ k < ringLen a z, (ringGet arr (a + k)).toNat < 2 ^ 30) →
      ((2 ≤ a ∧ a ≤ z ∧ z ≤ 2047) → arr.getD 2047 0#32 = 0#32) →
      let (arr1, z1, carry1) := decfloatShiftLeftInner arr a z steps cur carry
      arr1.length = 2048 ∧ z1 < 2048 ∧ a ≠ z1 ∧
      carry1.toNat < 1000000000 ∧
      (∀ k < ringLen a z1, (ringGet arr1 (a + k)).toNat < 2 ^ 30) ∧
      ((2 ≤ a ∧ a ≤ z1 ∧ z1 ≤ 2047) → arr1.getD 2047 0#32 = 0#32) ∧
      (ringGet arr a ≠ 0#32 → ringGet arr1 a ≠ 0#32 ∨ carry1 ≠ 0#32) ∧
      ((ringGet arr a).toNat ≥ 2 → carry1 ≠ 0#32) ∧
      ((ringGet arr a).toNat = 1 → carry1 = 0#32 → (ringGet arr1 a).toNat ≥ 2) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ s ih =>
    intro arr z cur carry hlen hz hcur haz _ hle hcurEq hc hlt h2047
    have hcur_lt : (ringGet arr cur).toNat < 2 ^ 30 := by
      have h1 := hlt s (by omega)
      have hmod : cur % 2048 = (a + s) % 2048 := by rw [hcurEq]; omega
      unfold ringGet at h1 ⊢
      rw [hmod]; exact h1
    have hmul := decfloatMul29Step_props hcur_lt hc
    generalize hstepDef : decfloatMul29Step (ringGet arr cur) carry = stepRes
    rw [hstepDef] at hmul
    rcases stepRes with ⟨nv, carry'⟩
    dsimp only at hmul
    let arr' := ringSet arr cur nv
    have hlen' : arr'.length = 2048 := by simp [arr', ringSet_length, hlen]
    have hlt' : ∀ k < ringLen a z, (ringGet arr' (a + k)).toNat < 2 ^ 30 := by
      intro k hk
      by_cases heq : cur % 2048 = (a + k) % 2048
      · rw [ringGet_ringSet_eq arr hlen cur (a + k) nv heq]; exact hmul.1
      · rw [ringGet_ringSet_ne arr cur (a + k) nv heq]; exact hlt k hk
    by_cases hs0 : s = 0
    · subst hs0
      have hcur_a : cur = a := by
        rw [hcurEq]; simp only [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt ha
      have hstepEq : decfloatShiftLeftInner arr a z 1 cur carry = (arr', z, carry') := by
        rw [decfloatShiftLeftInner.eq_2, hstepDef]; dsimp only
        have hfalse : ¬ (cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a) := fun h => h.2.2 hcur_a
        rw [ite_eq_right_iff.2 (fun h => absurd h hfalse),
            ite_eq_left_iff.2 (fun h => absurd hcur_a h)]
      rw [hstepEq]
      refine ⟨hlen', hz, haz, hmul.2.1, hlt', ?_, ?_, ?_, ?_⟩
      · intro hcond
        have hcur_ne2047 : cur ≠ 2047 := by omega
        rw [show arr'.getD 2047 0#32 = ringGet arr' 2047 from (ringGet_lt _ (by omega)).symm,
            ringGet_ringSet_ne arr cur 2047 nv (by omega), ringGet_lt _ (by omega)]
        exact h2047 hcond
      · rw [← hcur_a]
        rw [ringGet_ringSet_eq arr hlen cur cur nv rfl]
        exact hmul.2.2.1
      · rw [← hcur_a]; exact hmul.2.2.2.1
      · rw [← hcur_a]
        rw [ringGet_ringSet_eq arr hlen cur cur nv rfl]
        exact hmul.2.2.2.2
    · have hs_pos : 1 ≤ s := by omega
      have hcur_ne_a : cur ≠ a := by
        have hrl : ringLen a z ≤ 2047 := by unfold ringLen; omega
        rw [hcurEq]; omega
      let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
      have hstepEq : decfloatShiftLeftInner arr a z (s + 1) cur carry =
          decfloatShiftLeftInner arr' a z' s ((cur + 2047) % 2048) carry' := by
        rw [decfloatShiftLeftInner.eq_2, hstepDef]; dsimp only
        rw [ite_eq_right_iff.2 (fun h => absurd h hcur_ne_a)]
      rw [hstepEq]
      have hz'_lt : z' < 2048 := by
        dsimp only [z']; split <;> omega
      have haz' : a ≠ z' := by
        dsimp only [z']; split
        · intro heq; exact hcur_ne_a heq.symm
        · exact haz
      have hle' : s ≤ ringLen a z' := by
        dsimp only [z']; split
        · rename_i hcnd
          unfold ringLen at hle ⊢; omega
        · omega
      have hlt_z' : ∀ k < ringLen a z', (ringGet arr' (a + k)).toNat < 2 ^ 30 := by
        intro k hk
        apply hlt' k
        dsimp only [z'] at hk
        split at hk
        · unfold ringLen at hk hle ⊢; omega
        · exact hk
      have h2047' : (2 ≤ a ∧ a ≤ z' ∧ z' ≤ 2047) → arr'.getD 2047 0#32 = 0#32 := by
        intro hcond
        dsimp only [z'] at hcond
        by_cases hsh : cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a
        · rw [ite_eq_left_iff.2 (fun h => absurd hsh h)] at hcond
          by_cases hc2047 : cur = 2047
          · rw [show arr'.getD 2047 0#32 = ringGet arr' 2047 from (ringGet_lt _ (by omega)).symm,
                ringGet_ringSet_eq arr hlen cur 2047 nv (by omega)]
            exact hsh.2.1
          · have hz_ge : a ≤ z ∧ z ≤ 2047 := by omega
            rw [show arr'.getD 2047 0#32 = ringGet arr' 2047 from (ringGet_lt _ (by omega)).symm,
                ringGet_ringSet_ne arr cur 2047 nv (by omega), ringGet_lt _ (by omega)]
            exact h2047 ⟨hcond.1, hz_ge.1, hz_ge.2⟩
        · rw [ite_eq_right_iff.2 (fun h => absurd h hsh)] at hcond
          have hc_ne2047 : cur ≠ 2047 := by
            unfold ringLen at hle; omega
          rw [show arr'.getD 2047 0#32 = ringGet arr' 2047 from (ringGet_lt _ (by omega)).symm,
              ringGet_ringSet_ne arr cur 2047 nv (by omega), ringGet_lt _ (by omega)]
          exact h2047 hcond
      have hprevEq : (cur + 2047) % 2048 = (a + s - 1) % 2048 := by
        rw [hcurEq]; omega
      have hgeta : ringGet arr' a = ringGet arr a :=
        ringGet_ringSet_ne arr cur a nv (by omega)
      have hmodlt : (cur + 2047) % 2048 < 2048 := Nat.mod_lt (cur + 2047) (by omega)
      generalize hz'Def : z' = zNext
      rw [hz'Def] at hz'_lt haz' hle' hlt_z' h2047'
      have hrec := ih arr' zNext ((cur + 2047) % 2048) carry' hlen' hz'_lt hmodlt
        haz' hs_pos hle' hprevEq hmul.2.1 hlt_z' h2047'
      rw [hgeta] at hrec
      exact hrec

theorem decfloatShiftLeftOnce_pres {arr : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (hInv : LeftInv arr a z rp e2) (hNeed : decfloatNeedShiftLeft arr a rp = true) :
    let (arr', a', z', rp', e2') := decfloatShiftLeftOnce arr a z rp e2
    LeftInv arr' a' z' rp' e2' ∧ shiftLeftMeasure arr' a' rp' < shiftLeftMeasure arr a rp := by
  rcases hInv with ⟨hlen, ha, hz, haz, hnz, hlt, h2047, hrpmod, hrplo, hrphi, ha2rp, he2lo, he2hi⟩
  have hrp_le36 : rp.toInt ≤ 36 := by
    unfold decfloatNeedShiftLeft at hNeed
    by_cases h1 : rp.toInt < 36
    · omega
    · simp only [decide_eq_false h1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hNeed
      rw [hNeed.1]; decide
  have hrl_pos : 1 ≤ ringLen a z := by unfold ringLen; omega
  have hstart : (z + 2047) % 2048 = (a + ringLen a z - 1) % 2048 := by unfold ringLen; omega
  have hinner := decfloatShiftLeftInner_props a ha (ringLen a z) arr z ((z + 2047) % 2048) 0#32
    hlen hz (Nat.mod_lt _ (by decide)) haz hrl_pos (Nat.le_refl _) hstart (by decide) hlt h2047
  unfold decfloatShiftLeftOnce
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hz]
  have hrl_simp : (z + 2048 - a) % 2048 = ringLen a z := by unfold ringLen; rw [Nat.mod_eq_of_lt ha]
  rw [← hrl_simp] at hinner
  generalize hres : decfloatShiftLeftInner arr a z ((z + 2048 - a) % 2048) ((z + 2047) % 2048) 0#32 = res
  rw [hres] at hinner
  rcases res with ⟨arr1, z1, carry⟩
  rcases hinner with ⟨hlen1, hz1, haz1, hc1, hlt1, h2047_1, hnz1, hge2, heq1⟩
  have he2'_int : (e2 - 29#32).toInt = e2.toInt - 29 := by
    have hm_le : shiftLeftMeasure arr a rp ≤ 3728 := by
      unfold shiftLeftMeasure
      by_cases h36 : 36 < rp.toInt
      · simp only [h36, ↓reduceIte]; omega
      · simp only [h36, ↓reduceIte]
        by_cases h2 : (ringGet arr a).toNat < 2 <;> simp only [h2, ↓reduceIte] <;> omega
    rw [BitVec.toInt_sub, show (29#32 : BitVec 32).toInt = 29 from by decide,
        int_bmod32_small (by omega) (by omega)]
  dsimp only
  by_cases hc0 : carry = 0#32
  · simp only [hc0, ↓reduceIte]
    have hnz' : ringGet arr1 a ≠ 0#32 := by
      rcases hnz1 hnz with h | h; exact h; exact absurd hc0 h
    have hx_lt2 : (ringGet arr a).toNat < 2 := by
      by_cases h2 : 2 ≤ (ringGet arr a).toNat
      · exact absurd hc0 (hge2 h2)
      · omega
    have hx_eq1 : (ringGet arr a).toNat = 1 := by
      have : (ringGet arr a).toNat ≠ 0 := fun h => hnz (by apply BitVec.eq_of_toNat_eq; simpa using h)
      omega
    have hx'_ge2 : (ringGet arr1 a).toNat ≥ 2 := heq1 hx_eq1 hc0
    have hmeas : shiftLeftMeasure arr1 a rp < shiftLeftMeasure arr a rp := by
      unfold shiftLeftMeasure
      have hnotgt : ¬ (36 < rp.toInt) := by omega
      simp only [hnotgt, ↓reduceIte, hx_lt2, show ¬ ((ringGet arr1 a).toNat < 2) from by omega]
      omega
    exact ⟨⟨hlen1, ha, hz1, haz1, hnz', hlt1, h2047_1, hrpmod, hrplo, hrphi, ha2rp,
            by omega, by omega⟩, hmeas⟩
  · simp only [hc0, ↓reduceIte]
    have hrp'_int : (rp + 9#32).toInt = rp.toInt + 9 := by
      rw [BitVec.toInt_add, show (9#32 : BitVec 32).toInt = 9 from by decide,
          int_bmod32_small (by omega) (by omega)]
    have hmeas_any : ∀ (arrX : List (BitVec 32)) (aX : Nat),
        shiftLeftMeasure arrX aX (rp + 9#32) < shiftLeftMeasure arr a rp := by
      intro arrX aX
      unfold shiftLeftMeasure
      have hnotgt : ¬ (36 < rp.toInt) := by omega
      simp only [hnotgt, ↓reduceIte]
      by_cases hgt' : 36 < (rp + 9#32).toInt
      · simp only [hgt', ↓reduceIte]
        by_cases h2 : (ringGet arr a).toNat < 2 <;> simp only [h2, ↓reduceIte] <;> omega
      · simp only [hgt', ↓reduceIte]
        have hgap : ((36 - (rp + 9#32).toInt) / 9).toNat + 1 = ((36 - rp.toInt) / 9).toNat := by omega
        by_cases h2a : (ringGet arrX aX).toNat < 2 <;> by_cases h2b : (ringGet arr a).toNat < 2 <;>
          simp only [h2a, h2b, ↓reduceIte] <;> omega
    by_cases hfull : z1 = (a + 2047) % 2048
    · rw [ite_eq_left_iff.2 (fun h => absurd hfull h)]
      dsimp only
      let a' := (a + 2047) % 2048
      let prev := (z1 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
      let arr3 := ringSet arr2 a' carry
      have hlen3 : arr3.length = 2048 := by simp [arr3, arr2, ringSet_length, hlen1]
      have ha'_lt : a' < 2048 := Nat.mod_lt (a + 2047) (by omega)
      have hp_lt : prev < 2048 := Nat.mod_lt (z1 + 2047) (by omega)
      have hap_ne : a' ≠ prev := by dsimp only [a', prev]; omega
      have hget_a' : ringGet arr3 a' = carry :=
        ringGet_ringSet_eq arr2 (by simp [arr2, ringSet_length, hlen1]) a' a' carry rfl
      have hlt3 : ∀ k < ringLen a' prev, (ringGet arr3 (a' + k)).toNat < 2 ^ 30 := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.add_zero, hget_a']; omega
        · have hne_a' : a' % 2048 ≠ (a' + k) % 2048 := by unfold ringLen at hk; omega
          rw [ringGet_ringSet_ne arr2 a' (a' + k) carry hne_a']
          by_cases hp2 : prev2 % 2048 = (a' + k) % 2048
          · rw [ringGet_ringSet_eq arr1 hlen1 prev2 (a' + k) _ hp2]
            have hrl1 : ringLen a z1 = 2047 := by unfold ringLen; omega
            have h1 := hlt1 2045 (by omega)
            have h2 := hlt1 2046 (by omega)
            have hm1 : prev2 % 2048 = (a + 2045) % 2048 := by dsimp only [prev2, prev]; omega
            have hm2 : prev % 2048 = (a + 2046) % 2048 := by dsimp only [prev]; omega
            have hg1 : ringGet arr1 prev2 = ringGet arr1 (a + 2045) := by unfold ringGet; rw [hm1]
            have hg2 : ringGet arr1 prev = ringGet arr1 (a + 2046) := by unfold ringGet; rw [hm2]
            rw [hg1, hg2]; exact bv32_or_lt_pow30 h1 h2
          · rw [ringGet_ringSet_ne arr1 prev2 (a' + k) _ hp2]
            have hk1 : k - 1 < ringLen a z1 := by unfold ringLen at hk ⊢; omega
            have h1 := hlt1 (k - 1) hk1
            have hm : (a' + k) % 2048 = (a + (k - 1)) % 2048 := by dsimp only [a']; omega
            have hg : ringGet arr1 (a' + k) = ringGet arr1 (a + (k - 1)) := by unfold ringGet; rw [hm]
            rw [hg]; exact h1
      have h2047_3 : (2 ≤ a' ∧ a' ≤ prev ∧ prev ≤ 2047) → arr3.getD 2047 0#32 = 0#32 := by
        intro hc; dsimp only [a', prev] at hc; omega
      have hm3 := hmeas_any arr3 a'
      dsimp only [arr3, arr2, prev2, prev, a'] at hm3
      exact ⟨⟨hlen3, ha'_lt, hp_lt, hap_ne, by rw [hget_a']; exact hc0, hlt3, h2047_3,
              by omega, by omega, by omega, fun _ => by omega, by omega, by omega⟩, hm3⟩
    · simp only [hfull, ↓reduceIte]
      let a' := (a + 2047) % 2048
      let arr2 := ringSet arr1 a' carry
      have hlen2 : arr2.length = 2048 := by simp [arr2, ringSet_length, hlen1]
      have ha'_lt : a' < 2048 := Nat.mod_lt (a + 2047) (by omega)
      have haz' : a' ≠ z1 := fun h => hfull h.symm
      have hget_a' : ringGet arr2 a' = carry := ringGet_ringSet_eq arr1 hlen1 a' a' carry rfl
      have hlt2 : ∀ k < ringLen a' z1, (ringGet arr2 (a' + k)).toNat < 2 ^ 30 := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.add_zero, hget_a']; omega
        · have hne_a' : a' % 2048 ≠ (a' + k) % 2048 := by unfold ringLen at hk; omega
          rw [ringGet_ringSet_ne arr1 a' (a' + k) carry hne_a']
          have hk1 : k - 1 < ringLen a z1 := by unfold ringLen at hk ⊢; omega
          have h1 := hlt1 (k - 1) hk1
          have hm : (a' + k) % 2048 = (a + (k - 1)) % 2048 := by dsimp only [a']; omega
          have hg : ringGet arr1 (a' + k) = ringGet arr1 (a + (k - 1)) := by unfold ringGet; rw [hm]
          rw [hg]; exact h1
      have h2047_2 : (2 ≤ a' ∧ a' ≤ z1 ∧ z1 ≤ 2047) → arr2.getD 2047 0#32 = 0#32 := by
        intro hc
        have ha'_lt2047 : a' < 2047 := by omega
        have ha_eq : a = a' + 1 := by dsimp only [a'] at ha'_lt2047 ⊢; omega
        rw [show arr2.getD 2047 0#32 = ringGet arr2 2047 from (ringGet_lt _ (by omega)).symm,
            ringGet_ringSet_ne arr1 a' 2047 carry (by omega), ringGet_lt _ (by omega)]
        exact h2047_1 ⟨by omega, by omega, hc.2.2⟩
      have hm2 := hmeas_any arr2 a'
      dsimp only [arr2, a'] at hm2
      exact ⟨⟨hlen2, ha'_lt, hz1, haz', by rw [hget_a']; exact hc0, hlt2, h2047_2,
              by omega, by omega, by omega, fun _ => by omega, by omega, by omega⟩, hm2⟩

theorem decfloatShiftLeftFuel_props :
    ∀ (fuel : Nat) (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      LeftInv arr a z rp e2 →
      shiftLeftMeasure arr a rp ≤ fuel →
      let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arr a z rp e2 fuel
      LeftInv arrL aL zL rpL e2L ∧ decfloatNeedShiftLeft arrL aL rpL = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro arr a z rp e2 hInv hle
    rw [decfloatShiftLeftFuel.eq_1]
    refine ⟨hInv, ?_⟩
    unfold shiftLeftMeasure at hle
    have hgt : 36 < rp.toInt := by
      by_cases h : 36 < rp.toInt
      · exact h
      · simp only [h, ↓reduceIte] at hle
        by_cases h2 : (ringGet arr a).toNat < 2 <;> simp only [h2, ↓reduceIte] at hle <;> omega
    unfold decfloatNeedShiftLeft
    have h1 : ¬ (rp.toInt < 36) := by omega
    have h2 : ¬ (rp = 36#32) := by
      intro h; subst h; exact absurd hgt (by decide)
    simp [h1, h2]
  | succ f ih =>
    intro arr a z rp e2 hInv hle
    rw [decfloatShiftLeftFuel.eq_2]
    by_cases hneed : decfloatNeedShiftLeft arr a rp = true
    · simp only [hneed, ↓reduceIte]
      have hstep := decfloatShiftLeftOnce_pres hInv hneed
      generalize hres : decfloatShiftLeftOnce arr a z rp e2 = res
      rw [hres] at hstep
      rcases res with ⟨arr', a', z', rp', e2'⟩
      exact ih arr' a' z' rp' e2' hstep.1 (by omega)
    · simp only [hneed]
      exact ⟨hInv, Bool.eq_false_iff.2 hneed⟩

theorem decfloatShiftLeftFuel_ge {fuel1 fuel2 : Nat} {arr : List (BitVec 32)} {a z : Nat}
    {rp e2 : BitVec 32} (hInv : LeftInv arr a z rp e2)
    (h1 : shiftLeftMeasure arr a rp ≤ fuel1) (h2 : shiftLeftMeasure arr a rp ≤ fuel2) :
    decfloatShiftLeftFuel arr a z rp e2 fuel1 = decfloatShiftLeftFuel arr a z rp e2 fuel2 := by
  induction fuel1 generalizing fuel2 arr a z rp e2 with
  | zero =>
    have hdone := (decfloatShiftLeftFuel_props 0 arr a z rp e2 hInv h1).2
    rw [decfloatShiftLeftFuel.eq_1]
    cases fuel2 with
    | zero => rfl
    | succ f2 => rw [decfloatShiftLeftFuel.eq_2]; simp [hdone]
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hdone := (decfloatShiftLeftFuel_props 0 arr a z rp e2 hInv h2).2
      rw [decfloatShiftLeftFuel.eq_2, decfloatShiftLeftFuel.eq_1]; simp [hdone]
    | succ f2 =>
      rw [decfloatShiftLeftFuel.eq_2, decfloatShiftLeftFuel.eq_2]
      by_cases hneed : decfloatNeedShiftLeft arr a rp = true
      · simp only [hneed, ↓reduceIte]
        have hstep := decfloatShiftLeftOnce_pres hInv hneed
        generalize hres : decfloatShiftLeftOnce arr a z rp e2 = res
        rw [hres] at hstep
        rcases res with ⟨arr', a', z', rp', e2'⟩
        dsimp only at hstep ⊢
        exact ih hstep.1 (by omega) (by omega)
      · simp only [hneed]; rfl

/-! ## 4. Stage 4 (`decfloatShiftRightOnce` / `decfloatShiftRightFuel`) -/

@[expose] def sub9Rank (x : Nat) : Nat :=
  if x < 512 then 0 else if x < 512 * 512 then 1 else if x < 512 * 512 * 512 then 2 else 3

@[expose] def shiftRightMeasure (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Nat :=
  let x0 := (ringGet arr a).toNat
  if 45 < rp.toInt then
    62 + 4 * ((rp.toInt - 54) / 9).toNat + sub9Rank x0
  else if rp.toInt = 45 then
    31 + Nat.log2 x0
  else
    Nat.log2 x0

@[expose] def RightInv (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32) : Prop :=
  arr.length = 2048 ∧ a < 2048 ∧ z < 2048 ∧ a ≠ z ∧
  ringGet arr a ≠ 0#32 ∧
  (∀ k < ringLen a z, (ringGet arr (a + k)).toNat < 2 ^ 30) ∧
  ((1024 ≤ a + ((rp.toInt - 36) / 9).toNat ∧ a ≤ z ∧ z ≤ 2047) → arr.getD 2047 0#32 = 0#32) ∧
  rp.toInt % 9 = 0 ∧ 36 ≤ rp.toInt ∧ rp.toInt ≤ 8256 ∧
  -120000 ≤ e2.toInt ∧ e2.toInt + 9 * (shiftRightMeasure arr a rp : Int) ≤ 40000

theorem leftInv_to_rightInv {arr : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (hL : LeftInv arr a z rp e2) (hDone : decfloatNeedShiftLeft arr a rp = false) :
    RightInv arr a z rp e2 := by
  rcases hL with ⟨hlen, ha, hz, haz, hnz, hlt, h2047, hrpmod, hrplo, hrphi, ha2rp, he2lo, he2hi⟩
  have hrp36 : 36 ≤ rp.toInt := by
    unfold decfloatNeedShiftLeft at hDone
    by_cases hlt36 : rp.toInt < 36
    · simp [hlt36] at hDone
    · omega
  have hrm : shiftRightMeasure arr a rp ≤ 3710 := by
    have hx0 : (ringGet arr a).toNat < 2 ^ 30 := by
      have := hlt 0 (by unfold ringLen; omega); simpa using this
    have hlog : Nat.log2 (ringGet arr a).toNat ≤ 29 := by
      by_cases h0 : (ringGet arr a).toNat = 0
      · simp [h0]
      · have hlt30 : Nat.log2 (ringGet arr a).toNat < 30 := (Nat.log2_lt h0).2 hx0
        omega
    have hsr : sub9Rank (ringGet arr a).toNat ≤ 3 := by
      unfold sub9Rank; by_cases h1 : (ringGet arr a).toNat < 512 <;> simp [h1]
      by_cases h2 : (ringGet arr a).toNat < 512 * 512 <;> simp [h2]
      by_cases h3 : (ringGet arr a).toNat < 512 * 512 * 512 <;> simp [h3]
    unfold shiftRightMeasure
    by_cases h45 : 45 < rp.toInt
    · simp only [h45, ↓reduceIte]; omega
    · simp only [h45, ↓reduceIte]
      by_cases heq45 : rp.toInt = 45 <;> simp only [heq45, ↓reduceIte] <;> omega
  have hlm : shiftLeftMeasure arr a rp ≤ 3728 := by
    unfold shiftLeftMeasure
    by_cases h36 : 36 < rp.toInt
    · simp only [h36, ↓reduceIte]; omega
    · simp only [h36, ↓reduceIte]
      by_cases h2 : (ringGet arr a).toNat < 2 <;> simp only [h2, ↓reduceIte] <;> omega
  refine ⟨hlen, ha, hz, haz, hnz, hlt, ?_, hrpmod, hrp36, hrphi, by omega, by omega⟩
  intro ⟨hbig, hazle, hzle⟩
  by_cases ha2 : 2 ≤ a
  · exact h2047 ⟨ha2, hazle, hzle⟩
  · omega

theorem decfloatShiftRightInner_props (z : Nat) (hz : z < 2048) (sh : Nat) (mask mul : BitVec 32)
    (hcfg : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨
            (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32)) :
    ∀ (steps : Nat) (arr : List (BitVec 32)) (a cur : Nat) (rp carry : BitVec 32),
      arr.length = 2048 →
      a < 2048 → cur < 2048 →
      steps ≤ 2047 →
      (cur + steps) % 2048 = z →
      (a = cur ∨ (a ≠ cur ∧ ((z + 2048 - a) % 2048 = steps + ((cur + 2048 - a) % 2048)) ∧
                  (cur + 2048 - a) % 2048 > 0 ∧ ringGet arr a ≠ 0#32)) →
      (a = cur → (steps ≥ 1 ∧ ringGet arr a ≠ 0#32) ∨ carry ≠ 0#32) →
      (∀ k < steps, (ringGet arr (cur + k)).toNat < 2 ^ 30) →
      (a ≠ cur → ∀ k < (cur + 2048 - a) % 2048, (ringGet arr (a + k)).toNat < 2 ^ 30) →
      carry.toNat ≤ (if sh = 1 then 500000000 else 998046875) →
      let (arr1, a1, rp1, carry1) := decfloatShiftRightInner arr a z sh mask mul steps cur rp carry
      arr1.length = 2048 ∧ a1 < 2048 ∧
      carry1.toNat ≤ (if sh = 1 then 500000000 else 998046875) ∧
      (a1 = z → carry1 ≠ 0#32) ∧
      (a1 ≠ z → ringGet arr1 a1 ≠ 0#32) ∧
      (∀ k < ringLen a1 z, (ringGet arr1 (a1 + k)).toNat < 2 ^ 30) ∧
      (∀ j < 2048, (∀ k < steps, (cur + k) % 2048 ≠ j) → ringGet arr1 j = ringGet arr j) ∧
      ((carry ≠ 0#32 ∨ a ≠ cur) → a1 = a ∧ rp1 = rp) ∧
      (a = cur ∧ carry = 0#32 ∧ 1 ≤ steps →
        (((ringGet arr a).toNat / 2 ^ sh = 0 → a1 = (a + 1) % 2048 ∧ rp1 = rp - 9#32) ∧
         ((ringGet arr a).toNat / 2 ^ sh ≠ 0 →
            a1 = a ∧ rp1 = rp ∧ (ringGet arr1 a).toNat = (ringGet arr a).toNat / 2 ^ sh))) := by
  intro steps
  induction steps with
  | zero =>
    intro arr a cur rp carry hlen ha hcur _ hcz hrel hnz _ hlt_pre hc
    rw [decfloatShiftRightInner.eq_1]
    have hcurz : cur = z := by
      have : cur % 2048 = z := by simpa using hcz
      rw [Nat.mod_eq_of_lt hcur] at this; exact this
    refine ⟨hlen, ha, hc, ?_, ?_, ?_, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    · intro haz
      have hac : a = cur := by omega
      rcases hnz hac with ⟨h1, _⟩ | hcn
      · omega
      · exact hcn
    · intro hne
      rcases hrel with hac | ⟨_, _, _, hnz'⟩
      · omega
      · exact hnz'
    · intro k hk
      rcases hrel with hac | ⟨hne, hsum, _, _⟩
      · subst hac; unfold ringLen at hk; rw [hcurz, Nat.mod_eq_of_lt hz] at hk; omega
      · apply hlt_pre hne k
        unfold ringLen at hk; rw [Nat.mod_eq_of_lt ha] at hk; omega
  | succ s ih =>
    intro arr a cur rp carry hlen ha hcur hs_le hcz hrel hnz hlt_rem hlt_pre hc
    let curVal := ringGet arr cur
    let rem := curVal &&& mask
    let nv := (curVal >>> sh) + carry
    let arr' := ringSet arr cur nv
    let carry' := mul * rem
    have hcur_lt : curVal.toNat < 2 ^ 30 := by simpa [curVal] using hlt_rem 0 (by omega)
    have hsh_eq : (curVal >>> sh).toNat = curVal.toNat / 2 ^ sh := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hnv_bnd : curVal.toNat / 2 ^ sh + carry.toNat < 2 ^ 30 := by
      rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp at hc ⊢ <;> omega
    have hnv_nat : nv.toNat = curVal.toNat / 2 ^ sh + carry.toNat := by
      show ((curVal >>> sh) + carry).toNat = _
      rw [BitVec.toNat_add, hsh_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hrem_nat : rem.toNat = curVal.toNat % 2 ^ sh := by
      show (curVal &&& mask).toNat = _
      rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from by decide,
            Nat.and_two_pow_sub_one_eq_mod]
      · rw [BitVec.toNat_and, show (511#32 : BitVec 32).toNat = 2 ^ 9 - 1 from by decide,
            Nat.and_two_pow_sub_one_eq_mod]
    have hc'_nat : carry'.toNat = mul.toNat * rem.toNat ∧
        carry'.toNat ≤ (if sh = 1 then 500000000 else 998046875) := by
      rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hr : rem.toNat < 2 := by rw [hrem_nat]; omega
        have hm : (500000000#32 : BitVec 32).toNat = 500000000 := by decide
        have heq : (500000000#32 * rem).toNat = 500000000 * rem.toNat := by
          rw [BitVec.toNat_mul, hm]; exact Nat.mod_eq_of_lt (by omega)
        exact ⟨by show (500000000#32 * rem).toNat = _; rw [hm, heq],
               by show (500000000#32 * rem).toNat ≤ _; rw [heq]; simp; omega⟩
      · have hr : rem.toNat < 512 := by rw [hrem_nat]; omega
        have hm : (1953125#32 : BitVec 32).toNat = 1953125 := by decide
        have heq : (1953125#32 * rem).toNat = 1953125 * rem.toNat := by
          rw [BitVec.toNat_mul, hm]; exact Nat.mod_eq_of_lt (by omega)
        exact ⟨by show (1953125#32 * rem).toNat = _; rw [hm, heq],
               by show (1953125#32 * rem).toNat ≤ _; rw [heq]; simp; omega⟩
    have hlen' : arr'.length = 2048 := by simp [arr', ringSet_length, hlen]
    let nextCur := (cur + 1) % 2048
    have hnc_lt : nextCur < 2048 := Nat.mod_lt (cur + 1) (by omega)
    have hcz' : (nextCur + s) % 2048 = z := by dsimp only [nextCur]; omega
    have hlt_rem' : ∀ k < s, (ringGet arr' (nextCur + k)).toNat < 2 ^ 30 := by
      intro k hk
      have hne : cur % 2048 ≠ (nextCur + k) % 2048 := by dsimp only [nextCur]; omega
      rw [ringGet_ringSet_ne arr cur (nextCur + k) nv hne]
      have h1 := hlt_rem (k + 1) (by omega)
      have hm : (nextCur + k) % 2048 = (cur + (k + 1)) % 2048 := by dsimp only [nextCur]; omega
      have hg : ringGet arr (nextCur + k) = ringGet arr (cur + (k + 1)) := by unfold ringGet; rw [hm]
      rw [hg]; exact h1
    by_cases hstep : nv = 0#32 ∧ cur = a
    · rcases hstep with ⟨hnv0, hcura⟩
      have hnv0_nat : nv.toNat = 0 := by rw [hnv0]; rfl
      have hc0 : carry = 0#32 := by apply BitVec.eq_of_toNat_eq; simp; omega
      have hcur_ne0 : curVal ≠ 0#32 := by
        rcases hnz hcura.symm with ⟨_, hne⟩ | hne
        · simpa [curVal, hcura] using hne
        · exact absurd hc0 hne
      have hrem_pos : rem.toNat ≠ 0 := by
        have hdm := Nat.div_add_mod curVal.toNat (2 ^ sh)
        have hpos : curVal.toNat ≠ 0 := fun h => hcur_ne0 (by apply BitVec.eq_of_toNat_eq; simpa using h)
        have hq0 : curVal.toNat / 2 ^ sh = 0 := by omega
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
        omega
      have hc'_ne : carry' ≠ 0#32 := by
        intro h; have h0 : carry'.toNat = 0 := by rw [h]; rfl
        rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hm : (500000000#32 : BitVec 32).toNat = 500000000 := by decide
          rw [hc'_nat.1, hm] at h0; omega
        · have hm : (1953125#32 : BitVec 32).toNat = 1953125 := by decide
          rw [hc'_nat.1, hm] at h0; omega
      have hite : (if nv = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)) =
          (nextCur, rp - 9#32) := by
        rw [ite_eq_left_iff.2 (fun h => absurd ⟨hnv0, hcura⟩ h)]; simp [nextCur, hcura]
      have hstepEq : decfloatShiftRightInner arr a z sh mask mul (s + 1) cur rp carry =
          decfloatShiftRightInner arr' nextCur z sh mask mul s nextCur (rp - 9#32) carry' := by
        rw [decfloatShiftRightInner.eq_2]; dsimp only; rw [hite]
      rw [hstepEq]
      have hrec := ih arr' nextCur nextCur (rp - 9#32) carry' hlen' hnc_lt hnc_lt (by omega) hcz'
        (Or.inl rfl) (fun _ => Or.inr hc'_ne) hlt_rem' (fun h => absurd rfl h) hc'_nat.2
      rcases hrec with ⟨hl', ha1', hc1', haz1', hne1', hlt1', hpres1', hstay', _⟩
      have hstay := hstay' (Or.inl hc'_ne)
      refine ⟨hl', ha1', hc1', haz1', hne1', hlt1', ?_, ?_, ?_⟩
      · intro j hj hnot
        have hne_cur : cur % 2048 ≠ j % 2048 := by
          have := hnot 0 (by omega); simp only [Nat.add_zero] at this
          rw [Nat.mod_eq_of_lt hj]; exact this
        have hnot' : ∀ k < s, (nextCur + k) % 2048 ≠ j := by
          intro k hk
          have := hnot (k + 1) (by omega)
          have hm : (nextCur + k) % 2048 = (cur + (k + 1)) % 2048 := by dsimp only [nextCur]; omega
          rw [hm]; exact this
        rw [hpres1' j hj hnot', ringGet_ringSet_ne arr cur j nv hne_cur]
      · intro hbad
        rcases hbad with hcn | hne
        · exact absurd hc0 hcn
        · exact absurd hcura.symm hne
      · intro _
        refine ⟨fun _ => ⟨by rw [hstay.1]; simp [nextCur, hcura], hstay.2⟩,
                fun hdiv => by
                  exfalso; rw [← hcura] at hdiv
                  have h0 : curVal.toNat / 2 ^ sh = 0 := by rw [hnv0_nat] at hnv_nat; omega
                  exact hdiv h0⟩
    · have hite : (if nv = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)) = (a, rp) :=
        ite_eq_right_iff.2 (fun h => absurd h hstep)
      have hstepEq : decfloatShiftRightInner arr a z sh mask mul (s + 1) cur rp carry =
          decfloatShiftRightInner arr' a z sh mask mul s nextCur rp carry' := by
        rw [decfloatShiftRightInner.eq_2]; dsimp only; rw [hite]
      rw [hstepEq]
      have hne_a_nc : a ≠ nextCur := by
        rcases hrel with hac | ⟨hne, hsum, hpos, _⟩
        · dsimp only [nextCur]; omega
        · dsimp only [nextCur]; omega
      have hnz_a' : ringGet arr' a ≠ 0#32 := by
        by_cases hca : cur = a
        · rw [ringGet_ringSet_eq arr hlen cur a nv (by omega)]
          intro h0; exact hstep ⟨h0, hca⟩
        · rw [ringGet_ringSet_ne arr cur a nv (by omega)]
          rcases hrel with hac | ⟨_, _, _, hnz'⟩
          · exact absurd hac.symm hca
          · exact hnz'
      have hrel' : a ≠ nextCur ∧ ((z + 2048 - a) % 2048 = s + ((nextCur + 2048 - a) % 2048)) ∧
          (nextCur + 2048 - a) % 2048 > 0 ∧ ringGet arr' a ≠ 0#32 := by
        refine ⟨hne_a_nc, ?_, ?_, hnz_a'⟩
        · rcases hrel with hac | ⟨hne, hsum, hpos, _⟩
          · subst hac; dsimp only [nextCur]; omega
          · dsimp only [nextCur]; omega
        · rcases hrel with hac | ⟨hne, hsum, hpos, _⟩
          · subst hac; dsimp only [nextCur]; omega
          · dsimp only [nextCur]; omega
      have hlt_pre' : a ≠ nextCur → ∀ k < (nextCur + 2048 - a) % 2048, (ringGet arr' (a + k)).toNat < 2 ^ 30 := by
        intro _ k hk
        by_cases hca : cur % 2048 = (a + k) % 2048
        · rw [ringGet_ringSet_eq arr hlen cur (a + k) nv hca]; omega
        · rw [ringGet_ringSet_ne arr cur (a + k) nv hca]
          rcases hrel with hac | ⟨hne, hsum, hpos, _⟩
          · subst hac; dsimp only [nextCur] at hk; exfalso; omega
          · apply hlt_pre hne k
            dsimp only [nextCur] at hk
            have hk_ne : k ≠ (cur + 2048 - a) % 2048 := by
              intro heq; apply hca; omega
            omega
      have hrec := ih arr' a nextCur rp carry' hlen' ha hnc_lt (by omega) hcz'
        (Or.inr hrel') (fun h => absurd h hne_a_nc) hlt_rem' hlt_pre' hc'_nat.2
      rcases hrec with ⟨hl', ha1', hc1', haz1', hne1', hlt1', hpres1', hstay', _⟩
      have hstay := hstay' (Or.inr hne_a_nc)
      refine ⟨hl', ha1', hc1', haz1', hne1', hlt1', ?_, fun _ => hstay, ?_⟩
      · intro j hj hnot
        have hne_cur : cur % 2048 ≠ j % 2048 := by
          have := hnot 0 (by omega); simp only [Nat.add_zero] at this
          rw [Nat.mod_eq_of_lt hj]; exact this
        have hnot' : ∀ k < s, (nextCur + k) % 2048 ≠ j := by
          intro k hk
          have := hnot (k + 1) (by omega)
          have hm : (nextCur + k) % 2048 = (cur + (k + 1)) % 2048 := by dsimp only [nextCur]; omega
          rw [hm]; exact this
        rw [hpres1' j hj hnot', ringGet_ringSet_ne arr cur j nv hne_cur]
      · intro ⟨hac, hc0, _⟩
        have hc0_nat : carry.toNat = 0 := by rw [hc0]; rfl
        have hpres_a : ringGet (decfloatShiftRightInner arr' a z sh mask mul s nextCur rp carry').1 a =
            ringGet arr' a := by
          apply hpres1' a ha
          intro k hk; dsimp only [nextCur]; omega
        refine ⟨fun hdiv0 => ?_, fun _ => ?_⟩
        · exfalso; apply hstep
          refine ⟨?_, hac.symm⟩
          apply BitVec.eq_of_toNat_eq
          rw [hnv_nat, hc0_nat, Nat.add_zero]
          dsimp only [curVal]; rw [← hac]; exact hdiv0
        · refine ⟨hstay.1, hstay.2, ?_⟩
          rw [hpres_a, ringGet_ringSet_eq arr hlen cur a nv (by omega), hnv_nat, hc0_nat,
              Nat.add_zero]
          dsimp only [curVal]; rw [← hac]

theorem decfloatNeedShiftRight_rp36_x0_ge {arr : List (BitVec 32)} {a z : Nat}
    (ha : a < 2048) (hz : z < 2048) (haz : a ≠ z)
    (hNeed : decfloatNeedShiftRight arr a z 36#32 = true) :
    (decfloatTh 0).toNat ≤ (ringGet arr a).toNat := by
  unfold decfloatNeedShiftRight decfloatNeedShiftRightAux at hNeed
  have hne : (a + 0) % 2048 ≠ z % 2048 := by rw [Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hz]; exact haz
  simp only [Nat.add_zero, ringGet_mod] at hNeed
  by_cases hlt : (ringGet arr a).toNat < (decfloatTh 0).toNat
  · simp [hlt] at hNeed
  · omega

theorem decfloatNeedShiftRight_false_rp36 {arr : List (BitVec 32)} {a z : Nat} {rp : BitVec 32}
    (hFalse : decfloatNeedShiftRight arr a z rp = false) :
    rp = 36#32 := by
  unfold decfloatNeedShiftRight at hFalse
  suffices ∀ rem i, decfloatNeedShiftRightAux arr a z rp rem i = false → rp = 36#32 from
    this 4 0 hFalse
  intro rem
  induction rem with
  | zero => intro i h; unfold decfloatNeedShiftRightAux at h; simpa using h
  | succ r ih =>
    intro i h
    unfold decfloatNeedShiftRightAux at h
    dsimp only at h
    split at h
    · simpa using h
    · split at h
      · simpa using h
      · split at h
        · cases h
        · exact ih (i + 1) h

theorem decfloatShiftRightOnce_pres {arr : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (hInv : RightInv arr a z rp e2) (hNeed : decfloatNeedShiftRight arr a z rp = true) :
    let (arr', a', z', rp', e2') := decfloatShiftRightOnce arr a z rp e2
    RightInv arr' a' z' rp' e2' ∧ shiftRightMeasure arr' a' rp' < shiftRightMeasure arr a rp := by
  rcases hInv with ⟨hlen, ha, hz, haz, hnz, hlt, h2047, hrpmod, hrplo, hrphi, he2lo, he2hi⟩
  unfold decfloatShiftRightOnce
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hz]
  let sh : Nat := if 45 < rp.toInt then 9 else 1
  let mask : BitVec 32 := if 45 < rp.toInt then 511#32 else 1#32
  let mul : BitVec 32 := if 45 < rp.toInt then 1953125#32 else 500000000#32
  have hcfg : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨
              (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32) := by
    by_cases h45 : 45 < rp.toInt
    · right; simp [sh, mask, mul, h45]
    · left; simp [sh, mask, mul, h45]
  have hsh_tup : (if 45 < rp.toInt then (9, 511#32, 1953125#32) else (1, 1#32, 500000000#32)) =
      (sh, mask, mul) := by
    by_cases h45 : 45 < rp.toInt <;> simp [sh, mask, mul, h45]
  have hrl_pos : 1 ≤ ringLen a z := by unfold ringLen; omega
  have hrl_le : ringLen a z ≤ 2047 := by unfold ringLen; omega
  have hrl_simp : (z + 2048 - a) % 2048 = ringLen a z := by unfold ringLen; rw [Nat.mod_eq_of_lt ha]
  have hcz : (a + ringLen a z) % 2048 = z := by unfold ringLen; omega
  have hinner := decfloatShiftRightInner_props z hz sh mask mul hcfg (ringLen a z) arr a a rp 0#32
    hlen ha ha hrl_le hcz (Or.inl rfl) (fun _ => Or.inl ⟨hrl_pos, hnz⟩) hlt
    (fun h => absurd rfl h) (by split <;> decide)
  rw [← hrl_simp] at hinner
  rw [hsh_tup]
  dsimp only
  generalize hres : decfloatShiftRightInner arr a z sh mask mul ((z + 2048 - a) % 2048) a rp 0#32 = res
  rw [hres] at hinner
  rcases res with ⟨arr1, a1, rp1, carry⟩
  rcases hinner with ⟨hlen1, ha1, hc1, haz1, hne1, hlt1, hpres1, _, hfirst⟩
  have hfirst' := hfirst ⟨rfl, rfl, by omega⟩
  have hx0_lt : (ringGet arr a).toNat < 2 ^ 30 := by
    have := hlt 0 hrl_pos; simpa using this
  have hx0_pos : 1 ≤ (ringGet arr a).toNat := by
    have : (ringGet arr a).toNat ≠ 0 := fun h => hnz (by apply BitVec.eq_of_toNat_eq; simpa using h)
    omega
  have hrp1_and_meas :
      (a1 = a ∧ rp1 = rp ∧ (ringGet arr1 a1).toNat = (ringGet arr a).toNat / 2 ^ sh) ∨
      (a1 = (a + 1) % 2048 ∧ rp1 = rp - 9#32 ∧ 45 ≤ rp.toInt ∧ (ringGet arr a).toNat < 2 ^ sh) := by
    by_cases hdiv0 : (ringGet arr a).toNat / 2 ^ sh = 0
    · right
      have h1 := hfirst'.1 hdiv0
      have hlt_sh : (ringGet arr a).toNat < 2 ^ sh := by
        exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).1 hdiv0
      have hrp45 : 45 ≤ rp.toInt := by
        by_cases h36 : rp.toInt = 36
        · have hrpEq : rp = 36#32 := by apply BitVec.eq_of_toInt_eq; rw [h36]; decide
          rw [hrpEq] at hNeed
          have hge := decfloatNeedShiftRight_rp36_x0_ge ha hz haz hNeed
          have hth : (decfloatTh 0).toNat = 10384593 := by decide
          have hsh1 : sh = 1 := by simp [sh, h36]
          rw [hsh1] at hlt_sh; omega
        · omega
      exact ⟨h1.1, h1.2, hrp45, hlt_sh⟩
    · left
      have h1 := hfirst'.2 hdiv0
      exact ⟨h1.1, h1.2.1, by rw [h1.1]; exact h1.2.2⟩
  have hrp1_bounds : rp1.toInt % 9 = 0 ∧ 36 ≤ rp1.toInt ∧ rp1.toInt ≤ 8256 ∧
      (rp1 = rp ∨ (rp1.toInt = rp.toInt - 9 ∧ a1 = (a + 1) % 2048)) := by
    rcases hrp1_and_meas with ⟨_, rfl, _⟩ | ⟨ha1eq, rfl, hrp45, _⟩
    · exact ⟨hrpmod, hrplo, hrphi, Or.inl rfl⟩
    · have hsub : (rp - 9#32).toInt = rp.toInt - 9 := by
        rw [BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
            int_bmod32_small (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega, Or.inr ⟨hsub, ha1eq⟩⟩
  have hsh_le9 : sh ≤ 9 := by rcases hcfg with ⟨hsh, _, _⟩ | ⟨hsh, _, _⟩ <;> omega
  have he2'_int : (e2 + BitVec.ofNat 32 sh).toInt = e2.toInt + sh := by
    have hshInt : (BitVec.ofNat 32 sh).toInt = sh := by
      rcases hcfg with ⟨hsh, _, _⟩ | ⟨hsh, _, _⟩ <;> rw [hsh] <;> decide
    rw [BitVec.toInt_add, hshInt, int_bmod32_small (by omega) (by omega)]
  have hmeas_arr : ∀ arrX, ringGet arrX a1 = ringGet arr1 a1 →
      (ringGet arrX a1).toNat < 2 ^ 30 →
      shiftRightMeasure arrX a1 rp1 < shiftRightMeasure arr a rp := by
    intro arrX hgetX hltX
    have hlog_le : Nat.log2 (ringGet arrX a1).toNat ≤ 29 := by
      by_cases h0 : (ringGet arrX a1).toNat = 0
      · simp [h0]
      · have := (Nat.log2_lt h0).2 hltX; omega
    have hsr_le : sub9Rank (ringGet arrX a1).toNat ≤ 3 := by
      unfold sub9Rank
      by_cases c1 : (ringGet arrX a1).toNat < 512 <;> simp [c1]
      by_cases c2 : (ringGet arrX a1).toNat < 512 * 512 <;> simp [c2]
      by_cases c3 : (ringGet arrX a1).toNat < 512 * 512 * 512 <;> simp [c3]
    rcases hrp1_and_meas with ⟨ha1eq, hrp1eq, hdiv⟩ | ⟨_, hrp1eq, hrp45, hlt_sh⟩
    · unfold shiftRightMeasure
      rw [hrp1eq, hgetX]
      by_cases h45 : 45 < rp.toInt
      · have hsh9 : sh = 9 := by simp [sh, h45]
        rw [hsh9] at hdiv
        simp only [h45, ↓reduceIte, hdiv]
        unfold sub9Rank
        have hge512 : 512 ≤ (ringGet arr a).toNat := by
          have : (ringGet arr a).toNat / 2 ^ 9 ≠ 0 := by
            intro hz0; rw [hz0] at hdiv
            have hne0 := hne1 (by rw [ha1eq]; exact haz)
            have h0 : (ringGet arr1 a1).toNat = 0 := hdiv
            exact hne0 (by apply BitVec.eq_of_toNat_eq; simpa using h0)
          omega
        by_cases c1 : (ringGet arr a).toNat < 512 * 512
        · have c1' : (ringGet arr a).toNat / 2 ^ 9 < 512 := by omega
          simp [show ¬ ((ringGet arr a).toNat < 512) from by omega, c1, c1']
        · by_cases c2 : (ringGet arr a).toNat < 512 * 512 * 512
          · have c2a : ¬ ((ringGet arr a).toNat / 2 ^ 9 < 512) := by omega
            have c2b : (ringGet arr a).toNat / 2 ^ 9 < 512 * 512 := by omega
            simp [show ¬ ((ringGet arr a).toNat < 512) from by omega, c1, c2, c2a, c2b]
          · have c3a : ¬ ((ringGet arr a).toNat / 2 ^ 9 < 512) := by omega
            have c3b : ¬ ((ringGet arr a).toNat / 2 ^ 9 < 512 * 512) := by omega
            have c3c : (ringGet arr a).toNat / 2 ^ 9 < 512 * 512 * 512 := by omega
            simp [show ¬ ((ringGet arr a).toNat < 512) from by omega, c1, c2, c3a, c3b, c3c]
      · have hsh1 : sh = 1 := by simp [sh, h45]
        rw [hsh1] at hdiv
        have hge2 : 2 ≤ (ringGet arr a).toNat := by
          have : (ringGet arr a).toNat / 2 ^ 1 ≠ 0 := by
            intro hz0; rw [hz0] at hdiv
            have hne0 := hne1 (by rw [ha1eq]; exact haz)
            exact hne0 (by apply BitVec.eq_of_toNat_eq; simpa using hdiv)
          omega
        have hlog_dec : Nat.log2 ((ringGet arr a).toNat / 2) + 1 = Nat.log2 (ringGet arr a).toNat := by
          symm; rw [Nat.log2_def, ite_eq_left_iff.2 (fun h => absurd hge2 h)]
        simp only [h45, ↓reduceIte, hdiv, Nat.pow_one]
        by_cases heq45 : rp.toInt = 45 <;> simp only [heq45, ↓reduceIte] <;> omega
    · have hsub : rp1.toInt = rp.toInt - 9 := by
        rw [hrp1eq, BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
            int_bmod32_small (by omega) (by omega)]
      unfold shiftRightMeasure
      by_cases h45 : 45 < rp.toInt
      · have hsh9 : sh = 9 := by simp [sh, h45]
        rw [hsh9] at hlt_sh
        have hsr0 : sub9Rank (ringGet arr a).toNat = 0 := by unfold sub9Rank; simp [hlt_sh]
        simp only [h45, ↓reduceIte, hsr0]
        by_cases h45' : 45 < rp1.toInt
        · simp only [h45', ↓reduceIte]; omega
        · simp only [h45', ↓reduceIte]
          by_cases heq45' : rp1.toInt = 45 <;> simp only [heq45', ↓reduceIte] <;> omega
      · have heq45 : rp.toInt = 45 := by omega
        have hsh1 : sh = 1 := by simp [sh, h45]
        rw [hsh1] at hlt_sh
        have hlog0 : Nat.log2 (ringGet arr a).toNat = 0 := by
          have : (ringGet arr a).toNat = 1 := by omega
          rw [this]; decide
        simp only [h45, ↓reduceIte]
        simp only [heq45, hlog0, show ¬ (45 < rp1.toInt) from by omega,
            show ¬ (rp1.toInt = 45) from by omega, eq_self, ↓reduceIte]
        omega
  have h2047_base : ∀ z', z' < 2048 → a1 ≠ z' →
      (1024 ≤ a1 + ((rp1.toInt - 36) / 9).toNat ∧ a1 ≤ z' ∧ z' ≤ 2047) →
      (z' = z ∨ z' = (z + 1) % 2048) →
      a ≤ z ∧ z ≤ 2047 ∧ arr1.getD 2047 0#32 = 0#32 := by
    intro z' hz' haz' ⟨hbig, ha1z', hz'le⟩ hz'cas
    have haslack : a1 + ((rp1.toInt - 36) / 9).toNat ≤ a + ((rp.toInt - 36) / 9).toNat := by
      rcases hrp1_and_meas with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hrp45, _⟩
      · exact Nat.le_refl _
      · have hsub : (rp - 9#32).toInt = rp.toInt - 9 := by
          rw [BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
              int_bmod32_small (by omega) (by omega)]
        omega
    have ha1_ge : a1 ≤ a ∨ (a < 2047 ∧ a1 = a + 1) := by
      rcases hrp1_and_meas with ⟨rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
      · left; exact Nat.le_refl _
      · by_cases ha2047 : a = 2047
        · exfalso
          have h0 : (a + 1) % 2048 = 0 := by omega
          rw [h0] at hbig
          have hsub : (rp - 9#32).toInt = rp.toInt - 9 := by
            rw [BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
                int_bmod32_small (by omega) (by omega)]
          omega
        · right; exact ⟨by omega, by omega⟩
    have haz_le : a ≤ z := by
      rcases hz'cas with rfl | hz'eq
      · omega
      · by_cases hz2047 : z = 2047
        · exfalso; have : z' = 0 := by rw [hz'eq, hz2047]
          omega
        · omega
    have hpre2047 : arr.getD 2047 0#32 = 0#32 := h2047 ⟨by omega, haz_le, by omega⟩
    have hnot_touched : ∀ k < (z + 2048 - a) % 2048, (a + k) % 2048 ≠ 2047 := by
      intro k hk; omega
    have h1 := hpres1 2047 (by omega) hnot_touched
    rw [ringGet_lt _ (by omega), ringGet_lt _ (by omega)] at h1
    exact ⟨haz_le, by omega, by rw [h1, hpre2047]⟩
  by_cases hc0 : carry = 0#32
  · simp only [hc0, ↓reduceIte]
    have haz1' : a1 ≠ z := fun h => absurd hc0 (haz1 h)
    have hne1' := hne1 haz1'
    have hlt_a1 : (ringGet arr1 a1).toNat < 2 ^ 30 := by
      have := hlt1 0 (by unfold ringLen; omega); simpa using this
    have hm := hmeas_arr arr1 rfl hlt_a1
    refine ⟨⟨hlen1, ha1, hz, haz1', hne1', hlt1, ?_, hrp1_bounds.1, hrp1_bounds.2.1,
             hrp1_bounds.2.2.1, by omega, by omega⟩, hm⟩
    intro hcond
    exact (h2047_base z hz haz1' hcond (Or.inl rfl)).2.2
  · simp only [hc0, ↓reduceIte]
    by_cases hfull : (z + 1) % 2048 = a1
    · simp only [hfull, ↓reduceIte]
      let prev := (z + 2047) % 2048
      let arr2 := ringSet arr1 prev (ringGet arr1 prev ||| 1#32)
      have hlen2 : arr2.length = 2048 := by simp [arr2, ringSet_length, hlen1]
      have haz1' : a1 ≠ z := by omega
      have hprev_ne_a1 : prev % 2048 ≠ a1 % 2048 := by dsimp only [prev]; omega
      have hget_a1 : ringGet arr2 a1 = ringGet arr1 a1 :=
        ringGet_ringSet_ne arr1 prev a1 _ hprev_ne_a1
      have hlt2 : ∀ k < ringLen a1 z, (ringGet arr2 (a1 + k)).toNat < 2 ^ 30 := by
        intro k hk
        by_cases hp : prev % 2048 = (a1 + k) % 2048
        · rw [ringGet_ringSet_eq arr1 hlen1 prev (a1 + k) _ hp]
          have hk1 := hlt1 k hk
          have hg : ringGet arr1 prev = ringGet arr1 (a1 + k) := by unfold ringGet; rw [hp]
          rw [hg]; exact bv32_or_one_lt_pow30 hk1
        · rw [ringGet_ringSet_ne arr1 prev (a1 + k) _ hp]; exact hlt1 k hk
      have hlt_a1 : (ringGet arr2 a1).toNat < 2 ^ 30 := by
        have := hlt2 0 (by unfold ringLen; omega); simpa using this
      have hm := hmeas_arr arr2 hget_a1 hlt_a1
      dsimp only [arr2, prev] at hm
      refine ⟨⟨hlen2, ha1, hz, haz1', by rw [hget_a1]; exact hne1 haz1', hlt2, ?_,
               hrp1_bounds.1, hrp1_bounds.2.1, hrp1_bounds.2.2.1, by omega, by omega⟩, hm⟩
      intro hcond
      exfalso; omega
    · simp only [hfull, ↓reduceIte]
      let zNext := (z + 1) % 2048
      let arr2 := ringSet arr1 z carry
      have hlen2 : arr2.length = 2048 := by simp [arr2, ringSet_length, hlen1]
      have hzn_lt : zNext < 2048 := Nat.mod_lt (z + 1) (by omega)
      have hazn : a1 ≠ zNext := fun h => hfull h.symm
      have hlt2 : ∀ k < ringLen a1 zNext, (ringGet arr2 (a1 + k)).toNat < 2 ^ 30 := by
        intro k hk
        by_cases hkz : z % 2048 = (a1 + k) % 2048
        · rw [ringGet_ringSet_eq arr1 hlen1 z (a1 + k) carry hkz]
          split at hc1 <;> omega
        · rw [ringGet_ringSet_ne arr1 z (a1 + k) carry hkz]
          have hk' : k < ringLen a1 z := by unfold ringLen at hk ⊢; dsimp only [zNext] at hk; omega
          exact hlt1 k hk'
      have hnz2 : ringGet arr2 a1 ≠ 0#32 := by
        by_cases haz_eq : z % 2048 = a1 % 2048
        · rw [ringGet_ringSet_eq arr1 hlen1 z a1 carry haz_eq]; exact hc0
        · rw [ringGet_ringSet_ne arr1 z a1 carry haz_eq]
          exact hne1 (by omega)
      have hmeas2 : shiftRightMeasure arr2 a1 rp1 < shiftRightMeasure arr a rp := by
        by_cases haz_eq : z % 2048 = a1 % 2048
        · have ha1z : a1 = z := by omega
          have hlt_a1 : (ringGet arr2 a1).toNat < 2 ^ 30 := by
            have := hlt2 0 (by unfold ringLen; omega); simpa using this
          -- Must have been the `a1 = (a + 1) % 2048` branch with `rp1 = rp - 9`, since `a ≠ z`!
          rcases hrp1_and_meas with ⟨rfl, _, _⟩ | ⟨_, hrp1eq, hrp45, hlt_sh⟩
          · exact absurd ha1z haz
          · have hsub : rp1.toInt = rp.toInt - 9 := by
              rw [hrp1eq, BitVec.toInt_sub, show (9#32 : BitVec 32).toInt = 9 from by decide,
                  int_bmod32_small (by omega) (by omega)]
            have hlog_le : Nat.log2 (ringGet arr2 a1).toNat ≤ 29 := by
              by_cases h0 : (ringGet arr2 a1).toNat = 0
              · simp [h0]
              · have := (Nat.log2_lt h0).2 hlt_a1; omega
            have hsr_le : sub9Rank (ringGet arr2 a1).toNat ≤ 3 := by
              unfold sub9Rank
              by_cases c1 : (ringGet arr2 a1).toNat < 512 <;> simp [c1]
              by_cases c2 : (ringGet arr2 a1).toNat < 512 * 512 <;> simp [c2]
              by_cases c3 : (ringGet arr2 a1).toNat < 512 * 512 * 512 <;> simp [c3]
            unfold shiftRightMeasure
            by_cases h45 : 45 < rp.toInt
            · have hsh9 : sh = 9 := by simp [sh, h45]
              rw [hsh9] at hlt_sh
              have hsr0 : sub9Rank (ringGet arr a).toNat = 0 := by unfold sub9Rank; simp [hlt_sh]
              simp only [h45, ↓reduceIte, hsr0]
              by_cases h45' : 45 < rp1.toInt
              · simp only [h45', ↓reduceIte]; omega
              · simp only [h45', ↓reduceIte]
                by_cases heq45' : rp1.toInt = 45 <;> simp only [heq45', ↓reduceIte] <;> omega
            · have heq45 : rp.toInt = 45 := by omega
              have hsh1 : sh = 1 := by simp [sh, h45]
              rw [hsh1] at hlt_sh
              have hlog0 : Nat.log2 (ringGet arr a).toNat = 0 := by
                have : (ringGet arr a).toNat = 1 := by omega
                rw [this]; decide
              simp only [h45, ↓reduceIte]
              simp only [heq45, hlog0, show ¬ (45 < rp1.toInt) from by omega,
                  show ¬ (rp1.toInt = 45) from by omega, eq_self, ↓reduceIte]
              omega
        · have hget_a1 : ringGet arr2 a1 = ringGet arr1 a1 :=
            ringGet_ringSet_ne arr1 z a1 carry haz_eq
          have hlt_a1 : (ringGet arr2 a1).toNat < 2 ^ 30 := by
            have := hlt2 0 (by unfold ringLen; omega); simpa using this
          exact hmeas_arr arr2 hget_a1 hlt_a1
      dsimp only [arr2] at hmeas2
      refine ⟨⟨hlen2, ha1, hzn_lt, hazn, hnz2, hlt2, ?_, hrp1_bounds.1, hrp1_bounds.2.1,
               hrp1_bounds.2.2.1, by omega, by omega⟩, hmeas2⟩
      intro hcond
      have hbase := h2047_base zNext hzn_lt hazn hcond (Or.inr rfl)
      have hz_lt2047 : z < 2047 := by
        by_cases hz2047 : z = 2047
        · exfalso; omega
        · omega
      rw [show arr2.getD 2047 0#32 = ringGet arr2 2047 from (ringGet_lt _ (by omega)).symm,
          ringGet_ringSet_ne arr1 z 2047 carry (by omega), ringGet_lt _ (by omega)]
      exact hbase.2.2

theorem decfloatShiftRightFuel_props :
    ∀ (fuel : Nat) (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      RightInv arr a z rp e2 →
      shiftRightMeasure arr a rp ≤ fuel →
      let (arrR, aR, zR, rpR, e2R) := decfloatShiftRightFuel arr a z rp e2 fuel
      RightInv arrR aR zR rpR e2R ∧ decfloatNeedShiftRight arrR aR zR rpR = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro arr a z rp e2 hInv hle
    rw [decfloatShiftRightFuel.eq_1]
    refine ⟨hInv, ?_⟩
    by_cases hneed : decfloatNeedShiftRight arr a z rp = true
    · exfalso
      have hstep := decfloatShiftRightOnce_pres hInv hneed
      omega
    · exact Bool.eq_false_iff.2 hneed
  | succ f ih =>
    intro arr a z rp e2 hInv hle
    rw [decfloatShiftRightFuel.eq_2]
    by_cases hneed : decfloatNeedShiftRight arr a z rp = true
    · simp only [hneed, ↓reduceIte]
      have hstep := decfloatShiftRightOnce_pres hInv hneed
      generalize hres : decfloatShiftRightOnce arr a z rp e2 = res
      rw [hres] at hstep
      rcases res with ⟨arr', a', z', rp', e2'⟩
      exact ih arr' a' z' rp' e2' hstep.1 (by omega)
    · simp only [hneed]
      exact ⟨hInv, Bool.eq_false_iff.2 hneed⟩

theorem decfloatShiftRightFuel_ge {fuel1 fuel2 : Nat} {arr : List (BitVec 32)} {a z : Nat}
    {rp e2 : BitVec 32} (hInv : RightInv arr a z rp e2)
    (h1 : shiftRightMeasure arr a rp ≤ fuel1) (h2 : shiftRightMeasure arr a rp ≤ fuel2) :
    decfloatShiftRightFuel arr a z rp e2 fuel1 = decfloatShiftRightFuel arr a z rp e2 fuel2 := by
  induction fuel1 generalizing fuel2 arr a z rp e2 with
  | zero =>
    have hdone := (decfloatShiftRightFuel_props 0 arr a z rp e2 hInv h1).2
    rw [decfloatShiftRightFuel.eq_1]
    cases fuel2 with
    | zero => rfl
    | succ f2 => rw [decfloatShiftRightFuel.eq_2]; simp [hdone]
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hdone := (decfloatShiftRightFuel_props 0 arr a z rp e2 hInv h2).2
      rw [decfloatShiftRightFuel.eq_2, decfloatShiftRightFuel.eq_1]; simp [hdone]
    | succ f2 =>
      rw [decfloatShiftRightFuel.eq_2, decfloatShiftRightFuel.eq_2]
      by_cases hneed : decfloatNeedShiftRight arr a z rp = true
      · simp only [hneed, ↓reduceIte]
        have hstep := decfloatShiftRightOnce_pres hInv hneed
        generalize hres : decfloatShiftRightOnce arr a z rp e2 = res
        rw [hres] at hstep
        rcases res with ⟨arr', a', z', rp', e2'⟩
        dsimp only at hstep ⊢
        exact ih hstep.1 (by omega) (by omega)
      · simp only [hneed]; rfl

/-! ## 5. End-to-End Pure Phase 2 → Phase 3 Handoff (`decfloatScale_phase3Pre`) -/

theorem hexfloatArgsValid_maxLrp_le {bits emin sign : BitVec 32}
    (h : HexfloatArgsValid bits emin sign) :
    (-emin.toInt).tdiv 2 ≤ 8247 := by
  rcases h with ⟨⟨prec, hlt, _, hemin⟩, _⟩
  subst hemin
  have : prec = 0 ∨ prec = 1 ∨ prec = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem decfloatScale_phase3Pre_gen {arr : List (BitVec 32)} {kP : Nat}
    {rp32 bits emin sign : BitVec 32} {fuelL fuelR : Nat}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign)
    (hfL : 3728 ≤ fuelL) (hfR : 3710 ≤ fuelR) :
    let zStrip := decfloatStripZeros arr kP
    let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
    let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
    let (arrR, aR, zR, rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
    DecfloatPhase3Pre arrR aR zR bits emin sign e2R ∧ rpR = 36#32 := by
  dsimp only
  rcases hPre with ⟨hlen, hk1, hk2, h0, hlt, hvalid, hrplo, hrphi⟩
  have hemin := hexfloatArgsValid_emin_bounds hvalid
  have hmaxLrp := hexfloatArgsValid_maxLrp_le hvalid
  rcases decfloatStripZeros_props arr kP hk1 h0 with ⟨hz1, hz2, _⟩
  let zStrip := decfloatStripZeros arr kP
  have halign := decfloatAlign9_props (rp32 := rp32) hlen hz1 (by omega) h0
    (fun i hi => hlt i (by omega)) (by omega) (by omega)
  generalize hA : decfloatAlign9 arr zStrip rp32 = resA
  rw [hA] at halign
  rcases resA with ⟨arrA, aA, zA, rpA⟩
  rcases halign with ⟨hlenA, haA1, haAzA, hzA, hnzA, hltA, hrpAmod, hrpAlo, hrpAhi⟩
  have hlmA : shiftLeftMeasure arrA aA rpA ≤ 3728 := by
    unfold shiftLeftMeasure
    by_cases h36 : 36 < rpA.toInt
    · simp only [h36, ↓reduceIte]; omega
    · simp only [h36, ↓reduceIte]
      by_cases h2 : (ringGet arrA aA).toNat < 2 <;> simp only [h2, ↓reduceIte] <;> omega
  have hL0 : LeftInv arrA aA zA rpA 0#32 := by
    refine ⟨hlenA, by omega, by omega, by omega, hnzA, hltA, fun h => by omega,
            hrpAmod, hrpAlo, hrpAhi, fun h => by omega, ?_, by decide⟩
    have : (0#32 : BitVec 32).toInt = 0 := by decide
    omega
  have hL := decfloatShiftLeftFuel_props fuelL arrA aA zA rpA 0#32 hL0 (by omega)
  generalize hresL : decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL = resL
  rw [hresL] at hL
  rcases resL with ⟨arrL, aL, zL, rpL, e2L⟩
  have hR0 : RightInv arrL aL zL rpL e2L := leftInv_to_rightInv hL.1 hL.2
  have hrmL : shiftRightMeasure arrL aL rpL ≤ 3710 := by
    rcases hR0 with ⟨_, haL, hzL, hazL, _, hltL, _, _, _, hrpLhi, _, _⟩
    have hx0 : (ringGet arrL aL).toNat < 2 ^ 30 := by
      have := hltL 0 (by unfold ringLen; omega); simpa using this
    have hlog : Nat.log2 (ringGet arrL aL).toNat ≤ 29 := by
      by_cases h0 : (ringGet arrL aL).toNat = 0
      · simp [h0]
      · have hlt30 : Nat.log2 (ringGet arrL aL).toNat < 30 := (Nat.log2_lt h0).2 hx0; omega
    have hsr : sub9Rank (ringGet arrL aL).toNat ≤ 3 := by
      unfold sub9Rank
      by_cases h1 : (ringGet arrL aL).toNat < 512 <;> simp [h1]
      by_cases h2 : (ringGet arrL aL).toNat < 512 * 512 <;> simp [h2]
      by_cases h3 : (ringGet arrL aL).toNat < 512 * 512 * 512 <;> simp [h3]
    unfold shiftRightMeasure
    by_cases h45 : 45 < rpL.toInt
    · simp only [h45, ↓reduceIte]; omega
    · simp only [h45, ↓reduceIte]
      by_cases heq45 : rpL.toInt = 45 <;> simp only [heq45, ↓reduceIte] <;> omega
  have hR := decfloatShiftRightFuel_props fuelR arrL aL zL rpL e2L hR0 (by omega)
  generalize hresR : decfloatShiftRightFuel arrL aL zL rpL e2L fuelR = resR
  rw [hresR] at hR
  rcases resR with ⟨arrR, aR, zR, rpR, e2R⟩
  have hrpR36 : rpR = 36#32 := decfloatNeedShiftRight_false_rp36 hR.2
  rcases hR.1 with ⟨hlenR, haR, hzR, hazR, _, hltR, h2047R, _, _, _, he2loR, he2hiR⟩
  dsimp only
  refine ⟨⟨hlenR, ⟨haR, hzR, hazR, ?_⟩, ?_, hvalid, by omega, by omega⟩, hrpR36⟩
  · intro hcond; apply h2047R
    rw [hrpR36]; refine ⟨?_, hcond.2.1, hcond.2.2⟩
    have : (36#32 : BitVec 32).toInt = 36 := by decide
    omega
  · intro k hk
    apply hltR k
    unfold ringLen; rw [Nat.mod_eq_of_lt haR]; exact hk

theorem decfloatScale_phase3Pre {arr : List (BitVec 32)} {kP : Nat} {rp32 bits emin sign : BitVec 32}
    (hPre : DecfloatPhase2Pre arr kP rp32 bits emin sign) :
    let zStrip := decfloatStripZeros arr kP
    let (arrA, aA, zA, rpA) := decfloatAlign9 arr zStrip rp32
    let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
    let (arrR, aR, zR, rpR, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
    DecfloatPhase3Pre arrR aR zR bits emin sign e2R ∧ rpR = 36#32 :=
  decfloatScale_phase3Pre_gen (fuelL := 6000) (fuelR := 60000) hPre (by omega) (by omega)

end

end VerifiedLibraries.Musl.Floatscan


