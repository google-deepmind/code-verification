/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel

/-!
# `ryu::pretty::format64` Step 3: the `mul_shift_64` lane (`CaseStudies.Ryu.Proofs.Format64.Step3Lane`)

- **Role**: `Role::Proof` (untrusted). Pure `BitVec` facts. The compiled `mul_shift_64(u, (lo, hi), j)`
  computes `mid = umulh(lo, u) + hi * u`, `top = umulh(hi, u) + carry`, then selects
  `top >>> (j - 64)` when bit 6 of the shift amount is set and the funnel
  `(top <<< 1 <<< (127 - j)) ||| (mid >>> (j - 64))` otherwise. For `64 ≤ j < 128` this is
  `mulShift64 u (lo, hi) j`.
- **Key Exports**: `mulShift64_lane`, `mulShift64_lane_mod` (the lane equations, stated on the
  shape symbolic execution produces), `shiftAmt_and64_all` (the shift amounts for `64 ≤ j < 128`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## Shift amounts -/

theorem shiftAmt_and64_all : ∀ k < 64,
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (k + 64)) &&& 127#64 ^^^ 274877907008#64)) &&&
        64#64 == 0#64) = true ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (k + 64)) &&& 127#64 ^^^ 274877907008#64))).toNat %
        64 = k ∧
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (~~~BitVec.zeroExtend 64 (BitVec.ofNat 32 (k + 64))))).toNat % 64 = 63 - k := by
  decide +kernel

/-! ## 128-bit arithmetic -/

private theorem or_eq_add_of_dvd_lt {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ha
    rw [h2] at hq
    have ha0 : a % 2 = 0 := by rw [hq, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    have ha_div : a / 2 = 2 ^ k * q := by
      rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    have ha' : (a / 2) % 2 ^ k = 0 := by rw [ha_div, Nat.mul_mod_right]
    have hb' : b / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [h2] at hb)
    have hrec := ih ha' hb'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, ha0]
      simp [show (a + b) % 2 = b % 2 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (a + b) / 2 = a / 2 + b / 2 by omega, ← hrec, Nat.testBit_or]

private theorem umulh_toNat (x y : BitVec 64) :
    (BitVec.truncate 64 ((BitVec.zeroExtend 128 x * BitVec.zeroExtend 128 y) >>> 64)).toNat =
      x.toNat * y.toNat / 2 ^ 64 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hmul : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by decide
  have hdiv : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' hx hy
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt hdiv]

/-- Adding `a < 2^64` and `b < 2^64` with carry into `h + 1 < 2^64`. -/
private theorem carry_toNat (a b hh : BitVec 64) (hlt : hh.toNat + 1 < 2 ^ 64) :
    (if a.ule (a + b) = true then hh else hh + 1#64).toNat * 2 ^ 64 + (a + b).toNat =
      hh.toNat * 2 ^ 64 + (a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hmid : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  have h1 : (hh + 1#64).toNat = hh.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases hab : a.toNat + b.toNat < 2 ^ 64
  · have hule : a.ule (a + b) = true := by
      rw [BitVec.ule, decide_eq_true_eq, hmid, Nat.mod_eq_of_lt hab]; omega
    simp only [hule, ite_true, hmid, Nat.mod_eq_of_lt hab]
  · have hule : a.ule (a + b) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, hmid]; omega
    simp only [hule, Bool.false_eq_true, ite_false, h1, hmid]
    omega

/-- The funnel shift `(top <<< 1 <<< (63 - k)) ||| (mid >>> k)` for `k < 64`. -/
private theorem funnel_toNat (top mid : BitVec 64) (k : Nat) (hk : k < 64) :
    ((top <<< 1 <<< (63 - k)) ||| (mid >>> k)).toNat =
      (top.toNat * 2 ^ 64 + mid.toNat) / 2 ^ k % 2 ^ 64 := by
  rw [← BitVec.shiftLeft_add, show 1 + (63 - k) = 64 - k by omega]
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hPQ : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hmid : mid.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hP, hPQ]; exact mid.isLt
  have hshl : (top <<< (64 - k)).toNat = top.toNat % 2 ^ k * 2 ^ (64 - k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hPQ, Nat.mul_comm (2 ^ (64 - k)) (2 ^ k),
      Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, hshl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    or_eq_add_of_dvd_lt (Nat.mul_mod_left _ _) hmid]
  have hsplit : top.toNat * 2 ^ 64 + mid.toNat =
      mid.toNat + (top.toNat * 2 ^ (64 - k)) * 2 ^ k := by
    rw [Nat.mul_assoc, hPQ, Nat.add_comm]
  rw [hsplit, Nat.add_mul_div_right _ _ hP, ← hPQ, Nat.mod_mul]
  have h1 : (mid.toNat / 2 ^ k + top.toNat * 2 ^ (64 - k)) % 2 ^ (64 - k) =
      mid.toNat / 2 ^ k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]
  have h2 : (mid.toNat / 2 ^ k + top.toNat * 2 ^ (64 - k)) / 2 ^ (64 - k) =
      mid.toNat / 2 ^ k / 2 ^ (64 - k) + top.toNat :=
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)
  rw [h1, h2, Nat.div_eq_of_lt hmid, Nat.zero_add, Nat.mul_comm (2 ^ (64 - k)), Nat.add_comm]

/-! ## The lane -/

/-- One `mul_shift_64` lane: multiplier `u` (`u.toNat = n`), table entry `(lo, hi)`,
    shift `jx = j` with `64 ≤ j < 128`. -/
theorem mulShift64_lane (u : BitVec 64) (n lo hi j : Nat) (jx : BitVec 32)
    (hu : u.toNat = n) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) (hjx : jx = BitVec.ofNat 32 j) :
    (if ¬(BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64)) &&& 64#64 == 0#64) = true then
        (if (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64)).ule
            (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) >>>
          ((BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64))).toNat % 64)
      else
        (if (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64)).ule
            (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) <<< 1 <<<
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 jx))).toNat % 64) |||
        (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
            BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) >>>
          ((BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64))).toNat % 64)) =
      BitVec.ofNat 64 (mulShift64 n (lo, hi) j) := by
  subst hjx hu
  obtain ⟨hz, hsh, hnot⟩ := shiftAmt_and64_all (j - 64) (by omega)
  rw [show j - 64 + 64 = j by omega] at hz hsh hnot
  simp only [hz, not_true_eq_false, ite_false]
  rw [hsh, hnot]
  generalize hA : BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
    BitVec.zeroExtend 128 u) >>> 64) = A
  generalize hH : BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
    BitVec.zeroExtend 128 u) >>> 64) = H
  have hAn : A.toNat = lo * u.toNat / 2 ^ 64 := by
    rw [← hA, umulh_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo]
  have hHn : H.toNat = hi * u.toNat / 2 ^ 64 := by
    rw [← hH, umulh_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  have hBn : (BitVec.ofNat 64 hi * u).toNat = hi * u.toNat % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  have hHlt : H.toNat + 1 < 2 ^ 64 := by
    rw [hHn]
    have hu := u.isLt
    have : hi * u.toNat < (2 ^ 64 - 1) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) hu (by decide)
    have : hi * u.toNat / 2 ^ 64 < 2 ^ 64 - 1 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [funnel_toNat _ _ (j - 64) (by omega), carry_toNat _ _ _ hHlt, hAn, hHn, hBn,
    BitVec.toNat_ofNat, mulShift64]
  have hdm := Nat.div_add_mod (hi * u.toNat) (2 ^ 64)
  have hmod : ((u.toNat * lo / 2 ^ 64 + u.toNat * hi) / 2 ^ (j - 64)) % 2 ^ 64 % 2 ^ 64 =
      ((u.toNat * lo / 2 ^ 64 + u.toNat * hi) / 2 ^ (j - 64)) % 2 ^ 64 := Nat.mod_mod _ _
  rw [hmod, Nat.mul_comm u.toNat lo, Nat.mul_comm u.toNat hi]
  congr 2
  rw [Nat.mul_comm (hi * u.toNat / 2 ^ 64)] at *
  omega

/-! ## The lane with a shift known modulo `128` -/

private theorem andMask_eq (jx jy : BitVec 32) (h : jx.toNat % 128 = jy.toNat % 128) :
    BitVec.zeroExtend 64 jx &&& 127#64 = BitVec.zeroExtend 64 jy &&& 127#64 := by
  apply BitVec.eq_of_toNat_eq
  have e : ∀ x : BitVec 32, (BitVec.zeroExtend 64 x &&& 127#64).toNat = x.toNat % 128 := by
    intro x
    rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := x.isLt; omega : x.toNat < 2 ^ 64),
      show (127#64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e, e, h]

private theorem notMask_eq (jx jy : BitVec 32) (h : jx.toNat % 128 = jy.toNat % 128) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 jx))).toNat % 64 =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 jy))).toNat % 64 := by
  have e : ∀ x : BitVec 32,
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 x))).toNat % 64 =
        (2 ^ 64 - 1 - x.toNat) % 2 ^ 32 % 64 := by
    intro x
    have hx := x.isLt
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (a := (2 ^ 64 - 1 - x.toNat) % 2 ^ 32) (by omega)]
  have hx := jx.isLt
  have hy := jy.isLt
  rw [e, e]
  omega

/-- `mulShift64_lane` for a shift register known only modulo `128`. -/
theorem mulShift64_lane_mod (u : BitVec 64) (n lo hi j : Nat) (jx : BitVec 32)
    (hu : u.toNat = n) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) (hjx : jx.toNat % 128 = j) :
    (if ¬(BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64)) &&& 64#64 == 0#64) = true then
        (if (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64)).ule
            (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) >>>
          ((BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64))).toNat % 64)
      else
        (if (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64)).ule
            (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
              BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) = true then
          BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64)
        else BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 hi) *
            BitVec.zeroExtend 128 u) >>> 64) + 1#64) <<< 1 <<<
          ((BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 jx))).toNat % 64) |||
        (BitVec.truncate 64 ((BitVec.zeroExtend 128 (BitVec.ofNat 64 lo) *
            BitVec.zeroExtend 128 u) >>> 64) + BitVec.ofNat 64 hi * u) >>>
          ((BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 jx &&& 127#64 ^^^ 274877907008#64))).toNat % 64)) =
      BitVec.ofNat 64 (mulShift64 n (lo, hi) j) := by
  have hj : jx.toNat % 128 = (BitVec.ofNat 32 j).toNat % 128 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [andMask_eq jx (BitVec.ofNat 32 j) hj, notMask_eq jx (BitVec.ofNat 32 j) hj]
  exact mulShift64_lane u n lo hi j _ hu hlo hhi hj1 hj2 rfl

end CaseStudies.Ryu
