/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.X86.Format64.Common
public import CaseStudies.Ryu.Proofs.Math.D2DModel

import CaseStudies.Ryu.Proofs.Shared.Format64.Step3Cert
import CaseStudies.Ryu.Proofs.Shared.Format64.Step3NegCert

/-!
# Step 3 (`e2 < 0`) & Shared Step 3 Helpers of `format64` (`CaseStudies.Ryu.Proofs.X86.Format64.Step3`)

Proves the negative-exponent branch (`blk 12..17, 22..24`) and shared `mul_shift_64` / comparison
helpers reused by `Step3Pos`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format64

open AsmCore AtomSep
open _root_.X86.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.Program
open CaseStudies.Ryu CaseStudies.Ryu.X86
open scoped X86.SepNotation

local macro "norm_l2" : tactic =>
  `(tactic| simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, W.bits, evalBinOp])

/-! ## 1. x86-64 Exponent & `mul_shift_64` Lane Lemmas -/

private def x86NegQ32 (me2 : Nat) : BitVec 32 :=
  (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int)))) * 4294234373#32) >>> 20 -
    BitVec.truncate 32 (bvInsertBits 0 8 0#64
      (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32 (BitVec.ofInt 32 (-(me2 : Int)))
          (BitVec.truncate 32 (-1#64)) = true then 1#64 else 0#64))

private def x86NegOk (me2 : Nat) : Bool :=
  (x86NegQ32 me2 == BitVec.ofNat 32 (f64s3NegQ me2)) &&
  ((BitVec.truncate 8 (BitVec.ofNat 32 (f64s3NegQ me2) -
    ((BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) * 65891505#32) >>> 19) +
      124#8 &&& 127#8 ^^^ 64#8) == BitVec.ofNat 8 (f64s3NegJ me2 - 64)) &&
  (0#32 - (BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) ==
    BitVec.ofNat 32 (negI me2)) &&
  (BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2) ==
    BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)))

private theorem x86NegOk_all : ∀ me2 < 1077, 1 ≤ me2 → x86NegOk me2 = true := by decide +kernel

private theorem x86_neg_q (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076)
    (c : BitVec 64) (hc : c = -1#64) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int)))) * 4294234373#32) >>> 20 -
      BitVec.truncate 32 (bvInsertBits 0 8 0#64
        (if evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w32 (BitVec.ofInt 32 (-(me2 : Int)))
            (BitVec.truncate 32 c) = true then 1#64 else 0#64)) =
    BitVec.ofNat 32 (f64s3NegQ me2) := by
  subst hc
  have h := x86NegOk_all me2 (by omega) h1
  simp only [x86NegOk, x86NegQ32, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

private theorem x86_neg_j (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (BitVec.truncate 8 (BitVec.ofNat 32 (f64s3NegQ me2) -
      ((BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) * 65891505#32) >>> 19) +
        124#8 &&& 127#8 ^^^ 64#8) =
    BitVec.ofNat 8 (f64s3NegJ me2 - 64) := by
  have h := x86NegOk_all me2 (by omega) h1
  simp only [x86NegOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

private theorem x86_neg_i (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    0#32 - (BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2)) =
    BitVec.ofNat 32 (negI me2) := by
  have h := x86NegOk_all me2 (by omega) h1
  simp only [x86NegOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private theorem x86_neg_e10 (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    BitVec.ofInt 32 (-(me2 : Int)) + BitVec.ofNat 32 (f64s3NegQ me2) =
    BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)) := by
  have h := x86NegOk_all me2 (by omega) h1
  simp only [x86NegOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private theorem bvInsertBits_0_8_and63 (junk : BitVec 64) (k : Nat) (hk : k < 64) :
    bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 k)) &&& 63#64 =
      BitVec.ofNat 64 k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
  by_cases hi6 : i < 6
  · have h63 : Nat.testBit 63 i = true := by
      have : ∀ j : Fin 6, Nat.testBit 63 j.val = true := by decide
      exact this ⟨i, hi6⟩
    have h255 : Nat.testBit 255 i = true := by
      have : ∀ j : Fin 6, Nat.testBit 255 j.val = true := by decide
      exact this ⟨i, hi6⟩
    have hi8 : i < 8 := by omega
    simp [h63, h255, hi8, hi, show ¬(i < 0) by omega, Nat.sub_zero]
  · have h63 : Nat.testBit 63 i = false := by
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hi6]
    have hkBit : Nat.testBit k i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)))
    simp [h63, hkBit]

private theorem bvInsertBits_0_8_truncate8 (junk v : BitVec 64) :
    (bvInsertBits 0 8 junk v).truncate 8 = v.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  have h255 : Nat.testBit 255 i = true := by
    have : ∀ j : Fin 8, Nat.testBit 255 j.val = true := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  simp [hi, h255, show i < 64 by omega, show ¬(i < 0) by omega]

private theorem shift8_bit6_zero (k : Nat) (hk : k < 64) :
    (BitVec.ofNat 8 k &&& 64#8 == 0#8) = true := by
  have : ∀ j : Fin 64, (BitVec.ofNat 8 j.val &&& 64#8 == 0#8) = true := by decide
  exact this ⟨k, hk⟩

private theorem or_eq_add_of_dvd_lt {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  induction k generalizing a b with
  | zero =>
    have h0 : b = 0 := by omega
    subst h0; simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero ha
    rw [h2] at hq
    have ha0 : a % 2 = 0 := by rw [hq, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    have ha_div : a / 2 = 2 ^ k * q := by rw [hq, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    have ha' : (a / 2) % 2 ^ k = 0 := by rw [ha_div, Nat.mul_mod_right]
    have hb' : b / 2 < 2 ^ k := Nat.div_lt_of_lt_mul (by rwa [h2] at hb)
    have hrec := ih ha' hb'
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, ha0]
      simp [show (a + b) % 2 = b % 2 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (a + b) / 2 = a / 2 + b / 2 by omega, ← hrec, Nat.testBit_or]

private theorem shrd_toNat (top mid : BitVec 64) (k : Nat) (hk1 : 0 < k) (hk2 : k < 64) :
    ((mid >>> k) ||| (top <<< (64 - k))).toNat =
      (top.toNat * 2 ^ 64 + mid.toNat) / 2 ^ k % 2 ^ 64 := by
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  have hPQ : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hmid : mid.toNat / 2 ^ k < 2 ^ (64 - k) := by
    rw [Nat.div_lt_iff_lt_mul hP, hPQ]; exact mid.isLt
  have hshl : (top <<< (64 - k)).toNat = top.toNat % 2 ^ k * 2 ^ (64 - k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hPQ, Nat.mul_comm (2 ^ (64 - k)) (2 ^ k),
      Nat.mul_mod_mul_right]
  rw [BitVec.or_comm, BitVec.toNat_or, hshl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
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

/-- Single x86-64 `mul_shift_64` lane (`mul` + `mul` + `add`/`adc` + `shrd`) for `64 ≤ j < 128`. -/
private theorem x86_mulShift64_lane (u junk : BitVec 64) (n lo hi j : Nat)
    (hu : u.toNat = n) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) :
    (if (BitVec.ofNat 8 (j - 64) &&& 64#8 == 0#8) = true then
      if (bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64 == 0#64) = true then
        BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)
      else
        (BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)) >>>
          ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64).toNat % 64) |||
        evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
          (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
            (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) <<<
          ((64#64 - (bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64)).toNat % 64)
    else
      evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
        (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
          (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) >>>
        ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64)))).toNat % 64)) =
    BitVec.ofNat 64 (mulShift64 n (lo, hi) j) := by
  subst hu
  have hk : j - 64 < 64 := by omega
  rw [shift8_bit6_zero (j - 64) hk]; simp only [↓reduceIte]; rw [bvInsertBits_0_8_and63 junk (j - 64) hk]
  have hLoN : (BitVec.ofNat 64 lo).toNat = lo := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo]
  have hHiN : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi]
  have hKN : (BitVec.ofNat 64 (j - 64)).toNat = j - 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMulLo : lo * u.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' hlo u.isLt
  have hMulHi : hi * u.toNat / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : hi * u.toNat < (2 ^ 64 - 1) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) u.isLt (by decide)
    have : hi * u.toNat / 2 ^ 64 < 2 ^ 64 - 1 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; exact this
    omega
  rw [hLoN, hHiN]
  have hA : (BitVec.ofNat 64 hi * u).toNat = hi * u.toNat % 2 ^ 64 := by
    rw [BitVec.toNat_mul, hHiN]
  have hB : (BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)).toNat = lo * u.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMulLo]
  have hH : (BitVec.ofNat 64 (hi * u.toNat / 2 ^ 64)).toNat = hi * u.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdm := Nat.div_add_mod (hi * u.toNat) (2 ^ 64)
  by_cases hk0 : j - 64 = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte, mulShift64, Nat.pow_zero, Nat.div_one]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hA, hB, BitVec.toNat_ofNat, Nat.mod_mod]
    have hEq : (hi * u.toNat % 2 ^ 64 + lo * u.toNat / 2 ^ 64) % 2 ^ 64 =
        (u.toNat * lo / 2 ^ 64 + u.toNat * hi) % 2 ^ 64 := by
      rw [Nat.mul_comm u.toNat lo, Nat.mul_comm u.toNat hi, Nat.add_comm]
      have h1 : hi * u.toNat = (hi * u.toNat / 2 ^ 64) * 2 ^ 64 + hi * u.toNat % 2 ^ 64 := by omega
      conv => rhs; rw [h1]
      rw [Nat.add_comm ((hi * u.toNat / 2 ^ 64) * 2 ^ 64), ← Nat.add_assoc,
        Nat.add_mul_mod_self_right]
    exact hEq
  · have hNe : (BitVec.ofNat 64 (j - 64) == 0#64) = false := by
      simp only [Bool.eq_false_iff]
      intro h; have h1 := congrArg BitVec.toNat (eq_of_beq h); rw [hKN] at h1; exact hk0 h1
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hKMod : (BitVec.ofNat 64 (j - 64)).toNat % 64 = j - 64 := by rw [hKN]; omega
    have hSubK : (64#64 - BitVec.ofNat 64 (j - 64)).toNat % 64 = 64 - (j - 64) := by
      rw [BitVec.toNat_sub, hKN, show (64#64).toNat = 64 from rfl]; omega
    rw [hKMod, hSubK]
    apply BitVec.eq_of_toNat_eq
    rw [shrd_toNat _ _ (j - 64) (by omega) hk, BitVec.toNat_ofNat, mulShift64, Nat.mod_mod]
    have hCarry : (evalAdc W.w64 (BitVec.ofNat 64 (hi * u.toNat / 2 ^ 64)) 0#64
        (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
          (BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)))).toNat * 2 ^ 64 +
        (BitVec.ofNat 64 hi * u + BitVec.ofNat 64 (lo * u.toNat / 2 ^ 64)).toNat =
        lo * u.toNat / 2 ^ 64 + hi * u.toNat := by
      unfold evalAdc evalOvfPred
      simp only [W.bits, BitVec.add_zero, hA, hB, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : hi * u.toNat / 2 ^ 64 < 2 ^ 64)]
      by_cases hov : 2 ^ 64 ≤ hi * u.toNat % 2 ^ 64 + lo * u.toNat / 2 ^ 64
      · simp only [hov, decide_true, ↓reduceIte, Nat.mod_eq_of_lt hMulHi]
        omega
      · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
    rw [hCarry, Nat.mul_comm u.toNat lo, Nat.mul_comm u.toNat hi]

private theorem neg_pow2_check (v q : Nat) (hv : v < 2 ^ 64) (hq : q < 64) :
    (BitVec.ofNat 64 v &&& ~~~(BitVec.allOnes 64 <<< ((BitVec.zeroExtend 64 (BitVec.ofNat 32 q)).toNat % 64)) == 0#64) =
      multipleOfPowerOf2 v q :=
  neg_bics v q hv hq rfl

public section

theorem bvInsertBits_0_8_truncate8_pub (junk v : BitVec 64) :
    (bvInsertBits 0 8 junk v).truncate 8 = v.truncate 8 :=
  bvInsertBits_0_8_truncate8 junk v

theorem x86_mulShift64_lane_pub (u junk : BitVec 64) (m lo hi j : Nat)
    (hm : u.toNat = m) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (hj1 : 64 ≤ j) (hj2 : j < 128) :
    (if ((BitVec.ofNat 8 (j - 64) &&& 64#8) == 0#8) = true then
      if ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64) == 0#64) = true then
        BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)
      else
        (BitVec.ofNat 64 hi * u + BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64)) >>>
            ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64).toNat % 64) |||
          evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
              (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
                (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) <<<
            ((64#64 - (bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64))) &&& 63#64)).toNat % 64)
    else
      evalAdc W.w64 (BitVec.ofNat 64 ((BitVec.ofNat 64 hi).toNat * u.toNat / 2 ^ 64)) 0#64
          (evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 hi * u)
            (BitVec.ofNat 64 ((BitVec.ofNat 64 lo).toNat * u.toNat / 2 ^ 64))) >>>
        ((bvInsertBits 0 8 junk (BitVec.zeroExtend 64 (BitVec.ofNat 8 (j - 64)))).toNat % 64)) =
    BitVec.ofNat 64 (mulShift64 m (lo, hi) j) :=
  x86_mulShift64_lane u junk m lo hi j hm hlo hhi hj1 hj2

theorem u32_cmp_ge_ofNat (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32 (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) =
      decide (b ≤ a) := by
  simp only [L2.cmpPredInvert, evalCmpPred, BitVec.ule, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem u8_and1_eq0_iff (m2 : Nat) :
    evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w8 (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8) 0#8 =
      decide (m2 % 2 ≠ 0) := by
  simp only [L2.cmpPredInvert, evalCmpPred]
  have hAnd : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8).toNat = m2 % 2 := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64),
      BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  by_cases h : m2 % 2 = 0
  · have hz : BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 = 0#8 :=
      BitVec.eq_of_toNat_eq (by rw [hAnd, h]; rfl)
    rw [hz]; simp [h]
  · have hnz : BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 ≠ 0#8 := fun heq =>
      h (by have := congrArg BitVec.toNat heq; rw [hAnd] at this; exact this)
    have hne : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8 != 0#8) = true :=
      bne_iff_ne.mpr hnz
    rw [hne]; simp [h]

set_option maxRecDepth 32768 in
/-- Step 3 negative exponent (`e2 < 0`, `blk 12..17, 22..24`): dispatches into `blk 30` (common)
    or `blk 32` (general) with the exact `d2dStep3Neg me2 m2 mms (m2 % 2 == 0)` state. -/
theorem step3_neg_correct {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {tls : Option (BitVec 64)} {x p : BitVec 64}
    {ab : AllocaId → BitVec 64} {bufS : List (BitVec 8)} {sign : Bool}
    (me2 m2 mms : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076)
    (hm1 : 1 ≤ m2) (hm2 : m2 < 2 ^ 53) (hmms : mms ≤ 1)
    (hCommon :
      let s := d2dStep3Neg me2 m2 mms (m2 % 2 == 0)
      s.vmTz = false → s.vrTz = false →
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
        f64Wp runCfg pl ctx tls x p ab 30
          [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
           .int .w64 0xcccccccccccccccd#64,
           .int .w64 (BitVec.ofNat 64 s.vr),
           .int .w64 (BitVec.ofNat 64 s.vm),
           .int .w64 (BitVec.ofNat 64 s.vp)])
    (hGeneral :
      let s := d2dStep3Neg me2 m2 mms (m2 % 2 == 0)
      (s.vmTz = true ∨ s.vrTz = true) →
      ∀ (vmTzReg vrTzReg : BitVec 64),
        vmTzReg.truncate 8 = BitVec.ofNat 8 s.vmTz.toNat →
        vrTzReg.truncate 8 = BitVec.ofNat 8 s.vrTz.toNat →
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
          f64Wp runCfg pl ctx tls x p ab 32
            [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 s.e10)),
             .int .w64 0xcccccccccccccccd#64,
             .int .w64 (BitVec.ofNat 64 s.vr),
             .int .w64 vmTzReg,
             .int .w64 (BitVec.ofNat 64 s.vm),
             .int .w64 (BitVec.ofNat 64 s.vp),
             .int .w64 vrTzReg]) :
    (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      f64Wp runCfg pl ctx tls x p ab 12
        [.int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (-(me2 : Int)))),
         .int .w64 0xcccccccccccccccd#64,
         .int .w64 (bvInsertBits 0 8 p (BitVec.ofNat 64 mms)),
         .int .w64 (BitVec.ofNat 64 (4 * m2)),
         .int .w64 (BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 mms))] := by
  unfold f64Wp
  prog_steps
  obtain ⟨hiLt, hj1, hj2, hqLt⟩ := neg_bounds me2 h1 h2
  obtain ⟨hLoLt, hHiLt⟩ := pow5Split_lt (negI me2) hiLt
  let q := f64s3NegQ me2
  let i := negI me2
  let j := f64s3NegJ me2
  unfold f64Ro
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      (X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
       X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
       f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS))) ?_
  have hAddrLo : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 3 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i) := by
    rw [f64_symAddr_3, neg_addr me2 h1 h2, BitVec.add_comm]
  refine f64_load_u64_slice (off := 16 * i)
    (by simp only [envGet]; norm_l2; rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_i me2 h1 h2]; exact hAddrLo)
    (by rw [pow5SplitBytes_length]; omega) ?_
  rw [pow5Split_word64_lo i hiLt]
  prog_steps
  have hAddrHi : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) <<< 4 +
      (f64Arch runCfg pl ctx tls).symAddr (f64Env pl ctx tls).toV4 4 =
      pl.atomAddr pow5SplitAtomId + BitVec.ofNat 64 (16 * i + 8) := by
    rw [f64_symAddr_4, neg_addr me2 h1 h2,
      BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm 8#64, ← BitVec.add_assoc, add_ofNat_add8]
  refine f64_load_u64_slice (off := 16 * i + 8)
    (by simp only [envGet]; norm_l2; rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_i me2 h1 h2]; exact hAddrHi)
    (by rw [pow5SplitBytes_length]; omega) ?_
  rw [pow5Split_word64_hi i hiLt]
  prog_steps; norm_l2
  rw [x86_neg_q me2 h1 h2 _ (by decide), x86_neg_j me2 h1 h2, x86_neg_e10 me2 h1 h2]
  have hMp : (BitVec.ofNat 64 (4 * m2) ||| 2#64).toNat = 4 * m2 + 2 := mp_toNat m2 (by omega)
  have hMm : (BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) + BitVec.ofNat 64 (4 * m2)).toNat =
      4 * m2 - 1 - mms := by
    rw [BitVec.add_comm]
    have hEq : BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) =
        BitVec.signExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms)))) := by
      rcases (by omega : mms = 0 ∨ mms = 1) with rfl | rfl <;> decide
    rw [hEq]; exact mm_toNat m2 mms (by omega) hm1 hmms
  have hMv : (BitVec.ofNat 64 (4 * m2)).toNat = 4 * m2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [x86_mulShift64_lane (BitVec.ofNat 64 (4 * m2)) _ (4 * m2) _ _ j hMv hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane (BitVec.ofNat 64 (4 * m2) ||| 2#64) _ (4 * m2 + 2) _ _ j hMp hLoLt hHiLt hj1 hj2,
      x86_mulShift64_lane (BitVec.signExtend 64 (~~~BitVec.ofNat 32 mms) + BitVec.ofNat 64 (4 * m2)) _
        (4 * m2 - 1 - mms) _ _ j hMm hLoLt hHiLt hj1 hj2]
  have hCmp2 : evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32 (BitVec.ofNat 32 q)
      (BitVec.truncate 32 2#64) = decide (2 ≤ q) := u32_cmp_ge_ofNat q 2 (by omega) (by decide)
  rw [hCmp2]
  have hPermBack : (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
      X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
      f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) ⊢
      (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
    unfold f64Ro; sep_perm
  split
  · -- `q ≥ 2` (`blk 15`)
    rename_i hGe2
    have hGe2' : 2 ≤ q := of_decide_eq_true hGe2
    prog_steps; norm_l2
    have hCmp63 : evalCmpPred (L2.cmpPredInvert CmpPred.ult) W.w32
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q))) (BitVec.truncate 32 63#64) =
        decide (63 ≤ q) := by
      have hT : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)) = BitVec.ofNat 32 q := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
      rw [hT]; exact u32_cmp_ge_ofNat q 63 (by omega) (by decide)
    rw [hCmp63]; split
    · -- `q ≥ 63` (`blk 17` -> `blk 30`)
      rename_i hGe63
      have hGe63' : 63 ≤ q := of_decide_eq_true hGe63
      prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), false, false⟩ := by
        simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
          show ¬(f64s3NegQ me2 < 63) by omega, ↓reduceIte, q]
      refine X86.Entails.trans hPermBack ?_
      have hC := hCommon (by rw [hModel]) (by rw [hModel])
      simpa only [hModel, negV, f64Wp] using hC
    · -- `2 ≤ q < 63` (`blk 16`)
      rename_i hLt63
      have hLt63' : q < 63 := by
        by_cases h : 63 ≤ q
        · exact absurd (decide_eq_true h) hLt63
        · omega
      prog_steps
      rw [neg_bics (4 * m2) q (by omega) (by omega) (by decide)]; split
      · -- `multipleOfPowerOf2 (4 * m2) q = true` -> `blk 23` -> `blk 24` -> `blk 32`
        rename_i hDiv2
        prog_steps_block; prog_steps_block
        have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
            ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
              (q : Int) - (me2 : Int), false, true⟩ := by
          simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
            show f64s3NegQ me2 < 63 by omega, ↓reduceIte, q, hDiv2]
        refine X86.Entails.trans hPermBack ?_
        have hG := hGeneral (by rw [hModel]; exact Or.inr rfl) 0#64
          (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
          (by rw [hModel]; rfl) (by rw [hModel, bvInsertBits_0_8_truncate8]; rfl)
        simpa only [hModel, negV, f64Wp] using hG
      · -- `multipleOfPowerOf2 (4 * m2) q = false` -> `blk 17` -> `blk 30`
        rename_i hNotDiv2
        have hDiv2F : multipleOfPowerOf2 (4 * m2) q = false := Bool.eq_false_iff.mpr hNotDiv2
        prog_steps_block
        have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
            ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
              (q : Int) - (me2 : Int), false, false⟩ := by
          simp only [d2dStep3Neg_eq, show ¬(f64s3NegQ me2 ≤ 1) by omega,
            show f64s3NegQ me2 < 63 by omega, ↓reduceIte, q, hDiv2F]
        refine X86.Entails.trans hPermBack ?_
        have hC := hCommon (by rw [hModel]) (by rw [hModel])
        simpa only [hModel, negV, f64Wp] using hC
  · -- `q ≤ 1` (`blk 13`): loads `ab 0` low byte (`m2 % 2`)
    rename_i hLt2
    have hLe1 : q ≤ 1 := by
      by_cases h : 2 ≤ q
      · exact absurd (decide_eq_true h) hLt2
      · omega
    prog_steps
    unfold f64Stack3
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        (X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
         X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
         X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
         X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
         X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
         X86.ptsTo p .full bufS))) ?_
    refine f64_load_slot64_u8 (addr := ab 0) (v := BitVec.ofNat 64 m2) (by simp [envGet]) ?_
    prog_steps
    rw [u8_and1_eq0_iff m2]
    have hPermBack2 : (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 (BitVec.ofNat 64 m2)) ∗
        X86.ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes ∗
        X86.ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes ∗
        X86.ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 p) ∗
        X86.ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 sign.toNat)) ∗
        X86.ptsTo p .full bufS) ⊢
        (f64Ro pl ∗ f64Stack3 ab (BitVec.ofNat 64 m2) p (BitVec.ofNat 64 sign.toNat) ∗ X86.ptsTo p .full bufS) := by
      unfold f64Ro f64Stack3; sep_perm
    split
    · -- `m2 % 2 ≠ 0` (`acceptBounds = false`): `blk 22` -> `blk 23` -> `blk 24` -> `blk 32`
      rename_i hOdd
      have hOdd' : m2 % 2 ≠ 0 := of_decide_eq_true hOdd
      prog_steps_block; prog_steps_block; prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, wsub64 (negV (4 * m2 + 2) me2) 1, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), false, true⟩ := by
        simp only [d2dStep3Neg_eq, show f64s3NegQ me2 ≤ 1 by omega,
          show (m2 % 2 == 0) = false by simp [hOdd'], Bool.false_eq_true, ↓reduceIte, q]
      have hVpSub : BitVec.ofNat 64 (negV (4 * m2 + 2) me2) - 1#64 =
          BitVec.ofNat 64 (wsub64 (negV (4 * m2 + 2) me2) 1) :=
        neg_ofNat_sub_wsub _ 1 (Nat.mod_lt _ (by decide)) (by decide)
      have hEta : ((pow5Split (negI me2)).1, (pow5Split (negI me2)).2) = pow5Split (negI me2) := rfl
      refine X86.Entails.trans hPermBack2 ?_
      have hG := hGeneral (by rw [hModel]; exact Or.inr rfl) 0#64
        (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
        (by rw [hModel]; rfl) (by rw [hModel, bvInsertBits_0_8_truncate8]; rfl)
      rw [hModel] at hG
      simpa only [negV, f64Wp, hEta, hVpSub, j] using hG
    · -- `m2 % 2 = 0` (`acceptBounds = true`): `blk 14` -> `blk 24` -> `blk 32`
      rename_i hEven
      have hEven' : m2 % 2 = 0 := Classical.byContradiction fun h => hEven (decide_eq_true h)
      prog_steps_block; prog_steps_block
      have hModel : d2dStep3Neg me2 m2 mms (m2 % 2 == 0) =
          ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
            (q : Int) - (me2 : Int), mms == 1, true⟩ := by
        simp only [d2dStep3Neg_eq, show f64s3NegQ me2 ≤ 1 by omega,
          show (m2 % 2 == 0) = true by simp [hEven'], ↓reduceIte, q]
      refine X86.Entails.trans hPermBack2 ?_
      have hG := hGeneral (by rw [hModel]; exact Or.inr rfl)
        (bvInsertBits 0 8 p (BitVec.ofNat 64 mms))
        (bvInsertBits 0 8 (BitVec.ofNat 64 (4 * m2)) (BitVec.zeroExtend 64 1#8))
        (by rw [hModel, bvInsertBits_0_8_truncate8]
            rcases (by omega : mms = 0 ∨ mms = 1) with rfl | rfl <;> rfl)
        (by rw [hModel, bvInsertBits_0_8_truncate8]; rfl)
      simpa only [hModel, negV, f64Wp] using hG

end

end CaseStudies.Ryu.X86.Format64
