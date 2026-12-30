/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat
public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel

/-!
# IEEE-754 Widening Preservation (`f32 -> f64 -> f128`)

Proves that exact lossless widening (`f32ToF64 : BitVec 32 -> BitVec 64` and
`f64ToF128 : BitVec 64 -> BitVec 128`) preserves `fmtIeeeAtPrec` for every bit pattern
(including `±0`, subnormals, normals, `±∞`, and `NaN`) and every `prec ≥ 1`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-- Pure format-generic IEEE-754 floating-point precision conversion (`.RNE`). -/
@[expose] def fpConvertRN (src dst : AsmCore.FpFormat) (x : BitVec src.width) : BitVec dst.width :=
  let (sign, _, frac) := src.unpackRaw x.toNat
  match src.unpackFp x with
  | .nan _ =>
    let qfrac :=
      if dst.fracBits ≥ src.fracBits then
        (frac ||| (1 <<< (src.fracBits - 1))) <<< (dst.fracBits - src.fracBits)
      else
        (frac >>> (src.fracBits - dst.fracBits)) ||| (1 <<< (dst.fracBits - 1))
    BitVec.ofNat dst.width (dst.packNat sign dst.maxExp qfrac)
  | .inf _ => BitVec.ofNat dst.width (dst.packInf sign)
  | .zero _ => BitVec.ofNat dst.width (dst.packZero sign)
  | .finite _ sig exp2 =>
    BitVec.ofNat dst.width (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN dst sign sig exp2 false)

/-- Pure exact IEEE-754 `binary32` → `binary64` widening conversion (`.RNE`). -/
@[expose] def f32ToF64 (x : BitVec 32) : BitVec 64 :=
  fpConvertRN AsmCore.fpFormat32 AsmCore.fpFormat64 x

private theorem nat_or_mul_pow2_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (a * 2 ^ k).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - (i + 1))) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1; omega
      have hmul : a * 2 ^ k = 2 ^ i * (2 * (a * 2 ^ (k - (i + 1)))) := by
        rw [hpow]; ac_rfl
      rw [hmul, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
      simp
    have h2 : (a * 2 ^ k + b).testBit i = b.testBit i := by
      have hpow : 2 ^ k = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hsp : a * 2 ^ k + b = 2 ^ (i + 1) * (a * 2 ^ (k - (i + 1))) + b := by
        rw [hpow]; ac_rfl
      rw [hsp, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 ^ (i + 1) * (a * 2 ^ (k - (i + 1))) + b) / 2 ^ i =
          2 * (a * 2 ^ (k - (i + 1))) + b / 2 ^ i := by
        have h2i : 2 ^ (i + 1) * (a * 2 ^ (k - (i + 1))) = 2 ^ i * (2 * (a * 2 ^ (k - (i + 1)))) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [h2i, Nat.mul_add_div (Nat.pow_pos (by omega))]
      rw [hdiv]
      simp
    rw [h1, Bool.false_or, h2]
  · have hk_le : k ≤ i := by omega
    have h2 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk_le))
    have h3 : (a * 2 ^ k + b).testBit i = (a * 2 ^ k).testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm a (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [h2, Bool.or_false, h3]

private theorem nat_or_pow2_eq_add {n k : Nat} (h : n < 2 ^ k) : (1 <<< k) ||| n = 2 ^ k + n := by
  have hsh : 1 <<< k = 1 * 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [hsh, nat_or_mul_pow2_eq_add h, Nat.one_mul]

/-- Format positive dyadic `m * 2^e` with sign `sg` at `%.*g` precision `prec`. -/
@[expose] def fmtDyadic (sg : Bool) (prec m : Nat) (e : Int) : List (BitVec 8) :=
  let (num, den, exp10) := normalizeDecimal m e
  let (digits, exp10') := roundDecimalDigits num den exp10 prec
  formatG sg digits exp10' prec

/-- Two positive dyadics with the same exact rational value produce identical `fmtDyadic` output. -/
theorem fmtDyadic_of_same_dyadic (sg : Bool) (prec m1 m2 : Nat) (e1 e2 : Int)
    (hp : 1 ≤ prec)
    (hm1_pos : 0 < m1) (hm1_lt : m1 < 2 ^ 113) (he1_lo : -16494 ≤ e1) (he1_hi : e1 ≤ 16271)
    (hm2_pos : 0 < m2) (hm2_lt : m2 < 2 ^ 113) (he2_lo : -16494 ≤ e2) (he2_hi : e2 ≤ 16271)
    (hval : (if e1 ≥ e2 then m1 * 2 ^ (e1 - e2).toNat else m1) =
            (if e1 ≥ e2 then m2 else m2 * 2 ^ (e2 - e1).toNat)) :
    fmtDyadic sg prec m1 e1 = fmtDyadic sg prec m2 e2 := by
  have hn1 := normalizeDecimal_spec m1 e1 hm1_pos hm1_lt he1_lo he1_hi
  have hn2 := normalizeDecimal_spec m2 e2 hm2_pos hm2_lt he2_lo he2_hi
  have hrat := dyadicEqDecimal_to_ratEq hval hn1.2.2.2 hn2.2.2.2
  have hrc := roundDecimalDigits_congr prec hn1.1 hn1.2.1 hn1.2.2.1 hn2.1 hn2.2.1 hn2.2.2.1 hrat hp
  unfold fmtDyadic
  rcases h1 : normalizeDecimal m1 e1 with ⟨n1, d1, ex1⟩
  rcases h2 : normalizeDecimal m2 e2 with ⟨n2, d2, ex2⟩
  rw [h1, h2] at hrc
  dsimp only at hrc ⊢
  rw [hrc]

/-- Unpacked normal form of `fmtIeeeAtPrec` given explicit `(sign, exp, mant)` witnesses. -/
theorem fmtIeeeAtPrec_eq_of_unpack (bits : Nat) (fmt : IeeeFormat) (prec : Nat)
    (sign : Bool) (exp mant : Nat)
    (hs : (((bits >>> (1 + fmt.expBits + fmt.sigBits - 1)) &&& 1) != 0) = sign)
    (he : ((bits >>> fmt.sigBits) &&& ((1 <<< fmt.expBits) - 1)) = exp)
    (hm : (bits &&& ((1 <<< fmt.sigBits) - 1)) = mant) :
    fmtIeeeAtPrec bits fmt prec =
      if exp == (1 <<< fmt.expBits) - 1 then
        if mant != 0 then bytesOfAscii (if sign then "-nan" else "nan")
        else bytesOfAscii (if sign then "-inf" else "inf")
      else if exp == 0 && mant == 0 then
        bytesOfAscii (if sign then "-0" else "0")
      else
        let (m, e) := if exp == 0 then (mant, 1 - fmt.bias - Int.ofNat fmt.sigBits)
          else ((1 <<< fmt.sigBits) ||| mant, Int.ofNat exp - fmt.bias - Int.ofNat fmt.sigBits)
        fmtDyadic sign prec m e := by
  unfold fmtIeeeAtPrec fmtDyadic
  simp only [hs, he, hm]

private theorem unpack128_pack (sg : Bool) (e128 m128 : Nat)
    (he128 : e128 < 2 ^ 15) (hm128 : m128 < 2 ^ 112) :
    let y := (if sg then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128)
    (((y.toNat >>> (1 + f128Fmt.expBits + f128Fmt.sigBits - 1)) &&& 1) != 0) = sg ∧
    ((y.toNat >>> f128Fmt.sigBits) &&& ((1 <<< f128Fmt.expBits) - 1)) = e128 ∧
    (y.toNat &&& ((1 <<< f128Fmt.sigBits) - 1)) = m128 := by
  have hval_lt : e128 * 2 ^ 112 + m128 < 2 ^ 127 := by
    have : (e128 + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ he128
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at this; omega
  have hval_lt128 : e128 * 2 ^ 112 + m128 < 2 ^ 128 := by
    have : 2 ^ 127 < 2 ^ 128 := by decide
    omega
  have htoNat :
      ((if sg then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128)).toNat =
      (if sg then 2 ^ 127 else 0) + (e128 * 2 ^ 112 + m128) := by
    cases sg
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt128]
    · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt128]
      have h127 : (1#128 <<< 127 : BitVec 128).toNat = 2 ^ 127 := by decide
      rw [h127]
      have := nat_or_pow2_eq_add hval_lt
      simpa [Nat.shiftLeft_eq] using this
  dsimp only [f128Fmt]
  refine ⟨?_, ?_, ?_⟩
  · change (((_ >>> 127) &&& 1) != 0) = sg
    rw [htoNat, Nat.shiftRight_eq_div_pow]
    cases sg
    · simp [Nat.div_eq_of_lt hval_lt]
    · simp [Nat.add_div_left _ (by decide : 0 < 2 ^ 127), Nat.div_eq_of_lt hval_lt]
  · rw [htoNat, Nat.shiftRight_eq_div_pow, show ((1 <<< 15) - 1 : Nat) = 2 ^ 15 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod _ 15]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e128 (2 ^ 112), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hm128, Nat.add_zero, Nat.mod_eq_of_lt he128]
    · simp only [↓reduceIte]
      have hsplit : 2 ^ 127 + (e128 * 2 ^ 112 + m128) = 2 ^ 112 * (2 ^ 15 + e128) + m128 := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_comm (2 ^ 112) e128]
        have : 2 ^ (112 + 15) = 2 ^ 127 := by decide
        omega
      rw [hsplit, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hm128, Nat.add_zero,
          Nat.add_mod_left, Nat.mod_eq_of_lt he128]
  · rw [htoNat, show ((1 <<< 112) - 1 : Nat) = 2 ^ 112 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e128 (2 ^ 112), Nat.mul_add_mod, Nat.mod_eq_of_lt hm128]
    · simp only [↓reduceIte]
      have hsplit : 2 ^ 127 + (e128 * 2 ^ 112 + m128) = 2 ^ 112 * (2 ^ 15 + e128) + m128 := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_comm (2 ^ 112) e128]
        have : 2 ^ (112 + 15) = 2 ^ 127 := by decide
        omega
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hm128]

private theorem f64ToF128_subnormal_fmt (sg : Bool) (mant prec : Nat)
    (hp : 1 ≤ prec) (hmant0 : mant ≠ 0) (hmant_lt : mant < 2 ^ 52) :
    let e128 := 15309 + Nat.log2 mant
    let m128 := (mant - 2 ^ Nat.log2 mant) * 2 ^ (112 - Nat.log2 mant)
    fmtIeeeAtPrec ((if sg then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128)).toNat f128Fmt prec =
      fmtDyadic sg prec mant (1 - f64Fmt.bias - Int.ofNat f64Fmt.sigBits) := by
  intro e128 m128
  have hk_lt : Nat.log2 mant < 52 := by
    by_cases h : Nat.log2 mant < 52
    · exact h
    · have : 2 ^ 52 ≤ 2 ^ Nat.log2 mant := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.log2_self_le hmant0; omega
  have hm_lo : 2 ^ Nat.log2 mant ≤ mant := Nat.log2_self_le hmant0
  have hm_hi : mant < 2 ^ (Nat.log2 mant + 1) := Nat.lt_log2_self
  have hm128_lt : m128 < 2 ^ 112 := by
    dsimp only [m128]
    have hdiff : mant - 2 ^ Nat.log2 mant < 2 ^ Nat.log2 mant := by rw [Nat.pow_succ] at hm_hi; omega
    have hmul := Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 mant))
    rw [← Nat.pow_add] at hmul
    have hsum : Nat.log2 mant + (112 - Nat.log2 mant) = 112 := by omega
    rwa [hsum] at hmul
  have hu := unpack128_pack sg e128 m128 (by omega) hm128_lt
  rw [fmtIeeeAtPrec_eq_of_unpack _ f128Fmt prec sg e128 m128 hu.1 hu.2.1 hu.2.2]
  have he128_ne_max : (e128 == 32767) = false := by simp [e128]; omega
  have he128_ne_0 : (e128 == 0) = false := by simp [e128]
  have hm15 : ((1 <<< 15) - 1 : Nat) = 32767 := by decide
  dsimp only [f128Fmt, f64Fmt]
  simp only [hm15, he128_ne_max, he128_ne_0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hsig_eq : (1 <<< 112) ||| m128 = mant * 2 ^ (112 - Nat.log2 mant) := by
    rw [nat_or_pow2_eq_add hm128_lt]
    have h2112 : 2 ^ 112 = 2 ^ Nat.log2 mant * 2 ^ (112 - Nat.log2 mant) := by
      rw [← Nat.pow_add]; congr 1; omega
    dsimp only [m128]
    rw [h2112, ← Nat.add_mul, Nat.add_sub_cancel' hm_lo]
  have hsig_lt : mant * 2 ^ (112 - Nat.log2 mant) < 2 ^ 113 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hm_hi (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 mant))
    rw [← Nat.pow_add] at h1
    have : Nat.log2 mant + 1 + (112 - Nat.log2 mant) = 113 := by omega
    rwa [this] at h1
  rw [hsig_eq]
  exact fmtDyadic_of_same_dyadic sg prec
    (mant * 2 ^ (112 - Nat.log2 mant)) mant
    (Int.ofNat e128 - 16383 - Int.ofNat 112) (1 - 1023 - Int.ofNat 52) hp
    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hsig_lt
    (by dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega)
    (by dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega)
    (by omega) (Nat.lt_trans hmant_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
    (by decide) (by decide)
    (by
      have hge : ¬ (Int.ofNat e128 - 16383 - Int.ofNat 112 ≥ 1 - 1023 - Int.ofNat 52) := by
        dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega
      simp only [hge, ↓reduceIte]
      have hd : (1 - 1023 - Int.ofNat 52 - (Int.ofNat e128 - 16383 - Int.ofNat 112)).toNat =
          112 - Nat.log2 mant := by dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega
      rw [hd])

private theorem f64ToF128_normal_fmt (sg : Bool) (exp mant prec : Nat)
    (hp : 1 ≤ prec) (_hexp0 : exp ≠ 0) (_hexpMax : exp ≠ 2047) (hexp_lt : exp < 2048) (hmant_lt : mant < 2 ^ 52) :
    let e128 := exp + 15360
    let m128 := mant * 2 ^ 60
    fmtIeeeAtPrec ((if sg then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128)).toNat f128Fmt prec =
      fmtDyadic sg prec (2 ^ 52 + mant) (Int.ofNat exp - 1023 - Int.ofNat 52) := by
  intro e128 m128
  have hm128_lt : m128 < 2 ^ 112 := by
    dsimp only [m128]
    have h1 := Nat.mul_lt_mul_of_pos_right hmant_lt (Nat.pow_pos (by omega) : 0 < 2 ^ 60)
    rw [← Nat.pow_add, show 52 + 60 = 112 from rfl] at h1
    exact h1
  have hu := unpack128_pack sg e128 m128 (by omega) hm128_lt
  rw [fmtIeeeAtPrec_eq_of_unpack _ f128Fmt prec sg e128 m128 hu.1 hu.2.1 hu.2.2]
  have he128_max : (e128 == 32767) = false := by simp [e128]; omega
  have he128_0 : (e128 == 0) = false := by simp [e128]
  have hm15 : ((1 <<< 15) - 1 : Nat) = 32767 := by decide
  dsimp only [f128Fmt]
  simp only [hm15, he128_max, he128_0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hsig128 : (1 <<< 112) ||| m128 = (2 ^ 52 + mant) * 2 ^ 60 := by
    rw [nat_or_pow2_eq_add hm128_lt, Nat.add_mul, ← Nat.pow_add, show 52 + 60 = 112 from rfl]
  have hsig52_lt : 2 ^ 52 + mant < 2 ^ 53 := by
    have : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hsig128_lt : (2 ^ 52 + mant) * 2 ^ 60 < 2 ^ 113 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hsig52_lt (Nat.pow_pos (by omega) : 0 < 2 ^ 60)
    rw [← Nat.pow_add, show 53 + 60 = 113 from rfl] at h1
    exact h1
  rw [hsig128]
  exact fmtDyadic_of_same_dyadic sg prec
    ((2 ^ 52 + mant) * 2 ^ 60) (2 ^ 52 + mant)
    (Int.ofNat e128 - 16383 - Int.ofNat 112) (Int.ofNat exp - 1023 - Int.ofNat 52) hp
    (Nat.mul_pos (Nat.add_pos_left (Nat.pow_pos (by omega)) mant) (Nat.pow_pos (by omega)))
    hsig128_lt
    (by dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega)
    (by dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega)
    (Nat.add_pos_left (Nat.pow_pos (by omega)) mant)
    (Nat.lt_trans hsig52_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by simp only [Int.ofNat_eq_natCast]; omega)
    (by
      have hge : ¬ (Int.ofNat e128 - 16383 - Int.ofNat 112 ≥ Int.ofNat exp - 1023 - Int.ofNat 52) := by
        dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega
      simp only [hge, ↓reduceIte]
      have hd : (Int.ofNat exp - 1023 - Int.ofNat 52 - (Int.ofNat e128 - 16383 - Int.ofNat 112)).toNat = 60 := by
        dsimp only [e128]; simp only [Int.ofNat_eq_natCast]; omega
      rw [hd])

/-- Exact widening preservation from `binary64` to `binary128` via `f64ToF128` (`__extenddftf2`). -/
theorem f64_to_f128_preserves_fmtIeeeAtPrec (d : BitVec 64) (prec : Nat) (hp : 1 ≤ prec) :
    fmtIeeeAtPrec (f64ToF128 d).toNat f128Fmt prec = fmtIeeeAtPrec d.toNat f64Fmt prec := by
  have hsign : (((d.toNat >>> (1 + f64Fmt.expBits + f64Fmt.sigBits - 1)) &&& 1) != 0) = d.msb := by
    change (((d.toNat >>> 63) &&& 1) != 0) = d.msb
    rw [BitVec.msb_eq_decide]
    have hlt : d.toNat < 2 ^ 64 := d.isLt
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    by_cases hge : 2 ^ 63 ≤ d.toNat
    · have hq : d.toNat / 2 ^ 63 = 1 := by
        have h64 : 2 ^ 64 = 2 ^ 63 * 2 := by decide
        have hlt2 : d.toNat / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hge1 : 1 ≤ d.toNat / 2 ^ 63 := Nat.div_pos hge (by decide)
        omega
      simp [hge, hq]
    · have hq : d.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hq]
  let exp := (d.extractLsb' 52 11).toNat
  let mant := (d.extractLsb' 0 52).toNat
  have hexp_eq : ((d.toNat >>> f64Fmt.sigBits) &&& ((1 <<< f64Fmt.expBits) - 1)) = exp := by
    dsimp only [exp, f64Fmt]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        show ((1 <<< 11) - 1 : Nat) = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmant_eq : (d.toNat &&& ((1 <<< f64Fmt.sigBits) - 1)) = mant := by
    dsimp only [mant, f64Fmt]
    rw [BitVec.extractLsb'_toNat, show ((1 <<< 52) - 1 : Nat) = 2 ^ 52 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    simp
  have hexp_lt : exp < 2048 := (d.extractLsb' 52 11).isLt
  have hmant_lt : mant < 2 ^ 52 := (d.extractLsb' 0 52).isLt
  have hf64_rhs := fmtIeeeAtPrec_eq_of_unpack d.toNat f64Fmt prec d.msb exp mant hsign hexp_eq hmant_eq
  rw [hf64_rhs]
  have hm11 : ((1 <<< f64Fmt.expBits) - 1 : Nat) = 2047 := by decide
  rw [hm11]
  by_cases hexp0 : exp = 0
  · by_cases hmant0 : mant = 0
    · have hy : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (0 * 2 ^ 112 + 0) := by
        unfold f64ToF128
        change (if exp == 0 then if mant == 0 then (if d.msb then 1#128 <<< 127 else 0#128) else _ else _) = _
        simp only [hexp0, hmant0, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, BitVec.or_zero]
      rw [hy]
      have hu := unpack128_pack d.msb 0 0 (by decide) (by decide)
      rw [fmtIeeeAtPrec_eq_of_unpack _ f128Fmt prec d.msb 0 0 hu.1 hu.2.1 hu.2.2]
      have hm15 : ((1 <<< f128Fmt.expBits) - 1 : Nat) = 32767 := by decide
      simp only [hexp0, hmant0, hm15, show (0 == 32767) = false by decide,
        show (0 == 2047) = false by decide, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
    · have hy : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) |||
          BitVec.ofNat 128 ((15309 + Nat.log2 mant) * 2 ^ 112 + (mant - 2 ^ Nat.log2 mant) * 2 ^ (112 - Nat.log2 mant)) := by
        unfold f64ToF128
        change (if exp == 0 then if mant == 0 then _ else
          (if d.msb then 1#128 <<< 127 else 0#128) |||
            BitVec.ofNat 128 ((15309 + Nat.log2 mant) * 2 ^ 112 + (mant - 2 ^ Nat.log2 mant) * 2 ^ (112 - Nat.log2 mant)) else _) = _
        have hnz : (mant == 0) = false := beq_false_of_ne hmant0
        simp only [hexp0, hnz, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [hy]
      have hnz : (mant == 0) = false := beq_false_of_ne hmant0
      simp only [hexp0, hnz, show (0 == 2047) = false by decide, beq_self_eq_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact f64ToF128_subnormal_fmt d.msb mant prec hp hmant0 hmant_lt
  · by_cases hexpMax : exp = 2047
    · have hm128_lt : mant * 2 ^ 60 < 2 ^ 112 := by
        have h1 := Nat.mul_lt_mul_of_pos_right hmant_lt (by decide : 0 < 2 ^ 60)
        rwa [← Nat.pow_add] at h1
      have hy : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60) := by
        unfold f64ToF128
        change (if exp == 0 then _ else if exp == 2047 then
          (if d.msb then 1#128 <<< 127 else 0#128) ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60) else _) = _
        simp only [hexpMax, show (2047 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      rw [hy]
      have hu := unpack128_pack d.msb 0x7fff (mant * 2 ^ 60) (by decide) hm128_lt
      rw [fmtIeeeAtPrec_eq_of_unpack _ f128Fmt prec d.msb 0x7fff (mant * 2 ^ 60) hu.1 hu.2.1 hu.2.2]
      have hm15 : ((1 <<< f128Fmt.expBits) - 1 : Nat) = 0x7fff := by decide
      have hne : (mant * 2 ^ 60 != 0) = (mant != 0) := by
        by_cases h : mant = 0
        · simp [h]
        · have hnz : mant * 2 ^ 60 ≠ 0 := Nat.mul_ne_zero h (by decide)
          have h1 : (mant * 2 ^ 60 == 0) = false := beq_false_of_ne hnz
          have h2 : (mant == 0) = false := beq_false_of_ne h
          simp [bne, h1, h2]
      simp only [hexpMax, hm15, hne, beq_self_eq_true, ↓reduceIte]
    · have hy : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60) := by
        unfold f64ToF128
        change (if exp == 0 then _ else if exp == 2047 then _ else
          (if d.msb then 1#128 <<< 127 else 0#128) ||| BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60)) = _
        have h0 : (exp == 0) = false := beq_false_of_ne hexp0
        have hm : (exp == 2047) = false := beq_false_of_ne hexpMax
        simp only [h0, hm, Bool.false_eq_true, ↓reduceIte]
      rw [hy]
      have h0 : (exp == 0) = false := beq_false_of_ne hexp0
      have hm : (exp == 2047) = false := beq_false_of_ne hexpMax
      simp only [h0, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsig52 : (1 <<< f64Fmt.sigBits) ||| mant = 2 ^ 52 + mant := nat_or_pow2_eq_add hmant_lt
      rw [hsig52]
      exact f64ToF128_normal_fmt d.msb exp mant prec hp hexp0 hexpMax hexp_lt hmant_lt

private theorem unpack64_packNat (sg : Bool) (e64 m64 : Nat)
    (he64 : e64 < 2048) (hm64 : m64 < 2 ^ 52) :
    let raw := AsmCore.fpFormat64.packNat sg e64 m64
    let y := BitVec.ofNat 64 raw
    (((y.toNat >>> (1 + f64Fmt.expBits + f64Fmt.sigBits - 1)) &&& 1) != 0) = sg ∧
    ((y.toNat >>> f64Fmt.sigBits) &&& ((1 <<< f64Fmt.expBits) - 1)) = e64 ∧
    (y.toNat &&& ((1 <<< f64Fmt.sigBits) - 1)) = m64 := by
  have hval_lt : e64 * 2 ^ 52 + m64 < 2 ^ 63 := by
    have : (e64 + 1) * 2 ^ 52 ≤ 2048 * 2 ^ 52 := Nat.mul_le_mul_right _ he64
    rw [Nat.add_mul, Nat.one_mul] at this
    have h2 : 2048 * 2 ^ 52 = 2 ^ 63 := by decide
    omega
  have hraw_eq : AsmCore.fpFormat64.packNat sg e64 m64 =
      (if sg then 2 ^ 63 else 0) + (e64 * 2 ^ 52 + m64) := by
    have h1 : (e64 <<< 52) ||| m64 = e64 * 2 ^ 52 + m64 := by
      rw [Nat.shiftLeft_eq]; exact nat_or_mul_pow2_eq_add hm64
    unfold AsmCore.FpFormat.packNat
    have he_mod : e64 % (1 <<< AsmCore.fpFormat64.expBits) = e64 := Nat.mod_eq_of_lt he64
    have hm_mod : m64 % (1 <<< AsmCore.fpFormat64.fracBits) = m64 := Nat.mod_eq_of_lt hm64
    have hfb : AsmCore.fpFormat64.fracBits = 52 := rfl
    have hsf : AsmCore.fpFormat64.expBits + AsmCore.fpFormat64.fracBits = 63 := rfl
    dsimp only
    rw [he_mod, hm_mod, hsf, hfb]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.zero_add]; exact h1
    · simp only [↓reduceIte]; rw [Nat.or_assoc, h1]; exact nat_or_pow2_eq_add hval_lt
  have h64 : 2 ^ 63 + 2 ^ 63 = 2 ^ 64 := by decide
  have hlt64 : AsmCore.fpFormat64.packNat sg e64 m64 < 2 ^ 64 := by
    rw [hraw_eq]; cases sg <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;> omega
  have htoNat : (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sg e64 m64)).toNat =
      (if sg then 2 ^ 63 else 0) + (e64 * 2 ^ 52 + m64) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hraw_eq]
  dsimp only [f64Fmt]
  refine ⟨?_, ?_, ?_⟩
  · change (((_ >>> 63) &&& 1) != 0) = sg
    rw [htoNat, Nat.shiftRight_eq_div_pow]
    cases sg
    · simp [Nat.div_eq_of_lt hval_lt]
    · simp [Nat.add_div_left _ (by decide : 0 < 2 ^ 63), Nat.div_eq_of_lt hval_lt]
  · rw [htoNat, Nat.shiftRight_eq_div_pow, show ((1 <<< 11) - 1 : Nat) = 2 ^ 11 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e64 (2 ^ 52), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hm64, Nat.add_zero, Nat.mod_eq_of_lt he64]
    · simp only [↓reduceIte]
      have hsp : 2 ^ 63 + (e64 * 2 ^ 52 + m64) = 2 ^ 52 * (2 ^ 11 + e64) + m64 := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_comm (2 ^ 52) e64]
        have : 2 ^ (52 + 11) = 2 ^ 63 := by decide
        omega
      rw [hsp, Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hm64, Nat.add_zero,
          Nat.add_mod_left, Nat.mod_eq_of_lt he64]
  · rw [htoNat, show ((1 <<< 52) - 1 : Nat) = 2 ^ 52 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e64 (2 ^ 52), Nat.mul_add_mod, Nat.mod_eq_of_lt hm64]
    · simp only [↓reduceIte]
      have hsp : 2 ^ 63 + (e64 * 2 ^ 52 + m64) = 2 ^ 52 * (2 ^ 11 + e64) + m64 := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_comm (2 ^ 52) e64]
        have : 2 ^ (52 + 11) = 2 ^ 63 := by decide
        omega
      rw [hsp, Nat.mul_add_mod, Nat.mod_eq_of_lt hm64]

private theorem unpackFp32_eq (s : BitVec 32) :
    let sign := (((s.toNat >>> 31) &&& 1) != 0)
    let exp := (s.toNat >>> 23) &&& 0xff
    let mant := s.toNat &&& ((1 <<< 23) - 1)
    AsmCore.fpFormat32.unpackFp s =
      if exp == 255 then
        if mant == 0 then AsmCore.UnpackedFp.inf sign
        else AsmCore.UnpackedFp.nan (((mant >>> 22) &&& 1) == 0)
      else if exp == 0 && mant == 0 then AsmCore.UnpackedFp.zero sign
      else if exp == 0 then AsmCore.UnpackedFp.finite sign mant (-149)
      else AsmCore.UnpackedFp.finite sign ((1 <<< 23) ||| mant) (Int.ofNat exp - 127 - Int.ofNat 23) := by
  intro sign exp mant
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw
  have he255 : AsmCore.fpFormat32.maxExp = 255 := rfl
  have hbias : AsmCore.fpFormat32.bias = 127 := rfl
  have hmin32 : AsmCore.fpFormat32.minExp2 = -149 := rfl
  have hfb32 : AsmCore.fpFormat32.fracBits = 23 := rfl
  have heb32 : AsmCore.fpFormat32.expBits = 8 := rfl
  have h8 : ((1 <<< 8) - 1 : Nat) = 255 := by decide
  have h31 : (8 + 23 : Nat) = 31 := by decide
  have h22 : (23 - 1 : Nat) = 22 := by decide
  dsimp only [sign, exp, mant]
  simp only [he255, hbias, hmin32, hfb32, heb32, h8, h31, h22]
  have hnat : @BitVec.toNat AsmCore.fpFormat32.width s = s.toNat := rfl
  rw [hnat]
  by_cases h1 : (s.toNat >>> 23 &&& 255 == 255) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.toNat >>> 23 &&& 255 == 0 && s.toNat &&& 1 <<< 23 - 1 == 0) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (s.toNat >>> 23 &&& 255 == 0) = true <;> simp only [h3, Bool.false_eq_true, ↓reduceIte]

private theorem f32ToF64_cases (s : BitVec 32) :
    let sign := (((s.toNat >>> 31) &&& 1) != 0)
    let exp := (s.toNat >>> 23) &&& 0xff
    let mant := s.toNat &&& ((1 <<< 23) - 1)
    f32ToF64 s =
      if exp == 255 then
        if mant == 0 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 2047 0)
        else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 2047 ((mant ||| (1 <<< 22)) <<< 29))
      else if exp == 0 && mant == 0 then
        BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 0)
      else if exp == 0 then
        BitVec.ofNat 64 (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign mant (-149) false)
      else BitVec.ofNat 64 (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign ((1 <<< 23) ||| mant) (Int.ofNat exp - 127 - Int.ofNat 23) false) := by
  intro sign exp mant
  unfold f32ToF64 fpConvertRN
  have hu := unpackFp32_eq s
  dsimp only at hu ⊢
  rw [hu]
  have hraw : AsmCore.fpFormat32.unpackRaw (@BitVec.toNat AsmCore.fpFormat32.width s) = (sign, exp, mant) := by
    unfold AsmCore.FpFormat.unpackRaw
    have hfb32 : AsmCore.fpFormat32.fracBits = 23 := rfl
    have heb32 : AsmCore.fpFormat32.expBits = 8 := rfl
    have h8 : ((1 <<< 8) - 1 : Nat) = 255 := by decide
    have h31 : (8 + 23 : Nat) = 31 := by decide
    simp only [hfb32, heb32, h8, h31]; rfl
  rw [hraw]
  have hmax64 : AsmCore.fpFormat64.maxExp = 2047 := rfl
  have hfb64 : AsmCore.fpFormat64.fracBits = 52 := rfl
  have hfb32 : AsmCore.fpFormat32.fracBits = 23 := rfl
  have h22 : (23 - 1 : Nat) = 22 := by decide
  have h29 : (52 - 23 : Nat) = 29 := by decide
  simp only [hmax64, hfb64, hfb32, h22, h29, show (52 : Nat) ≥ 23 by decide, ↓reduceIte]
  dsimp only [sign, exp, mant]
  by_cases h1 : (s.toNat >>> 23 &&& 255 == 255) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (s.toNat &&& 1 <<< 23 - 1 == 0) = true
    · simp only [h2, ↓reduceIte, AsmCore.FpFormat.packInf, AsmCore.fpFormat64, AsmCore.FpFormat.maxExp]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (s.toNat >>> 23 &&& 255 == 0 && s.toNat &&& 1 <<< 23 - 1 == 0) = true
    · simp only [h2, ↓reduceIte, AsmCore.FpFormat.packZero]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (s.toNat >>> 23 &&& 255 == 0) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Exact widening preservation from `binary32` to `binary64` via `f32ToF64`. -/
theorem f32_to_f64_preserves_fmtIeeeAtPrec (s : BitVec 32) (prec : Nat) (hp : 1 ≤ prec) :
    fmtIeeeAtPrec (f32ToF64 s).toNat f64Fmt prec = fmtIeeeAtPrec s.toNat f32Fmt prec := by
  let sign := (((s.toNat >>> 31) &&& 1) != 0)
  let exp := (s.toNat >>> 23) &&& 0xff
  let mant := s.toNat &&& ((1 <<< 23) - 1)
  have hexp_lt : exp < 256 := by
    dsimp only [exp]; rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hmant_lt : mant < 2 ^ 23 := by
    dsimp only [mant]; rw [show (1 <<< 23) - 1 = 2 ^ 23 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hf32_rhs := fmtIeeeAtPrec_eq_of_unpack s.toNat f32Fmt prec sign exp mant rfl rfl rfl
  have hcvt : f32ToF64 s =
      if exp == 255 then
        if mant == 0 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 2047 0)
        else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 2047 ((mant ||| (1 <<< 22)) <<< 29))
      else if exp == 0 && mant == 0 then
        BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 0)
      else if exp == 0 then
        BitVec.ofNat 64 (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign mant (-149) false)
      else BitVec.ofNat 64 (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign ((1 <<< 23) ||| mant) (Int.ofNat exp - 127 - Int.ofNat 23) false) :=
    f32ToF64_cases s
  rw [hcvt, hf32_rhs]
  by_cases hexpMax : exp = 255
  · by_cases hmant0 : mant = 0
    · simp only [hexpMax, hmant0, beq_self_eq_true, ↓reduceIte]
      have hu := unpack64_packNat sign 2047 0 (by decide) (by decide)
      rw [fmtIeeeAtPrec_eq_of_unpack _ f64Fmt prec sign 2047 0 hu.1 hu.2.1 hu.2.2]
      simp [f64Fmt, f32Fmt]
    · have hm_nz : (mant == 0) = false := beq_false_of_ne hmant0
      simp only [hexpMax, hm_nz, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hqfrac_lt : ((mant ||| (1 <<< 22)) <<< 29) < 2 ^ 52 := by
        have h1 : mant ||| (1 <<< 22) < 2 ^ 23 := Nat.or_lt_two_pow hmant_lt (by decide)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (by decide : 0 < 2 ^ 29)
        simpa [Nat.shiftLeft_eq] using h2
      have hqfrac_pos : 0 < ((mant ||| (1 <<< 22)) <<< 29) := by
        have hbit : ((mant ||| (1 <<< 22)).testBit 22) = true := by
          rw [Nat.testBit_or, show (1 <<< 22 : Nat) = 2 ^ 22 by decide, Nat.testBit_two_pow_self]; simp
        have hnz : (mant ||| (1 <<< 22)) ≠ 0 := fun h => by rw [h] at hbit; simp at hbit
        have : 0 < (mant ||| (1 <<< 22)) * 2 ^ 29 := Nat.mul_pos (by omega) (by decide)
        rw [Nat.shiftLeft_eq]; exact this
      have hu := unpack64_packNat sign 2047 ((mant ||| (1 <<< 22)) <<< 29) (by decide) hqfrac_lt
      rw [fmtIeeeAtPrec_eq_of_unpack _ f64Fmt prec sign 2047 ((mant ||| (1 <<< 22)) <<< 29) hu.1 hu.2.1 hu.2.2]
      simp [f64Fmt, f32Fmt, hmant0]
  · have hneMax : (exp == 255) = false := beq_false_of_ne hexpMax
    by_cases hexp0 : exp = 0
    · by_cases hmant0 : mant = 0
      · simp only [hexp0, hmant0, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
          show (0 == 255) = false by decide]
        have hu := unpack64_packNat sign 0 0 (by decide) (by decide)
        rw [fmtIeeeAtPrec_eq_of_unpack _ f64Fmt prec sign 0 0 hu.1 hu.2.1 hu.2.2]
        simp [f64Fmt, f32Fmt]
      · have hm_nz : (mant == 0) = false := beq_false_of_ne hmant0
        simp only [hexp0, hm_nz, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show (0 == 255) = false by decide]
        have hk_lt : Nat.log2 mant < 23 := by
          by_cases h : Nat.log2 mant < 23
          · exact h
          · have : 2 ^ 23 ≤ 2 ^ Nat.log2 mant := Nat.pow_le_pow_right (by omega) (by omega)
            have := Nat.log2_self_le hmant0; omega
        have hm_lo : 2 ^ Nat.log2 mant ≤ mant := Nat.log2_self_le hmant0
        have hm_hi : mant < 2 ^ (Nat.log2 mant + 1) := Nat.lt_log2_self
        have hq_lo : 2 ^ 52 ≤ mant <<< (52 - Nat.log2 mant) := by
          rw [Nat.shiftLeft_eq]
          have h1 := Nat.mul_le_mul_right (2 ^ (52 - Nat.log2 mant)) hm_lo
          rw [← Nat.pow_add] at h1
          have : Nat.log2 mant + (52 - Nat.log2 mant) = 52 := by omega
          rwa [this] at h1
        have hq_hi : mant <<< (52 - Nat.log2 mant) < 2 ^ 53 := by
          rw [Nat.shiftLeft_eq]
          have h1 := Nat.mul_lt_mul_of_pos_right hm_hi (Nat.pow_pos (by omega) : 0 < 2 ^ (52 - Nat.log2 mant))
          rw [← Nat.pow_add] at h1
          have : Nat.log2 mant + 1 + (52 - Nat.log2 mant) = 53 := by omega
          rwa [this] at h1
        have hround : VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign mant (-149) false =
            AsmCore.fpFormat64.packNat sign (874 + Nat.log2 mant) (mant <<< (52 - Nat.log2 mant) - 2 ^ 52) := by
          unfold VerifiedLibraries.Musl.Pure.fpRoundDyadicRN
          have hmin64 : AsmCore.fpFormat64.minExp2 = -1074 := by decide
          have hmax64 : AsmCore.fpFormat64.maxExp2 = 971 := by decide
          have hfb64 : AsmCore.fpFormat64.fracBits = 52 := rfl
          have hnotTiny : ¬ ((-149 : Int) + Int.ofNat (Nat.log2 mant + 1) - Int.ofNat (52 + 1) < -1074) := by
            simp only [Int.ofNat_eq_natCast]; omega
          have hshift_nn : (-149 : Int) - ((-149 : Int) + Int.ofNat (Nat.log2 mant + 1) - Int.ofNat (52 + 1)) ≥ 0 := by
            simp only [Int.ofNat_eq_natCast]; omega
          have hshift_eq : ((-149 : Int) - ((-149 : Int) + Int.ofNat (Nat.log2 mant + 1) - Int.ofNat (52 + 1))).toNat =
              52 - Nat.log2 mant := by simp only [Int.ofNat_eq_natCast]; omega
          have hnotOv : ¬ (mant <<< (52 - Nat.log2 mant) ≥ 1 <<< (52 + 1)) := by
            have : (1 <<< (52 + 1) : Nat) = 2 ^ 53 := by decide
            omega
          have hnotMax : ¬ ((-149 : Int) + Int.ofNat (Nat.log2 mant + 1) - Int.ofNat (52 + 1) > 971) := by
            simp only [Int.ofNat_eq_natCast]; omega
          have hnotSub : ¬ (mant <<< (52 - Nat.log2 mant) < 1 <<< 52) := by
            have : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
            omega
          have hexp_val : ((-149 : Int) + Int.ofNat (Nat.log2 mant + 1) - Int.ofNat (52 + 1) - -1074 + 1).toNat =
              874 + Nat.log2 mant := by simp only [Int.ofNat_eq_natCast]; omega
          simp only [hm_nz, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hmin64, hmax64, hfb64, hnotTiny, decide_false, hshift_nn, hshift_eq,
            Bool.false_or, hnotOv, hnotMax, hnotSub, hexp_val]
          rfl
        rw [hround]
        have hu := unpack64_packNat sign (874 + Nat.log2 mant) (mant <<< (52 - Nat.log2 mant) - 2 ^ 52)
          (by omega) (by omega)
        rw [fmtIeeeAtPrec_eq_of_unpack _ f64Fmt prec sign (874 + Nat.log2 mant)
            (mant <<< (52 - Nat.log2 mant) - 2 ^ 52) hu.1 hu.2.1 hu.2.2]
        have hm11 : ((1 <<< 11) - 1 : Nat) = 2047 := by decide
        have hm8 : ((1 <<< 8) - 1 : Nat) = 255 := by decide
        dsimp only [f64Fmt, f32Fmt]
        simp only [hm11, hm8,
          show (874 + Nat.log2 mant == 2047) = false by simp; omega,
          show (874 + Nat.log2 mant == 0) = false by simp,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hor : (1 <<< 52) ||| (mant <<< (52 - Nat.log2 mant) - 2 ^ 52) = mant * 2 ^ (52 - Nat.log2 mant) := by
          rw [nat_or_pow2_eq_add (by omega), Nat.add_sub_cancel' hq_lo, Nat.shiftLeft_eq]
        rw [hor]
        exact fmtDyadic_of_same_dyadic sign prec
          (mant * 2 ^ (52 - Nat.log2 mant)) mant
          (Int.ofNat (874 + Nat.log2 mant) - 1023 - Int.ofNat 52) (1 - 127 - Int.ofNat 23) hp
          (by omega) (by rw [← Nat.shiftLeft_eq]; exact Nat.lt_trans hq_hi (Nat.pow_lt_pow_right (by omega) (by omega)))
          (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
          (by omega) (Nat.lt_trans hmant_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
          (by decide) (by decide)
          (by
            have hge : ¬ (Int.ofNat (874 + Nat.log2 mant) - 1023 - Int.ofNat 52 ≥ 1 - 127 - Int.ofNat 23) := by
              simp only [Int.ofNat_eq_natCast]; omega
            simp only [hge, ↓reduceIte]
            have hd : (1 - 127 - Int.ofNat 23 - (Int.ofNat (874 + Nat.log2 mant) - 1023 - Int.ofNat 52)).toNat =
                52 - Nat.log2 mant := by simp only [Int.ofNat_eq_natCast]; omega
            rw [hd])
    · have hne0 : (exp == 0) = false := beq_false_of_ne hexp0
      simp only [hneMax, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsig_eq : (1 <<< 23) ||| mant = 2 ^ 23 + mant := nat_or_pow2_eq_add hmant_lt
      have hsig_log2 : Nat.log2 (2 ^ 23 + mant) = 23 := by
        apply Nat.le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (by omega))
        · exact (Nat.le_log2 (by omega)).mpr (by omega)
      have hq_hi : (2 ^ 23 + mant) <<< 29 < 2 ^ 53 := by
        rw [Nat.shiftLeft_eq]
        have : 2 ^ 23 + mant < 2 ^ 24 := by omega
        have h1 := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 29)
        rwa [← Nat.pow_add] at h1
      have hround : VerifiedLibraries.Musl.Pure.fpRoundDyadicRN AsmCore.fpFormat64 sign (2 ^ 23 + mant)
          (Int.ofNat exp - 127 - Int.ofNat 23) false =
          AsmCore.fpFormat64.packNat sign (exp + 896) (mant * 2 ^ 29) := by
        unfold VerifiedLibraries.Musl.Pure.fpRoundDyadicRN
        have hmin64 : AsmCore.fpFormat64.minExp2 = -1074 := by decide
        have hmax64 : AsmCore.fpFormat64.maxExp2 = 971 := by decide
        have hfb64 : AsmCore.fpFormat64.fracBits = 52 := rfl
        have hnotTiny : ¬ (Int.ofNat exp - 127 - Int.ofNat 23 + Int.ofNat (23 + 1) - Int.ofNat (52 + 1) < -1074) := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hshift_nn : (Int.ofNat exp - 127 - Int.ofNat 23) -
            (Int.ofNat exp - 127 - Int.ofNat 23 + Int.ofNat (23 + 1) - Int.ofNat (52 + 1)) ≥ 0 := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hshift_eq : ((Int.ofNat exp - 127 - Int.ofNat 23) -
            (Int.ofNat exp - 127 - Int.ofNat 23 + Int.ofNat (23 + 1) - Int.ofNat (52 + 1))).toNat = 29 := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hnotOv : ¬ ((2 ^ 23 + mant) <<< 29 ≥ 1 <<< (52 + 1)) := by
          have : (1 <<< (52 + 1) : Nat) = 2 ^ 53 := by decide
          omega
        have hnotMax : ¬ (Int.ofNat exp - 127 - Int.ofNat 23 + Int.ofNat (23 + 1) - Int.ofNat (52 + 1) > 971) := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hnotSub : ¬ ((2 ^ 23 + mant) <<< 29 < 1 <<< 52) := by
          rw [Nat.shiftLeft_eq]
          have : (1 <<< 52 : Nat) = 2 ^ 23 * 2 ^ 29 := by decide
          have : 2 ^ 23 * 2 ^ 29 ≤ (2 ^ 23 + mant) * 2 ^ 29 := Nat.mul_le_mul_right _ (by omega)
          omega
        have hexp_val : (Int.ofNat exp - 127 - Int.ofNat 23 + Int.ofNat (23 + 1) - Int.ofNat (52 + 1) - -1074 + 1).toNat =
            exp + 896 := by simp only [Int.ofNat_eq_natCast]; omega
        have hfrac_val : (2 ^ 23 + mant) <<< 29 - (1 <<< 52) = mant * 2 ^ 29 := by
          rw [Nat.shiftLeft_eq, Nat.add_mul, ← Nat.pow_add]
          have : (1 <<< 52 : Nat) = 2 ^ (23 + 29) := by decide
          omega
        simp only [show (2 ^ 23 + mant == 0) = false by simp, Bool.not_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hsig_log2, hmin64, hmax64, hfb64,
          hnotTiny, decide_false, hshift_nn, hshift_eq, Bool.false_or,
          hnotOv, hnotMax, hnotSub, hexp_val]
        rw [hfrac_val]
      rw [hsig_eq, hround]
      have hm64_lt : mant * 2 ^ 29 < 2 ^ 52 := by
        have h1 := Nat.mul_lt_mul_of_pos_right hmant_lt (by decide : 0 < 2 ^ 29)
        rwa [← Nat.pow_add] at h1
      have hu := unpack64_packNat sign (exp + 896) (mant * 2 ^ 29) (by omega) hm64_lt
      rw [fmtIeeeAtPrec_eq_of_unpack _ f64Fmt prec sign (exp + 896) (mant * 2 ^ 29) hu.1 hu.2.1 hu.2.2]
      have hm11 : ((1 <<< 11) - 1 : Nat) = 2047 := by decide
      have hm8 : ((1 <<< 8) - 1 : Nat) = 255 := by decide
      dsimp only [f64Fmt, f32Fmt]
      simp only [hm11, hm8, hneMax,
        show (exp + 896 == 2047) = false by simp; omega,
        show (exp + 896 == 0) = false by simp,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hor : (1 <<< 52) ||| (mant * 2 ^ 29) = (2 ^ 23 + mant) * 2 ^ 29 := by
        rw [nat_or_pow2_eq_add hm64_lt, Nat.add_mul, ← Nat.pow_add]
      rw [hor, hsig_eq]
      exact fmtDyadic_of_same_dyadic sign prec
        ((2 ^ 23 + mant) * 2 ^ 29) (2 ^ 23 + mant)
        (Int.ofNat (exp + 896) - 1023 - Int.ofNat 52) (Int.ofNat exp - 127 - Int.ofNat 23) hp
        (by omega) (by rw [← Nat.shiftLeft_eq]; exact Nat.lt_trans hq_hi (Nat.pow_lt_pow_right (by omega) (by omega)))
        (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
        (by omega) (by omega)
        (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
        (by
          have hge : ¬ (Int.ofNat (exp + 896) - 1023 - Int.ofNat 52 ≥ Int.ofNat exp - 127 - Int.ofNat 23) := by
            simp only [Int.ofNat_eq_natCast]; omega
          simp only [hge, ↓reduceIte]
          have hd : (Int.ofNat exp - 127 - Int.ofNat 23 - (Int.ofNat (exp + 896) - 1023 - Int.ofNat 52)).toNat = 29 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [hd])

/-- Exact widening preservation from `binary32` to `binary128` via `f32ToF64` + `f64ToF128`. -/
theorem f32_to_f128_preserves_fmtIeeeAtPrec (s : BitVec 32) (prec : Nat) (hp : 1 ≤ prec) :
    fmtIeeeAtPrec (f64ToF128 (f32ToF64 s)).toNat f128Fmt prec =
      fmtIeeeAtPrec s.toNat f32Fmt prec := by
  rw [f64_to_f128_preserves_fmtIeeeAtPrec _ prec hp, f32_to_f64_preserves_fmtIeeeAtPrec s prec hp]

end

end VerifiedLibraries.Musl.Pure.FmtFp
