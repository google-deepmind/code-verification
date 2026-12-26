/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel

/-!
# Exact Normal `binary128` Arithmetic Helpers (`mkNormF128`)

Provides `mkNormF128 m e` (exact positive normal `binary128` representation of
`m * 2^e` for `m < 2^113`) and proves exactness of `f128OfUInt32`, `f128ToUInt32`,
`f128CmpLe`, doubling via `f128AddSpecFn`, exact products via `f128MulSpecFn`, and
exact integer-part subtraction via `f128SubSpecFn`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem or_mul_pow2_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (a * 2 ^ k).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - (i + 1))) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hmul : a * 2 ^ k = 2 ^ i * (2 * (a * 2 ^ (k - (i + 1)))) := by rw [hpow]; ac_rfl
      rw [hmul, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]; simp
    have h2 : (a * 2 ^ k + b).testBit i = b.testBit i := by
      have hpow : 2 ^ k = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
      have hsp : a * 2 ^ k + b = 2 ^ (i + 1) * (a * 2 ^ (k - (i + 1))) + b := by rw [hpow]; ac_rfl
      rw [hsp, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have h2i : 2 ^ (i + 1) * (a * 2 ^ (k - (i + 1))) = 2 ^ i * (2 * (a * 2 ^ (k - (i + 1)))) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h2i, Nat.mul_add_div (Nat.pow_pos (by omega))]; simp
    rw [h1, Bool.false_or, h2]
  · have h2 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : (a * 2 ^ k + b).testBit i = (a * 2 ^ k).testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm a (2 ^ k), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [h2, Bool.or_false, h3]

theorem log2_le_of_lt_pow2 {m k : Nat} (hm : m ≠ 0) (hlt : m < 2 ^ (k + 1)) :
    Nat.log2 m ≤ k := by
  by_cases h : Nat.log2 m ≤ k
  · exact h
  · have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
    omega

/-- Exact positive normal `binary128` encoding of `m * 2^e` (`0 ≤ m < 2^113`, normal exponent). -/
@[expose] def mkNormF128 (m : Nat) (e : Int) : BitVec 128 :=
  if m == 0 then 0#128
  else
    let k := Nat.log2 m
    let exp : Nat := (e + Int.ofNat k + 16383).toNat
    let frac : Nat := (m - 2 ^ k) * 2 ^ (112 - k)
    BitVec.ofNat 128 (exp * 2 ^ 112 + frac)

theorem mkNormF128_fields (m : Nat) (e : Int)
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 113)
    (he_lo : -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : e + Int.ofNat (Nat.log2 m) ≤ 16383) :
    let x := mkNormF128 m e
    let k := Nat.log2 m
    let exp := (e + Int.ofNat k + 16383).toNat
    let frac := (m - 2 ^ k) * 2 ^ (112 - k)
    f128Sign x = false ∧
    (f128Exp x).toNat = exp ∧
    (f128Mant x).toNat = frac ∧
    1 ≤ exp ∧ exp < 32767 ∧ frac < 2 ^ 112 ∧
    (2 ^ 112 + frac = m * 2 ^ (112 - k)) ∧
    x.toNat < 2 ^ 127 := by
  intro x k exp frac
  have hk_le : k ≤ 112 := log2_le_of_lt_pow2 (by omega) hm_lt
  have hm_lo : 2 ^ k ≤ m := Nat.log2_self_le (by omega)
  have hm_hi : m < 2 ^ (k + 1) := Nat.lt_log2_self
  have hfrac_lt : frac < 2 ^ 112 := by
    have hdiff : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two] at hm_hi; omega
    have hmul := Nat.mul_lt_mul_of_pos_right hdiff (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - k))
    rw [← Nat.pow_add] at hmul
    have hsum : k + (112 - k) = 112 := by omega
    rwa [hsum] at hmul
  have hexp_lo : 1 ≤ exp := by dsimp only [exp]; simp only [Int.ofNat_eq_natCast] at he_lo ⊢; omega
  have hexp_hi : exp < 32767 := by dsimp only [exp]; simp only [Int.ofNat_eq_natCast] at he_hi ⊢; omega
  have hval_lt127 : exp * 2 ^ 112 + frac < 2 ^ 127 := by
    have h1 : (exp + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show 15 + 112 = 127 from rfl] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfrac_lt _) h1
  have hval_lt128 : exp * 2 ^ 112 + frac < 2 ^ 128 :=
    Nat.lt_trans hval_lt127 (Nat.pow_lt_pow_right (by omega) (by omega))
  have hx_eq : x = BitVec.ofNat 128 (exp * 2 ^ 112 + frac) := by
    dsimp only [x, mkNormF128]
    simp [show (m == 0) = false by simp; omega, k, exp, frac]
  have hx_nat : x.toNat = exp * 2 ^ 112 + frac := by
    rw [hx_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt128]
  refine ⟨?_, ?_, ?_, hexp_lo, hexp_hi, hfrac_lt, ?_, hx_nat ▸ hval_lt127⟩
  · rw [f128Sign_eq, hx_nat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hval_lt127]; decide
  · rw [f128Exp_toNat, hx_nat, Nat.shiftRight_eq_div_pow,
        show ((1 <<< 15) - 1 : Nat) = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_comm exp (2 ^ 112), Nat.mul_add_div (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt hfrac_lt, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
  · rw [f128Mant_toNat, hx_nat,
        show ((1 <<< 112) - 1 : Nat) = 2 ^ 112 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_comm exp (2 ^ 112), Nat.mul_add_mod, Nat.mod_eq_of_lt hfrac_lt]
  · dsimp only [frac]
    have h2112 : 2 ^ 112 = 2 ^ k * 2 ^ (112 - k) := by rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
    rw [h2112, ← Nat.add_mul, Nat.add_sub_cancel' hm_lo]

private theorem mkNormF128_msb (m : Nat) (e : Int)
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 113)
    (he_lo : -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : e + Int.ofNat (Nat.log2 m) ≤ 16383) :
    (mkNormF128 m e).msb = false := by
  have hs := (mkNormF128_fields m e hm_pos hm_lt he_lo he_hi).1
  rw [BitVec.msb_eq_getMsbD_zero]
  exact hs

private theorem packNat_fpFormat128_eq (exp frac : Nat)
    (hexp_lt : exp < 2 ^ 15) (hfrac_lt : frac < 2 ^ 112) :
    fpFormat128.packNat false exp frac = exp * 2 ^ 112 + frac := by
  unfold AsmCore.FpFormat.packNat
  have hpe : (1 <<< fpFormat128.expBits : Nat) = 2 ^ 15 := by decide
  have hpf : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by decide
  have hfb : fpFormat128.fracBits = 112 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or]
  rw [hpe, hpf, hfb, Nat.mod_eq_of_lt hexp_lt, Nat.mod_eq_of_lt hfrac_lt, Nat.shiftLeft_eq]
  exact or_mul_pow2_eq_add hfrac_lt

theorem mkNormF128_scale_pow2 (m s : Nat) (e : Int)
    (hm_lt : m * 2 ^ s < 2 ^ 113) :
    mkNormF128 (m * 2 ^ s) (e - Int.ofNat s) = mkNormF128 m e := by
  by_cases hm0 : m = 0
  · subst hm0; simp [mkNormF128]
  · have hms_nz : m * 2 ^ s ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have hlog : Nat.log2 (m * 2 ^ s) = Nat.log2 m + s := by
      have hm_lo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
      have hm_hi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ; rw [Nat.log2_lt hms_nz]
        have h1 := Nat.mul_lt_mul_of_pos_right hm_hi (Nat.pow_pos (by omega) : 0 < 2 ^ s)
        rw [← Nat.pow_add] at h1
        have hEq : Nat.log2 m + 1 + s = Nat.log2 m + s + 1 := by omega
        rwa [hEq] at h1
      · rw [Nat.le_log2 hms_nz, Nat.pow_add]; exact Nat.mul_le_mul_right (2 ^ s) hm_lo
    have hk_le : Nat.log2 m + s ≤ 112 := by
      have := log2_le_of_lt_pow2 hms_nz hm_lt; omega
    unfold mkNormF128
    simp only [show (m * 2 ^ s == 0) = false by simp [hms_nz],
      show (m == 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte, hlog]
    apply congrArg (BitVec.ofNat 128)
    have hexp : (e - Int.ofNat s + Int.ofNat (Nat.log2 m + s) + 16383).toNat =
        (e + Int.ofNat (Nat.log2 m) + 16383).toNat := by
      apply congrArg Int.toNat; simp only [Int.ofNat_eq_natCast]; omega
    have hfrac : (m * 2 ^ s - 2 ^ (Nat.log2 m + s)) * 2 ^ (112 - (Nat.log2 m + s)) =
        (m - 2 ^ Nat.log2 m) * 2 ^ (112 - Nat.log2 m) := by
      rw [Nat.pow_add, ← Nat.sub_mul, Nat.mul_assoc, ← Nat.pow_add]
      have : s + (112 - (Nat.log2 m + s)) = 112 - Nat.log2 m := by omega
      rw [this]
    rw [hexp, hfrac]

theorem f128OfUInt32_eq_mkNormF128 (u : BitVec 32) :
    f128OfUInt32 u = mkNormF128 u.toNat 0 := by
  unfold f128OfUInt32 mkNormF128
  by_cases hu : u = 0#32
  · subst hu; decide
  · have hnz : u.toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq h)
    simp only [show (u == 0#32) = false by simp [hu],
      show (u.toNat == 0) = false by simp [hnz], Bool.false_eq_true, ↓reduceIte]
    apply congrArg (BitVec.ofNat 128)
    have : (0 + Int.ofNat (Nat.log2 u.toNat) + 16383).toNat = 16383 + Nat.log2 u.toNat := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [this]

theorem f128CmpLe_mkNormF128_zero (m : Nat) (e : Int)
    (hm_lt : m < 2 ^ 113)
    (he_lo : m ≠ 0 → -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : m ≠ 0 → e + Int.ofNat (Nat.log2 m) ≤ 16383) :
    (f128CmpLe (mkNormF128 m e) 0#128 == 0#32) = (m == 0) := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : mkNormF128 0 e = 0#128 := by simp [mkNormF128]
    rw [h0]; decide
  · have hf := mkNormF128_fields m e (by omega) hm_lt (he_lo hm0) (he_hi hm0)
    rcases hf with ⟨hs, he, _, hexp_lo, hexp_hi, _, _, _⟩
    have hnotNaN : f128IsNaN (mkNormF128 m e) = false := by
      unfold f128IsNaN
      have : f128Exp (mkNormF128 m e) ≠ 0x7fff#15 := fun h => by
        rw [h] at he
        have : (0x7fff#15 : BitVec 15).toNat = 32767 := by decide
        omega
      simp [this]
    have hnotZero : f128IsZero (mkNormF128 m e) = false := by
      unfold f128IsZero
      have : f128Exp (mkNormF128 m e) ≠ 0#15 := fun h => by
        rw [h] at he
        have : (0#15 : BitVec 15).toNat = 0 := rfl
        omega
      simp [this]
    have hne0 : mkNormF128 m e ≠ 0#128 := fun h => by
      rw [h] at he
      have : (f128Exp 0#128).toNat = 0 := by decide
      omega
    unfold f128CmpLe
    simp only [hnotNaN, hnotZero, show f128IsNaN 0#128 = false by decide,
      show f128Sign 0#128 = false by decide, hs,
      show (mkNormF128 m e == 0#128) = false by simp [hne0],
      show ¬ ((mkNormF128 m e).toNat < (0#128 : BitVec 128).toNat) by simp,
      Bool.false_or, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      show (m == 0) = false by simp [hm0]]
    decide

theorem f128ToUInt32_mkNormF128 (m s : Nat)
    (hm_lt : m < 2 ^ 113) (hs_le : s ≤ 84) (hq_lt : m / 2 ^ s < 2 ^ 32) :
    f128ToUInt32 (mkNormF128 m (-Int.ofNat s)) = BitVec.ofNat 32 (m / 2 ^ s) := by
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : mkNormF128 0 (-Int.ofNat s) = 0#128 := by simp [mkNormF128]
    rw [h0, Nat.zero_div]; decide
  · have hm_pos : 0 < m := by omega
    have hk_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 hm0 hm_lt
    have hf := mkNormF128_fields m (-Int.ofNat s) hm_pos hm_lt
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
    rcases hf with ⟨hsgn, hexp, hmant, _, _, _, hsig, _⟩
    unfold f128ToUInt32
    rw [hsgn]
    by_cases hlt : Nat.log2 m < s
    · have hm_lt_2s : m < 2 ^ s :=
        Nat.lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by omega) (by omega))
      have hexp_lt : f128Exp (mkNormF128 m (-Int.ofNat s)) < 16383#15 := by
        rw [BitVec.lt_def, hexp]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [Int.ofNat_eq_natCast]; omega
      simp only [Bool.false_or, decide_eq_true hexp_lt, ↓reduceIte, Nat.div_eq_of_lt hm_lt_2s]
    · have hge_s : s ≤ Nat.log2 m := by omega
      have hshift_lt32 : Nat.log2 m - s < 32 := by
        by_cases h : Nat.log2 m - s < 32
        · exact h
        · have h1 : 2 ^ (s + 32) ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
          have h3 : 2 ^ 32 * 2 ^ s ≤ m := by rw [← Nat.pow_add, Nat.add_comm]; exact Nat.le_trans h1 h2
          have h4 := Nat.div_le_div_right (c := 2 ^ s) h3
          rw [Nat.mul_div_cancel _ (Nat.pow_pos (by omega))] at h4; omega
      have hnotLt : ¬ (f128Exp (mkNormF128 m (-Int.ofNat s)) < 16383#15) := by
        rw [BitVec.lt_def, hexp]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [Int.ofNat_eq_natCast]; omega
      have hnotGe : ¬ (f128Exp (mkNormF128 m (-Int.ofNat s)) ≥ 16415#15) := by
        rw [ge_iff_le, BitVec.le_def, hexp]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [Int.ofNat_eq_natCast]; omega
      simp only [Bool.false_or, decide_eq_false hnotLt, Bool.false_eq_true, hnotGe, ↓reduceIte]
      apply congrArg (BitVec.ofNat 32)
      rw [hmant, hsig, hexp]
      have hsub : ((-Int.ofNat s + Int.ofNat (Nat.log2 m) + 16383).toNat - 16383) = Nat.log2 m - s := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hsub]
      have hpow : 2 ^ (112 - (Nat.log2 m - s)) = 2 ^ (112 - Nat.log2 m) * 2 ^ s := by
        rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]

private theorem unpackFp_f128_normal (x : BitVec 128) (sg : Bool) (exp frac : Nat)
    (hs : f128Sign x = sg) (he : (f128Exp x).toNat = exp) (hm : (f128Mant x).toNat = frac)
    (hexp_lo : 1 ≤ exp) (hexp_hi : exp < 32767) (hfrac_lt : frac < 2 ^ 112) :
    fpFormat128.unpackFp x =
      AsmCore.UnpackedFp.finite sg (2 ^ 112 + frac) (Int.ofNat exp - 16383 - Int.ofNat 112) := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw
  have hnat : @BitVec.toNat fpFormat128.width x = x.toNat := rfl
  have hmax : fpFormat128.maxExp = 32767 := by decide
  have hbias : fpFormat128.bias = 16383 := by decide
  have hfb : fpFormat128.fracBits = 112 := rfl
  have heb : fpFormat128.expBits = 15 := rfl
  have hs' : (x.toNat >>> (15 + 112) &&& 1 != 0) = sg := by
    rw [show 15 + 112 = 127 from rfl, ← f128Sign_eq]; exact hs
  have he' : (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) = exp := by
    rw [← f128Exp_toNat]; exact he
  have hm' : (x.toNat &&& ((1 <<< 112) - 1)) = frac := by
    rw [← f128Mant_toNat]; exact hm
  simp only [hnat, hmax, hbias, hfb, heb, hs', he', hm',
    show (exp == 32767) = false by simp; omega,
    show (exp == 0) = false by simp; omega,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hsh : (1 <<< 112 : Nat) = 1 * 2 ^ 112 := by decide
  rw [hsh, or_mul_pow2_eq_add hfrac_lt, Nat.one_mul]

theorem unpackFp_mkNormF128 (m : Nat) (e : Int)
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 113)
    (he_lo : -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : e + Int.ofNat (Nat.log2 m) ≤ 16383) :
    fpFormat128.unpackFp (mkNormF128 m e) =
      AsmCore.UnpackedFp.finite false (m * 2 ^ (112 - Nat.log2 m))
        (e - Int.ofNat (112 - Nat.log2 m)) := by
  have hk_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 (by omega) hm_lt
  have hf := mkNormF128_fields m e hm_pos hm_lt he_lo he_hi
  rcases hf with ⟨hs, he, hm, hexp_lo, hexp_hi, hfrac_lt, hsig, _⟩
  rw [unpackFp_f128_normal _ false _ _ hs he hm hexp_lo hexp_hi hfrac_lt, hsig]
  congr 1
  simp only [Int.ofNat_eq_natCast] at he_lo ⊢; omega

private theorem fpProcessNaNs2_f128_of_nonNaN (a b : BitVec 128)
    (ha : match fpFormat128.unpackFp a with | .nan _ => False | _ => True)
    (hb : match fpFormat128.unpackFp b with | .nan _ => False | _ => True) :
    VerifiedLibraries.Musl.Pure.fpProcessNaNs2 fpFormat128 a b = none := by
  unfold VerifiedLibraries.Musl.Pure.fpProcessNaNs2
  cases h1 : fpFormat128.unpackFp a <;> cases h2 : fpFormat128.unpackFp b <;>
    simp [h1, h2] at ha hb ⊢

/-- Exact `fpRoundDyadicRN` on `(m * 2^s)` with zero rounding error (`m < 2^113`, normal exponent). -/
private theorem fpRoundDyadicRN_f128_exact_shift (m s : Nat) (e : Int)
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 113)
    (he_lo : -16382 ≤ e + Int.ofNat s + Int.ofNat (Nat.log2 m))
    (he_hi : e + Int.ofNat s + Int.ofNat (Nat.log2 m) ≤ 16383) :
    BitVec.ofNat 128 (VerifiedLibraries.Musl.Pure.fpRoundDyadicRN fpFormat128 false (m * 2 ^ s) e false) =
      mkNormF128 m (e + Int.ofNat s) := by
  have hk_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 (by omega) hm_lt
  have hms_pos : 0 < m * 2 ^ s := Nat.mul_pos hm_pos (Nat.pow_pos (by omega))
  have hlog : Nat.log2 (m * 2 ^ s) = Nat.log2 m + s := by
    have hm_lo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
    have hm_hi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ; rw [Nat.log2_lt (by omega)]
      have h1 := Nat.mul_lt_mul_of_pos_right hm_hi (Nat.pow_pos (by omega) : 0 < 2 ^ s)
      rw [← Nat.pow_add] at h1
      have hEq : Nat.log2 m + 1 + s = Nat.log2 m + s + 1 := by omega
      rwa [hEq] at h1
    · rw [Nat.le_log2 (by omega), Nat.pow_add]; exact Nat.mul_le_mul_right _ hm_lo
  have hsig_lo : 2 ^ 112 ≤ m * 2 ^ (112 - Nat.log2 m) := by
    have h1 := Nat.mul_le_mul_right (2 ^ (112 - Nat.log2 m)) (Nat.log2_self_le (by omega : m ≠ 0))
    rw [← Nat.pow_add] at h1
    have : Nat.log2 m + (112 - Nat.log2 m) = 112 := by omega
    rwa [this] at h1
  have hsig_hi : m * 2 ^ (112 - Nat.log2 m) < 2 ^ 113 := by
    have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self : m < 2 ^ (Nat.log2 m + 1))
      (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 m))
    rw [← Nat.pow_add] at h1
    have : Nat.log2 m + 1 + (112 - Nat.log2 m) = 113 := by omega
    rwa [this] at h1
  have hfrac_eq : m * 2 ^ (112 - Nat.log2 m) - (1 <<< 112) = (m - 2 ^ Nat.log2 m) * 2 ^ (112 - Nat.log2 m) := by
    have hpow : (1 <<< 112 : Nat) = 2 ^ 112 := by decide
    rw [hpow, Nat.sub_mul, ← Nat.pow_add]
    have : Nat.log2 m + (112 - Nat.log2 m) = 112 := by omega
    rw [this]
  have hfrac_lt : (m - 2 ^ Nat.log2 m) * 2 ^ (112 - Nat.log2 m) < 2 ^ 112 := by
    have hpow : (1 <<< 112 : Nat) = 2 ^ 112 := by decide
    have h113 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    rw [← hfrac_eq, hpow]
    exact Nat.sub_lt_left_of_lt_add hsig_lo (h113 ▸ hsig_hi)
  have hexp_lt : (e + Int.ofNat s + Int.ofNat (Nat.log2 m) + 16383).toNat < 2 ^ 15 := by
    have : 2 ^ 15 = 32768 := by decide
    simp only [Int.ofNat_eq_natCast] at he_lo he_hi ⊢; omega
  have hpack : BitVec.ofNat 128
      (fpFormat128.packNat false (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1) - -16494 + 1).toNat
        (m * 2 ^ (112 - Nat.log2 m) - (1 <<< 112))) = mkNormF128 m (e + Int.ofNat s) := by
    have hev : (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1) - -16494 + 1).toNat =
        (e + Int.ofNat s + Int.ofNat (Nat.log2 m) + 16383).toNat := by
      apply congrArg Int.toNat; simp only [Int.ofNat_eq_natCast]; omega
    rw [hev, hfrac_eq, packNat_fpFormat128_eq _ _ hexp_lt hfrac_lt]
    unfold mkNormF128
    simp [show (m == 0) = false by simp; omega]
  unfold VerifiedLibraries.Musl.Pure.fpRoundDyadicRN
  have hmin : fpFormat128.minExp2 = -16494 := by decide
  have hmax : fpFormat128.maxExp2 = 16271 := by decide
  have hfb : fpFormat128.fracBits = 112 := rfl
  have hnotTiny : ¬ (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1) < -16494) := by
    simp only [Int.ofNat_eq_natCast] at he_lo ⊢; omega
  have hnotMax : ¬ (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1) > 16271) := by
    simp only [Int.ofNat_eq_natCast] at he_hi ⊢; omega
  have hnotOv : ¬ (m * 2 ^ (112 - Nat.log2 m) ≥ 1 <<< (112 + 1)) := by
    have hpow : (1 <<< (112 + 1) : Nat) = 2 ^ 113 := by decide
    rw [hpow]; exact Nat.not_le_of_lt hsig_hi
  have hnotSub : ¬ (m * 2 ^ (112 - Nat.log2 m) < 1 <<< 112) := by
    have hpow : (1 <<< 112 : Nat) = 2 ^ 112 := by decide
    rw [hpow]; exact Nat.not_lt_of_ge hsig_lo
  simp only [show (m * 2 ^ s == 0) = false by simp; omega, Bool.not_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hlog, hmin, hmax, hfb, hnotTiny, decide_false]
  by_cases hle : s ≤ 112 - Nat.log2 m
  · have hsnn : e - (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1)) ≥ 0 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hsto : (e - (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1))).toNat =
        112 - Nat.log2 m - s := by simp only [Int.ofNat_eq_natCast]; omega
    have hshl : (m * 2 ^ s) <<< (112 - Nat.log2 m - s) = m * 2 ^ (112 - Nat.log2 m) := by
      rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      have : s + (112 - Nat.log2 m - s) = 112 - Nat.log2 m := by omega
      rw [this]
    simp only [hsnn, hsto, hshl, ↓reduceIte, Bool.false_and, Bool.false_or,
      Bool.false_eq_true, hnotOv, hnotMax, hnotSub]
    exact hpack
  · have hsgt : 112 - Nat.log2 m < s := by omega
    let rsh := s - (112 - Nat.log2 m)
    have hrsh_pos : 0 < rsh := by omega
    have hsneg : ¬ (e - (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1)) ≥ 0) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hrsh_eq : (-(e - (e + Int.ofNat (Nat.log2 m + s + 1) - Int.ofNat (112 + 1)))).toNat = rsh := by
      dsimp only [rsh]; simp only [Int.ofNat_eq_natCast]; omega
    have hdiv : (m * 2 ^ s) >>> rsh = m * 2 ^ (112 - Nat.log2 m) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ s = 2 ^ (112 - Nat.log2 m) * 2 ^ rsh := by
        rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
    have hshift_zero : VerifiedLibraries.Musl.Pure.fpRshiftWithRoundSticky (Nat.log2 m + s + 1 + 1) (m * 2 ^ s) rsh false =
        (m * 2 ^ (112 - Nat.log2 m), false, false) := by
      unfold VerifiedLibraries.Musl.Pure.fpRshiftWithRoundSticky
      have hnotGt : ¬ (rsh > Nat.log2 m + s + 1 + 1) := by dsimp only [rsh]; omega
      have hnot0 : ¬ (rsh = 0) := by omega
      have hrbit : (((m * 2 ^ s) >>> (rsh - 1)) &&& 1 != 0) = false := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        have hpow : 2 ^ s = 2 ^ (112 - Nat.log2 m) * 2 * 2 ^ (rsh - 1) := by
          rw [Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add]; apply congrArg (2 ^ ·); omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega)),
            ← Nat.mul_assoc, Nat.mul_mod_left]; decide
      have hstick : ((m * 2 ^ s &&& ((1 <<< (rsh - 1)) - 1)) != 0) = false := by
        rw [show (1 <<< (rsh - 1)) - 1 = 2 ^ (rsh - 1) - 1 by rw [Nat.shiftLeft_eq, Nat.one_mul],
            Nat.and_two_pow_sub_one_eq_mod]
        have hpow : 2 ^ s = 2 ^ (112 - Nat.log2 m + 1) * 2 ^ (rsh - 1) := by
          rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_mod_left]; decide
      simp only [hnotGt, ↓reduceIte, hdiv, hrbit, hstick, Bool.false_or]
    simp only [hsneg, hrsh_eq, hshift_zero, ↓reduceIte, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, hnotOv, hnotMax, hnotSub]
    exact hpack

/-- Doubling an exact `mkNormF128` via `f128AddSpecFn` adds 1 to the binary exponent. -/
theorem f128AddSpecFn_double (m : Nat) (e : Int)
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ 113)
    (he_lo : -16382 ≤ e + Int.ofNat (Nat.log2 m))
    (he_hi : e + Int.ofNat (Nat.log2 m) ≤ 16382) :
    f128AddSpecFn (mkNormF128 m e) (mkNormF128 m e) = mkNormF128 m (e + 1) := by
  have hk_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 (by omega) hm_lt
  have hu := unpackFp_mkNormF128 m e hm_pos hm_lt he_lo (by omega)
  have hnan : VerifiedLibraries.Musl.Pure.fpProcessNaNs2 fpFormat128 (mkNormF128 m e) (mkNormF128 m e) = none :=
    fpProcessNaNs2_f128_of_nonNaN _ _ (by rw [hu]; trivial) (by rw [hu]; trivial)
  unfold f128AddSpecFn VerifiedLibraries.Musl.Pure.f128Add
    VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpAddFiniteDyadicRN
  dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan hu ⊢
  rw [hnan, hu]
  have hge : e - Int.ofNat (112 - Nat.log2 m) ≥ e - Int.ofNat (112 - Nat.log2 m) := Int.le_refl _
  have hsub0 : (e - Int.ofNat (112 - Nat.log2 m)) - (e - Int.ofNat (112 - Nat.log2 m)) = 0 := by omega
  simp only [hge, ↓reduceIte, hsub0, Int.toNat_zero, Nat.shiftLeft_zero,
    beq_self_eq_true, show (0 : Nat) ≤ 2 * 112 + 6 by decide]
  have hsum : m * 2 ^ (112 - Nat.log2 m) + m * 2 ^ (112 - Nat.log2 m) = m * 2 ^ (112 - Nat.log2 m + 1) := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
  rw [hsum]
  have hrd := fpRoundDyadicRN_f128_exact_shift m (112 - Nat.log2 m + 1) (e - Int.ofNat (112 - Nat.log2 m))
    hm_pos hm_lt
    (by simp only [Int.ofNat_eq_natCast] at he_lo ⊢; omega)
    (by simp only [Int.ofNat_eq_natCast] at he_hi ⊢; omega)
  have heq : (e - Int.ofNat (112 - Nat.log2 m) + Int.ofNat (112 - Nat.log2 m + 1)) = e + 1 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [heq] at hrd
  exact hrd

/-- Exact multiplication of `mkNormF128 m1 e1` and `mkNormF128 m2 e2` whenever `m1 * m2 < 2^113`. -/
theorem f128MulSpecFn_exact (m1 m2 : Nat) (e1 e2 : Int)
    (hm1_lt : m1 < 2 ^ 113) (hm2_lt : m2 < 2 ^ 113)
    (hprod_lt : m1 * m2 < 2 ^ 113)
    (he1_lo : m1 ≠ 0 → -16382 ≤ e1 + Int.ofNat (Nat.log2 m1))
    (he1_hi : m1 ≠ 0 → e1 + Int.ofNat (Nat.log2 m1) ≤ 16383)
    (he2_lo : m2 ≠ 0 → -16382 ≤ e2 + Int.ofNat (Nat.log2 m2))
    (he2_hi : m2 ≠ 0 → e2 + Int.ofNat (Nat.log2 m2) ≤ 16383)
    (hpe_lo : m1 * m2 ≠ 0 → -16382 ≤ (e1 + e2) + Int.ofNat (Nat.log2 (m1 * m2)))
    (hpe_hi : m1 * m2 ≠ 0 → (e1 + e2) + Int.ofNat (Nat.log2 (m1 * m2)) ≤ 16383) :
    f128MulSpecFn (mkNormF128 m1 e1) (mkNormF128 m2 e2) = mkNormF128 (m1 * m2) (e1 + e2) := by
  by_cases hm1 : m1 = 0
  · subst hm1
    have h0a : mkNormF128 0 e1 = 0#128 := by simp [mkNormF128]
    have h0p : mkNormF128 (0 * m2) (e1 + e2) = 0#128 := by simp [mkNormF128]
    rw [h0a, h0p]
    by_cases hm2 : m2 = 0
    · subst hm2
      have h0b : mkNormF128 0 e2 = 0#128 := by simp [mkNormF128]
      rw [h0b]; decide
    · have h0u : fpFormat128.unpackFp 0#128 = AsmCore.UnpackedFp.zero false := by decide
      have hu2 := unpackFp_mkNormF128 m2 e2 (by omega) hm2_lt (he2_lo hm2) (he2_hi hm2)
      have hnan := fpProcessNaNs2_f128_of_nonNaN 0#128 (mkNormF128 m2 e2) (by rw [h0u]; trivial) (by rw [hu2]; trivial)
      have hmsb2 : @BitVec.msb fpFormat128.width (mkNormF128 m2 e2) = false :=
        mkNormF128_msb m2 e2 (by omega) hm2_lt (he2_lo hm2) (he2_hi hm2)
      unfold f128MulSpecFn VerifiedLibraries.Musl.Pure.f128Mul VerifiedLibraries.Musl.Pure.fpMulRN
      dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan h0u hu2 hmsb2 ⊢
      rw [hnan, h0u, hu2]
      dsimp only
      rw [hmsb2]
      rfl
  · by_cases hm2 : m2 = 0
    · subst hm2
      have h0b : mkNormF128 0 e2 = 0#128 := by simp [mkNormF128]
      have h0p : mkNormF128 (m1 * 0) (e1 + e2) = 0#128 := by simp [mkNormF128]
      rw [h0b, h0p]
      have h0u : fpFormat128.unpackFp 0#128 = AsmCore.UnpackedFp.zero false := by decide
      have hu1 := unpackFp_mkNormF128 m1 e1 (by omega) hm1_lt (he1_lo hm1) (he1_hi hm1)
      have hnan := fpProcessNaNs2_f128_of_nonNaN (mkNormF128 m1 e1) 0#128 (by rw [hu1]; trivial) (by rw [h0u]; trivial)
      have hmsb1 : @BitVec.msb fpFormat128.width (mkNormF128 m1 e1) = false :=
        mkNormF128_msb m1 e1 (by omega) hm1_lt (he1_lo hm1) (he1_hi hm1)
      unfold f128MulSpecFn VerifiedLibraries.Musl.Pure.f128Mul VerifiedLibraries.Musl.Pure.fpMulRN
      dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan hu1 h0u hmsb1 ⊢
      rw [hnan, hu1, h0u]
      dsimp only
      rw [hmsb1]
      rfl
    · have hp_pos : 0 < m1 * m2 := Nat.mul_pos (by omega) (by omega)
      have hu1 := unpackFp_mkNormF128 m1 e1 (by omega) hm1_lt (he1_lo hm1) (he1_hi hm1)
      have hu2 := unpackFp_mkNormF128 m2 e2 (by omega) hm2_lt (he2_lo hm2) (he2_hi hm2)
      have hnan := fpProcessNaNs2_f128_of_nonNaN _ _ (by rw [hu1]; trivial) (by rw [hu2]; trivial)
      have hmsb1 : @BitVec.msb fpFormat128.width (mkNormF128 m1 e1) = false :=
        mkNormF128_msb m1 e1 (by omega) hm1_lt (he1_lo hm1) (he1_hi hm1)
      have hmsb2 : @BitVec.msb fpFormat128.width (mkNormF128 m2 e2) = false :=
        mkNormF128_msb m2 e2 (by omega) hm2_lt (he2_lo hm2) (he2_hi hm2)
      unfold f128MulSpecFn VerifiedLibraries.Musl.Pure.f128Mul VerifiedLibraries.Musl.Pure.fpMulRN
      dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan hu1 hu2 hmsb1 hmsb2 ⊢
      rw [hnan, hu1, hu2]
      dsimp only
      rw [hmsb1, hmsb2, bne_self_eq_false]
      have hprod_eq : m1 * 2 ^ (112 - Nat.log2 m1) * (m2 * 2 ^ (112 - Nat.log2 m2)) =
          (m1 * m2) * 2 ^ ((112 - Nat.log2 m1) + (112 - Nat.log2 m2)) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hprod_eq]
      have hpe1 := hpe_lo (by omega)
      have hpe2 := hpe_hi (by omega)
      have hrd := fpRoundDyadicRN_f128_exact_shift (m1 * m2) ((112 - Nat.log2 m1) + (112 - Nat.log2 m2))
        (e1 - Int.ofNat (112 - Nat.log2 m1) + (e2 - Int.ofNat (112 - Nat.log2 m2)))
        hp_pos hprod_lt
        (by simp only [Int.ofNat_eq_natCast] at hpe1 ⊢; omega)
        (by simp only [Int.ofNat_eq_natCast] at hpe2 ⊢; omega)
      have heq : (e1 - Int.ofNat (112 - Nat.log2 m1) + (e2 - Int.ofNat (112 - Nat.log2 m2)) +
          Int.ofNat ((112 - Nat.log2 m1) + (112 - Nat.log2 m2))) = e1 + e2 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [heq] at hrd
      exact hrd

/-- Exact integer subtraction `mkNormF128 m (-s) - floor(m / 2^s) = mkNormF128 (m % 2^s) (-s)`. -/
theorem f128SubSpecFn_intPart (m s : Nat)
    (hm_lt : m < 2 ^ 113) (hs_le : s ≤ 84) (hq_lt : m / 2 ^ s < 2 ^ 32) :
    f128SubSpecFn (mkNormF128 m (-Int.ofNat s)) (f128OfUInt32 (BitVec.ofNat 32 (m / 2 ^ s))) =
      mkNormF128 (m % 2 ^ s) (-Int.ofNat s) := by
  let q := m / 2 ^ s
  let r := m % 2 ^ s
  have hq_mod : (BitVec.ofNat 32 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
  by_cases hq0 : q = 0
  · have hm_lt_2s : m < 2 ^ s := by
      have hdm := Nat.div_add_mod m (2 ^ s)
      have hq' : m / 2 ^ s = 0 := hq0
      rw [hq', Nat.mul_zero, Nat.zero_add] at hdm
      rw [← hdm]; exact Nat.mod_lt m (Nat.pow_pos (by omega))
    have hr_eq : m % 2 ^ s = m := Nat.mod_eq_of_lt hm_lt_2s
    have hbv0 : BitVec.ofNat 32 (m / 2 ^ s) = 0#32 := by
      have hq' : m / 2 ^ s = 0 := hq0
      rw [hq']
    rw [hbv0, show f128OfUInt32 0#32 = 0#128 by decide, hr_eq]
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : mkNormF128 0 (-Int.ofNat s) = 0#128 := by simp [mkNormF128]
      rw [h0]; decide
    · have hk_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 hm0 hm_lt
      have hu := unpackFp_mkNormF128 m (-Int.ofNat s) (by omega) hm_lt
        (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
      have hneg0 : fpFormat128.unpackFp (0#128 ^^^ (1#128 <<< 127)) = AsmCore.UnpackedFp.zero true := by decide
      have hnan := fpProcessNaNs2_f128_of_nonNaN _ _ (by rw [hu]; trivial) (by rw [hneg0]; trivial)
      unfold f128SubSpecFn f128AddSpecFn VerifiedLibraries.Musl.Pure.f128Add VerifiedLibraries.Musl.Pure.fpAddRN
      dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan hu hneg0 ⊢
      rw [hnan, hu, hneg0]
  · have hm_pos : 0 < m := by
      have hdm := Nat.div_add_mod m (2 ^ s)
      have h1 : 1 ≤ m / 2 ^ s := by omega
      have h2 := Nat.mul_pos (Nat.pow_pos (a := 2) (n := s) (by omega)) h1
      omega
    have hq_pos : 0 < q := by omega
    have hm_decomp : m = q * 2 ^ s + r := by
      have := Nat.div_add_mod m (2 ^ s); rw [Nat.mul_comm] at this; exact this.symm
    have hq_lo : 2 ^ Nat.log2 q ≤ q := Nat.log2_self_le hq0
    have hq_hi : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
    have hlog_m : Nat.log2 m = Nat.log2 q + s := by
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ; rw [Nat.log2_lt (by omega)]
        have h1 : (q + 1) * 2 ^ s ≤ 2 ^ (Nat.log2 q + 1) * 2 ^ s := Nat.mul_le_mul_right _ hq_hi
        rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
        have hr_lt : r < 2 ^ s := Nat.mod_lt m (Nat.pow_pos (by omega))
        have hEq : Nat.log2 q + 1 + s = Nat.log2 q + s + 1 := by omega
        rw [hEq] at h1
        rw [hm_decomp]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr_lt _) h1
      · rw [Nat.le_log2 (by omega), Nat.pow_add, hm_decomp]
        exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ s) hq_lo) (Nat.le_add_right _ _)
    have hk_q_lt32 : Nat.log2 q ≤ 31 := log2_le_of_lt_pow2 hq0 hq_lt
    have hk_m_le : Nat.log2 m ≤ 112 := log2_le_of_lt_pow2 (by omega) hm_lt
    have hneg_q : fpFormat128.unpackFp ((f128OfUInt32 (BitVec.ofNat 32 q)) ^^^ (1#128 <<< 127)) =
        AsmCore.UnpackedFp.finite true (q * 2 ^ (112 - Nat.log2 q)) (-Int.ofNat (112 - Nat.log2 q)) := by
      rw [f128OfUInt32_eq_mkNormF128, hq_mod]
      have hf := mkNormF128_fields q 0 hq_pos (Nat.lt_trans hq_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
        (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
      rcases hf with ⟨hs, he, hm, hexp_lo, hexp_hi, hfrac_lt, hsig, _⟩
      have hs_t : f128Sign (mkNormF128 q 0 ^^^ (1#128 <<< 127)) = true := by
        unfold f128Sign at hs ⊢
        rw [BitVec.getMsbD, show decide (0 < 128) = true by decide, Bool.true_and,
            show 128 - 1 - 0 = 127 by decide] at hs ⊢
        rw [BitVec.getLsbD_xor, hs, show (1#128 <<< 127 : BitVec 128).getLsbD 127 = true by decide]
        rfl
      have he_t : (f128Exp (mkNormF128 q 0 ^^^ (1#128 <<< 127))).toNat = (0 + Int.ofNat (Nat.log2 q) + 16383).toNat := by
        have hEq : f128Exp (mkNormF128 q 0 ^^^ (1#128 <<< 127)) = f128Exp (mkNormF128 q 0) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [f128Exp, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
          have hbit : (1#128 <<< 127 : BitVec 128).getLsbD (112 + i) = false := by
            rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ (127 ≤ 112 + i) by omega]
          rw [hbit, Bool.xor_false]
        rw [hEq, he]
      have hm_t : (f128Mant (mkNormF128 q 0 ^^^ (1#128 <<< 127))).toNat = (q - 2 ^ Nat.log2 q) * 2 ^ (112 - Nat.log2 q) := by
        have hEq : f128Mant (mkNormF128 q 0 ^^^ (1#128 <<< 127)) = f128Mant (mkNormF128 q 0) := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [f128Mant, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, Nat.zero_add]
          have hbit : (1#128 <<< 127 : BitVec 128).getLsbD i = false := by
            rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ (127 ≤ i) by omega]
          rw [hbit, Bool.xor_false]
        rw [hEq, hm]
      rw [unpackFp_f128_normal _ true _ _ hs_t he_t hm_t hexp_lo hexp_hi hfrac_lt, hsig]
      apply congrArg (AsmCore.UnpackedFp.finite true (q * 2 ^ (112 - Nat.log2 q)))
      simp only [Int.ofNat_eq_natCast]; omega
    have hu1 := unpackFp_mkNormF128 m (-Int.ofNat s) hm_pos hm_lt
      (by simp only [Int.ofNat_eq_natCast]; omega) (by simp only [Int.ofNat_eq_natCast]; omega)
    have hnan := fpProcessNaNs2_f128_of_nonNaN _ _ (by rw [hu1]; trivial) (by rw [hneg_q]; trivial)
    unfold f128SubSpecFn f128AddSpecFn VerifiedLibraries.Musl.Pure.f128Add
      VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpAddFiniteDyadicRN
    dsimp only [fpFormat128, VerifiedLibraries.Musl.Pure.fpFormat128] at hnan hu1 hneg_q ⊢
    rw [hnan, hu1, hneg_q]
    have hexp_same : (-Int.ofNat s - Int.ofNat (112 - Nat.log2 m)) = -Int.ofNat (112 - Nat.log2 q) := by
      rw [hlog_m]; simp only [Int.ofNat_eq_natCast]; omega
    have hsig_diff : m * 2 ^ (112 - Nat.log2 m) =
        q * 2 ^ (112 - Nat.log2 q) + r * 2 ^ (112 - Nat.log2 m) := by
      have hpow_eq : s + (112 - Nat.log2 m) = 112 - Nat.log2 q := by rw [hlog_m]; omega
      calc m * 2 ^ (112 - Nat.log2 m)
          = (q * 2 ^ s + r) * 2 ^ (112 - Nat.log2 m) := by rw [hm_decomp]
        _ = q * (2 ^ s * 2 ^ (112 - Nat.log2 m)) + r * 2 ^ (112 - Nat.log2 m) := by
            rw [Nat.add_mul, Nat.mul_assoc]
        _ = q * 2 ^ (112 - Nat.log2 q) + r * 2 ^ (112 - Nat.log2 m) := by
            rw [← Nat.pow_add, hpow_eq]
    rw [hexp_same]
    have hge : (-Int.ofNat (112 - Nat.log2 q)) ≥ (-Int.ofNat (112 - Nat.log2 q)) := Int.le_refl _
    have hsub0 : (-Int.ofNat (112 - Nat.log2 q)) - (-Int.ofNat (112 - Nat.log2 q)) = 0 := by omega
    simp only [hge, ↓reduceIte, hsub0, Int.toNat_zero, Nat.shiftLeft_zero,
      show (0 : Nat) ≤ 2 * 112 + 6 by decide,
      show (false == true) = false by decide, Bool.false_eq_true]
    by_cases hr0 : r = 0
    · have hsig_eq : m * 2 ^ (112 - Nat.log2 m) = q * 2 ^ (112 - Nat.log2 q) := by
        rw [hsig_diff, hr0, Nat.zero_mul, Nat.add_zero]
      have hrm0 : m % 2 ^ s = 0 := hr0
      have h0mk : mkNormF128 0 (-Int.ofNat s) = 0#128 := by simp [mkNormF128]
      rw [hrm0, h0mk]
      simp only [hsig_eq, beq_self_eq_true, Bool.not_false, ↓reduceIte]
      rfl
    · have hgt : m * 2 ^ (112 - Nat.log2 m) > q * 2 ^ (112 - Nat.log2 q) := by
        have := Nat.mul_pos (by omega : 0 < r) (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 m))
        omega
      have hnotBeq : (m * 2 ^ (112 - Nat.log2 m) == q * 2 ^ (112 - Nat.log2 q)) = false := by
        simp; omega
      have hsub_val : m * 2 ^ (112 - Nat.log2 m) - q * 2 ^ (112 - Nat.log2 q) = r * 2 ^ (112 - Nat.log2 m) := by omega
      simp only [hnotBeq, Bool.false_eq_true, hgt, ↓reduceIte, hsub_val, Bool.not_false]
      have hr_lt : r < 2 ^ s := Nat.mod_lt m (Nat.pow_pos (by omega))
      have hr_lt113 : r < 2 ^ 113 := Nat.lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
      have hrd := fpRoundDyadicRN_f128_exact_shift r (112 - Nat.log2 m) (-Int.ofNat (112 - Nat.log2 q))
        (by omega) hr_lt113
        (by
          have : Nat.log2 r ≤ 112 := log2_le_of_lt_pow2 hr0 hr_lt113
          rw [hlog_m]; simp only [Int.ofNat_eq_natCast]; omega)
        (by
          have : Nat.log2 r ≤ 112 := log2_le_of_lt_pow2 hr0 hr_lt113
          rw [hlog_m]; simp only [Int.ofNat_eq_natCast]; omega)
      have heq : (-Int.ofNat (112 - Nat.log2 q) + Int.ofNat (112 - Nat.log2 m)) = -Int.ofNat s := by
        rw [hlog_m]; simp only [Int.ofNat_eq_natCast]; omega
      rw [heq] at hrd
      exact hrd

end

end VerifiedLibraries.Musl.Pure.FmtFp
