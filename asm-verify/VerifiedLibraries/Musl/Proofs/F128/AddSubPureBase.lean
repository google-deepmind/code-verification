/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.F128

/-!
# Pure IEEE-754 `binary128` Addition Foundation (`F128.AddSubPureBase`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.F128

open VerifiedLibraries.Musl.Pure

private theorem f128IsNaN_iff_unpackFp_nan (x : BitVec 128) :
    f128IsNaN x = true ↔ ∃ s, fpFormat128.unpackFp x = .nan s := by
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hunp : fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then AsmCore.UnpackedFp.inf ((x.toNat >>> 127 &&& 1) != 0)
        else AsmCore.UnpackedFp.nan (((f128Mant x).toNat >>> 111 &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        AsmCore.UnpackedFp.zero ((x.toNat >>> 127 &&& 1) != 0)
      else
        let (s, sig, exp2) := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite s sig exp2 := by
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw
    dsimp only [fpFormat128, AsmCore.FpFormat.maxExp]
    change (if (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) == 32767 then
        if (x.toNat &&& ((1 <<< 112) - 1)) == 0 then AsmCore.UnpackedFp.inf ((x.toNat >>> 127 &&& 1) != 0)
        else AsmCore.UnpackedFp.nan ((((x.toNat &&& ((1 <<< 112) - 1)) >>> 111) &&& 1) == 0)
      else if (x.toNat >>> 112 &&& ((1 <<< 15) - 1)) == 0 && (x.toNat &&& ((1 <<< 112) - 1)) == 0 then
        AsmCore.UnpackedFp.zero ((x.toNat >>> 127 &&& 1) != 0)
      else
        let (s, sig, exp2) := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite s sig exp2) = _
    rw [h1, h2]
    rfl
  rw [hunp]
  unfold f128IsNaN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨he, hm⟩
    have he' : (f128Exp x).toNat = 32767 := by rw [he]; rfl
    have hm' : (f128Mant x).toNat ≠ 0 := fun h0 => hm (BitVec.eq_of_toNat_eq h0)
    refine ⟨((f128Mant x).toNat >>> 111 &&& 1) == 0, ?_⟩
    simp [he', hm']
  · rintro ⟨s, hs⟩
    by_cases he : (f128Exp x).toNat = 32767
    · by_cases hm : (f128Mant x).toNat = 0
      · simp [he, hm] at hs
      · exact ⟨BitVec.eq_of_toNat_eq he, fun h0 => hm (by rw [h0]; rfl)⟩
    · simp only [he, ↓reduceIte] at hs
      split at hs <;> cases hs

private theorem f128IsNaN_or_quiet (x : BitVec 128) (hx : f128IsNaN x = true) :
    f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
  unfold f128IsNaN f128Exp f128Mant at hx ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx ⊢
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have hxe := congrArg BitVec.toNat hx.1
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at hxe ⊢
    have hq : (BitVec.ofNat 128 (1 <<< 111)).toNat = 2 ^ 111 := by decide
    rw [hq, ← hxe]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < 15
    · simp [hi]
    · simp [hi]
  · intro h0
    have h0' := congrArg (fun v : BitVec 112 => v.getLsbD 111) h0
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero] at h0'
    simp at h0'

private theorem fpProcessNaNs2_isNaN_of_some {a b res : BitVec 128}
    (h : fpProcessNaNs2 fpFormat128 a b = some res) : f128IsNaN res = true := by
  unfold fpProcessNaNs2 at h
  cases ha : fpFormat128.unpackFp a with
  | nan sa =>
    cases sa
    · cases hb : fpFormat128.unpackFp b with
      | nan sb =>
        cases sb
        · rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan a).2 ⟨false, ha⟩
        · rw [ha, hb] at h; cases h; exact f128IsNaN_or_quiet b ((f128IsNaN_iff_unpackFp_nan b).2 ⟨true, hb⟩)
      | _ => rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan a).2 ⟨false, ha⟩
    · rw [ha] at h; cases h
      exact f128IsNaN_or_quiet a ((f128IsNaN_iff_unpackFp_nan a).2 ⟨true, ha⟩)
  | _ =>
    cases hb : fpFormat128.unpackFp b with
    | nan sb =>
      cases sb
      · rw [ha, hb] at h; cases h; exact (f128IsNaN_iff_unpackFp_nan b).2 ⟨false, hb⟩
      · rw [ha, hb] at h; cases h; exact f128IsNaN_or_quiet b ((f128IsNaN_iff_unpackFp_nan b).2 ⟨true, hb⟩)
    | _ => rw [ha, hb] at h; cases h

private theorem fpProcessNaNs2_isSome_iff (a b : BitVec 128) :
    (fpProcessNaNs2 fpFormat128 a b).isSome = (f128IsNaN a || f128IsNaN b) := by
  have haN := f128IsNaN_iff_unpackFp_nan a
  have hbN := f128IsNaN_iff_unpackFp_nan b
  unfold fpProcessNaNs2
  cases ha : fpFormat128.unpackFp a with
  | nan sa =>
    have hA : f128IsNaN a = true := haN.2 ⟨sa, ha⟩
    cases sa
    · cases hb : fpFormat128.unpackFp b with
      | nan sb => cases sb <;> rw [hA] <;> rfl
      | inf _ | zero _ | finite _ _ _ => rw [hA]; rfl
    · rw [hA]; rfl
  | inf _ | zero _ | finite _ _ _ =>
    have hA : f128IsNaN a = false := by
      cases h : f128IsNaN a; · rfl
      · obtain ⟨_, hs⟩ := haN.1 h; rw [ha] at hs; cases hs
    cases hb : fpFormat128.unpackFp b with
    | nan sb =>
      have hB : f128IsNaN b = true := hbN.2 ⟨sb, hb⟩
      cases sb <;> rw [hA, hB] <;> rfl
    | inf _ | zero _ | finite _ _ _ =>
      have hB : f128IsNaN b = false := by
        cases h : f128IsNaN b; · rfl
        · obtain ⟨_, hs⟩ := hbN.1 h; rw [hb] at hs; cases hs
      rw [hA, hB]; rfl

theorem f128Sub_eq_f128Add_neg_rel (a b r : BitVec 128)
    (h : F128ResultEq (f128Add a (f128Neg b)) r) :
    F128ResultEq (f128Sub a b) r := by
  have hNeg : fpNegPure fpFormat128 b = f128Neg b := rfl
  unfold F128ResultEq at h ⊢
  unfold f128Sub fpSubRN
  unfold f128Add fpAddRN at h
  cases hNaN : fpProcessNaNs2 fpFormat128 a b with
  | none =>
    rw [hNeg]
    exact h
  | some res =>
    have hResNaN : f128IsNaN res = true := fpProcessNaNs2_isNaN_of_some hNaN
    have hSome2 : (fpProcessNaNs2 fpFormat128 a (f128Neg b)).isSome = true := by
      rw [fpProcessNaNs2_isSome_iff, f128IsNaN_neg, ← fpProcessNaNs2_isSome_iff, hNaN]; rfl
    rcases Option.isSome_iff_exists.mp hSome2 with ⟨res2, hNaN2⟩
    have hRes2NaN : f128IsNaN res2 = true := fpProcessNaNs2_isNaN_of_some hNaN2
    simp only [hResNaN, ↓reduceIte]
    simp only [hNaN2, hRes2NaN, ↓reduceIte] at h
    exact h


/-! ## 4. Pure `binary128` Decomposition, Guards, 128-Bit Shifts, & CLZ -/

theorem nat_and_pow2_sub1 (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod n k

theorem nat_or_shiftLeft_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hadd : (a <<< k) + b = a * 2 ^ k + b := by rw [Nat.shiftLeft_eq]
  rw [hadd]
  by_cases hi : i < k
  · have hlt : ¬ (k ≤ i) := by omega
    have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hk, show a * (2 ^ i * 2 ^ (k - i)) = 2 ^ i * (a * 2 ^ (k - i)) by
        rw [Nat.mul_left_comm]]
      exact Nat.mul_add_div (Nat.two_pow_pos i) _ _
    have hpow2 : 2 ∣ 2 ^ (k - i) := by
      have h1 : k - i = (k - i - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rcases hpow2 with ⟨m, hm⟩
    simp only [hlt, decide_false, Bool.false_and, Bool.false_or, Nat.testBit,
      Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
    rw [hm, Nat.mul_left_comm a 2 m, Nat.mul_add_mod]
  · have hge : k ≤ i := by omega
    have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    have hdiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      have hi' : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hi', ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hb0, Bool.or_false]
    simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b = 0#64) ↔ (a = 0#64 ∧ b = 0#64) := by
  constructor
  · intro h
    refine ⟨BitVec.eq_of_getLsbD_eq fun i _ => ?_, BitVec.eq_of_getLsbD_eq fun i _ => ?_⟩
    · have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.1]
    · have hb := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hb
      simp [hb.2]
  · rintro ⟨rfl, rfl⟩; rfl

theorem bv64_xor_eq_zero_iff (a b : BitVec 64) :
    (a ^^^ b = 0#64) ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using this
  · rintro rfl; simp

theorem nat_mul_add_eq_zero_iff {a b p : Nat} (hp : 0 < p) :
    a * p + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb0 : b = 0 := by omega
    have ha0 : a * p = 0 := by omega
    rcases Nat.mul_eq_zero.mp ha0 with h1 | h2
    · exact ⟨h1, hb0⟩
    · omega
  · rintro ⟨rfl, rfl⟩; simp

theorem nat_lex_lt_iff {a1 a2 b1 b2 p : Nat} (ha2 : a2 < p) (hb2 : b2 < p) :
    a1 * p + a2 < b1 * p + b2 ↔ (a1 < b1 ∨ (a1 = b1 ∧ a2 < b2)) := by
  constructor
  · intro h
    by_cases hlt : a1 < b1
    · exact Or.inl hlt
    · by_cases heq : a1 = b1
      · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
      · exfalso
        have h1 : (b1 + 1) * p ≤ a1 * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
  · rintro (hlt | ⟨rfl, hlt2⟩)
    · have h1 : (a1 + 1) * p ≤ b1 * p := Nat.mul_le_mul_right p hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · omega

theorem f128_decomp (x : BitVec 128) :
    let lo := x.extractLsb' 0 64
    let hi := x.extractLsb' 64 64
    let absHi := hi &&& 0x7fffffffffffffff#64
    hi ++ lo = x ∧
    x.toNat = hi.toNat * 2 ^ 64 + lo.toNat ∧
    hi.msb = x.msb ∧
    absHi.toNat = (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 ∧
    lo.toNat = (f128Mant x).toNat % 2 ^ 64 ∧
    (hi &&& 0xffffffffffff#64).toNat = (f128Mant x).toNat / 2 ^ 64 ∧
    (hi.extractLsb' 48 15) = f128Exp x ∧
    (hi &&& 0x8000000000000000#64) = (if x.msb then 0x8000000000000000#64 else 0#64) ∧
    (f128Abs x).toNat = absHi.toNat * 2 ^ 64 + lo.toNat := by
  dsimp only
  have hcat : x.extractLsb' 64 64 ++ x.extractLsb' 0 64 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64]
    · have h2 : i - 64 < 64 := by omega
      have h3 : 64 + (i - 64) = i := by omega
      simp [h64, h2, h3]
  have htoNat : x.toNat = (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    have h1 := congrArg BitVec.toNat hcat
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add (x.extractLsb' 0 64).isLt] at h1
    exact h1.symm
  have hmsb : (x.extractLsb' 64 64).msb = x.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp []
  have hexpEq : (x.extractLsb' 64 64).extractLsb' 48 15 = f128Exp x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Exp; simp only [BitVec.getLsbD_extractLsb']
    have h1 : 48 + i < 64 := by omega
    have h2 : 64 + (48 + i) = 112 + i := by omega
    simp [hi, h1, h2]
  have hmantLo : (x.extractLsb' 0 64).toNat = (f128Mant x).toNat % 2 ^ 64 := by
    unfold f128Mant
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 64 ∣ 2 ^ 112 from Nat.pow_dvd_pow 2 (by omega))]
  have hmantHi : (x.extractLsb' 64 64 &&& 0xffffffffffff#64).toNat = (f128Mant x).toNat / 2 ^ 64 := by
    unfold f128Mant
    rw [BitVec.toNat_and, show (0xffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 from rfl,
      nat_and_pow2_sub1, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow]
    have h1 : (x.toNat / 2 ^ 64) % 2 ^ 64 % 2 ^ 48 = (x.toNat / 2 ^ 64) % 2 ^ 48 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h1]
    have h2 : x.toNat % 2 ^ 112 / 2 ^ 64 = (x.toNat / 2 ^ 64) % 2 ^ 48 := by
      rw [show (2 : Nat) ^ 112 = 2 ^ 64 * 2 ^ 48 from rfl, Nat.mod_mul_right_div_self]
    exact h2.symm
  have habsHi : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat =
      (f128Exp x).toNat * 2 ^ 48 + (f128Mant x).toNat / 2 ^ 64 := by
    rw [← hmantHi, ← hexpEq]
    generalize x.extractLsb' 64 64 = hi64
    rw [BitVec.toNat_and, BitVec.toNat_and,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
      show (0xffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 from rfl,
      nat_and_pow2_sub1, nat_and_pow2_sub1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    generalize hi64.toNat = h
    have h1 : h % 2 ^ 63 = (h % 2 ^ 63 / 2 ^ 48) * 2 ^ 48 + (h % 2 ^ 63) % 2 ^ 48 := by
      have := Nat.div_add_mod (h % 2 ^ 63) (2 ^ 48); rw [Nat.mul_comm] at this; exact this.symm
    have h2 : h % 2 ^ 63 / 2 ^ 48 = (h / 2 ^ 48) % 2 ^ 15 := by
      rw [show (2 : Nat) ^ 63 = 2 ^ 48 * 2 ^ 15 from rfl, Nat.mod_mul_right_div_self]
    have h3 : h % 2 ^ 63 % 2 ^ 48 = h % 2 ^ 48 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h1, h2, h3]
  have hsignMask : (x.extractLsb' 64 64 &&& 0x8000000000000000#64) =
      (if x.msb then 0x8000000000000000#64 else 0#64) := by
    rw [← hmsb]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h63 : i = 63
    · subst h63
      have hlsb : (x.extractLsb' 64 64).getLsbD 63 = (x.extractLsb' 64 64).msb :=
        (BitVec.msb_eq_getLsbD_last _).symm
      rw [hlsb]
      cases (x.extractLsb' 64 64).msb <;> decide
    · have hm : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        change (2 ^ 63).testBit i = false
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [hm, Bool.and_false]
      cases (x.extractLsb' 64 64).msb
      · simp
      · exact hm.symm
  have habsNat : (f128Abs x).toNat =
      (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat := by
    unfold f128Abs
    rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
      nat_and_pow2_sub1, htoNat, BitVec.toNat_and,
      show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl, nat_and_pow2_sub1]
    have hloLt := (x.extractLsb' 0 64).isLt
    have h1 : (2 : Nat) ^ 127 = 2 ^ 63 * 2 ^ 64 := rfl
    have hq : (x.extractLsb' 64 64).toNat =
        (x.extractLsb' 64 64).toNat / 2 ^ 63 * 2 ^ 63 + (x.extractLsb' 64 64).toNat % 2 ^ 63 := by
      have := Nat.div_add_mod (x.extractLsb' 64 64).toNat (2 ^ 63)
      rw [Nat.mul_comm] at this; exact this.symm
    have hmulEq : (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat =
        ((x.extractLsb' 64 64).toNat / 2 ^ 63) * (2 ^ 63 * 2 ^ 64) +
          ((x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat) := by
      calc (x.extractLsb' 64 64).toNat * 2 ^ 64 + (x.extractLsb' 0 64).toNat
        _ = ((x.extractLsb' 64 64).toNat / 2 ^ 63 * 2 ^ 63 + (x.extractLsb' 64 64).toNat % 2 ^ 63) * 2 ^ 64 +
              (x.extractLsb' 0 64).toNat := by rw [← hq]
        _ = ((x.extractLsb' 64 64).toNat / 2 ^ 63) * (2 ^ 63 * 2 ^ 64) +
              ((x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hbound : (x.extractLsb' 64 64).toNat % 2 ^ 63 * 2 ^ 64 + (x.extractLsb' 0 64).toNat < 2 ^ 63 * 2 ^ 64 := by
      have hlt1 : (x.extractLsb' 64 64).toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (Nat.two_pow_pos 63)
      have hmul : ((x.extractLsb' 64 64).toNat % 2 ^ 63 + 1) * 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 64 :=
        Nat.mul_le_mul_right _ hlt1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    rw [h1, hmulEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbound]
  exact ⟨hcat, htoNat, hmsb, habsHi, hmantLo, hmantHi, hexpEq, hsignMask, habsNat⟩


/-! ## 5. Pure IEEE-754 `binary128` Addition, Normalization, & Rounding Equivalence -/

/-- Exact post-normalization packing and RNE rounding computed by `b26..b30`. -/
@[expose] def hwPackF128 (sOut : Bool) (resSig116 : Nat) (resExp : Int) : BitVec 128 :=
  if 32767 ≤ resExp then
    BitVec.ofNat 128 (fpFormat128.packInf sOut)
  else if resExp ≤ 0 then
    (if sOut then (1#128 <<< 127) else 0#128) |||
      BitVec.ofNat 128 (resSig116 / 2 ^ (4 - resExp).toNat)
  else
    let q := resSig116 / 8
    let rgs := resSig116 % 8
    let inc := if 4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 128 ((if sOut then 2 ^ 127 else 0) + resExp.toNat * 2 ^ 112 + (q - 2 ^ 112) + inc)

/-- Normalized `(sig, expI)` representation of a finite non-zero `binary128` value (`2^112 ≤ sig < 2^113`,
    `-111 ≤ expI ≤ 32766`, value `= (-1)^sign * sig * 2^(expI - 16495)`). -/
@[expose] def normF128 (x : BitVec 128) : Nat × Int :=
  let e := (f128Exp x).toNat
  let m := (f128Mant x).toNat
  if e = 0 then
    let shift := 112 - Nat.log2 m
    (m * 2 ^ shift, 1 - Int.ofNat shift)
  else
    (2 ^ 112 + m, Int.ofNat e)

private theorem fpFormat128_packNat_eq (sign : Bool) (e m : Nat) (he : e < 32768) (hm : m < 2 ^ 112) :
    fpFormat128.packNat sign e m = (if sign then 2 ^ 127 else 0) + e * 2 ^ 112 + m := by
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  rw [show (1 <<< 15 : Nat) = 32768 from rfl, show (1 <<< 112 : Nat) = 2 ^ 112 from rfl,
    show (1 <<< (15 + 112) : Nat) = 2 ^ 127 from rfl,
    Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm, Nat.shiftLeft_eq]
  have h1 : (if sign then 2 ^ 127 else 0) = (if sign then 1 else 0) * 2 ^ 127 := by
    cases sign <;> simp
  have hemLt : e * 2 ^ 112 + m < 2 ^ 127 := by
    have hmul : (e + 1) * 2 ^ 112 ≤ 32768 * 2 ^ 112 := Nat.mul_le_mul_right _ he
    rw [show (32768 : Nat) * 2 ^ 112 = 2 ^ 127 from rfl, Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [h1, Nat.or_assoc, nat_or_shiftLeft_eq_add hm, nat_or_shiftLeft_eq_add hemLt]
  cases sign <;> simp [Nat.add_assoc]

private theorem f128_finite_unpack (x : BitVec 128)
    (hNZ : f128IsZero x = false) (hNI : f128IsInf x = false) (hNN : f128IsNaN x = false) :
    let e := (f128Exp x).toNat
    let m := (f128Mant x).toNat
    e < 32767 ∧ (e = 0 → 0 < m) ∧
    fpFormat128.unpackFp x =
      if e = 0 then .finite x.msb m (-16494)
      else .finite x.msb (2 ^ 112 + m) ((e : Int) - 16495) := by
  dsimp only
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl,
      nat_and_pow2_sub1]
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, (f128Exp x).toNat, (f128Mant x).toNat) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  have heLt32768 : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
  have heNeMax : (f128Exp x).toNat ≠ 32767 := by
    intro he
    by_cases hm : (f128Mant x).toNat = 0
    · unfold f128IsInf at hNI
      have he' : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq he
      have hm' : f128Mant x = 0#112 := BitVec.eq_of_toNat_eq hm
      simp [he', hm'] at hNI
    · unfold f128IsNaN at hNN
      have he' : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq he
      have hm' : f128Mant x ≠ 0#112 := fun h0 => hm (by rw [h0]; rfl)
      simp [he', hm'] at hNN
  have hPosOfE0 : (f128Exp x).toNat = 0 → 0 < (f128Mant x).toNat := by
    intro he0
    apply Classical.byContradiction; intro hle
    have hm0 : (f128Mant x).toNat = 0 := by omega
    have hAbs := (f128_decomp x).2.2.2.2.2.2.2.2
    have hAbsHi := (f128_decomp x).2.2.2.1
    have hLo := (f128_decomp x).2.2.2.2.1
    unfold f128IsZero at hNZ
    have h0 : f128Abs x = 0#128 := BitVec.eq_of_toNat_eq (by rw [hAbs, hAbsHi, hLo, he0, hm0]; rfl)
    simp [h0] at hNZ
  refine ⟨by omega, hPosOfE0, ?_⟩
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite
  dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  dsimp only [fpFormat128, AsmCore.FpFormat.maxExp, AsmCore.FpFormat.minExp2, AsmCore.FpFormat.bias]
  simp only [heNeMax, show (1 <<< 15) - 1 = 32767 from rfl, beq_iff_eq, ↓reduceIte]
  by_cases he0 : (f128Exp x).toNat = 0
  · have hmPos : (f128Mant x).toNat ≠ 0 := Nat.ne_of_gt (hPosOfE0 he0)
    simp [he0, hmPos]
  · have heNe0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne he0
    simp only [he0, heNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hor : (1 <<< 112) ||| (f128Mant x).toNat = 2 ^ 112 + (f128Mant x).toNat := by
      have := nat_or_shiftLeft_eq_add (a := 1) (f128Mant x).isLt
      simpa [Nat.one_mul] using this
    rw [hor]
    congr 1
    rw [show Int.ofNat (1 <<< (15 - 1) - 1) = (16383 : Int) from rfl,
      show Int.ofNat 112 = (112 : Int) from rfl, Int.ofNat_eq_natCast]
    omega

theorem normF128_props (x : BitVec 128)
    (hNZ : f128IsZero x = false) (hNI : f128IsInf x = false) (hNN : f128IsNaN x = false) :
    let e := (f128Exp x).toNat
    let m := (f128Mant x).toNat
    2 ^ 112 ≤ (normF128 x).1 ∧ (normF128 x).1 < 2 ^ 113 ∧
    -111 ≤ (normF128 x).2 ∧ (normF128 x).2 ≤ 32766 ∧
    (e = 0 → (normF128 x).2 ≤ 0 ∧ (normF128 x).1 = m * 2 ^ (1 - (normF128 x).2).toNat ∧
      2 ^ (1 - (normF128 x).2).toNat ∣ (normF128 x).1) ∧
    (e ≠ 0 → (normF128 x).2 = (e : Int) ∧ (normF128 x).1 = 2 ^ 112 + m) := by
  rcases f128_finite_unpack x hNZ hNI hNN with ⟨heLt, hPos, _⟩
  unfold normF128
  by_cases he0 : (f128Exp x).toNat = 0
  · simp only [he0, ↓reduceIte]
    have hmPos := hPos he0
    have hmNe : (f128Mant x).toNat ≠ 0 := Nat.ne_of_gt hmPos
    have hlogLt : Nat.log2 (f128Mant x).toNat < 112 := (Nat.log2_lt hmNe).mpr (f128Mant x).isLt
    have hge : 2 ^ Nat.log2 (f128Mant x).toNat ≤ (f128Mant x).toNat := Nat.log2_self_le hmNe
    have hlt : (f128Mant x).toNat < 2 ^ (Nat.log2 (f128Mant x).toNat + 1) := Nat.lt_log2_self
    have hlo : 2 ^ 112 ≤ (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) := by
      have h1 : 2 ^ Nat.log2 (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) ≤
          (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) := Nat.mul_le_mul_right _ hge
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)] at h1; exact h1
    have hhi : (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) < 2 ^ 113 := by
      have h1 : (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) <
          2 ^ (Nat.log2 (f128Mant x).toNat + 1) * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
      rw [← Nat.pow_add, show Nat.log2 (f128Mant x).toNat + 1 + (112 - Nat.log2 (f128Mant x).toNat) = 113 by omega] at h1
      exact h1
    have hExpCast : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat) =
        1 - ((112 - Nat.log2 (f128Mant x).toNat : Nat) : Int) := rfl
    have hShift : (1 - (1 - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat))).toNat =
        112 - Nat.log2 (f128Mant x).toNat := by rw [hExpCast]; omega
    refine ⟨hlo, hhi, by rw [hExpCast]; omega, by rw [hExpCast]; omega,
      fun _ => ⟨by rw [hExpCast]; omega, by rw [hShift], by rw [hShift]; exact Nat.dvd_mul_left _ _⟩,
      fun hne => absurd rfl hne⟩
  · simp only [he0, ↓reduceIte]
    have hmLt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
    have hCast : Int.ofNat (f128Exp x).toNat = ((f128Exp x).toNat : Int) := rfl
    refine ⟨by omega, by rw [show (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 from by rfl]; omega,
      by rw [hCast]; omega, by rw [hCast]; omega, fun h => False.elim h, fun _ => ⟨rfl, trivial⟩⟩

theorem normF128_mono {a b : BitVec 128}
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false)
    (hle : (f128Abs a).toNat ≤ (f128Abs b).toNat) :
    (normF128 a).2 ≤ (normF128 b).2 ∧
    ((normF128 a).2 = (normF128 b).2 → (normF128 a).1 ≤ (normF128 b).1) := by
  have habsEq : ∀ x : BitVec 128, (f128Abs x).toNat = (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat := by
    intro x
    rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
    rw [habsNat, habsHi, hlo, Nat.add_mul, Nat.mul_assoc,
      show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 from rfl, Nat.add_assoc]
    have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
    rw [Nat.mul_comm] at hdm; rw [hdm]
  rw [habsEq a, habsEq b] at hle
  have hLex : (f128Exp a).toNat < (f128Exp b).toNat ∨
      ((f128Exp a).toNat = (f128Exp b).toNat ∧ (f128Mant a).toNat ≤ (f128Mant b).toNat) := by
    by_cases hlt : (f128Exp a).toNat < (f128Exp b).toNat
    · exact Or.inl hlt
    · by_cases heq : (f128Exp a).toNat = (f128Exp b).toNat
      · exact Or.inr ⟨heq, by rw [heq] at hle; omega⟩
      · exfalso
        have h1 : ((f128Exp b).toNat + 1) * 2 ^ 112 ≤ (f128Exp a).toNat * 2 ^ 112 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hmb := (f128Mant b).isLt
        omega
  rcases normF128_props a haZ haI haN with ⟨_, _, _, _, haSub, haNorm⟩
  rcases normF128_props b hbZ hbI hbN with ⟨_, _, _, _, hbSub, hbNorm⟩
  by_cases ha0 : (f128Exp a).toNat = 0
  · by_cases hb0 : (f128Exp b).toNat = 0
    · have hmLe : (f128Mant a).toNat ≤ (f128Mant b).toNat := by
        rcases hLex with hlt | ⟨_, hm⟩; · omega
        · exact hm
      have haPos := (f128_finite_unpack a haZ haI haN).2.1 ha0
      have hbPos := (f128_finite_unpack b hbZ hbI hbN).2.1 hb0
      have hlogLe : Nat.log2 (f128Mant a).toNat ≤ Nat.log2 (f128Mant b).toNat :=
        (Nat.le_log2 (Nat.ne_of_gt hbPos)).mpr (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt haPos)) hmLe)
      have hlogA : Nat.log2 (f128Mant a).toNat < 112 := (Nat.log2_lt (Nat.ne_of_gt haPos)).mpr (f128Mant a).isLt
      have hlogB : Nat.log2 (f128Mant b).toNat < 112 := (Nat.log2_lt (Nat.ne_of_gt hbPos)).mpr (f128Mant b).isLt
      dsimp only [normF128]
      simp only [ha0, hb0, ↓reduceIte]
      have hA : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant a).toNat) = 1 - ((112 - Nat.log2 (f128Mant a).toNat : Nat) : Int) := rfl
      have hB : (1 : Int) - Int.ofNat (112 - Nat.log2 (f128Mant b).toNat) = 1 - ((112 - Nat.log2 (f128Mant b).toNat : Nat) : Int) := rfl
      constructor
      · rw [hA, hB]; omega
      · intro heq
        rw [hA, hB] at heq
        have hlogEq : Nat.log2 (f128Mant a).toNat = Nat.log2 (f128Mant b).toNat := by omega
        rw [hlogEq]; exact Nat.mul_le_mul_right _ hmLe
    · rcases haSub ha0 with ⟨haE, _, _⟩
      rcases hbNorm hb0 with ⟨hbE, _⟩
      constructor <;> omega
  · have hb0 : (f128Exp b).toNat ≠ 0 := by rcases hLex with hlt | ⟨heq, _⟩ <;> omega
    rcases haNorm ha0 with ⟨haE, haS⟩
    rcases hbNorm hb0 with ⟨hbE, hbS⟩
    rcases hLex with hlt | ⟨heq, hm⟩
    · constructor <;> omega
    · constructor
      · omega
      · intro _; rw [haS, hbS]; omega

/-- Commutativity of `f128Add` on finite non-zero operands. -/
theorem f128Add_comm_finite (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    f128Add a b = f128Add b a := by
  have hNaN1 : fpProcessNaNs2 fpFormat128 a b = none := by
    cases h : fpProcessNaNs2 fpFormat128 a b with
    | none => rfl
    | some _ =>
      have hSome := fpProcessNaNs2_isSome_iff a b
      rw [h, haN, hbN] at hSome; cases hSome
  have hNaN2 : fpProcessNaNs2 fpFormat128 b a = none := by
    cases h : fpProcessNaNs2 fpFormat128 b a with
    | none => rfl
    | some _ =>
      have hSome := fpProcessNaNs2_isSome_iff b a
      rw [h, haN, hbN] at hSome; cases hSome
  rcases f128_finite_unpack a haZ haI haN with ⟨_, _, huA⟩
  rcases f128_finite_unpack b hbZ hbI hbN with ⟨_, _, huB⟩
  unfold f128Add fpAddRN
  rw [hNaN1, hNaN2, huA, huB]
  have hSym : ∀ sA mA eA sB mB eB,
      fpAddFiniteDyadicRN fpFormat128 sA mA eA sB mB eB =
        fpAddFiniteDyadicRN fpFormat128 sB mB eB sA mA eA := by
    intro sA mA eA sB mB eB
    unfold fpAddFiniteDyadicRN
    by_cases hgt : eB < eA
    · have h1 : eA ≥ eB := by omega
      have h2 : ¬ (eB ≥ eA) := by omega
      simp [h1, h2]
    · by_cases hlt : eA < eB
      · have h1 : ¬ (eA ≥ eB) := by omega
        have h2 : eB ≥ eA := by omega
        simp [h1, h2]
      · have heq : eA = eB := by omega
        subst heq
        simp only [ge_iff_le, Int.le_refl, ↓reduceIte, Int.sub_self, Int.toNat_zero,
          show (0 : Nat) ≤ 2 * fpFormat128.fracBits + 6 from Nat.zero_le _, Nat.shiftLeft_zero,
          Bool.not_false]
        by_cases hs : sA = sB
        · subst hs; simp [Nat.add_comm]
        · have hs1 : (sA == sB) = false := beq_false_of_ne hs
          have hs2 : (sB == sA) = false := beq_false_of_ne (Ne.symm hs)
          simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte]
          by_cases hm : mA = mB
          · subst hm; simp
          · by_cases hltM : mA < mB
            · have h1 : (mA == mB) = false := beq_false_of_ne hm
              have h2 : (mB == mA) = false := beq_false_of_ne (Ne.symm hm)
              have h3 : ¬ (mA > mB) := by omega
              have h4 : mB > mA := by omega
              simp [h1, h2, h3, h4]
            · have h1 : (mA == mB) = false := beq_false_of_ne hm
              have h2 : (mB == mA) = false := beq_false_of_ne (Ne.symm hm)
              have h3 : mA > mB := by omega
              have h4 : ¬ (mB > mA) := by omega
              simp [h1, h2, h3, h4]
  by_cases ha0 : (f128Exp a).toNat = 0 <;> by_cases hb0 : (f128Exp b).toNat = 0 <;>
    simp only [ha0, hb0, ↓reduceIte] <;> rw [hSym]

/-- Core normal-range & overflow rounding equivalence: relates `hwPackF128` (`resExp ≥ 1`) to
    `fpRoundDyadicRN` on any exact positive dyadic `M * 2^e`. -/
theorem hwPackF128_eq_fpRoundDyadicRN_normal (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32767)
    (heLe : e ≤ resExp - 16495)
    (hBounds : let q := resSig116 / 8; let d := (resExp - 16495 - e).toNat
      q * 2 ^ d ≤ M ∧ M < (q + 1) * 2 ^ d)
    (hZeroD : (resExp - 16495 - e).toNat = 0 → resSig116 % 8 = 0)
    (hHalf : let q := resSig116 / 8; let rgs := resSig116 % 8; let d := (resExp - 16495 - e).toNat
      0 < d →
        (rgs < 4 → 2 * M < (2 * q + 1) * 2 ^ d) ∧
        (rgs = 4 → 2 * M = (2 * q + 1) * 2 ^ d) ∧
        (4 < rgs → (2 * q + 1) * 2 ^ d < 2 * M)) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  let q := resSig116 / 8
  let rgs := resSig116 % 8
  let d := (resExp - 16495 - e).toNat
  change q * 2 ^ d ≤ M ∧ M < (q + 1) * 2 ^ d at hBounds
  change d = 0 → rgs = 0 at hZeroD
  change 0 < d → (rgs < 4 → 2 * M < (2 * q + 1) * 2 ^ d) ∧
    (rgs = 4 → 2 * M = (2 * q + 1) * 2 ^ d) ∧
    (4 < rgs → (2 * q + 1) * 2 ^ d < 2 * M) at hHalf
  have hqLo : 2 ^ 112 ≤ q := by omega
  have hqHi : q < 2 ^ 113 := by omega
  have hMLo : 2 ^ (112 + d) ≤ M := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hqLo) hBounds.1
  have hMHi : M < 2 ^ (113 + d) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le hBounds.2 (Nat.mul_le_mul_right _ hqHi)
  have hMNe : M ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hMLo)
  have hLogM : Nat.log2 M = 112 + d := by
    apply Nat.le_antisymm
    · have hMHi' : M < 2 ^ (112 + d + 1) := by
        rwa [show 112 + d + 1 = 113 + d by omega]
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr hMHi')
    · exact (Nat.le_log2 hMNe).mpr hMLo
  have hEd : e + Int.ofNat d = resExp - 16495 := by rw [Int.ofNat_eq_natCast]; omega
  have hNotTiny : ¬ (resExp - 16495 < -16494) := by omega
  -- Unfold fpRoundDyadicRN
  unfold fpRoundDyadicRN
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have hExpNorm : e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) = resExp - 16495 := by
    rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hUlp : (if decide (e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
      then fpFormat128.minExp2 else e + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
      resExp - 16495 := by
    rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
  -- Compute (quot, roundBit, stickyBit)
  have hQRS :
      (if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false) =
      (q, decide (4 ≤ rgs), decide (4 < rgs)) ∨
      ((if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false).1 = q ∧
       (if e - (resExp - 16495) ≥ 0 then
          (M <<< (e - (resExp - 16495)).toNat, false, false)
        else
          fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false).2.1 = false ∧
       rgs < 4) := by
    by_cases hd0 : d = 0
    · have hGe : e - (resExp - 16495) ≥ 0 := by omega
      have hToNat : (e - (resExp - 16495)).toNat = 0 := by omega
      have hMEq : M = q := by rw [hd0] at hBounds; simp at hBounds; omega
      have hrgs0 : rgs = 0 := hZeroD hd0
      left
      simp only [hGe, ↓reduceIte, hToNat, hMEq, hrgs0, Nat.shiftLeft_zero]
      rfl
    · have hdPos : 0 < d := by omega
      have hNotGe : ¬ (e - (resExp - 16495) ≥ 0) := by omega
      have hNegToNat : (-(e - (resExp - 16495))).toNat = d := by omega
      simp only [hNotGe, ↓reduceIte, hNegToNat]
      unfold fpRshiftWithRoundSticky
      have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
      simp only [hLeMax, ↓reduceIte, Bool.or_false]
      have hQuot : M >>> d = q := by
        rw [Nat.shiftRight_eq_div_pow]
        have h1 : q * 2 ^ d ≤ M := hBounds.1
        have h2 : M < (q + 1) * 2 ^ d := hBounds.2
        have hdm := Nat.div_add_mod M (2 ^ d)
        have hmodLt := Nat.mod_lt M (Nat.two_pow_pos d)
        rw [Nat.mul_comm] at hdm
        apply Nat.le_antisymm
        · apply Classical.byContradiction; intro hgt
          have hmul : (q + 1) * 2 ^ d ≤ (M / 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
          omega
        · apply Classical.byContradiction; intro hlt
          have hmul : (M / 2 ^ d + 1) * 2 ^ d ≤ q * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hRem : M = q * 2 ^ d + M % 2 ^ d := by
        have hdm := Nat.div_add_mod M (2 ^ d)
        rw [Nat.mul_comm, ← Nat.shiftRight_eq_div_pow, hQuot] at hdm
        exact hdm.symm
      have hPowSplit : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have h1 : 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) (by omega)
        rw [h1, Nat.pow_succ, Nat.mul_comm]
      have hRBit : ((M >>> (d - 1) &&& 1) != 0) = decide (2 ^ (d - 1) ≤ M % 2 ^ d) := by
        have hM2 : M = 2 ^ (d - 1) * (2 * q) + M % 2 ^ d := by
          have h1 : q * 2 ^ d = 2 ^ (d - 1) * (2 * q) := by
            rw [hPowSplit, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_comm _ (2 ^ (d - 1))]
          rw [← h1]; exact hRem
        have hLhs : M >>> (d - 1) &&& 1 = (M % 2 ^ d / 2 ^ (d - 1)) % 2 := by
          calc M >>> (d - 1) &&& 1
              = M / 2 ^ (d - 1) % 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
            _ = (2 ^ (d - 1) * (2 * q) + M % 2 ^ d) / 2 ^ (d - 1) % 2 := by rw [← hM2]
            _ = (2 * q + M % 2 ^ d / 2 ^ (d - 1)) % 2 := by rw [Nat.mul_add_div (Nat.two_pow_pos (d - 1))]
            _ = (M % 2 ^ d / 2 ^ (d - 1)) % 2 := Nat.mul_add_mod 2 q _
        rw [hLhs]
        have hlt2' : M % 2 ^ d < 2 * 2 ^ (d - 1) := by rw [← hPowSplit]; exact Nat.mod_lt M (Nat.two_pow_pos d)
        have hdiv : M % 2 ^ d / 2 ^ (d - 1) = if 2 ^ (d - 1) ≤ M % 2 ^ d then 1 else 0 := by
          split
          · apply Nat.le_antisymm
            · have := Nat.div_lt_of_lt_mul (by omega : M % 2 ^ d < 2 ^ (d - 1) * 2); omega
            · exact Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by omega)
          · exact Nat.div_eq_of_lt (by omega)
        rw [hdiv]
        by_cases hge : 2 ^ (d - 1) ≤ M % 2 ^ d <;> simp [hge]
      have hSBit : ((M &&& (1 <<< (d - 1)) - 1) != 0) = decide (M % 2 ^ (d - 1) ≠ 0) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1]
        by_cases h0 : M % 2 ^ (d - 1) = 0 <;> simp [h0]
      rcases hHalf hdPos with ⟨hLt4, hEq4, hGt4⟩
      have h2M : 2 * M = 2 * q * 2 ^ d + 2 * (M % 2 ^ d) := by
        have := congrArg (2 * ·) hRem
        rw [Nat.mul_add, ← Nat.mul_assoc] at this; exact this
      by_cases hrLt : rgs < 4
      · right
        have h2lt := hLt4 hrLt
        rw [h2M, Nat.add_mul, Nat.one_mul] at h2lt
        have hRemLt : M % 2 ^ d < 2 ^ (d - 1) := by
          have : 2 * (M % 2 ^ d) < 2 ^ d := by omega
          rw [hPowSplit] at this; omega
        refine ⟨hQuot, ?_, hrLt⟩
        rw [hRBit]; exact decide_eq_false (by omega)
      · by_cases hrEq : rgs = 4
        · left
          have h2eq := hEq4 hrEq
          rw [h2M, Nat.add_mul, Nat.one_mul] at h2eq
          have hRemEq : M % 2 ^ d = 2 ^ (d - 1) := by
            have : 2 * (M % 2 ^ d) = 2 ^ d := by omega
            rw [hPowSplit] at this; omega
          have hMod0 : M % 2 ^ (d - 1) = 0 := by
            have h1 : M % 2 ^ (d - 1) = (M % 2 ^ d) % 2 ^ (d - 1) :=
              (Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 2 (by omega))).symm
            rw [h1, hRemEq, Nat.mod_self]
          rw [hQuot, hRBit, hSBit, hRemEq, hMod0]
          simp [hrEq]
        · left
          have hrGt : 4 < rgs := by omega
          have h2gt := hGt4 hrGt
          rw [h2M, Nat.add_mul, Nat.one_mul] at h2gt
          have hRemGt : 2 ^ (d - 1) < M % 2 ^ d := by
            have : 2 ^ d < 2 * (M % 2 ^ d) := by omega
            rw [hPowSplit] at this; omega
          have hRemLt : M % 2 ^ d < 2 * 2 ^ (d - 1) := by rw [← hPowSplit]; exact Nat.mod_lt M (Nat.two_pow_pos d)
          have hModNe : M % 2 ^ (d - 1) ≠ 0 := by
            have h1 : M % 2 ^ (d - 1) = (M % 2 ^ d) % 2 ^ (d - 1) :=
              (Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 2 (by omega))).symm
            rw [h1]
            have hsub : M % 2 ^ d = 2 ^ (d - 1) + (M % 2 ^ d - 2 ^ (d - 1)) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hQuot, hRBit, hSBit]
          have h1 : decide (2 ^ (d - 1) ≤ M % 2 ^ d) = true := decide_eq_true (by omega)
          have h2 : decide (M % 2 ^ (d - 1) ≠ 0) = true := decide_eq_true hModNe
          have h3 : decide (4 ≤ rgs) = true := decide_eq_true (by omega)
          have h4 : decide (4 < rgs) = true := decide_eq_true hrGt
          rw [h1, h2, h3, h4]
  -- Finish packing comparison
  rw [hUlp]
  let qrs := if e - (resExp - 16495) ≥ 0 then (M <<< (e - (resExp - 16495)).toNat, false, false)
    else fpRshiftWithRoundSticky (112 + d + 1 + 1) M (-(e - (resExp - 16495))).toNat false
  change hwPackF128 sOut resSig116 resExp =
    BitVec.ofNat 128 (
      let (quot, roundBit, stickyBit) := qrs
      let inc := roundBit && (stickyBit || ((quot &&& 1) != 0))
      let qRounded := if inc then quot + 1 else quot
      let (qFinal, exp2Final) :=
        if qRounded ≥ 1 <<< (fpFormat128.fracBits + 1) then
          (qRounded >>> 1, (resExp - 16495) + 1)
        else
          (qRounded, resExp - 16495)
      if exp2Final > fpFormat128.maxExp2 then
        fpFormat128.packInf sOut
      else if qFinal < 1 <<< fpFormat128.fracBits then
        fpFormat128.packNat sOut 0 qFinal
      else
        let biasedExp := (exp2Final - fpFormat128.minExp2 + 1).toNat
        fpFormat128.packNat sOut biasedExp (qFinal - (1 <<< fpFormat128.fracBits)))
  dsimp only
  change qrs = (q, decide (4 ≤ rgs), decide (4 < rgs)) ∨
    (qrs.1 = q ∧ qrs.2.1 = false ∧ rgs < 4) at hQRS
  have hQeq : qrs.1 = q := by
    rcases hQRS with h | ⟨h, _, _⟩
    · rw [h]
    · exact h
  have hIncEq : (qrs.2.1 && (qrs.2.2 || ((qrs.1 &&& 1) != 0))) =
      decide (4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1)) := by
    rw [hQeq, Nat.and_one_is_mod]
    rcases hQRS with h | ⟨_, hR, hrLt⟩
    · rw [h]; dsimp only
      by_cases hgt : 4 < rgs
      · have hle : 4 ≤ rgs := by omega
        simp [hgt, hle]
      · by_cases heq : rgs = 4
        · rw [heq]; simp only [Nat.lt_irrefl, decide_false, Nat.le_refl, decide_true, Bool.true_and,
            Bool.false_or, false_or, true_and]
          by_cases hodd : q % 2 = 1 <;> simp [hodd] <;> omega
        · have hnot : ¬ (4 ≤ rgs) := by omega
          simp [hgt, heq, hnot]
    · rw [hR]; simp only [Bool.false_and]
      have h1 : ¬ (4 < rgs) := by omega
      have h2 : rgs ≠ 4 := by omega
      simp [h1, h2]
  let inc := if 4 < rgs ∨ (rgs = 4 ∧ q % 2 = 1) then 1 else 0
  have hQRounded : (if (qrs.2.1 && (qrs.2.2 || ((qrs.1 &&& 1) != 0))) = true then qrs.1 + 1 else qrs.1) =
      q + inc := by
    rw [hIncEq, hQeq]; dsimp only [inc]; split <;> simp_all
  rw [hQRounded]
  have hincLe : inc ≤ 1 := by dsimp only [inc]; split <;> omega
  unfold hwPackF128
  by_cases hOvf : 32767 ≤ resExp
  · simp only [hOvf, ↓reduceIte]
    have hGtMax : resExp - 16495 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
    have hGtMax1 : resExp - 16495 + 1 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
    by_cases hC : q + inc ≥ 1 <<< (fpFormat128.fracBits + 1)
    · simp only [hC, ↓reduceIte, hGtMax1]
    · simp only [hC, ↓reduceIte, hGtMax]
  · have hNotLe0 : ¬ (resExp ≤ 0) := by omega
    simp only [hOvf, hNotLe0, ↓reduceIte]
    have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by
      rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
    by_cases hCarry : q + inc ≥ 2 ^ 113
    · have hEq2113 : q + inc = 2 ^ 113 := by omega
      have hGeShift : q + inc ≥ 1 <<< (fpFormat128.fracBits + 1) := by
        rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hCarry
      have hShr : (q + inc) >>> 1 = 2 ^ 112 := by
        rw [hEq2113, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]
      simp only [hGeShift, ↓reduceIte, hShr]
      by_cases hExpMax : resExp = 32766
      · subst hExpMax
        have hGtMax : (32766 : Int) - 16495 + 1 > fpFormat128.maxExp2 := by rw [hMaxExp]; omega
        simp only [hGtMax, ↓reduceIte]
        unfold AsmCore.FpFormat.packInf
        rw [show fpFormat128.maxExp = 32767 from by decide,
          fpFormat128_packNat_eq sOut 32767 0 (by omega) (Nat.two_pow_pos 112)]
        apply congrArg (BitVec.ofNat 128)
        have hqEq : resSig116 / 8 = 2 ^ 113 - 1 := by omega
        have hincEq1 : (if 4 < resSig116 % 8 ∨ resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1 then 1 else 0) = 1 :=
          show inc = 1 by omega
        have hToNat : (32766 : Int).toNat = 32766 := rfl
        have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
        rw [h2113] at hqEq
        generalize (2 : Nat) ^ 112 = p at hqEq h2112pos ⊢
        rw [hToNat, hincEq1, hqEq]
        omega
      · have hNotGt : ¬ (resExp - 16495 + 1 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hNotGt, hNotLt, ↓reduceIte]
        have hBiased : (resExp - 16495 + 1 - fpFormat128.minExp2 + 1).toNat = resExp.toNat + 1 := by
          rw [hMinExp]; omega
        have hFrac0 : 2 ^ 112 - 1 <<< fpFormat128.fracBits = 0 := by rw [h112, Nat.sub_self]
        rw [hBiased, hFrac0, fpFormat128_packNat_eq sOut (resExp.toNat + 1) 0 (by omega) (Nat.two_pow_pos 112)]
        apply congrArg (BitVec.ofNat 128)
        have hqEq : resSig116 / 8 = 2 ^ 113 - 1 := by omega
        have hincEq1 : (if 4 < resSig116 % 8 ∨ resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1 then 1 else 0) = 1 :=
          show inc = 1 by omega
        have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
        rw [hincEq1, hqEq, h2113, Nat.add_mul, Nat.one_mul]
        generalize (2 : Nat) ^ 112 = p at h2112pos ⊢
        omega
    · have hNotGeShift : ¬ (q + inc ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
        rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hCarry
      have hNotGt : ¬ (resExp - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
      have hNotLt : ¬ (q + inc < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
      simp only [hNotGeShift, hNotGt, hNotLt, ↓reduceIte]
      have hBiased : (resExp - 16495 - fpFormat128.minExp2 + 1).toNat = resExp.toNat := by
        rw [hMinExp]; omega
      have hFracLt : q + inc - 1 <<< fpFormat128.fracBits < 2 ^ 112 := by
        rw [h112]; omega
      rw [hBiased, fpFormat128_packNat_eq sOut resExp.toNat _ (by omega) hFracLt, h112]
      apply congrArg (BitVec.ofNat 128)
      dsimp only [q, rgs, inc]
      omega

/-- Subnormal-output rounding equivalence: whenever `resExp ≤ 0` and `resSig116` is exact at scale
    `2^(-16494)` with `e ≥ -16494`, `hwPackF128` equals `fpRoundDyadicRN`. -/
theorem hwPackF128_eq_fpRoundDyadicRN_subnormal (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : -111 ≤ resExp) (hExpHi : resExp ≤ 0)
    (heGe : -16494 ≤ e)
    (hMEq : M * 2 ^ (e - -16494).toNat = resSig116 / 2 ^ (4 - resExp).toNat) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  let k := (4 - resExp).toNat
  let qSub := resSig116 / 2 ^ k
  let sh := (e - -16494).toNat
  have hkLo : 4 ≤ k := by omega
  have hkHi : k ≤ 115 := by omega
  have hqSubPos : 0 < qSub := by
    refine Nat.div_pos_iff.mpr ⟨Nat.two_pow_pos k, ?_⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hkHi) hSigLo
  have hqSubLt : qSub < 2 ^ 112 := by
    refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr ?_
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hSigHi (Nat.pow_le_pow_right (by omega) (by omega))
  have hMNe : M ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hMEq; exact Nat.ne_of_gt hqSubPos hMEq.symm
  have hMLt : M * 2 ^ sh < 2 ^ 112 := by rw [hMEq]; exact hqSubLt
  have hLogLt : Nat.log2 M + sh < 112 := by
    have hge : 2 ^ (Nat.log2 M + sh) ≤ M * 2 ^ sh := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le hMNe)
    have hlt : 2 ^ (Nat.log2 M + sh) < 2 ^ 112 := Nat.lt_of_le_of_lt hge hMLt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  unfold fpRoundDyadicRN
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have hIsTiny : e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) < -16494 := by
    rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  simp only [hMinExp, decide_eq_true hIsTiny, ↓reduceIte]
  have hGe : e - -16494 ≥ 0 := by omega
  have hShl : M <<< (e - -16494).toNat = qSub := by
    rw [Nat.shiftLeft_eq]; exact hMEq
  simp only [hGe, ↓reduceIte, hShl, Bool.false_and, Bool.false_eq_true]
  have hNotGe : ¬ (qSub ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
    have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hNotGt : ¬ ((-16494 : Int) > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
  have hLtFrac : qSub < 1 <<< fpFormat128.fracBits := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact hqSubLt
  simp only [hNotGe, hNotGt, hLtFrac, ↓reduceIte]
  rw [fpFormat128_packNat_eq sOut 0 qSub (by omega) hqSubLt]
  unfold hwPackF128
  have hNotOvf : ¬ (32767 ≤ resExp) := by omega
  simp only [hNotOvf, hExpHi, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hSignBv : (if sOut then (1#128 <<< 127 : BitVec 128) else 0#128).toNat =
      if sOut then 2 ^ 127 else 0 := by cases sOut <;> decide
  rw [hSignBv, Nat.zero_mul, Nat.add_zero]
  have hqMod : qSub % 2 ^ 128 = qSub := Nat.mod_eq_of_lt (Nat.lt_trans hqSubLt (by decide))
  have hsumMod : ((if sOut then 2 ^ 127 else 0) + qSub) % 2 ^ 128 = (if sOut then 2 ^ 127 else 0) + qSub := by
    apply Nat.mod_eq_of_lt
    have h2128 : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := rfl
    have h2112 : (2 : Nat) ^ 112 < 2 ^ 127 := by decide
    cases sOut <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [hqMod, hsumMod]
  cases sOut
  · simp
  · have := nat_or_shiftLeft_eq_add (a := 1) (k := 127) (Nat.lt_trans hqSubLt (by decide))
    simpa [Nat.one_mul] using this

private theorem fpRoundDyadicRN_exact_normal (sOut : Bool) (M q : Nat) (e resExp : Int)
    (hMNe : M ≠ 0) (hqLo : 2 ^ 112 ≤ q) (hqHi : q < 2 ^ 113)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766)
    (heGe : resExp - 16495 ≤ e)
    (hLog : e + Int.ofNat (Nat.log2 M + 1) - 113 = resExp - 16495)
    (hShl : M <<< (e - (resExp - 16495)).toNat = q) :
    fpRoundDyadicRN fpFormat128 sOut M e false =
      fpFormat128.packNat sOut resExp.toNat (q - 2 ^ 112) := by
  have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have hNotTiny : ¬ (resExp - 16495 < -16494) := by omega
  have hGe : e - (resExp - 16495) ≥ 0 := by omega
  have hNotGe : ¬ (q ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_le.mpr hqHi
  have hNotGt : ¬ (resExp - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
  have hNotLt : ¬ (q < 2 ^ 112) := Nat.not_lt.mpr hqLo
  have hExpNorm : e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) = resExp - 16495 := by
    rw [hFracBits]; exact hLog
  unfold fpRoundDyadicRN
  simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hUlp2 : (if decide (e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
      then fpFormat128.minExp2
      else e + Int.ofNat (Nat.log2 M + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
      resExp - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
  rw [hUlp2]
  rw [show (if e - (resExp - 16495) ≥ 0 then (M <<< (e - (resExp - 16495)).toNat, false, false)
      else fpRshiftWithRoundSticky (Nat.log2 M + 1 + 1) M (-(e - (resExp - 16495))).toNat false) =
      (q, false, false) by simp only [hGe, ↓reduceIte, hShl]]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [show (if q ≥ 1 <<< (fpFormat128.fracBits + 1) then (q >>> 1, resExp - 16495 + 1) else (q, resExp - 16495)) =
      (q, resExp - 16495) by simp only [hNotGe, ↓reduceIte]]
  rw [h112, hMinExp]
  simp only [hNotGt, hNotLt, ↓reduceIte]
  rw [show (resExp - 16495 - -16494 + 1).toNat = resExp.toNat by omega]

private theorem exact_log2_aux (resSig116 M sh : Nat)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hMEq : resSig116 = M * 2 ^ sh * 8) :
    M ≠ 0 ∧ sh ≤ 112 ∧ Nat.log2 M = 112 - sh ∧
    2 ^ 112 ≤ resSig116 / 8 ∧ resSig116 / 8 < 2 ^ 113 ∧
    resSig116 / 8 = M * 2 ^ sh ∧ resSig116 % 8 = 0 := by
  have hqEq : resSig116 / 8 = M * 2 ^ sh := by
    rw [hMEq, Nat.mul_div_cancel _ (by decide)]
  have hrgs0 : resSig116 % 8 = 0 := by rw [hMEq, Nat.mul_mod_left]
  have hqLo : 2 ^ 112 ≤ resSig116 / 8 := by
    refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    rwa [show 2 ^ 112 * 8 = 2 ^ 115 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
  have hqHi : resSig116 / 8 < 2 ^ 113 := by
    refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
    rwa [show 2 ^ 113 * 8 = 2 ^ 116 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
  have hMNe : M ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hqEq
    exact Nat.not_le.mpr (Nat.two_pow_pos 112) (hqEq ▸ hqLo)
  have hShLe : sh ≤ 112 := by
    apply Classical.byContradiction; intro hgt
    have h1 : 2 ^ 113 ≤ M * 2 ^ sh := by
      have hm1 : 1 ≤ M := Nat.pos_of_ne_zero hMNe
      have hp : 2 ^ 113 ≤ 2 ^ sh :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Nat.lt_of_not_le hgt))
      calc 2 ^ 113 = 1 * 2 ^ 113 := (Nat.one_mul _).symm
        _ ≤ M * 2 ^ sh := Nat.mul_le_mul hm1 hp
    exact Nat.not_lt.mpr (hqEq ▸ h1) hqHi
  have hLogM : Nat.log2 M = 112 - sh := by
    apply Nat.le_antisymm
    · refine Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr ?_)
      have h1 : M * 2 ^ sh < 2 ^ (112 - sh + 1) * 2 ^ sh := by
        rw [← Nat.pow_add, show 112 - sh + 1 + sh = 113 by clear hSigLo hSigHi hqLo hqHi; omega]
        exact hqEq ▸ hqHi
      exact Nat.lt_of_mul_lt_mul_right h1
    · refine (Nat.le_log2 hMNe).mpr ?_
      have h1 : 2 ^ (112 - sh) * 2 ^ sh ≤ M * 2 ^ sh := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hShLe]; exact hqEq ▸ hqLo
      exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)
  exact ⟨hMNe, hShLe, hLogM, hqLo, hqHi, hqEq, hrgs0⟩

private theorem hwPackF128_normal_rgs0 (sOut : Bool) (resSig116 : Nat) (resExp : Int)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766) (hrgs0 : resSig116 % 8 = 0) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 ((if sOut then 2 ^ 127 else 0) + resExp.toNat * 2 ^ 112 + (resSig116 / 8 - 2 ^ 112)) := by
  unfold hwPackF128
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  apply congrArg (BitVec.ofNat 128)
  have hInc0 : (if 4 < resSig116 % 8 ∨ (resSig116 % 8 = 4 ∧ resSig116 / 8 % 2 = 1) then 1 else 0) = 0 := by
    rw [hrgs0]; exact ite_eq_right_iff.mpr (by intro h; rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide))
  exact Eq.trans (congrArg _ hInc0) (Nat.add_zero _)

/-- Exact normal-output left-shift equivalence: whenever `1 ≤ resExp ≤ 32766`, `resExp - 16495 ≤ e`,
    and `resSig116 = (M * 2^(e - (resExp - 16495)).toNat) * 8`, `hwPackF128` equals `fpRoundDyadicRN`. -/
theorem hwPackF128_eq_fpRoundDyadicRN_exact (sOut : Bool)
    (resSig116 : Nat) (resExp : Int) (M : Nat) (e : Int)
    (hSigLo : 2 ^ 115 ≤ resSig116) (hSigHi : resSig116 < 2 ^ 116)
    (hExpLo : 1 ≤ resExp) (hExpHi : resExp ≤ 32766)
    (heGe : resExp - 16495 ≤ e)
    (hMEq : resSig116 = M * 2 ^ (e - (resExp - 16495)).toNat * 8) :
    hwPackF128 sOut resSig116 resExp =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M e false) := by
  rcases exact_log2_aux resSig116 M (e - (resExp - 16495)).toNat hSigLo hSigHi hMEq with
    ⟨hMNe, hShLe, hLogM, hqLo, hqHi, hqEq, hrgs0⟩
  have hLog : e + Int.ofNat (Nat.log2 M + 1) - 113 = resExp - 16495 := by
    rw [hLogM, Int.ofNat_eq_natCast]
    exact (fun (e r : Int) (_ : r - 16495 ≤ e) (_ : (e - (r - 16495)).toNat ≤ 112) => by omega) e resExp heGe hShLe
  have hShl : M <<< (e - (resExp - 16495)).toNat = resSig116 / 8 := by rw [Nat.shiftLeft_eq]; exact hqEq.symm
  have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
  have hFracLt : resSig116 / 8 - 2 ^ 112 < 2 ^ 112 := Nat.sub_lt_left_of_lt_add hqLo (h2113 ▸ hqHi)
  have hResLt : resExp.toNat < 32768 :=
    (fun (r : Int) (_ : 1 ≤ r) (_ : r ≤ 32766) => by omega) resExp hExpLo hExpHi
  rw [fpRoundDyadicRN_exact_normal sOut M (resSig116 / 8) e resExp hMNe hqLo hqHi hExpLo hExpHi heGe hLog hShl,
    fpFormat128_packNat_eq sOut resExp.toNat (resSig116 / 8 - 2 ^ 112) hResLt hFracLt,
    hwPackF128_normal_rgs0 sOut resSig116 resExp hExpLo hExpHi hrgs0]

/-- Rounding any dyadic value strictly within `±2^(d-3)` of a normal `binary128` significand `sigB * 2^d`
    (with `d ≥ 4` and any `stickyIn`) always rounds back to `(sOut, eB, sigB - 2^112)`. -/
private theorem fpRoundDyadicRN_near_normal (sOut : Bool) (sigB eB M d : Nat) (st : Bool)
    (hSigLo : 2 ^ 112 ≤ sigB) (hSigHi : sigB < 2 ^ 113)
    (heLo : 1 ≤ eB) (heHi : eB ≤ 32766)
    (hd : 4 ≤ d)
    (hLo : sigB * 2 ^ d < M + 2 ^ (d - 3))
    (hHi : M + 2 ^ (d - 3) < (sigB + 1) * 2 ^ d ∧ M < sigB * 2 ^ d + 2 ^ (d - 3)) :
    BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sOut M ((eB : Int) - 16495 - (d : Int)) st) =
      BitVec.ofNat 128 (fpFormat128.packNat sOut eB (sigB - 2 ^ 112)) := by
  have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
  have hPowD : 2 ^ d = 8 * 2 ^ (d - 3) := by
    have h1 : 2 ^ d = 2 ^ (3 + (d - 3)) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_add]
  have hPowD2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have h1 : 2 ^ d = 2 ^ ((d - 1) + 1) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  have hPowDm1 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
    have h1 : 2 ^ (d - 1) = 2 ^ (2 + (d - 3)) := congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.pow_add]
  have hMinExp : fpFormat128.minExp2 = -16494 := by decide
  have hMaxExp : fpFormat128.maxExp2 = 16271 := by decide
  have hFracBits : fpFormat128.fracBits = 112 := rfl
  have h112 : (1 <<< fpFormat128.fracBits : Nat) = 2 ^ 112 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have h113 : (1 <<< (fpFormat128.fracBits + 1) : Nat) = 2 ^ 113 := by rw [hFracBits, Nat.shiftLeft_eq, Nat.one_mul]
  have hMNe : M ≠ 0 := by
    have h1 : 2 ^ 112 * 2 ^ d ≤ sigB * 2 ^ d := Nat.mul_le_mul_right _ hSigLo
    have h2 : 2 ^ (d - 3) < 2 ^ 112 * 2 ^ d := by
      have hpos : 0 < 2 ^ (d - 3) := Nat.two_pow_pos (d - 3)
      rw [hPowD]
      calc 2 ^ (d - 3) < 8 * 2 ^ (d - 3) := by omega
        _ = 1 * (8 * 2 ^ (d - 3)) := (Nat.one_mul _).symm
        _ ≤ 2 ^ 112 * (8 * 2 ^ (d - 3)) := Nat.mul_le_mul_right _ (Nat.two_pow_pos 112)
    omega
  by_cases hGeB : sigB * 2 ^ d ≤ M
  · -- Case 1: M ≥ sigB * 2^d; quot = sigB, roundBit = false
    have hMLo : 2 ^ (112 + d) ≤ M := by
      rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hSigLo) hGeB
    have hMHi : M < 2 ^ (113 + d) := by
      rw [Nat.pow_add]
      have h1 : M < (sigB + 1) * 2 ^ d := by omega
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hSigHi)
    have hLogM : Nat.log2 M = 112 + d := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d + 1 = 113 + d by omega]; exact hMHi))
      · exact (Nat.le_log2 hMNe).mpr hMLo
    unfold fpRoundDyadicRN
    have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
    simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
    have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
        (eB : Int) - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    have hNotTiny : ¬ ((eB : Int) - 16495 < -16494) := by omega
    have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
        then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
        (eB : Int) - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
    rw [hUlp]
    have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495) ≥ 0) := by omega
    have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495))).toNat = d := by omega
    simp only [hNotGe, ↓reduceIte, hNeg]
    unfold fpRshiftWithRoundSticky
    have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
    simp only [hLeMax, ↓reduceIte]
    have hQuot : M >>> d = sigB := by
      rw [Nat.shiftRight_eq_div_pow]
      have hMsplit : M = 2 ^ d * sigB + (M - sigB * 2 ^ d) := by rw [Nat.mul_comm]; omega
      rw [hMsplit, Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hRBit : (M >>> (d - 1) &&& 1) = 0 := by
      have hMsplit : M = 2 ^ (d - 1) * (2 * sigB) + (M - sigB * 2 ^ d) := by
        have : sigB * 2 ^ d = 2 ^ (d - 1) * (2 * sigB) := by
          rw [hPowD2, ← Nat.mul_assoc, Nat.mul_comm sigB 2, Nat.mul_comm _ (2 ^ (d - 1))]
        omega
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hMsplit,
        Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
        Nat.mul_mod_right]
    simp only [hQuot, hRBit, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hNotGe113 : ¬ (sigB ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
    have hNotGt : ¬ ((eB : Int) - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
    have hNotLt : ¬ (sigB < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
    simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
    have hBiased : ((eB : Int) - 16495 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
    rw [hBiased, h112]
  · -- Case 2: M < sigB * 2^d
    have hLtB : M < sigB * 2 ^ d := by omega
    by_cases hEqMin : sigB = 2 ^ 112
    · -- Subcase 2a: sigB = 2^112, so M is just below 2^(112 + d), log2 M = 112 + d - 1
      have hMLo : 2 ^ (112 + d - 1) ≤ M := by
        have h1 : 2 ^ (112 + d - 1) = 2 ^ 112 * 2 ^ (d - 1) := by
          rw [← Nat.pow_add, show 112 + d - 1 = 112 + (d - 1) by omega]
        rw [hEqMin, hPowD2] at hLo
        have : 2 ^ 112 * (2 * 2 ^ (d - 1)) = 2 ^ 112 * 2 ^ (d - 1) + 2 ^ 112 * 2 ^ (d - 1) := by
          rw [Nat.mul_left_comm, Nat.two_mul]
        have : 2 ^ (d - 3) ≤ 2 ^ 112 * 2 ^ (d - 1) := by
          have : 1 ≤ 2 ^ 112 := Nat.two_pow_pos 112
          calc 2 ^ (d - 3) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ = 1 * 2 ^ (d - 1) := (Nat.one_mul _).symm
            _ ≤ 2 ^ 112 * 2 ^ (d - 1) := Nat.mul_le_mul_right _ this
        omega
      have hMHi : M < 2 ^ (112 + d) := by rw [Nat.pow_add, ← hEqMin]; exact hLtB
      have hLogM : Nat.log2 M = 112 + d - 1 := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d - 1 + 1 = 112 + d by omega]; exact hMHi))
        · exact (Nat.le_log2 hMNe).mpr hMLo
      unfold fpRoundDyadicRN
      have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
      simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
      by_cases he1 : eB = 1
      · -- Sub-subcase: eB = 1, ulpExp2 = -16494 = minExp2, shift = -d, quot = 2^112 - 1, round=1, sticky=1 → carries to (1, 0)
        subst he1
        have hIsTiny : ((((1 : Nat) : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) < -16494) := by
          rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        simp only [hMinExp, decide_eq_true hIsTiny, ↓reduceIte]
        have hNotGe : ¬ ((((1 : Nat) : Int) - 16495 - (d : Int)) - -16494 ≥ 0) := by omega
        have hNeg : (-((((1 : Nat) : Int) - 16495 - (d : Int)) - -16494)).toNat = d := by omega
        simp only [hNotGe, ↓reduceIte, hNeg]
        unfold fpRshiftWithRoundSticky
        have hLeMax : ¬ (d > 112 + d - 1 + 1 + 1) := by omega
        simp only [hLeMax, ↓reduceIte]
        have hRemEq : M = 2 ^ d * (2 ^ 112 - 1) + (2 ^ d - (2 ^ 112 * 2 ^ d - M)) := by
          rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
          have : 2 ^ d ≤ 2 ^ 112 * 2 ^ d := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 112)
          rw [hEqMin] at hLo hLtB; omega
        have hDelta : 2 ^ 112 * 2 ^ d - M < 2 ^ (d - 3) := by rw [hEqMin] at hLo hLtB; omega
        have hDeltaPos : 0 < 2 ^ 112 * 2 ^ d - M := by rw [hEqMin] at hLtB; omega
        have hQuot : M >>> d = 2 ^ 112 - 1 := by
          rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos d),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hSplit : M = 2 ^ (d - 1) * (2 * (2 ^ 112 - 1) + 1) + (2 ^ (d - 1) - (2 ^ 112 * 2 ^ d - M)) := by
          have h1 : 2 ^ (d - 1) * (2 * (2 ^ 112 - 1) + 1) = 2 ^ 112 * 2 ^ d - 2 ^ (d - 1) := by
            have h2112p : 1 ≤ (2 : Nat) ^ 112 := Nat.two_pow_pos 112
            rw [hPowD2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 1)) 2]
            generalize (2 : Nat) ^ 112 = p at h2112p ⊢
            generalize (2 : Nat) ^ (d - 1) = q
            rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc 2 q p, Nat.mul_comm q p]
            have hge : 2 * q ≤ 2 * (p * q) := by
              rw [Nat.mul_comm p q, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h2112p
            omega
          rw [h1]; omega
        have hRBit : (M >>> (d - 1) &&& 1) = 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
            Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
            Nat.mul_add_mod]
        have hSBit : (M &&& (1 <<< (d - 1)) - 1) ≠ 0 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1,
            hSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hSNe : ((M &&& (1 <<< (d - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
        simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
        have hAdd1 : 2 ^ 112 - 1 + 1 = 2 ^ 112 := Nat.sub_add_cancel (Nat.two_pow_pos 112)
        rw [hAdd1]
        have hNotGe113 : ¬ ((2 : Nat) ^ 112 ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
        have hNotGt : ¬ ((-16494 : Int) > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
        rw [h112, hEqMin, Nat.sub_self]
        rfl
      · -- Sub-subcase: eB ≥ 2, ulpExp2 = eB - 1 - 16495, shift = -(d - 1), quot = 2^113 - 1, round=1, sticky=1 → carries to (eB, 0)
        have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
            (eB : Int) - 1 - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
        have hNotTiny : ¬ ((eB : Int) - 1 - 16495 < -16494) := by omega
        have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
            then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d - 1 + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
            (eB : Int) - 1 - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
        rw [hUlp]
        have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 1 - 16495) ≥ 0) := by omega
        have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 1 - 16495))).toNat = d - 1 := by omega
        simp only [hNotGe, ↓reduceIte, hNeg]
        unfold fpRshiftWithRoundSticky
        have hLeMax : ¬ (d - 1 > 112 + d - 1 + 1 + 1) := by omega
        simp only [hLeMax, ↓reduceIte]
        have hPowDm2 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
          have h1 : 2 ^ (d - 1) = 2 ^ ((d - 2) + 1) := congrArg (2 ^ ·) (by omega)
          rw [h1, Nat.pow_succ, Nat.mul_comm]
        have hPowDm2' : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
          have h1 : 2 ^ (d - 2) = 2 ^ ((d - 3) + 1) := congrArg (2 ^ ·) (by omega)
          rw [h1, Nat.pow_succ, Nat.mul_comm]
        have h2113eq : 2 ^ 113 * 2 ^ (d - 1) = 2 ^ 112 * 2 ^ d := by
          rw [hPowD2, ← Nat.mul_assoc, Nat.pow_succ 2 112, Nat.mul_comm (2 ^ 112) 2]
        have hDelta : 2 ^ 113 * 2 ^ (d - 1) - M < 2 ^ (d - 3) := by rw [h2113eq, ← hEqMin]; omega
        have hDeltaPos : 0 < 2 ^ 113 * 2 ^ (d - 1) - M := by rw [h2113eq, ← hEqMin]; omega
        have hRemEq : M = 2 ^ (d - 1) * (2 ^ 113 - 1) + (2 ^ (d - 1) - (2 ^ 113 * 2 ^ (d - 1) - M)) := by
          rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
          have : 2 ^ (d - 1) ≤ 2 ^ 113 * 2 ^ (d - 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 113)
          omega
        have hQuot : M >>> (d - 1) = 2 ^ 113 - 1 := by
          rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos (d - 1)),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hSplit : M = 2 ^ (d - 2) * (2 * (2 ^ 113 - 1) + 1) + (2 ^ (d - 2) - (2 ^ 113 * 2 ^ (d - 1) - M)) := by
          have h1 : 2 ^ (d - 2) * (2 * (2 ^ 113 - 1) + 1) = 2 ^ 113 * 2 ^ (d - 1) - 2 ^ (d - 2) := by
            have h2113p : 1 ≤ (2 : Nat) ^ 113 := Nat.two_pow_pos 113
            rw [hPowDm2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 2)) 2]
            generalize (2 : Nat) ^ 113 = p at h2113p ⊢
            generalize (2 : Nat) ^ (d - 2) = q
            rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc 2 q p, Nat.mul_comm q p]
            have hge : 2 * q ≤ 2 * (p * q) := by
              rw [Nat.mul_comm p q, ← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ h2113p
            omega
          rw [h1]; omega
        have hRBit : (M >>> (d - 1 - 1) &&& 1) = 1 := by
          rw [show d - 1 - 1 = d - 2 by omega, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
            Nat.mul_add_div (Nat.two_pow_pos (d - 2)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
            Nat.mul_add_mod]
        have hSBit : (M &&& (1 <<< (d - 1 - 1)) - 1) ≠ 0 := by
          rw [show d - 1 - 1 = d - 2 by omega, Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1,
            hSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hSNe : ((M &&& (1 <<< (d - 1 - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
        simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
        have hAdd1 : 2 ^ 113 - 1 + 1 = 2 ^ 113 := Nat.sub_add_cancel (Nat.two_pow_pos 113)
        rw [hAdd1]
        have hGe113 : (2 : Nat) ^ 113 ≥ 1 <<< (fpFormat128.fracBits + 1) := by rw [h113]; exact Nat.le_refl _
        have hShr : (2 : Nat) ^ 113 >>> 1 = 2 ^ 112 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]
        have hNotGt : ¬ ((eB : Int) - 1 - 16495 + 1 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
        have hNotLt : ¬ ((2 : Nat) ^ 112 < 1 <<< fpFormat128.fracBits) := by rw [h112]; exact Nat.lt_irrefl _
        simp only [hGe113, hShr, hNotGt, hNotLt, ↓reduceIte]
        have hBiased : ((eB : Int) - 1 - 16495 + 1 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
        rw [hBiased, h112, hEqMin, Nat.sub_self]
    · -- Subcase 2b: sigB > 2^112, so M is in [(sigB - 1) * 2^d + 7/8 * 2^d, sigB * 2^d); quot = sigB - 1, round=1, sticky=1 → sigB
      have hSigGt : 2 ^ 112 < sigB := by omega
      have hMLo : 2 ^ (112 + d) ≤ M := by
        rw [Nat.pow_add]
        have h1 : 2 ^ 112 * 2 ^ d + 2 ^ d ≤ sigB * 2 ^ d := by
          have hadd : 2 ^ 112 * 2 ^ d + 2 ^ d = (2 ^ 112 + 1) * 2 ^ d := by rw [Nat.add_mul, Nat.one_mul]
          rw [hadd]; exact Nat.mul_le_mul_right _ hSigGt
        omega
      have hMHi : M < 2 ^ (113 + d) := by
        rw [Nat.pow_add]
        exact Nat.lt_of_lt_of_le hLtB (Nat.mul_le_mul_right _ (Nat.le_of_lt hSigHi))
      have hLogM : Nat.log2 M = 112 + d := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hMNe).mpr (by rw [Nat.succ_eq_add_one, show 112 + d + 1 = 113 + d by omega]; exact hMHi))
        · exact (Nat.le_log2 hMNe).mpr hMLo
      unfold fpRoundDyadicRN
      have hSigZero : (M == 0) = false := beq_false_of_ne hMNe
      simp only [hSigZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLogM]
      have hExpNorm : ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
          (eB : Int) - 16495 := by rw [hFracBits, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      have hNotTiny : ¬ ((eB : Int) - 16495 < -16494) := by omega
      have hUlp : (if decide (((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
          then fpFormat128.minExp2 else ((eB : Int) - 16495 - (d : Int)) + Int.ofNat (112 + d + 1) - Int.ofNat (fpFormat128.fracBits + 1)) =
          (eB : Int) - 16495 := by rw [hExpNorm, hMinExp, decide_eq_false hNotTiny]; rfl
      rw [hUlp]
      have hNotGe : ¬ (((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495) ≥ 0) := by omega
      have hNeg : (-(((eB : Int) - 16495 - (d : Int)) - ((eB : Int) - 16495))).toNat = d := by omega
      simp only [hNotGe, ↓reduceIte, hNeg]
      unfold fpRshiftWithRoundSticky
      have hLeMax : ¬ (d > 112 + d + 1 + 1) := by omega
      simp only [hLeMax, ↓reduceIte]
      have hDelta : sigB * 2 ^ d - M < 2 ^ (d - 3) := by omega
      have hDeltaPos : 0 < sigB * 2 ^ d - M := by omega
      have hRemEq : M = 2 ^ d * (sigB - 1) + (2 ^ d - (sigB * 2 ^ d - M)) := by
        rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
        have : 2 ^ d ≤ sigB * 2 ^ d := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hQuot : M >>> d = sigB - 1 := by
        rw [Nat.shiftRight_eq_div_pow, hRemEq, Nat.mul_add_div (Nat.two_pow_pos d),
          Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hSplit : M = 2 ^ (d - 1) * (2 * (sigB - 1) + 1) + (2 ^ (d - 1) - (sigB * 2 ^ d - M)) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (d - 1)) 2, ← hPowD2]; omega
      have hRBit : (M >>> (d - 1) &&& 1) = 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hSplit,
          Nat.mul_add_div (Nat.two_pow_pos (d - 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero,
          Nat.mul_add_mod]
      have hSBit : (M &&& (1 <<< (d - 1)) - 1) ≠ 0 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow2_sub1, hSplit, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hSNe : ((M &&& (1 <<< (d - 1)) - 1) != 0) = true := bne_iff_ne.mpr hSBit
      simp only [hQuot, hRBit, show ((1 : Nat) != 0) = true from rfl, hSNe, Bool.true_or, Bool.true_and, ↓reduceIte]
      have hAdd1 : sigB - 1 + 1 = sigB := Nat.sub_add_cancel (by omega)
      rw [hAdd1]
      have hNotGe113 : ¬ (sigB ≥ 1 <<< (fpFormat128.fracBits + 1)) := by rw [h113]; omega
      have hNotGt : ¬ ((eB : Int) - 16495 > fpFormat128.maxExp2) := by rw [hMaxExp]; omega
      have hNotLt : ¬ (sigB < 1 <<< fpFormat128.fracBits) := by rw [h112]; omega
      simp only [hNotGe113, hNotGt, hNotLt, ↓reduceIte]
      have hBiased : ((eB : Int) - 16495 - fpFormat128.minExp2 + 1).toNat = eB := by rw [hMinExp]; omega
      rw [hBiased, h112]

private theorem f128_unpackFp_inf {x : BitVec 128} (hInf : f128IsInf x = true) :
    fpFormat128.unpackFp x = .inf x.msb := by
  have hInf' := hInf
  unfold f128IsInf at hInf'
  simp only [Bool.and_eq_true, beq_iff_eq] at hInf'
  rcases hInf' with ⟨he, hm⟩
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = 32767 := by
    have hE : (f128Exp x).toNat = 32767 := by rw [he]; rfl
    unfold f128Exp at hE
    rw [BitVec.extractLsb'_toNat] at hE
    rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]; exact hE
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = 0 := by
    have hM : (f128Mant x).toNat = 0 := by rw [hm]; rfl
    unfold f128Mant at hM
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hM
    rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, nat_and_pow2_sub1]; exact hM
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, 32767, 0) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  unfold AsmCore.FpFormat.unpackFp; dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  have hMax : fpFormat128.maxExp = 32767 := by decide
  rw [hMax]; rfl

private theorem fpProcessNaNs2_eq_none {a b : BitVec 128}
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  have hS : (fpProcessNaNs2 fpFormat128 a b).isSome = false := by
    rw [fpProcessNaNs2_isSome_iff, haN, hbN]; rfl
  cases h : fpProcessNaNs2 fpFormat128 a b with
  | none => rfl
  | some _ => simp [h] at hS

theorem f128ResultEq_of_eq {a b : BitVec 128} (h : a = b) : F128ResultEq a b := by
  subst h; unfold F128ResultEq; split <;> simp_all

private theorem f128ResultEq_of_nan {a b : BitVec 128}
    (ha : f128IsNaN a = true) (hb : f128IsNaN b = true) : F128ResultEq a b := by
  unfold F128ResultEq; simp [ha, hb]

private theorem f128Add_of_finite {a b : BitVec 128}
    {sA sB : Bool} {mA mB : Nat} {eA eB : Int}
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false)
    (hUa : fpFormat128.unpackFp a = .finite sA mA eA)
    (hUb : fpFormat128.unpackFp b = .finite sB mB eB) :
    f128Add a b = BitVec.ofNat 128 (fpAddFiniteDyadicRN fpFormat128 sA mA eA sB mB eB) := by
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, hUa, hUb]
  rfl

private theorem f128_toNat_sign_abs (x : BitVec 128) :
    x.toNat = (if x.msb then 2 ^ 127 else 0) + (f128Abs x).toNat := by
  have habs : (f128Abs x).toNat = x.toNat % 2 ^ 127 := by
    unfold f128Abs
    rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 from rfl,
      nat_and_pow2_sub1]
  rw [habs, BitVec.msb_eq_decide, show (2 : Nat) ^ (128 - 1) = 2 ^ 127 from rfl]
  have hlt : x.toNat < 2 ^ 127 + 2 ^ 127 := by
    have : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := by rw [Nat.pow_succ, Nat.mul_two]
    have := x.isLt; omega
  by_cases hge : 2 ^ 127 ≤ x.toNat
  · simp only [decide_eq_true hge, ↓reduceIte]
    have hsub : x.toNat = 2 ^ 127 + (x.toNat - 2 ^ 127) := by omega
    have hmod : x.toNat % 2 ^ 127 = x.toNat - 2 ^ 127 := by
      calc x.toNat % 2 ^ 127 = (2 ^ 127 + (x.toNat - 2 ^ 127)) % 2 ^ 127 := by rw [← hsub]
        _ = (x.toNat - 2 ^ 127) % 2 ^ 127 := Nat.add_mod_left _ _
        _ = x.toNat - 2 ^ 127 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem f128_isZero_decomp {x : BitVec 128} (hZero : f128IsZero x = true) :
    (f128Abs x).toNat = 0 ∧ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 ∧ f128IsNaN x = false := by
  have hAbs0 : (f128Abs x).toNat = 0 := by
    unfold f128IsZero at hZero; rw [beq_iff_eq.mp hZero]; rfl
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  have h1 : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat = 0 ∧ (x.extractLsb' 0 64).toNat = 0 := by
    have := hAbs0; rw [habsNat] at this
    exact (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 64)).mp this
  have h2 : (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat / 2 ^ 64 = 0 := by
    have := h1.1; rw [habsHi] at this
    exact (nat_mul_add_eq_zero_iff (Nat.two_pow_pos 48)).mp this
  have hm0 : (f128Mant x).toNat = 0 := by
    have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
    have hmod0 : (f128Mant x).toNat % 2 ^ 64 = 0 := by rw [← hlo]; exact h1.2
    rw [h2.2, hmod0] at hdm; omega
  have hNN : f128IsNaN x = false := by
    unfold f128IsNaN
    have heNe : f128Exp x ≠ 0x7fff#15 := by
      intro h; have := congrArg BitVec.toNat h; rw [h2.1] at this; exact absurd this (by decide)
    simp [heNe]
  exact ⟨hAbs0, h2.1, hm0, hNN⟩

private theorem f128_unpackFp_zero {x : BitVec 128} (hZero : f128IsZero x = true) :
    fpFormat128.unpackFp x = .zero x.msb := by
  rcases f128_isZero_decomp hZero with ⟨_, he0, hm0, _⟩
  have h1 : x.toNat >>> 112 &&& ((1 <<< 15) - 1) = 0 := by
    unfold f128Exp at he0; rw [BitVec.extractLsb'_toNat] at he0
    rw [show (1 <<< 15) - 1 = 2 ^ 15 - 1 from rfl, nat_and_pow2_sub1]; exact he0
  have h2 : x.toNat &&& ((1 <<< 112) - 1) = 0 := by
    unfold f128Mant at hm0; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at hm0
    rw [show (1 <<< 112) - 1 = 2 ^ 112 - 1 from rfl, nat_and_pow2_sub1]; exact hm0
  have hSign : ((x.toNat >>> (15 + 112) &&& 1) != 0) = x.msb := by
    rw [BitVec.msb_eq_decide, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hlt : x.toNat < 2 ^ 127 * 2 := x.isLt
    by_cases hge : 2 ^ 127 ≤ x.toNat
    · have hdiv : x.toNat / 2 ^ 127 = 1 := by
        apply Nat.le_antisymm
        · have := Nat.div_lt_of_lt_mul hlt; omega
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos 127)).mpr (by omega)
      simp [hdiv, hge]
    · have hdiv : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv, hge]
  have hRaw : fpFormat128.unpackRaw x.toNat = (x.msb, 0, 0) := by
    unfold AsmCore.FpFormat.unpackRaw; dsimp only [fpFormat128]; rw [h1, h2, hSign]
  unfold AsmCore.FpFormat.unpackFp; dsimp only
  rw [show @BitVec.toNat fpFormat128.width x = x.toNat from rfl, hRaw]
  have hMax : fpFormat128.maxExp = 32767 := by decide
  rw [hMax]; rfl

theorem f128Add_nan_left (a b : BitVec 128) (ha : f128IsNaN a = true) :
    F128ResultEq (f128Add a b) (a ||| (1#128 <<< 111)) := by
  have hSome : (fpProcessNaNs2 fpFormat128 a b).isSome = true := by
    rw [fpProcessNaNs2_isSome_iff, ha]; rfl
  rcases Option.isSome_iff_exists.mp hSome with ⟨res, hres⟩
  have hAdd : f128Add a b = res := by unfold f128Add fpAddRN; rw [hres]
  rw [hAdd]
  exact f128ResultEq_of_nan (fpProcessNaNs2_isNaN_of_some hres) (f128IsNaN_or_quiet a ha)

theorem f128Add_nan_right (a b : BitVec 128) (hb : f128IsNaN b = true) :
    F128ResultEq (f128Add a b) (b ||| (1#128 <<< 111)) := by
  have hSome : (fpProcessNaNs2 fpFormat128 a b).isSome = true := by
    rw [fpProcessNaNs2_isSome_iff, hb, Bool.or_true]
  rcases Option.isSome_iff_exists.mp hSome with ⟨res, hres⟩
  have hAdd : f128Add a b = res := by unfold f128Add fpAddRN; rw [hres]
  rw [hAdd]
  exact f128ResultEq_of_nan (fpProcessNaNs2_isNaN_of_some hres) (f128IsNaN_or_quiet b hb)

theorem f128Add_inf_left (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false) (haI : f128IsInf a = true) :
    F128ResultEq (f128Add a b) (if f128IsInf b && (a.msb != b.msb) then f128DefaultQNaN else a) := by
  apply f128ResultEq_of_eq
  have hNone := fpProcessNaNs2_eq_none haN hbN
  have hUa := f128_unpackFp_inf haI
  unfold f128Add fpAddRN
  rw [hNone, hUa]
  by_cases hbI : f128IsInf b = true
  · have hUb := f128_unpackFp_inf hbI
    rw [hUb]; dsimp only
    by_cases hSame : a.msb = b.msb
    · simp [hbI, hSame]
    · have hNe : (a.msb == b.msb) = false := beq_false_of_ne hSame
      have hBne : (a.msb != b.msb) = true := bne_iff_ne.mpr hSame
      simp only [hbI, hNe, hBne, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      rfl
  · have hbIf : f128IsInf b = false := Bool.eq_false_iff.mpr hbI
    simp only [hbIf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hbZ : f128IsZero b = true
    · rw [f128_unpackFp_zero hbZ]
    · have hbZf : f128IsZero b = false := Bool.eq_false_iff.mpr hbZ
      have hFin := (f128_finite_unpack b hbZf hbIf hbN).2.2
      by_cases he0 : (f128Exp b).toNat = 0
      · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
      · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

theorem f128Add_inf_right (a b : BitVec 128)
    (haN : f128IsNaN a = false) (hbN : f128IsNaN b = false)
    (haI : f128IsInf a = false) (hbI : f128IsInf b = true) :
    F128ResultEq (f128Add a b) b := by
  apply f128ResultEq_of_eq
  have hNone := fpProcessNaNs2_eq_none haN hbN
  have hUb := f128_unpackFp_inf hbI
  unfold f128Add fpAddRN
  rw [hNone, hUb]
  by_cases haZ : f128IsZero a = true
  · rw [f128_unpackFp_zero haZ]
  · have haZf : f128IsZero a = false := Bool.eq_false_iff.mpr haZ
    have hFin := (f128_finite_unpack a haZf haI haN).2.2
    by_cases he0 : (f128Exp a).toNat = 0
    · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
    · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

theorem f128Add_zero_zero (a b : BitVec 128)
    (haZ : f128IsZero a = true) (hbZ : f128IsZero b = true) :
    F128ResultEq (f128Add a b) (b &&& a) := by
  apply f128ResultEq_of_eq
  have haN := (f128_isZero_decomp haZ).2.2.2
  have hbN := (f128_isZero_decomp hbZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero haZ, f128_unpackFp_zero hbZ]
  change BitVec.ofNat 128 (fpFormat128.packZero (a.msb && b.msb)) = b &&& a
  have hToNat : ∀ x : BitVec 128, f128IsZero x = true → x = if x.msb then (1#128 <<< 127) else 0#128 := by
    intro x hx
    have hAbs0 := (f128_isZero_decomp hx).1
    apply BitVec.eq_of_toNat_eq
    rw [f128_toNat_sign_abs x, hAbs0, Nat.add_zero]
    cases x.msb <;> decide
  have haEq := hToNat a haZ
  have hbEq := hToNat b hbZ
  unfold AsmCore.FpFormat.packZero
  rw [fpFormat128_packNat_eq (a.msb && b.msb) 0 0 (by decide) (Nat.two_pow_pos 112)]
  rw [haEq, hbEq]
  cases a.msb <;> cases b.msb <;> decide

theorem f128Add_zero_left (a b : BitVec 128)
    (haZ : f128IsZero a = true)
    (hbZ : f128IsZero b = false) (hbI : f128IsInf b = false) (hbN : f128IsNaN b = false) :
    F128ResultEq (f128Add a b) b := by
  apply f128ResultEq_of_eq
  have haN := (f128_isZero_decomp haZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero haZ]
  have hFin := (f128_finite_unpack b hbZ hbI hbN).2.2
  by_cases he0 : (f128Exp b).toNat = 0
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

theorem f128Add_zero_right (a b : BitVec 128)
    (haZ : f128IsZero a = false) (haI : f128IsInf a = false) (haN : f128IsNaN a = false)
    (hbZ : f128IsZero b = true) :
    F128ResultEq (f128Add a b) a := by
  apply f128ResultEq_of_eq
  have hbN := (f128_isZero_decomp hbZ).2.2.2
  have hNone := fpProcessNaNs2_eq_none haN hbN
  unfold f128Add fpAddRN
  rw [hNone, f128_unpackFp_zero hbZ]
  have hFin := (f128_finite_unpack a haZ haI haN).2.2
  by_cases he0 : (f128Exp a).toNat = 0
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]
  · simp only [he0, ↓reduceIte] at hFin; rw [hFin]

theorem f128_packNat_self (x : BitVec 128) :
    BitVec.ofNat 128 (fpFormat128.packNat x.msb (f128Exp x).toNat (f128Mant x).toNat) = x := by
  rw [fpFormat128_packNat_eq x.msb (f128Exp x).toNat (f128Mant x).toNat (f128Exp x).isLt (f128Mant x).isLt]
  rcases f128_decomp x with ⟨_, _, _, habsHi, hlo, _, _, _, habsNat⟩
  apply BitVec.eq_of_toNat_eq
  have hdm := Nat.div_add_mod (f128Mant x).toNat (2 ^ 64)
  rw [Nat.mul_comm] at hdm
  rw [BitVec.toNat_ofNat, f128_toNat_sign_abs x, habsNat, habsHi, hlo, Nat.add_mul, Nat.mul_assoc,
    show (2 : Nat) ^ 48 * 2 ^ 64 = 2 ^ 112 from rfl, Nat.add_assoc ((f128Exp x).toNat * 2 ^ 112), hdm]
  have hlt : (if x.msb = true then 2 ^ 127 else 0) + ((f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat) < 2 ^ 128 := by
    have h1 : (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat < 2 ^ 127 := by
      have hmul : ((f128Exp x).toNat + 1) * 2 ^ 112 ≤ 32768 * 2 ^ 112 :=
        Nat.mul_le_mul_right _ (f128Exp x).isLt
      have hltM := (f128Mant x).isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have : 32768 * 2 ^ 112 = 2 ^ 127 := by rw [show (32768 : Nat) = 2 ^ 15 from rfl, ← Nat.pow_add]
      omega
    have h2128 : (2 : Nat) ^ 128 = 2 ^ 127 + 2 ^ 127 := by rw [Nat.pow_succ, Nat.mul_two]
    cases x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [← Nat.add_assoc] at hlt ⊢
  exact Nat.mod_eq_of_lt hlt

/-- When `align = expB - expS ≥ 128` (`b17`), `f128Add big small = big` for both same and opposite signs. -/
private theorem f128Add_align_ge_128 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    f128Add big small = big := by
  rcases f128_finite_unpack big hbZ hbI hbN with ⟨heBLt, _, hUb⟩
  rcases f128_finite_unpack small hsZ hsI hsN with ⟨heSLt, hPosS, hUs⟩
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  have hExpBGe17 : 17 ≤ (normF128 big).2 := by omega
  have heBNe0 : (f128Exp big).toNat ≠ 0 := by
    intro h0; have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  let eB := (f128Exp big).toNat
  let sigB := 2 ^ 112 + (f128Mant big).toNat
  let mS := if (f128Exp small).toNat = 0 then (f128Mant small).toNat else 2 ^ 112 + (f128Mant small).toNat
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else ((f128Exp small).toNat : Int) - 16495
  have hUb' : fpFormat128.unpackFp big = .finite big.msb sigB ((eB : Int) - 16495) := by
    simp only [heBNe0, ↓reduceIte] at hUb; exact hUb
  have hUs' : fpFormat128.unpackFp small = .finite small.msb mS eS := by
    dsimp only [mS, eS]
    by_cases h0 : (f128Exp small).toNat = 0 <;> simp only [h0, ↓reduceIte] at hUs ⊢ <;> exact hUs
  rw [f128Add_of_finite hbN hsN hUb' hUs']
  have heBGe17 : 17 ≤ eB := by rw [hExpBEq] at hExpBGe17; omega
  have heBLe : eB ≤ 32766 := by omega
  have hSigBLo' : 2 ^ 112 ≤ sigB := by dsimp only [sigB]; omega
  have hSigBHi' : sigB < 2 ^ 113 := by
    have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
    have := (f128Mant big).isLt; dsimp only [sigB]; omega
  -- Key bound: eB - 16495 ≥ eS, diff ≥ 16, and mS + 1 < 2^(diff - 3)
  have hExpGe : (eB : Int) - 16495 ≥ eS := by
    dsimp only [eS]; split
    · omega
    · rename_i hne; have := (hSne hne).1; omega
  have hDiffBound : 16 ≤ ((eB : Int) - 16495 - eS).toNat ∧
      mS + 1 < 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) := by
    by_cases h0 : (f128Exp small).toNat = 0
    · have hmPos := hPosS h0
      have hmS : mS = (f128Mant small).toNat := by simp [mS, h0]
      have heS : eS = -16494 := by simp [eS, h0]
      have hDiffEq : ((eB : Int) - 16495 - eS).toNat = eB - 1 := by rw [heS]; omega
      rcases hS0 h0 with ⟨hExpSLe0, hSigSEq, _⟩
      have hShiftGe : 128 + 1 - eB ≤ (1 - (normF128 small).2).toNat := by omega
      have hLtPow : (f128Mant small).toNat * 2 ^ (1 - (normF128 small).2).toNat < 2 ^ 113 := by
        rw [← hSigSEq]; exact hSigSHi
      have hMLt : (f128Mant small).toNat < 2 ^ (eB - 15) := by
        have h1 : (f128Mant small).toNat * 2 ^ (1 - (normF128 small).2).toNat <
            2 ^ (eB - 15) * 2 ^ (1 - (normF128 small).2).toNat := by
          rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hLtPow (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.lt_of_mul_lt_mul_right h1
      refine ⟨by rw [hDiffEq]; omega, ?_⟩
      rw [hmS, hDiffEq]
      have hPow : 2 ^ (eB - 15) + 1 < 2 ^ (eB - 1 - 3) := by
        have h1 : 2 ^ (eB - 1 - 3) = 2 ^ 11 * 2 ^ (eB - 15) := by
          rw [← Nat.pow_add, show 11 + (eB - 15) = eB - 1 - 3 by omega]
        have hpos := Nat.two_pow_pos (eB - 15)
        rw [h1, show (2 : Nat) ^ 11 = 2048 from rfl]; omega
      omega
    · have hmS : mS = 2 ^ 112 + (f128Mant small).toNat := by simp [mS, h0]
      have heS : eS = ((f128Exp small).toNat : Int) - 16495 := by simp [eS, h0]
      have hExpSEq := (hSne h0).1
      have hDiffGe : 128 ≤ ((eB : Int) - 16495 - eS).toNat := by rw [heS]; omega
      refine ⟨by omega, ?_⟩
      have hmSLt : mS < 2 ^ 113 := by
        have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
        have := (f128Mant small).isLt; rw [hmS]; omega
      have hPow : 2 ^ 113 + 1 < 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) := by
        have hle : 2 ^ 125 ≤ 2 ^ (((eB : Int) - 16495 - eS).toNat - 3) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h125 : 2 ^ 125 = 2 ^ 12 * 2 ^ 113 := by rw [← Nat.pow_add]
        have hpos := Nat.two_pow_pos 113
        rw [h125, show (2 : Nat) ^ 12 = 4096 from rfl] at hle; omega
      omega
  -- Now unfold fpAddFiniteDyadicRN and apply fpRoundDyadicRN_near_normal in both diff ≤ 230 and diff > 230
  have hPackEq : BitVec.ofNat 128 (fpFormat128.packNat big.msb eB (sigB - 2 ^ 112)) = big := by
    have hSub : sigB - 2 ^ 112 = (f128Mant big).toNat := by dsimp only [sigB]; omega
    rw [hSub]; exact f128_packNat_self big
  refine Eq.trans ?_ hPackEq
  unfold fpAddFiniteDyadicRN
  simp only [hExpGe, ↓reduceIte]
  let diff := ((eB : Int) - 16495 - eS).toNat
  change 16 ≤ diff ∧ mS + 1 < 2 ^ (diff - 3) at hDiffBound
  have heBPos : 1 ≤ eB := by omega
  have hMaxShift : 2 * fpFormat128.fracBits + 6 = 230 := rfl
  rw [hMaxShift]
  by_cases hLe230 : diff ≤ 230
  · simp only [show ((eB : Int) - 16495 - eS).toNat ≤ 230 from hLe230, ↓reduceIte]
    have heSEq : eS = (eB : Int) - 16495 - (diff : Int) := by dsimp only [diff]; omega
    have hDiffSelf : ((eB : Int) - 16495 - ((eB : Int) - 16495 - (diff : Int))).toNat = diff := by omega
    rw [heSEq, hDiffSelf, Nat.shiftLeft_eq]
    have hmSPos : 0 < mS := by
      dsimp only [mS]; split
      · rename_i h0; exact hPosS h0
      · have := Nat.two_pow_pos 112; omega
    have hmSLt : mS < 2 ^ (diff - 3) := by have := hDiffBound.2; omega
    have hPowD : 2 ^ diff = 8 * 2 ^ (diff - 3) := by
      have h1 : 2 ^ diff = 2 ^ (3 + (diff - 3)) := congrArg (2 ^ ·) (by omega)
      rw [h1, Nat.pow_add]
    by_cases hSame : big.msb = small.msb
    · simp only [hSame, beq_self_eq_true, ↓reduceIte]
      have hHi1 : sigB * 2 ^ diff + mS + 2 ^ (diff - 3) < (sigB + 1) * 2 ^ diff := by
        rw [Nat.add_mul sigB 1, Nat.one_mul, hPowD]; omega
      exact fpRoundDyadicRN_near_normal small.msb sigB eB (sigB * 2 ^ diff + mS) diff false
        hSigBLo' hSigBHi' heBPos heBLe (by omega) (by omega) ⟨hHi1, by omega⟩
    · have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hSame
      have hGt : sigB * 2 ^ diff > mS := by
        have h1 : 8 * 2 ^ (diff - 3) ≤ sigB * 2 ^ diff :=
          hPowD ▸ Nat.le_mul_of_pos_left (2 ^ diff) (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hSigBLo')
        omega
      have hNe : (sigB * 2 ^ diff == mS) = false := beq_false_of_ne (by omega)
      simp only [hBeqF, Bool.false_eq_true, Bool.not_false, hNe, hGt, ↓reduceIte]
      have hLo1 : sigB * 2 ^ diff < sigB * 2 ^ diff - mS + 2 ^ (diff - 3) := by omega
      have hHi1 : sigB * 2 ^ diff - mS + 2 ^ (diff - 3) < (sigB + 1) * 2 ^ diff := by
        rw [Nat.add_mul sigB 1, Nat.one_mul, hPowD]; omega
      exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ diff - mS) diff false
        hSigBLo' hSigBHi' heBPos heBLe (by omega) hLo1 ⟨hHi1, by omega⟩
  · simp only [show ¬ (((eB : Int) - 16495 - eS).toNat ≤ 230) from hLe230, ↓reduceIte]
    rw [Nat.shiftLeft_eq]
    have h230eq : Int.ofNat 230 = (230 : Int) := rfl
    rw [h230eq]
    have hm2Lt : (if diff - 230 > 256 then 0 else mS >>> (diff - 230)) + 1 < 2 ^ 227 := by
      have hmSLt : mS < 2 ^ 113 := by
        dsimp only [mS]; split
        · exact Nat.lt_trans (f128Mant small).isLt (Nat.pow_lt_pow_right (by decide) (by decide))
        · have : (2 : Nat) ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
          have := (f128Mant small).isLt; omega
      have hLe : (if diff - 230 > 256 then 0 else mS >>> (diff - 230)) ≤ mS := by
        split
        · exact Nat.zero_le _
        · rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hPow227 : 2 ^ 113 + 1 < 2 ^ 227 := by
        have h1 : 2 ^ 227 = 2 ^ 114 * 2 ^ 113 := by rw [← Nat.pow_add]
        have h2 : 2 ≤ 2 ^ 114 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 114)
        have h3 := Nat.two_pow_pos 113
        rw [h1]; have : 2 * 2 ^ 113 ≤ 2 ^ 114 * 2 ^ 113 := Nat.mul_le_mul_right _ h2; omega
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hLe (Nat.le_of_lt hmSLt)) 1) hPow227
    have hPow230 : 2 ^ 230 = 8 * 2 ^ 227 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    let m2s := if diff - 230 > 256 then 0 else mS >>> (diff - 230)
    let st := if diff - 230 > 256 then (mS != 0) else ((mS &&& ((1 <<< (diff - 230)) - 1)) != 0)
    change BitVec.ofNat 128 (if (big.msb == small.msb) = true then
        fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 + m2s) ((eB : Int) - 16495 - 230) st
      else if (!st) = true then
        if (sigB * 2 ^ 230 == m2s) = true then fpFormat128.packZero false
        else if sigB * 2 ^ 230 > m2s then
          fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 - m2s) ((eB : Int) - 16495 - 230) false
        else fpRoundDyadicRN fpFormat128 small.msb (m2s - sigB * 2 ^ 230) ((eB : Int) - 16495 - 230) false
      else fpRoundDyadicRN fpFormat128 big.msb (sigB * 2 ^ 230 - m2s - 1) ((eB : Int) - 16495 - 230) true) = _
    have h227pos : 0 < (2 : Nat) ^ 227 := Nat.two_pow_pos 227
    have hGt : sigB * 2 ^ 230 > m2s := by
      have h1 : 8 * 2 ^ 227 ≤ sigB * 2 ^ 230 :=
        calc 8 * 2 ^ 227 = 2 ^ 230 := hPow230.symm
          _ ≤ sigB * 2 ^ 230 := Nat.le_mul_of_pos_left (2 ^ 230) (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hSigBLo')
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      generalize (2 : Nat) ^ 227 = p227 at h1 hm2Lt' h227pos
      generalize sigB * 2 ^ 230 = sb at h1 ⊢
      omega
    have hAdd1 : (sigB + 1) * 2 ^ 230 = sigB * 2 ^ 230 + 8 * 2 ^ 227 := by
      rw [Nat.add_mul sigB 1, Nat.one_mul, hPow230]
    have h230sub : (2 : Nat) ^ (230 - 3) = 2 ^ 227 := rfl
    by_cases hSame : big.msb = small.msb
    · simp only [hSame, beq_self_eq_true, ↓reduceIte]
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 + m2s + 2 ^ 227 := by
        generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
      have hHi1 : sigB * 2 ^ 230 + m2s + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
        rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at hm2Lt' h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
      have hHi2 : sigB * 2 ^ 230 + m2s < sigB * 2 ^ 230 + 2 ^ 227 := by
        generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb; omega
      exact fpRoundDyadicRN_near_normal small.msb sigB eB (sigB * 2 ^ 230 + m2s) 230 st
        hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩
    · have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hSame
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
      have hm2Lt' : m2s + 1 < 2 ^ 227 := hm2Lt
      cases hst : st
      · have hNe : (sigB * 2 ^ 230 == m2s) = false := beq_false_of_ne (Nat.ne_of_gt hGt)
        simp only [Bool.not_false, hNe, hGt, Bool.false_eq_true, ↓reduceIte]
        have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 - m2s + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb at hGt ⊢; omega
        have hHi1 : sigB * 2 ^ 230 - m2s + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
          rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        have hHi2 : sigB * 2 ^ 230 - m2s < sigB * 2 ^ 230 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ 230 - m2s) 230 false
          hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hLo1 : sigB * 2 ^ 230 < sigB * 2 ^ 230 - m2s - 1 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at hm2Lt' ⊢; generalize sigB * 2 ^ 230 = sb at hGt ⊢; omega
        have hHi1 : sigB * 2 ^ 230 - m2s - 1 + 2 ^ 227 < (sigB + 1) * 2 ^ 230 := by
          rw [hAdd1]; generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        have hHi2 : sigB * 2 ^ 230 - m2s - 1 < sigB * 2 ^ 230 + 2 ^ 227 := by
          generalize (2 : Nat) ^ 227 = p227 at h227pos ⊢; generalize sigB * 2 ^ 230 = sb; omega
        exact fpRoundDyadicRN_near_normal big.msb sigB eB (sigB * 2 ^ 230 - m2s - 1) 230 true
          hSigBLo' hSigBHi' heBPos heBLe (by decide) (h230sub ▸ hLo1) ⟨h230sub ▸ hHi1, h230sub ▸ hHi2⟩

/-- Hardware packing for `align ≥ 128` (`b17`), same sign (`b17 → b8 → b26 → b28 → b29`):
    `hwPackF128 big.msb (sigB * 8 + 1) expB = big`. -/
theorem hwPackF128_align_ge_128_same (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    hwPackF128 big.msb ((normF128 big).1 * 8 + 1) (normF128 big).2 = f128Add big small := by
  rw [f128Add_align_ge_128 big small hbZ hbI hbN hsZ hsI hsN hAlign]
  rcases normF128_props big hbZ hbI hbN with ⟨_, _, _, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, _, _, _⟩
  have heBNe0 : (f128Exp big).toNat ≠ 0 := fun h0 => by have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  rw [hExpBEq, hSigBEq]
  unfold hwPackF128
  have hExpGe17 : 17 ≤ (f128Exp big).toNat := by omega
  have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int)) := by omega
  have hNotLe0 : ¬ (((f128Exp big).toNat : Int) ≤ 0) := by omega
  simp only [hNotOvf, hNotLe0, ↓reduceIte]
  have hDiv : ((2 ^ 112 + (f128Mant big).toNat) * 8 + 1) / 8 = 2 ^ 112 + (f128Mant big).toNat := by omega
  have hMod : ((2 ^ 112 + (f128Mant big).toNat) * 8 + 1) % 8 = 1 := by omega
  have hToNat : (((f128Exp big).toNat : Int)).toNat = (f128Exp big).toNat := Int.toNat_natCast _
  rw [hDiv, hMod, hToNat]
  have hInc0 : (if 4 < 1 ∨ (1 = 4 ∧ (2 ^ 112 + (f128Mant big).toNat) % 2 = 1) then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr (by intro h; rcases h with h | ⟨h, _⟩ <;> exact absurd h (by decide))
  rw [hInc0, Nat.add_zero, Nat.add_sub_cancel_left]
  rw [← fpFormat128_packNat_eq big.msb (f128Exp big).toNat (f128Mant big).toNat (f128Exp big).isLt (f128Mant big).isLt]
  exact f128_packNat_self big

/-- Hardware packing for `align ≥ 128` (`b17`), opposite sign (`b17 → b18 → b24 → {b26, b25→b28}`):
    both `mantB > 0` (`resSig116 = sigB * 8 - 1, resExp = expB`) and `mantB = 0` (`resSig116 = (2^115 - 1) * 2, resExp = expB - 1`)
    pack back to `big = f128Add big small`. -/
theorem hwPackF128_align_ge_128_opp (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hAlign : 128 ≤ (normF128 big).2 - (normF128 small).2) :
    (if (normF128 big).1 = 2 ^ 112 then
      hwPackF128 big.msb (((normF128 big).1 * 8 - 1) * 2) ((normF128 big).2 - 1)
    else
      hwPackF128 big.msb ((normF128 big).1 * 8 - 1) (normF128 big).2) = f128Add big small := by
  rw [f128Add_align_ge_128 big small hbZ hbI hbN hsZ hsI hsN hAlign]
  rcases normF128_props big hbZ hbI hbN with ⟨_, _, _, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, _, hExpSLo, _, _, _⟩
  have heBNe0 : (f128Exp big).toNat ≠ 0 := fun h0 => by have := (hB0 h0).1; omega
  rcases hBne heBNe0 with ⟨hExpBEq, hSigBEq⟩
  rw [hExpBEq, hSigBEq]
  have hExpGe17 : 17 ≤ (f128Exp big).toNat := by omega
  have h2112pos : 0 < (2 : Nat) ^ 112 := Nat.two_pow_pos 112
  by_cases hm0 : (f128Mant big).toNat = 0
  · simp only [hm0, Nat.add_zero, ↓reduceIte]
    unfold hwPackF128
    have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int) - 1) := by omega
    have hNotLe0 : ¬ (((f128Exp big).toNat : Int) - 1 ≤ 0) := by omega
    simp only [hNotOvf, hNotLe0, ↓reduceIte]
    have hDiv : ((2 ^ 112 * 8 - 1) * 2) / 8 = 2 ^ 112 + 2 ^ 112 - 1 := by
      generalize (2 : Nat) ^ 112 = p at h2112pos ⊢; omega
    have hMod : ((2 ^ 112 * 8 - 1) * 2) % 8 = 6 := by
      generalize (2 : Nat) ^ 112 = p at h2112pos ⊢; omega
    have hToNat : (((f128Exp big).toNat : Int) - 1).toNat = (f128Exp big).toNat - 1 := by omega
    rw [hDiv, hMod, hToNat]
    have hSelf : BitVec.ofNat 128 ((if big.msb then 2 ^ 127 else 0) + (f128Exp big).toNat * 2 ^ 112 + 0) = big := by
      have h1 := f128_packNat_self big
      rw [hm0, fpFormat128_packNat_eq big.msb (f128Exp big).toNat 0 (f128Exp big).isLt (Nat.two_pow_pos 112)] at h1
      exact h1
    refine Eq.trans ?_ hSelf
    apply congrArg (BitVec.ofNat 128)
    have hInc1 : (if 4 < 6 ∨ (6 = 4 ∧ True) then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by decide)) h)
    rw [hInc1]
    have hmul : ((f128Exp big).toNat - 1) * 2 ^ 112 + 2 ^ 112 = (f128Exp big).toNat * 2 ^ 112 := by
      have h1 : (f128Exp big).toNat = ((f128Exp big).toNat - 1) + 1 := by omega
      calc ((f128Exp big).toNat - 1) * 2 ^ 112 + 2 ^ 112
          = ((f128Exp big).toNat - 1 + 1) * 2 ^ 112 := by rw [Nat.add_mul, Nat.one_mul]
        _ = (f128Exp big).toNat * 2 ^ 112 := by rw [← h1]
    generalize (2 : Nat) ^ 112 = p at h2112pos hmul ⊢
    omega
  · have hNe : ¬ (2 ^ 112 + (f128Mant big).toNat = 2 ^ 112) := by omega
    simp only [hNe, ↓reduceIte]
    unfold hwPackF128
    have hNotOvf : ¬ (32767 ≤ ((f128Exp big).toNat : Int)) := by omega
    have hNotLe0 : ¬ (((f128Exp big).toNat : Int) ≤ 0) := by omega
    simp only [hNotOvf, hNotLe0, ↓reduceIte]
    have hDiv : ((2 ^ 112 + (f128Mant big).toNat) * 8 - 1) / 8 = 2 ^ 112 + (f128Mant big).toNat - 1 := by omega
    have hMod : ((2 ^ 112 + (f128Mant big).toNat) * 8 - 1) % 8 = 7 := by omega
    have hToNat : (((f128Exp big).toNat : Int)).toNat = (f128Exp big).toNat := Int.toNat_natCast _
    rw [hDiv, hMod, hToNat]
    have hSelf : BitVec.ofNat 128 ((if big.msb then 2 ^ 127 else 0) + (f128Exp big).toNat * 2 ^ 112 + (f128Mant big).toNat) = big := by
      have h1 := f128_packNat_self big
      rw [fpFormat128_packNat_eq big.msb (f128Exp big).toNat (f128Mant big).toNat (f128Exp big).isLt (f128Mant big).isLt] at h1
      exact h1
    refine Eq.trans ?_ hSelf
    apply congrArg (BitVec.ofNat 128)
    have hInc1 : (if 4 < 7 ∨ (7 = 4 ∧ (2 ^ 112 + (f128Mant big).toNat - 1) % 2 = 1) then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd (Or.inl (by decide)) h)
    rw [hInc1]
    generalize (2 : Nat) ^ 112 = p at h2112pos ⊢
    omega

/-- Common dyadic bridge for `0 ≤ align ≤ 127`: expresses `f128Add big small` directly via
    `fpRoundDyadicRN` with `stickyIn = false` at scale `eS ≥ -16494`, relating `M * 2^shiftS`
    to `sigB * 2^align ± sigS`. -/
theorem f128Add_finite_align_le_127 (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
    let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
    expS ≤ expB ∧ -16494 ≤ eS ∧ eS = expS - 16495 + Int.ofNat shiftS ∧
    sigS ≤ sigB * 2 ^ align ∧
    (2 ^ shiftS ∣ sigS) ∧ (2 ^ shiftS ∣ sigB * 2 ^ align) ∧
    (big.msb = small.msb →
      f128Add big small =
        BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb ((sigB * 2 ^ align + sigS) / 2 ^ shiftS) eS false)) ∧
    (big.msb ≠ small.msb → sigB * 2 ^ align = sigS → f128Add big small = 0#128) ∧
    (big.msb ≠ small.msb → sigS < sigB * 2 ^ align →
      f128Add big small =
        BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb ((sigB * 2 ^ align - sigS) / 2 ^ shiftS) eS false)) := by
  rcases f128_finite_unpack big hbZ hbI hbN with ⟨heBLt, hPosB, hUb⟩
  rcases f128_finite_unpack small hsZ hsI hsN with ⟨heSLt, hPosS, hUs⟩
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases normF128_mono hsZ hsI hsN hbZ hbI hbN hle with ⟨hExpLe, hSigLeEq⟩
  dsimp only
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let mB := if (f128Exp big).toNat = 0 then (f128Mant big).toNat else 2 ^ 112 + (f128Mant big).toNat
  let eB : Int := if (f128Exp big).toNat = 0 then -16494 else ((f128Exp big).toNat : Int) - 16495
  let mS := if (f128Exp small).toNat = 0 then (f128Mant small).toNat else 2 ^ 112 + (f128Mant small).toNat
  have hUb' : fpFormat128.unpackFp big = .finite big.msb mB eB := by
    dsimp only [mB, eB]
    by_cases h0 : (f128Exp big).toNat = 0 <;> simp only [h0, ↓reduceIte] at hUb ⊢ <;> exact hUb
  have hUs' : fpFormat128.unpackFp small = .finite small.msb mS eS := by
    dsimp only [mS, eS, expS]
    by_cases h0 : (f128Exp small).toNat = 0
    · simp only [h0, ↓reduceIte] at hUs ⊢; exact hUs
    · simp only [h0, ↓reduceIte] at hUs ⊢
      rw [(hSne h0).1]; exact hUs
  have heSGe : -16494 ≤ eS := by
    dsimp only [eS, expS]; split
    · omega
    · rename_i hne; have := (hSne hne).1; omega
  have heSEq : eS = expS - 16495 + Int.ofNat shiftS := by
    dsimp only [eS, shiftS, expS]; split
    · rename_i h0; have := (hS0 h0).1; rw [Int.ofNat_eq_natCast]; omega
    · rw [show Int.ofNat 0 = (0 : Int) from rfl]; omega
  have hExpGe : eB ≥ eS := by
    dsimp only [eB, eS, expS]; split <;> split
    · omega
    · rename_i hB0' hSNe0
      have := (hB0 hB0').1; have := (hSne hSNe0).1; omega
    · omega
    · rename_i hBNe0 hSNe0
      have := (hBne hBNe0).1; have := (hSne hSNe0).1; omega
  have hDiffLe : (eB - eS).toNat ≤ align := by
    dsimp only [eB, eS, align, expB, expS]; split <;> split
    · omega
    · rename_i hB0' hSNe0
      have := (hB0 hB0').1; have := (hSne hSNe0).1; omega
    · rename_i hBNe0 hS0'
      have := (hBne hBNe0).1; have := (hS0 hS0').1; omega
    · rename_i hBNe0 hSNe0
      have := (hBne hBNe0).1; have := (hSne hSNe0).1; omega
  have hSigSMul : sigS = mS * 2 ^ shiftS := by
    dsimp only [sigS, mS, shiftS, expS]; split
    · rename_i h0; exact (hS0 h0).2.1
    · rename_i hne; rw [Nat.pow_zero, Nat.mul_one]; exact (hSne hne).2
  have hSigBMul : sigB * 2 ^ align = (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
    by_cases hB0' : (f128Exp big).toNat = 0
    · have hS0' : (f128Exp small).toNat = 0 := by
        apply Classical.byContradiction; intro hne
        have := (hB0 hB0').1; have := (hSne hne).1; omega
      have heBEq : eB = -16494 := by simp [eB, hB0']
      have heSEq' : eS = -16494 := by simp [eS, hS0']
      have hmBEq : mB = (f128Mant big).toNat := by simp [mB, hB0']
      have hShSEq : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
      have hBInfo := hB0 hB0'
      have hSInfo := hS0 hS0'
      rw [heBEq, heSEq', hmBEq, hShSEq]
      simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
      dsimp only [sigB, expB, expS]
      rw [hBInfo.2.1, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; dsimp only [align, expB, expS]; omega
    · have hmBEq : mB = sigB := by simp only [mB, sigB, hB0', ↓reduceIte]; exact (hBne hB0').2.symm
      have heBEq : eB = expB - 16495 := by simp only [eB, expB, hB0', ↓reduceIte]; rw [(hBne hB0').1]
      rw [hmBEq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      have hAdd : (eB - eS).toNat + shiftS = align := by
        rw [heBEq, heSEq, Int.ofNat_eq_natCast] at hExpGe ⊢
        dsimp only [align]; omega
      exact hAdd.symm
  have hDvdS : 2 ^ shiftS ∣ sigS := by rw [hSigSMul]; exact Nat.dvd_mul_left _ _
  have hDvdB : 2 ^ shiftS ∣ sigB * 2 ^ align := by rw [hSigBMul]; exact Nat.dvd_mul_left _ _
  have hSigLe : sigS ≤ sigB * 2 ^ align := by
    by_cases hEq : expS = expB
    · have ha0 : align = 0 := by dsimp only [align]; omega
      rw [ha0, Nat.pow_zero, Nat.mul_one]; exact hSigLeEq hEq
    · have haGe1 : 1 ≤ align := by dsimp only [align]; omega
      have hPow2 : 2 ≤ 2 ^ align := Nat.pow_le_pow_right (by decide : 0 < 2) haGe1
      have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 * 2 := by rw [Nat.pow_succ]
      calc sigS ≤ 2 ^ 113 := Nat.le_of_lt hSigSHi
        _ = 2 ^ 112 * 2 := h2113
        _ ≤ sigB * 2 ^ align := Nat.mul_le_mul hSigBLo hPow2
  have hmSLe : mS ≤ mB * 2 ^ (eB - eS).toNat := by
    have h1 : mS * 2 ^ shiftS ≤ (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
      rw [← hSigSMul, ← hSigBMul]; exact hSigLe
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos shiftS)
  have hSumDiv : (sigB * 2 ^ align + sigS) / 2 ^ shiftS = mB * 2 ^ (eB - eS).toNat + mS := by
    rw [hSigBMul, hSigSMul, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos shiftS)]
  have hSubDiv : (sigB * 2 ^ align - sigS) / 2 ^ shiftS = mB * 2 ^ (eB - eS).toNat - mS := by
    rw [hSigBMul, hSigSMul, ← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos shiftS)]
  have hLe230 : (eB - eS).toNat ≤ 2 * fpFormat128.fracBits + 6 := by
    change (eB - eS).toNat ≤ 230; dsimp only [align] at hDiffLe; omega
  have hAddUnfold : f128Add big small =
      BitVec.ofNat 128 (
        if (big.msb == small.msb) = true then
          fpRoundDyadicRN fpFormat128 big.msb (mB * 2 ^ (eB - eS).toNat + mS) eS false
        else if (mB * 2 ^ (eB - eS).toNat == mS) = true then
          fpFormat128.packZero false
        else if mB * 2 ^ (eB - eS).toNat > mS then
          fpRoundDyadicRN fpFormat128 big.msb (mB * 2 ^ (eB - eS).toNat - mS) eS false
        else
          fpRoundDyadicRN fpFormat128 small.msb (mS - mB * 2 ^ (eB - eS).toNat) eS false) := by
    rw [f128Add_of_finite hbN hsN hUb' hUs']
    unfold fpAddFiniteDyadicRN
    simp only [hExpGe, hLe230, ↓reduceIte, Bool.not_false, Nat.shiftLeft_eq]
  refine ⟨hExpLe, heSGe, heSEq, hSigLe, hDvdS, hDvdB, ?_, ?_, ?_⟩
  · intro hSame
    rw [hAddUnfold, hSumDiv]
    simp only [hSame, beq_self_eq_true, ↓reduceIte]; rfl
  · intro hOpp hEq
    have hmEq : mB * 2 ^ (eB - eS).toNat = mS := by
      have h1 : (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS = mS * 2 ^ shiftS := by
        rw [← hSigBMul, ← hSigSMul]; exact hEq
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos shiftS) h1
    have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hOpp
    rw [hAddUnfold]
    simp only [hBeqF, Bool.false_eq_true, hmEq, beq_self_eq_true, ↓reduceIte]
    unfold AsmCore.FpFormat.packZero
    rw [fpFormat128_packNat_eq false 0 0 (by decide) (Nat.two_pow_pos 112)]
    rfl
  · intro hOpp hLt
    have hmGt : mB * 2 ^ (eB - eS).toNat > mS := by
      have h1 : mS * 2 ^ shiftS < (mB * 2 ^ (eB - eS).toNat) * 2 ^ shiftS := by
        rw [← hSigSMul, ← hSigBMul]; exact hLt
      exact Nat.lt_of_mul_lt_mul_right h1
    have hBeqF : (big.msb == small.msb) = false := beq_false_of_ne hOpp
    have hNe : (mB * 2 ^ (eB - eS).toNat == mS) = false := beq_false_of_ne (Nat.ne_of_gt hmGt)
    rw [hAddUnfold, hSubDiv]
    simp only [hBeqF, Bool.false_eq_true, hNe, hmGt, ↓reduceIte]; rfl

/-- Bitwise OR with `1` (or `0`) on a natural number: preserves `n / 2` and `n / 8`, and shifts
    `n % 8` by at most `+1` (only setting bit 0 when `n` was even). -/
theorem nat_or_bit0_props (n : Nat) (b : Bool) :
    let m := n ||| (if b then 1 else 0)
    m / 2 = n / 2 ∧ m / 8 = n / 8 ∧ m % 8 = (n % 8) ||| (if b then 1 else 0) ∧
    (b = false → m = n) ∧
    (b = true → (n % 2 = 0 → m = n + 1) ∧ (n % 2 = 1 → m = n)) := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
    exact ⟨trivial, trivial, trivial, fun _ => trivial, fun h => absurd h (by decide)⟩
  · simp only [↓reduceIte]
    have hmEq : n ||| 1 = if n % 2 = 0 then n + 1 else n := by
      have hdm := Nat.div_add_mod n 2
      have h1 : n = (n / 2) * 2 + n % 2 := by rw [Nat.mul_comm] at hdm; exact hdm.symm
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte]
        have hOr := nat_or_shiftLeft_eq_add (a := n / 2) (b := 1) (k := 1) (by decide)
        have h2 : (n / 2) * 2 = n := by omega
        have h3 : n ||| 1 = (n / 2 * 2 ^ 1) ||| 1 := by rw [Nat.pow_one, h2]
        rw [h3, hOr, Nat.pow_one, h2]
      · have ho : n % 2 = 1 := by omega
        simp only [he, ↓reduceIte]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero, ho]
        | succ k => simp [Nat.testBit_succ]
    have hDiv2 : (n ||| 1) / 2 = n / 2 := by rw [hmEq]; split <;> omega
    have hDiv8 : (n ||| 1) / 8 = n / 8 := by rw [hmEq]; split <;> omega
    have hMod8 : (n ||| 1) % 8 = (n % 8) ||| 1 := by
      rw [hmEq]
      have h1 : (n % 8) ||| 1 = if (n % 8) % 2 = 0 then n % 8 + 1 else n % 8 := by
        have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
        revert hlt; generalize n % 8 = r; intro hlt
        match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      rw [h1]; split <;> split <;> omega
    refine ⟨hDiv2, hDiv8, hMod8, fun h => absurd h (by decide), fun _ => ⟨?_, ?_⟩⟩
    · intro he; rw [hmEq]; simp only [he, ↓reduceIte]
    · intro ho; rw [hmEq]; simp only [show ¬ (n % 2 = 0) by omega, ↓reduceIte]


end VerifiedLibraries.Musl.F128
