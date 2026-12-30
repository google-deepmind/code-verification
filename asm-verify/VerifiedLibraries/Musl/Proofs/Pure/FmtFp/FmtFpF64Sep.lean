/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpShrExact
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.F64MidpointGap

/-!
# `binary64` Midpoint-Separation Satisfaction (`VerifiedLibraries.Musl.Pure.FmtFp`)

Proves `f64_satisfies_midpoint_sep`: every finite nonzero widened IEEE-754 `double`
(`f64ToF128 d`) satisfies `F128MidpointSep (f64ToF128 d) prec` for all `1 ≤ prec ≤ 17`,
using `f64_midpoint_gap_neg`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem pack128_fields (sg : Bool) (e128 m128 : Nat) (he128 : e128 < 2 ^ 15) (hm128 : m128 < 2 ^ 112) :
    let bv := (if sg then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128)
    (f128Exp bv).toNat = e128 ∧ (f128Mant bv).toNat = m128 := by
  intro bv
  have hval_lt : e128 * 2 ^ 112 + m128 < 2 ^ 127 := by
    have : (e128 + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ he128
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm128 _) this
  have hval_lt128 : e128 * 2 ^ 112 + m128 < 2 ^ 128 :=
    Nat.lt_trans hval_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hor_pow2 : ∀ (n : Nat), n < 2 ^ 127 → (2 ^ 127) ||| n = 2 ^ 127 + n := by
    intro n hn
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    have hpow_tb : (2 ^ 127).testBit i = decide (i = 127) := by
      have : (2 ^ 127).testBit i = (1 * 2 ^ 127).testBit i := by rw [Nat.one_mul]
      rw [this, Nat.testBit_mul_two_pow]
      by_cases hi : 127 ≤ i
      · simp only [hi, decide_true, Bool.true_and]
        by_cases heq : i = 127
        · subst heq; simp
        · have hpos : 1 ≤ i - 127 := by omega
          have hne : decide (i = 127) = false := by simp [heq]
          rw [hne, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hlt1 : 1 < 2 ^ (i - 127) := by
            have := Nat.pow_le_pow_right (n := 2) (by omega) hpos; omega
          simp [Nat.div_eq_of_lt hlt1]
      · have hne : i ≠ 127 := by omega
        simp [hi, hne]
    by_cases hi : i < 127
    · have hne : i ≠ 127 := by omega
      simp only [hpow_tb, hne, decide_false, Bool.false_or]
      have hdiv : (2 ^ 127 + n) / 2 ^ i = 2 * 2 ^ (126 - i) + n / 2 ^ i := by
        have h1 : 2 ^ 127 = (2 * 2 ^ (126 - i)) * 2 ^ i := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']; apply congrArg (2 ^ ·); omega
        rw [h1, Nat.mul_comm _ (2 ^ i), Nat.mul_add_div (Nat.pow_pos (by omega))]
      have h1and : ∀ x, 1 &&& x = x % 2 := fun x => by
        rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, h1and, Nat.mul_add_mod]
    · have hge : 127 ≤ i := by omega
      have hn_tb : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hge))
      rw [hpow_tb, hn_tb, Bool.or_false]
      by_cases heq : i = 127
      · subst heq
        simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (2 ^ 127 + n) / 2 ^ 127 = 1 := by
          rw [show 2 ^ 127 + n = 2 ^ 127 * 1 + n by rw [Nat.mul_one],
              Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hn, Nat.add_zero]
        rw [hdiv]; rfl
      · have hgt : 128 ≤ i := by omega
        have hsum_lt : 2 ^ 127 + n < 2 ^ i :=
          Nat.lt_of_lt_of_le (by rw [show 2 ^ 128 = 2 ^ 127 + 2 ^ 127 by rw [Nat.pow_succ, Nat.mul_two]]; exact Nat.add_lt_add_left hn _)
            (Nat.pow_le_pow_right (by omega) hgt)
        have hne : decide (i = 127) = false := by simp [heq]
        rw [hne, Nat.testBit_lt_two_pow hsum_lt]
  have hbv_nat : bv.toNat = (if sg then 2 ^ 127 else 0) + (e128 * 2 ^ 112 + m128) := by
    dsimp only [bv]
    cases sg
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt128]
    · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt128]
      have h127 : (1#128 <<< 127 : BitVec 128).toNat = 2 ^ 127 := by simp
      rw [h127]; exact hor_pow2 _ hval_lt
  rw [f128Exp_toNat, f128Mant_toNat, hbv_nat]
  have hmask15 : (1 <<< 15) - 1 = 2 ^ 15 - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmask112 : (1 <<< 112) - 1 = 2 ^ 112 - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hsplit : 2 ^ 127 + (e128 * 2 ^ 112 + m128) = 2 ^ 112 * (2 ^ 15 + e128) + m128 := by
    rw [Nat.mul_add, ← Nat.pow_add, Nat.mul_comm (2 ^ 112) e128, show 112 + 15 = 127 by rfl, Nat.add_assoc]
  constructor
  · rw [hmask15, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e128 (2 ^ 112), Nat.mul_add_div (Nat.pow_pos (by omega)),
          Nat.div_eq_of_lt hm128, Nat.add_zero, Nat.mod_eq_of_lt he128]
    · simp only [↓reduceIte, hsplit]
      rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hm128, Nat.add_zero,
          Nat.add_mod_left, Nat.mod_eq_of_lt he128]
  · rw [hmask112, Nat.and_two_pow_sub_one_eq_mod]
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm e128 (2 ^ 112), Nat.mul_add_mod, Nat.mod_eq_of_lt hm128]
    · simp only [↓reduceIte, hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hm128]

private theorem fmtFp_extract_f64_core (y : BitVec 128)
    (hNotSp : f128Exp y ≠ 0x7fff#15) (hNotZ : f128IsZero y = false) :
    let rawExp := (f128Exp y).toNat
    let rawSig := (f128Mant y).toNat
    let m_raw := if rawExp == 0 then rawSig else 2 ^ 112 + rawSig
    let e_raw : Int := if rawExp == 0 then (1 - 16383 - Int.ofNat 112 : Int) else Int.ofNat rawExp - 16383 - Int.ofNat 112
    let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
    let yAbs := f128Abs y
    let y1 := (f128FrexpNonneg yAbs).1
    let e2_0 := (f128FrexpNonneg yAbs).2
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let e2_2 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
    2 ^ 112 ≤ m_norm ∧ m_norm < 2 ^ 113 ∧
    e2_2 - 84 ≤ e_raw ∧
    m_norm = m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat := by
  have h := fmtFp_extract_exact y hNotSp hNotZ
  dsimp only [] at h ⊢
  generalize f128FrexpNonneg (f128Abs y) = p at h ⊢
  rcases p with ⟨y1v, e2_0v⟩
  dsimp only [] at h ⊢
  by_cases hcmp : (f128CmpLe (f128AddSpecFn y1v y1v) 0#128 != 0#32) = true
  · simp only [hcmp, ↓reduceIte] at h ⊢
    by_cases hre : ((f128Exp y).toNat == 0) = true
    · simp only [hre, ↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · have hre_f : ((f128Exp y).toNat == 0) = false := by
        cases b : ((f128Exp y).toNat == 0) <;> simp [b] at hre ⊢
      simp only [hre_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · have hcmp_f : (f128CmpLe (f128AddSpecFn y1v y1v) 0#128 != 0#32) = false := by
      cases b : (f128CmpLe (f128AddSpecFn y1v y1v) 0#128 != 0#32) <;> simp [b] at hcmp ⊢
    simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hre : ((f128Exp y).toNat == 0) = true
    · simp only [hre, ↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · have hre_f : ((f128Exp y).toNat == 0) = false := by
        cases b : ((f128Exp y).toNat == 0) <;> simp [b] at hre ⊢
      simp only [hre_f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Every finite nonzero widened `binary64` satisfies `F128MidpointSep (f64ToF128 d) prec`
    for all `1 ≤ prec ≤ 17`. -/
theorem f64_satisfies_midpoint_sep (d : BitVec 64) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp17 : prec ≤ 17) :
    F128MidpointSep (f64ToF128 d) prec := by
  unfold F128MidpointSep
  intro rawExp rawSig
  let y := f64ToF128 d
  let m_raw := if rawExp == 0 then rawSig else 2 ^ 112 + rawSig
  let e_raw : Int := if rawExp == 0 then (1 - 16383 - Int.ofNat 112 : Int) else Int.ofNat rawExp - 16383 - Int.ofNat 112
  let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
  have hraw_eq : (if rawExp == 0 then (rawSig, (1 - 16383 - Int.ofNat 112 : Int))
                  else (2 ^ 112 + rawSig, Int.ofNat rawExp - 16383 - Int.ofNat 112)) = (m_raw, e_raw) := by
    dsimp only [m_raw, e_raw]; split <;> rfl
  rw [hraw_eq]; dsimp only []
  rcases hnorm_eq : normalizeDecimal m_raw e_raw with ⟨num, den, exp10⟩
  dsimp only []
  intro hNotSp hNotZ he2_neg
  let yAbs := f128Abs y
  let y1 := (f128FrexpNonneg yAbs).1
  let e2_0 := (f128FrexpNonneg yAbs).2
  let y2 := f128AddSpecFn y1 y1
  let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
  let e2_2 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
  have hext := fmtFp_extract_f64_core (f64ToF128 d) hNotSp hNotZ
  have hm_lo : 2 ^ 112 ≤ m_norm := hext.1
  have hm_hi : m_norm < 2 ^ 113 := hext.2.1
  have he2_le_raw : e2_2 - 84 ≤ e_raw := hext.2.2.1
  have hm_eq_raw : m_norm = m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat := hext.2.2.2
  change e2_2 < 0 at he2_neg
  have h64_unpack : ∃ m64 k64 : Nat,
      2 ^ 52 ≤ m64 ∧ m64 < 2 ^ 53 ∧ 25 ≤ k64 ∧ k64 ≤ 1126 ∧
      m_norm = m64 * 2 ^ 60 ∧ e2_2 = 24 - Int.ofNat k64 := by
    let exp64 := (d.extractLsb' 52 11).toNat
    let mant64 := (d.extractLsb' 0 52).toNat
    have hexp64_lt : exp64 < 2048 := (d.extractLsb' 52 11).isLt
    have hmant64_lt : mant64 < 2 ^ 52 := (d.extractLsb' 0 52).isLt
    have hy_unfold : y = f64ToF128 d := rfl
    unfold f64ToF128 at hy_unfold
    by_cases he2047 : exp64 = 2047
    · exfalso
      have hfields := pack128_fields d.msb 0x7fff (mant64 * 2 ^ 60) (by decide)
        (by have : 2 ^ 52 * 2 ^ 60 = 2 ^ 112 := by rw [← Nat.pow_add]
            exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hmant64_lt (Nat.pow_pos (by omega))) this)
      have he0_f : (exp64 == 0) = false := by simp [he2047]
      have hy_eq : y = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant64 * 2 ^ 60) := by
        simpa [exp64, mant64, he2047, he0_f] using hy_unfold
      change f128Exp y ≠ 0x7fff#15 at hNotSp
      rw [hy_eq] at hNotSp
      exact hNotSp (BitVec.eq_of_toNat_eq (by simpa using hfields.1))
    · by_cases he0 : exp64 = 0
      · by_cases hm0 : mant64 = 0
        · exfalso
          have hfields := pack128_fields d.msb 0 0 (by decide) (Nat.pow_pos (by omega))
          have hy_eq : y = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (0 * 2 ^ 112 + 0) := by
            simpa [exp64, mant64, he0, hm0] using hy_unfold
          change f128IsZero y = false at hNotZ
          unfold f128IsZero at hNotZ; rw [hy_eq] at hNotZ
          have h1 : f128Exp _ = 0#15 := BitVec.eq_of_toNat_eq (by simpa using hfields.1)
          have h2 : f128Mant _ = 0#112 := BitVec.eq_of_toNat_eq (by simpa using hfields.2)
          simp [h1, h2] at hNotZ
        · let k := Nat.log2 mant64
          have hk_lt : k < 52 := by
            by_cases hlt : k < 52
            · exact hlt
            · have h1 := Nat.log2_self_le hm0
              have h2 : 2 ^ 52 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              exact absurd (Nat.le_trans h2 h1) (Nat.not_le_of_gt hmant64_lt)
          let e128 := 15309 + k
          let m128 := (mant64 - 2 ^ k) * 2 ^ (112 - k)
          have he128_lt : e128 < 2 ^ 15 := by omega
          have hm128_lt : m128 < 2 ^ 112 := by
            have hlt : mant64 < 2 ^ (k + 1) := (Nat.log2_lt hm0).mp (by omega)
            have hsub_lt : mant64 - 2 ^ k < 2 ^ k := by
              have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            have h1 := Nat.mul_lt_mul_of_pos_right hsub_lt (Nat.pow_pos (a := 2) (n := 112 - k) (by omega))
            rw [← Nat.pow_add, show k + (112 - k) = 112 by omega] at h1
            exact h1
          have hfields := pack128_fields d.msb e128 m128 he128_lt hm128_lt
          have hy_eq : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128) := by
            have hm0_f : (mant64 == 0) = false := by simp [hm0]
            have hy' : f64ToF128 d = _ := hy_unfold
            simp only [exp64, mant64, he0, hm0_f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, k, e128, m128] at hy' ⊢
            exact hy'
          have hrawE : rawExp = e128 := by dsimp only [rawExp]; rw [hy_eq]; exact hfields.1
          have hrawS : rawSig = m128 := by dsimp only [rawSig]; rw [hy_eq]; exact hfields.2
          have hm128_add : 2 ^ 112 + m128 = mant64 * 2 ^ (112 - k) := by
            have hge := Nat.log2_self_le hm0
            dsimp only [m128]
            rw [Nat.sub_mul, ← Nat.pow_add, show k + (112 - k) = 112 by omega]
            have hle : 2 ^ 112 ≤ mant64 * 2 ^ (112 - k) := by
              have := Nat.mul_le_mul_right (2 ^ (112 - k)) hge
              rw [← Nat.pow_add, show k + (112 - k) = 112 by omega] at this; exact this
            exact Nat.add_sub_of_le hle
          let m64 := mant64 * 2 ^ (52 - k)
          let k64 := 1074 + (52 - k)
          have hm64_lo : 2 ^ 52 ≤ m64 := by
            have hge := Nat.log2_self_le hm0
            have := Nat.mul_le_mul_right (2 ^ (52 - k)) hge
            rw [← Nat.pow_add, show k + (52 - k) = 52 by omega] at this; exact this
          have hm64_hi : m64 < 2 ^ 53 := by
            have hlt : mant64 < 2 ^ (k + 1) := (Nat.log2_lt hm0).mp (by omega)
            have := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (a := 2) (n := 52 - k) (by omega))
            rw [← Nat.pow_add, show k + 1 + (52 - k) = 53 by omega] at this; exact this
          have hmnorm_eq : m_norm = m64 * 2 ^ 60 := by
            have hne0 : rawExp ≠ 0 := by omega
            dsimp only [m_norm]; simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hrawS, hm128_add]
            dsimp only [m64]; rw [Nat.mul_assoc, ← Nat.pow_add]; apply congrArg (mant64 * 2 ^ ·); omega
          have he2_eq : e2_2 = 24 - Int.ofNat k64 := by
            have hne0 : rawExp ≠ 0 := by omega
            have hm_raw_eq : m_raw = m_norm := by dsimp only [m_raw, m_norm]; simp [hne0]
            have hdiff0 : (e_raw - (e2_2 - 84)).toNat = 0 := by
              rw [hm_raw_eq] at hm_eq_raw
              have hpow1 : 2 ^ (e_raw - (e2_2 - 84)).toNat = 1 := by
                have h1 : m_norm * 1 = m_norm * 2 ^ (e_raw - (e2_2 - 84)).toNat := by
                  rw [Nat.mul_one]; exact hm_eq_raw
                have hm_pos : 0 < m_norm := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hm_lo
                exact (Nat.eq_of_mul_eq_mul_left hm_pos h1).symm
              by_cases hz : (e_raw - (e2_2 - 84)).toNat = 0
              · exact hz
              · have : 2 ≤ 2 ^ (e_raw - (e2_2 - 84)).toNat := by
                  have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ (e_raw - (e2_2 - 84)).toNat by omega); simpa using this
                omega
            have heraw_eq : e_raw = Int.ofNat e128 - 16383 - Int.ofNat 112 := by
              have he128_nz : e128 ≠ 0 := by omega
              dsimp only [e_raw]; rw [hrawE]; simp only [beq_false_of_ne he128_nz, Bool.false_eq_true, ↓reduceIte]
            simp only [Int.ofNat_eq_natCast] at heraw_eq he2_le_raw hdiff0 ⊢
            dsimp only [e128, k64] at heraw_eq ⊢; omega
          exact ⟨m64, k64, hm64_lo, hm64_hi, by omega, by omega, hmnorm_eq, he2_eq⟩
      · let e128 := exp64 + 15360
        let m128 := mant64 * 2 ^ 60
        have he128_lt : e128 < 2 ^ 15 := by omega
        have hm128_lt : m128 < 2 ^ 112 := by
          dsimp only [m128]
          have : 2 ^ 52 * 2 ^ 60 = 2 ^ 112 := by rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hmant64_lt (Nat.pow_pos (by omega))) this
        have hfields := pack128_fields d.msb e128 m128 he128_lt hm128_lt
        have hy_eq : f64ToF128 d = (if d.msb then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e128 * 2 ^ 112 + m128) := by
          have he0_f : (exp64 == 0) = false := by simp [he0]
          have he2047_f : (exp64 == 2047) = false := by simp [he2047]
          have hy' : f64ToF128 d = _ := hy_unfold
          simp only [exp64, mant64, he0_f, he2047_f, Bool.false_eq_true, ↓reduceIte, e128, m128] at hy' ⊢
          exact hy'
        have hrawE : rawExp = e128 := by dsimp only [rawExp]; rw [hy_eq]; exact hfields.1
        have hrawS : rawSig = m128 := by dsimp only [rawSig]; rw [hy_eq]; exact hfields.2
        let m64 := 2 ^ 52 + mant64
        have hm64_lo : 2 ^ 52 ≤ m64 := Nat.le_add_right _ _
        have hm64_hi : m64 < 2 ^ 53 := by
          have : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by rw [Nat.pow_succ, Nat.mul_two]
          rw [this]; exact Nat.add_lt_add_left hmant64_lt _
        have hmnorm_eq : m_norm = m64 * 2 ^ 60 := by
          have hne0 : rawExp ≠ 0 := by omega
          dsimp only [m_norm]; simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hrawS]
          dsimp only [m128, m64]; rw [Nat.add_mul, ← Nat.pow_add]
        have hdiff0 : (e_raw - (e2_2 - 84)).toNat = 0 := by
          have hne0 : rawExp ≠ 0 := by omega
          have hm_raw_eq : m_raw = m_norm := by dsimp only [m_raw, m_norm]; simp [hne0]
          rw [hm_raw_eq] at hm_eq_raw
          have hpow1 : 2 ^ (e_raw - (e2_2 - 84)).toNat = 1 := by
            have h1 : m_norm * 1 = m_norm * 2 ^ (e_raw - (e2_2 - 84)).toNat := by
              rw [Nat.mul_one]; exact hm_eq_raw
            have hm_pos : 0 < m_norm := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hm_lo
            exact (Nat.eq_of_mul_eq_mul_left hm_pos h1).symm
          by_cases hz : (e_raw - (e2_2 - 84)).toNat = 0
          · exact hz
          · have : 2 ≤ 2 ^ (e_raw - (e2_2 - 84)).toNat := by
              have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ (e_raw - (e2_2 - 84)).toNat by omega); simpa using this
            omega
        have heraw_eq : e_raw = Int.ofNat e128 - 16383 - Int.ofNat 112 := by
          have he128_nz : e128 ≠ 0 := by omega
          dsimp only [e_raw]; rw [hrawE]; simp only [beq_false_of_ne he128_nz, Bool.false_eq_true, ↓reduceIte]
        have he2_val : e2_2 = Int.ofNat exp64 - 1051 := by
          simp only [Int.ofNat_eq_natCast] at heraw_eq he2_le_raw hdiff0 ⊢
          dsimp only [e128] at heraw_eq; omega
        let k64 := 1075 - exp64
        have hk64_lo : 25 ≤ k64 := by
          simp only [Int.ofNat_eq_natCast] at he2_val he2_neg; dsimp only [k64]; omega
        have hk64_hi : k64 ≤ 1126 := by dsimp only [k64]; omega
        have he2_eq : e2_2 = 24 - Int.ofNat k64 := by
          simp only [Int.ofNat_eq_natCast] at he2_val ⊢; dsimp only [k64]; omega
        exact ⟨m64, k64, hm64_lo, hm64_hi, hk64_lo, hk64_hi, hmnorm_eq, he2_eq⟩
  rcases h64_unpack with ⟨m64, k64, hm64_lo, hm64_hi, hk64_lo, hk64_hi, hmnorm_eq, he2_eq⟩
  have hsteps_le : ((-e2_2).toNat + 8) / 9 ≤ 123 := by
    rw [he2_eq]; simp only [Int.ofNat_eq_natCast]; omega
  have hm_raw_pos : 1 ≤ m_raw := by
    by_cases hre0 : rawExp = 0
    · dsimp only [m_raw, m_norm] at hm_lo ⊢
      simp only [hre0, beq_self_eq_true, ↓reduceIte] at hm_lo ⊢
      cases h : rawSig with | zero => simp [h] at hm_lo | succ _ => omega
    · dsimp only [m_raw]; simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.pow_pos (by omega)) (Nat.le_add_right _ _)
  have hm_raw_hi : m_raw < 2 ^ 113 := by
    have hlt_s : rawSig < 2 ^ 112 := (f128Mant y).isLt
    by_cases hre0 : rawExp = 0
    · dsimp only [m_raw]; simp only [hre0, beq_self_eq_true, ↓reduceIte]
      exact Nat.lt_trans hlt_s (Nat.pow_lt_pow_right (by omega) (by omega))
    · dsimp only [m_raw]; simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte]
      rw [show 2 ^ 113 = 2 ^ 112 + 2 ^ 112 by rw [Nat.pow_succ, Nat.mul_two]]
      exact Nat.add_lt_add_left hlt_s _
  have he_raw_lo : -16494 ≤ e_raw := by
    dsimp only [e_raw]; by_cases hre0 : rawExp = 0
    · simp only [hre0, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
    · simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  have he_raw_hi : e_raw ≤ 16271 := by
    have hlt_e : rawExp < 32767 := by
      have h1 := (f128Exp y).isLt
      change f128Exp y ≠ 0x7fff#15 at hNotSp
      have hne : rawExp ≠ 32767 := fun h => hNotSp (BitVec.eq_of_toNat_eq h)
      omega
    dsimp only [e_raw]; by_cases hre0 : rawExp = 0
    · simp only [hre0, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
    · simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  have hnorm := normalizeDecimal_spec m_raw e_raw hm_raw_pos hm_raw_hi he_raw_lo he_raw_hi
  rw [hnorm_eq] at hnorm; dsimp only [] at hnorm
  rcases hnorm with ⟨hden_pos, hnum_lo, hnum_hi, hdyad_raw⟩
  have hdyad64_pos : exp10 ≥ 0 → m64 * den = num * 10 ^ exp10.toNat * 2 ^ k64 := by
    intro hx
    have hnx : ¬ (exp10 < 0) := by omega
    have hpow_m64 : m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat = m64 * 2 ^ 60 := by
      rw [← hm_eq_raw, hmnorm_eq]
    have hne_raw : e_raw - (e2_2 - 84) = e_raw + Int.ofNat k64 + 60 := by
      rw [he2_eq]; simp only [Int.ofNat_eq_natCast]; omega
    unfold DyadicEqDecimal at hdyad_raw
    simp only [hx, hnx, ↓reduceIte, Nat.mul_one] at hdyad_raw
    by_cases her : e_raw ≥ 0
    · simp only [her, ↓reduceIte, Nat.one_mul] at hdyad_raw
      have hdE_eq : (e_raw - (e2_2 - 84)).toNat = e_raw.toNat + k64 + 60 := by
        rw [hne_raw]; simp only [Int.ofNat_eq_natCast]; omega
      have hmr_eq : m_raw * 2 ^ e_raw.toNat * 2 ^ k64 = m64 := by
        have h1 : (m_raw * 2 ^ e_raw.toNat * 2 ^ k64) * 2 ^ 60 = m64 * 2 ^ 60 := by
          rw [← hpow_m64, hdE_eq, Nat.pow_add, Nat.pow_add]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
      rw [← hmr_eq]
      calc m_raw * 2 ^ e_raw.toNat * 2 ^ k64 * den = (m_raw * 2 ^ e_raw.toNat * den) * 2 ^ k64 := by ac_rfl
        _ = num * 10 ^ exp10.toNat * 2 ^ k64 := by rw [hdyad_raw]
    · simp only [her, ↓reduceIte] at hdyad_raw
      have h1 : (e_raw - (e2_2 - 84)).toNat + (-e_raw).toNat = k64 + 60 := by
        have hnn : 0 ≤ e_raw + Int.ofNat k64 + 60 := by rw [← hne_raw]; omega
        rw [hne_raw]; simp only [Int.ofNat_eq_natCast] at hnn ⊢; omega
      have hmr_eq : m_raw * 2 ^ k64 = m64 * 2 ^ (-e_raw).toNat := by
        have h2 : (m_raw * 2 ^ k64) * 2 ^ 60 = (m64 * 2 ^ (-e_raw).toNat) * 2 ^ 60 := by
          calc m_raw * 2 ^ k64 * 2 ^ 60 = m_raw * 2 ^ (k64 + 60) := by rw [Nat.pow_add, Nat.mul_assoc]
            _ = (m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat) * 2 ^ (-e_raw).toNat := by rw [← h1, Nat.pow_add, Nat.mul_assoc]
            _ = (m64 * 2 ^ 60) * 2 ^ (-e_raw).toNat := by rw [hpow_m64]
            _ = m64 * 2 ^ (-e_raw).toNat * 2 ^ 60 := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h2
      have h2 : (m64 * den) * 2 ^ (-e_raw).toNat = (num * 10 ^ exp10.toNat * 2 ^ k64) * 2 ^ (-e_raw).toNat := by
        calc m64 * den * 2 ^ (-e_raw).toNat = (m64 * 2 ^ (-e_raw).toNat) * den := by ac_rfl
          _ = (m_raw * 2 ^ k64) * den := by rw [← hmr_eq]
          _ = (m_raw * den) * 2 ^ k64 := by ac_rfl
          _ = (2 ^ (-e_raw).toNat * num * 10 ^ exp10.toNat) * 2 ^ k64 := by rw [hdyad_raw]
          _ = num * 10 ^ exp10.toNat * 2 ^ k64 * 2 ^ (-e_raw).toNat := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h2
  have hdyad64_neg : ¬ exp10 ≥ 0 → m64 * (den * 10 ^ (-exp10).toNat) = num * 2 ^ k64 := by
    intro hx
    have hlt : exp10 < 0 := by omega
    have hpow_m64 : m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat = m64 * 2 ^ 60 := by
      rw [← hm_eq_raw, hmnorm_eq]
    have hne_raw : e_raw - (e2_2 - 84) = e_raw + Int.ofNat k64 + 60 := by
      rw [he2_eq]; simp only [Int.ofNat_eq_natCast]; omega
    unfold DyadicEqDecimal at hdyad_raw
    simp only [hx, hlt, ↓reduceIte, Nat.mul_one] at hdyad_raw
    by_cases her : e_raw ≥ 0
    · simp only [her, ↓reduceIte, Nat.one_mul] at hdyad_raw
      have hdE_eq : (e_raw - (e2_2 - 84)).toNat = e_raw.toNat + k64 + 60 := by
        rw [hne_raw]; simp only [Int.ofNat_eq_natCast]; omega
      have hmr_eq : m_raw * 2 ^ e_raw.toNat * 2 ^ k64 = m64 := by
        have h1 : (m_raw * 2 ^ e_raw.toNat * 2 ^ k64) * 2 ^ 60 = m64 * 2 ^ 60 := by
          rw [← hpow_m64, hdE_eq, Nat.pow_add, Nat.pow_add]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
      rw [← hmr_eq]
      calc m_raw * 2 ^ e_raw.toNat * 2 ^ k64 * (den * 10 ^ (-exp10).toNat)
          = (m_raw * 2 ^ e_raw.toNat * den * 10 ^ (-exp10).toNat) * 2 ^ k64 := by ac_rfl
        _ = num * 2 ^ k64 := by rw [hdyad_raw]
    · simp only [her, ↓reduceIte] at hdyad_raw
      have h1 : (e_raw - (e2_2 - 84)).toNat + (-e_raw).toNat = k64 + 60 := by
        have hnn : 0 ≤ e_raw + Int.ofNat k64 + 60 := by rw [← hne_raw]; omega
        rw [hne_raw]; simp only [Int.ofNat_eq_natCast] at hnn ⊢; omega
      have hmr_eq : m_raw * 2 ^ k64 = m64 * 2 ^ (-e_raw).toNat := by
        have h2 : (m_raw * 2 ^ k64) * 2 ^ 60 = (m64 * 2 ^ (-e_raw).toNat) * 2 ^ 60 := by
          calc m_raw * 2 ^ k64 * 2 ^ 60 = m_raw * 2 ^ (k64 + 60) := by rw [Nat.pow_add, Nat.mul_assoc]
            _ = (m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat) * 2 ^ (-e_raw).toNat := by rw [← h1, Nat.pow_add, Nat.mul_assoc]
            _ = (m64 * 2 ^ 60) * 2 ^ (-e_raw).toNat := by rw [hpow_m64]
            _ = m64 * 2 ^ (-e_raw).toNat * 2 ^ 60 := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h2
      have h2 : (m64 * (den * 10 ^ (-exp10).toNat)) * 2 ^ (-e_raw).toNat = (num * 2 ^ k64) * 2 ^ (-e_raw).toNat := by
        calc m64 * (den * 10 ^ (-exp10).toNat) * 2 ^ (-e_raw).toNat
            = (m64 * 2 ^ (-e_raw).toNat) * (den * 10 ^ (-exp10).toNat) := by ac_rfl
          _ = (m_raw * 2 ^ k64) * (den * 10 ^ (-exp10).toNat) := by rw [← hmr_eq]
          _ = (m_raw * den * 10 ^ (-exp10).toNat) * 2 ^ k64 := by ac_rfl
          _ = (2 ^ (-e_raw).toNat * num) * 2 ^ k64 := by rw [hdyad_raw]
          _ = num * 2 ^ k64 * 2 ^ (-e_raw).toNat := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h2
  have hexp64_lo : (if exp10 ≥ 0 then 10 ^ exp10.toNat * 2 ^ k64 else 2 ^ k64) ≤
                   (if exp10 ≥ 0 then m64 else m64 * 10 ^ (-exp10).toNat) := by
    by_cases hx : exp10 ≥ 0 <;> simp only [hx, ↓reduceIte]
    · have h1 : 10 ^ exp10.toNat * 2 ^ k64 * den ≤ m64 * den := by
        rw [hdyad64_pos hx]
        calc 10 ^ exp10.toNat * 2 ^ k64 * den = den * (10 ^ exp10.toNat * 2 ^ k64) := by ac_rfl
          _ ≤ num * (10 ^ exp10.toNat * 2 ^ k64) := Nat.mul_le_mul_right _ hnum_lo
          _ = num * 10 ^ exp10.toNat * 2 ^ k64 := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h1 hden_pos
    · have h1 : 2 ^ k64 * den ≤ m64 * 10 ^ (-exp10).toNat * den := by
        have hrew : m64 * 10 ^ (-exp10).toNat * den = m64 * (den * 10 ^ (-exp10).toNat) := by ac_rfl
        rw [hrew, hdyad64_neg hx, Nat.mul_comm (2 ^ k64) den]; exact Nat.mul_le_mul_right _ hnum_lo
      exact Nat.le_of_mul_le_mul_right h1 hden_pos
  have hexp64_hi : (if exp10 + 1 ≥ 0 then m64 else m64 * 10 ^ (-(exp10 + 1)).toNat) <
                   (if exp10 + 1 ≥ 0 then 10 ^ (exp10 + 1).toNat * 2 ^ k64 else 2 ^ k64) := by
    by_cases hx : exp10 ≥ 0
    · have hx1 : exp10 + 1 ≥ 0 := by omega
      simp only [hx1, ↓reduceIte]
      have h1 : m64 * den < 10 ^ (exp10 + 1).toNat * 2 ^ k64 * den := by
        rw [hdyad64_pos hx, show (exp10 + 1).toNat = exp10.toNat + 1 by omega, Nat.pow_succ']
        calc num * 10 ^ exp10.toNat * 2 ^ k64 < (10 * den) * 10 ^ exp10.toNat * 2 ^ k64 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
          _ = 10 * 10 ^ exp10.toNat * 2 ^ k64 * den := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right h1
    · have hdn := hdyad64_neg hx
      by_cases hx1 : exp10 + 1 ≥ 0
      · have hexp_m1 : exp10 = -1 := by omega
        simp only [hexp_m1, show (-1 + 1 : Int) ≥ 0 by decide, ↓reduceIte,
          show (-1 + 1 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.one_mul]
        simp only [hexp_m1, show (-(-1 : Int)).toNat = 1 by decide, Nat.pow_one] at hdn
        have h1 : m64 * (10 * den) < 2 ^ k64 * (10 * den) := by
          have hrew : m64 * (10 * den) = m64 * (den * 10) := by ac_rfl
          rw [hrew, hdn]
          calc num * 2 ^ k64 < (10 * den) * 2 ^ k64 := Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.pow_pos (by omega))
            _ = 2 ^ k64 * (10 * den) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right h1
      · simp only [hx1, ↓reduceIte]
        have h10sp : 10 ^ (-exp10).toNat = 10 * 10 ^ (-(exp10 + 1)).toNat := by
          rw [show (-exp10).toNat = (-(exp10 + 1)).toNat + 1 by omega, Nat.pow_succ']
        have h1 : m64 * 10 ^ (-(exp10 + 1)).toNat * (10 * den) < 2 ^ k64 * (10 * den) := by
          have hrew : m64 * 10 ^ (-(exp10 + 1)).toNat * (10 * den) = m64 * (den * 10 ^ (-exp10).toNat) := by
            rw [h10sp]; ac_rfl
          rw [hrew, hdn]
          calc num * 2 ^ k64 < (10 * den) * 2 ^ k64 := Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.pow_pos (by omega))
            _ = 2 ^ k64 * (10 * den) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right h1
  have hgap_any_M : ∀ (M : Nat), M * den < 2 * num * 10 ^ (prec - 1) →
      125 * (2 * num * 10 ^ (prec - 1)) < (2 * num * 10 ^ (prec - 1) - M * den) * BASE ^ ((prec + 45) / 9) := by
    intro M hM_lt
    let scale := BASE ^ ((prec + 45) / 9)
    have hBase_ge : 10 ^ 45 ≤ scale := by
      dsimp only [scale]
      have h1 : BASE ^ 5 ≤ BASE ^ ((prec + 45) / 9) := Nat.pow_le_pow_right base_pos (by omega)
      have h2 : BASE ^ 5 = 10 ^ 45 := by decide
      omega
    let t : Int := exp10 - Int.ofNat prec + 1
    by_cases ht : t ≥ 0
    · have hx : exp10 ≥ 0 := by dsimp only [t] at ht; simp only [Int.ofNat_eq_natCast] at ht; omega
      have hdp := hdyad64_pos hx
      have hexp_sp : exp10.toNat = (prec - 1) + t.toNat := by dsimp only [t] at ht ⊢; simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
      have hrel : 2 * m64 * den = (2 * num * 10 ^ (prec - 1)) * (10 ^ t.toNat * 2 ^ k64) := by
        rw [hexp_sp, Nat.pow_add] at hdp
        calc 2 * m64 * den = 2 * (m64 * den) := Nat.mul_assoc _ _ _
          _ = 2 * (num * (10 ^ (prec - 1) * 10 ^ t.toNat) * 2 ^ k64) := by rw [hdp]
          _ = 2 * num * 10 ^ (prec - 1) * (10 ^ t.toNat * 2 ^ k64) := by ac_rfl
      have h2k : 2 ^ k64 = 2 * 2 ^ (k64 - 1) := by
        conv => lhs; rw [show k64 = (k64 - 1) + 1 by omega, Nat.pow_succ']
      have hM_mul : M * (10 ^ t.toNat * 2 ^ (k64 - 1)) < m64 := by
        have h1 := Nat.mul_lt_mul_of_pos_right hM_lt (Nat.mul_pos (Nat.pow_pos (a := 10) (n := t.toNat) (by omega)) (Nat.pow_pos (a := 2) (n := k64) (by omega)))
        rw [← hrel, h2k] at h1
        have h2 : M * den * (10 ^ t.toNat * (2 * 2 ^ (k64 - 1))) = M * (10 ^ t.toNat * 2 ^ (k64 - 1)) * (2 * den) := by ac_rfl
        have h3 : 2 * m64 * den = m64 * (2 * den) := by ac_rfl
        rw [h2, h3] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      have hdiff_ge : 1 ≤ m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1)) := by omega
      have h125_lt : 125 * m64 < (m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * scale := by
        have h53 : 125 * 2 ^ 53 < 10 ^ 45 := by decide
        have h1 : 125 * m64 < 125 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_left hm64_hi (by omega)
        have h2 : scale ≤ (m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * scale := Nat.le_mul_of_pos_left scale hdiff_ge
        omega
      have h1 := Nat.mul_lt_mul_of_pos_right h125_lt (Nat.mul_pos (by omega : 0 < 2) hden_pos)
      have hdiff_eq : (m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * (2 * den) =
          (2 * num * 10 ^ (prec - 1) - M * den) * (10 ^ t.toNat * 2 ^ k64) := by
        rw [Nat.sub_mul, Nat.sub_mul, h2k]
        have ha : m64 * (2 * den) = 2 * num * 10 ^ (prec - 1) * (10 ^ t.toNat * (2 * 2 ^ (k64 - 1))) := by
          rw [← h2k, ← hrel]; ac_rfl
        have hb : M * (10 ^ t.toNat * 2 ^ (k64 - 1)) * (2 * den) = M * den * (10 ^ t.toNat * (2 * 2 ^ (k64 - 1))) := by ac_rfl
        rw [ha, hb]
      have hL : 125 * m64 * (2 * den) = 125 * (2 * num * 10 ^ (prec - 1)) * (10 ^ t.toNat * 2 ^ k64) := by
        calc 125 * m64 * (2 * den) = 125 * (2 * m64 * den) := by ac_rfl
          _ = 125 * (2 * num * 10 ^ (prec - 1) * (10 ^ t.toNat * 2 ^ k64)) := by rw [hrel]
          _ = 125 * (2 * num * 10 ^ (prec - 1)) * (10 ^ t.toNat * 2 ^ k64) := by ac_rfl
      have hR : (m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * scale * (2 * den) =
          (2 * num * 10 ^ (prec - 1) - M * den) * scale * (10 ^ t.toNat * 2 ^ k64) := by
        calc (m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * scale * (2 * den)
            = ((m64 - M * (10 ^ t.toNat * 2 ^ (k64 - 1))) * (2 * den)) * scale := by ac_rfl
          _ = (2 * num * 10 ^ (prec - 1) - M * den) * (10 ^ t.toNat * 2 ^ k64) * scale := by rw [hdiff_eq]
          _ = (2 * num * 10 ^ (prec - 1) - M * den) * scale * (10 ^ t.toNat * 2 ^ k64) := by ac_rfl
      rw [hL, hR] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    · let u := (-t).toNat
      have hu_pos : 1 ≤ u := by dsimp only [u]; omega
      have hu_eq : Int.ofNat u = Int.ofNat prec - 1 - exp10 := by
        dsimp only [u, t] at ht ⊢; simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
      have hrel_u : m64 * 5 ^ u * 2 ^ (u + 1) * den = (2 * num * 10 ^ (prec - 1)) * 2 ^ k64 := by
        by_cases hx : exp10 ≥ 0
        · have hdp := hdyad64_pos hx
          have hadd : exp10.toNat + u = prec - 1 := by simp only [Int.ofNat_eq_natCast] at hu_eq; omega
          calc m64 * 5 ^ u * 2 ^ (u + 1) * den = (m64 * den) * (2 ^ u * 5 ^ u) * 2 := by rw [Nat.pow_succ]; ac_rfl
            _ = (num * 10 ^ exp10.toNat * 2 ^ k64) * 10 ^ u * 2 := by rw [hdp, ← Nat.mul_pow]
            _ = 2 * num * (10 ^ exp10.toNat * 10 ^ u) * 2 ^ k64 := by ac_rfl
            _ = 2 * num * 10 ^ (prec - 1) * 2 ^ k64 := by rw [← Nat.pow_add, hadd]
        · have hdn := hdyad64_neg hx
          have hsub : u = (prec - 1) + (-exp10).toNat := by simp only [Int.ofNat_eq_natCast] at hu_eq; omega
          rw [hsub, Nat.pow_add 5, show prec - 1 + (-exp10).toNat + 1 = (prec - 1) + (-exp10).toNat + 1 by omega,
              Nat.pow_succ 2, Nat.pow_add 2]
          calc m64 * (5 ^ (prec - 1) * 5 ^ (-exp10).toNat) * (2 ^ (prec - 1) * 2 ^ (-exp10).toNat * 2) * den
              = (m64 * (den * (2 ^ (-exp10).toNat * 5 ^ (-exp10).toNat))) * (2 ^ (prec - 1) * 5 ^ (prec - 1)) * 2 := by ac_rfl
            _ = (m64 * (den * 10 ^ (-exp10).toNat)) * 10 ^ (prec - 1) * 2 := by rw [← Nat.mul_pow, ← Nat.mul_pow]
            _ = (num * 2 ^ k64) * 10 ^ (prec - 1) * 2 := by rw [hdn]
            _ = 2 * num * 10 ^ (prec - 1) * 2 ^ k64 := by ac_rfl
      by_cases hku : u + 2 ≤ k64
      · let B := 2 ^ (k64 - u - 1)
        have h2k : 2 ^ k64 = 2 ^ (u + 1) * B := by
          dsimp only [B]; rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
        have hrel_B : m64 * 5 ^ u * den = (2 * num * 10 ^ (prec - 1)) * B := by
          have h1 : (m64 * 5 ^ u * den) * 2 ^ (u + 1) = (2 * num * 10 ^ (prec - 1) * B) * 2 ^ (u + 1) := by
            calc m64 * 5 ^ u * den * 2 ^ (u + 1) = m64 * 5 ^ u * 2 ^ (u + 1) * den := by ac_rfl
              _ = 2 * num * 10 ^ (prec - 1) * (2 ^ (u + 1) * B) := by rw [hrel_u, h2k]
              _ = 2 * num * 10 ^ (prec - 1) * B * 2 ^ (u + 1) := by ac_rfl
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
        have hMB_lt : M * B < m64 * 5 ^ u := by
          have h1 := Nat.mul_lt_mul_of_pos_right hM_lt (Nat.pow_pos (a := 2) (n := k64 - u - 1) (by omega))
          rw [← hrel_B] at h1
          exact Nat.lt_of_mul_lt_mul_right (by calc M * B * den = M * den * B := by ac_rfl
            _ < m64 * 5 ^ u * den := h1)
        have hgap := f64_midpoint_gap_neg m64 k64 prec u M exp10 hm64_lo hm64_hi hk64_lo hk64_hi
          hp1 hp17 hu_eq hu_pos hku hexp64_lo hexp64_hi (Nat.ne_of_gt hMB_lt)
        have hge_MB : m64 * 5 ^ u ≥ M * 2 ^ (k64 - u - 1) := Nat.le_of_lt hMB_lt
        simp only [hge_MB, ↓reduceIte] at hgap
        have h1 := Nat.mul_lt_mul_of_pos_right hgap hden_pos
        have hdiff_eq : (m64 * 5 ^ u - M * B) * den = (2 * num * 10 ^ (prec - 1) - M * den) * B := by
          rw [Nat.sub_mul, Nat.sub_mul, hrel_B]; congr 1; ac_rfl
        have hL : 125 * (m64 * 5 ^ u) * den = 125 * (2 * num * 10 ^ (prec - 1)) * B := by
          calc 125 * (m64 * 5 ^ u) * den = 125 * (m64 * 5 ^ u * den) := by ac_rfl
            _ = 125 * (2 * num * 10 ^ (prec - 1) * B) := by rw [hrel_B]
            _ = 125 * (2 * num * 10 ^ (prec - 1)) * B := by ac_rfl
        have hR : (m64 * 5 ^ u - M * B) * scale * den = (2 * num * 10 ^ (prec - 1) - M * den) * scale * B := by
          calc (m64 * 5 ^ u - M * B) * scale * den = ((m64 * 5 ^ u - M * B) * den) * scale := by ac_rfl
            _ = (2 * num * 10 ^ (prec - 1) - M * den) * B * scale := by rw [hdiff_eq]
            _ = (2 * num * 10 ^ (prec - 1) - M * den) * scale * B := by ac_rfl
        dsimp only [scale, B] at hL hR ⊢
        rw [hL, hR] at h1
        exact Nat.lt_of_mul_lt_mul_right h1
      · have h2u : 2 ^ (u + 1) = 2 ^ k64 * 2 ^ (u + 1 - k64) := by
          rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
        have hrel_int : (m64 * 5 ^ u * 2 ^ (u + 1 - k64)) * den = 2 * num * 10 ^ (prec - 1) := by
          have h1 : (m64 * 5 ^ u * 2 ^ (u + 1 - k64) * den) * 2 ^ k64 = (2 * num * 10 ^ (prec - 1)) * 2 ^ k64 := by
            rw [← hrel_u, h2u]; ac_rfl
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
        have hM_lt_N : M < m64 * 5 ^ u * 2 ^ (u + 1 - k64) := by
          rw [← hrel_int] at hM_lt; exact Nat.lt_of_mul_lt_mul_right hM_lt
        have hN_lt : m64 * 5 ^ u * 2 ^ (u + 1 - k64) < 2 * 10 ^ prec := by
          have h1 : (m64 * 5 ^ u * 2 ^ (u + 1 - k64)) * den < (2 * 10 ^ prec) * den := by
            rw [hrel_int]
            have h2 := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hnum_hi (by omega : 0 < 2)) (Nat.pow_pos (a := 10) (n := prec - 1) (by omega))
            have h3 : 2 * (10 * den) * 10 ^ (prec - 1) = 2 * 10 ^ prec * den := by
              have : 10 * 10 ^ (prec - 1) = 10 ^ prec := by
                conv => rhs; rw [show prec = (prec - 1) + 1 by omega, Nat.pow_succ']
              calc 2 * (10 * den) * 10 ^ (prec - 1) = 2 * (10 * 10 ^ (prec - 1)) * den := by ac_rfl
                _ = 2 * 10 ^ prec * den := by rw [this]
            exact Nat.lt_of_lt_of_eq h2 h3
          exact Nat.lt_of_mul_lt_mul_right h1
        have hdiff_ge : 1 ≤ m64 * 5 ^ u * 2 ^ (u + 1 - k64) - M := by omega
        have h125_lt : 125 * (m64 * 5 ^ u * 2 ^ (u + 1 - k64)) < (m64 * 5 ^ u * 2 ^ (u + 1 - k64) - M) * scale := by
          have h17 : 125 * (2 * 10 ^ prec) < 10 ^ 45 := by
            have : 10 ^ prec ≤ 10 ^ 17 := Nat.pow_le_pow_right (by omega) hp17
            have : 125 * (2 * 10 ^ 17) < 10 ^ 45 := by decide
            omega
          have h1 : 125 * (m64 * 5 ^ u * 2 ^ (u + 1 - k64)) < 125 * (2 * 10 ^ prec) :=
            Nat.mul_lt_mul_of_pos_left hN_lt (by omega)
          have h2 : scale ≤ (m64 * 5 ^ u * 2 ^ (u + 1 - k64) - M) * scale := Nat.le_mul_of_pos_left scale hdiff_ge
          omega
        have h1 := Nat.mul_lt_mul_of_pos_right h125_lt hden_pos
        have hdiff_eq : (m64 * 5 ^ u * 2 ^ (u + 1 - k64) - M) * den = 2 * num * 10 ^ (prec - 1) - M * den := by
          rw [Nat.sub_mul, hrel_int]
        calc 125 * (2 * num * 10 ^ (prec - 1)) = 125 * (m64 * 5 ^ u * 2 ^ (u + 1 - k64)) * den := by rw [← hrel_int, ← Nat.mul_assoc]
          _ < (m64 * 5 ^ u * 2 ^ (u + 1 - k64) - M) * scale * den := h1
          _ = (2 * num * 10 ^ (prec - 1) - M * den) * scale := by rw [← hdiff_eq]; ac_rfl
  constructor
  · intro hnum_gt
    have hM_lt : (2 * 10 ^ (prec - 1)) * den < 2 * num * 10 ^ (prec - 1) := by
      have := Nat.mul_lt_mul_of_pos_right hnum_gt (Nat.mul_pos (by omega : 0 < 2) (Nat.pow_pos (a := 10) (n := prec - 1) (by omega)))
      calc 2 * 10 ^ (prec - 1) * den = den * (2 * 10 ^ (prec - 1)) := Nat.mul_comm _ _
        _ < num * (2 * 10 ^ (prec - 1)) := this
        _ = 2 * num * 10 ^ (prec - 1) := by ac_rfl
    have h1 := hgap_any_M (2 * 10 ^ (prec - 1)) hM_lt
    have hdiff : 2 * num * 10 ^ (prec - 1) - 2 * 10 ^ (prec - 1) * den = (num - den) * (2 * 10 ^ (prec - 1)) := by
      rw [Nat.sub_mul]; congr 1 <;> ac_rfl
    rw [hdiff] at h1
    have h2 : (125 * num) * (2 * 10 ^ (prec - 1)) < ((num - den) * BASE ^ ((prec + 45) / 9)) * (2 * 10 ^ (prec - 1)) := by
      calc 125 * num * (2 * 10 ^ (prec - 1)) = 125 * (2 * num * 10 ^ (prec - 1)) := by ac_rfl
        _ < (num - den) * (2 * 10 ^ (prec - 1)) * BASE ^ ((prec + 45) / 9) := h1
        _ = (num - den) * BASE ^ ((prec + 45) / 9) * (2 * 10 ^ (prec - 1)) := by ac_rfl
    have h3 : 125 * num < (num - den) * BASE ^ ((prec + 45) / 9) :=
      Nat.lt_of_mul_lt_mul_right h2
    have h4 : ((-e2_2).toNat + 8) / 9 * num ≤ 125 * num := Nat.mul_le_mul_right num (by omega)
    exact Nat.lt_of_le_of_lt h4 h3
  · intro hr_gt
    let q := (num * 10 ^ (prec - 1)) / den
    let r := (num * 10 ^ (prec - 1)) % den
    have hdm : num * 10 ^ (prec - 1) = q * den + r := by
      dsimp only [q, r]; rw [Nat.mul_comm _ den]; exact (Nat.div_add_mod _ _).symm
    have hM_lt : (2 * q + 1) * den < 2 * num * 10 ^ (prec - 1) := by
      rw [Nat.mul_assoc, hdm, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc 2 q den]; omega
    have h1 := hgap_any_M (2 * q + 1) hM_lt
    have hdiff : 2 * num * 10 ^ (prec - 1) - (2 * q + 1) * den = 2 * r - den := by
      rw [Nat.mul_assoc, hdm, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc 2 q den]; omega
    rw [hdiff] at h1
    have hle_steps : 2 * (((-e2_2).toNat + 8) / 9) * num * 10 ^ (prec - 1) ≤ 125 * (2 * num * 10 ^ (prec - 1)) := by
      have h2 := Nat.mul_le_mul_right (2 * num * 10 ^ (prec - 1)) (show ((-e2_2).toNat + 8) / 9 ≤ 125 by omega)
      calc 2 * (((-e2_2).toNat + 8) / 9) * num * 10 ^ (prec - 1)
          = ((-e2_2).toNat + 8) / 9 * (2 * num * 10 ^ (prec - 1)) := by ac_rfl
        _ ≤ 125 * (2 * num * 10 ^ (prec - 1)) := h2
    exact Nat.lt_of_le_of_lt hle_steps h1

end

end VerifiedLibraries.Musl.Pure.FmtFp
