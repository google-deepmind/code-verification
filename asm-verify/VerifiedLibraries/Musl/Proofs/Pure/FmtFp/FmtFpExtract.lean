/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.F128Exact

/-!
# Exact Base-$10^9$ Extraction Proof for musl `fmt_fp`

Proves that for every finite nonzero `binary128` value `y`, musl `fmt_fp`'s
initial extraction phase (`f128FrexpNonneg` → doubling → `* 2^28` →
`fmtFpExtractAux` with 12-iteration fuel) extracts the exact 113-bit dyadic
significand `m_norm * 2^(e2_2 - 84)` into `≤ 11` base-$10^9$ limbs with zero
rounding error and nonzero head and tail limbs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

private theorem f128Pow2_28_eq : f128Pow2_28 = mkNormF128 1 28 := by decide
private theorem f128OneBillion_eq : f128OneBillion = mkNormF128 (5 ^ 9) 9 := by decide

private theorem log2_le_of_lt_pow2_ext {n k : Nat} (hn : n ≠ 0) (hlt : n < 2 ^ (k + 1)) :
    Nat.log2 n ≤ k :=
  Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr hlt)

/-- Exactness of `fmtFpExtractAux` starting from `mkNormF128 n (-s)` with `s ≤ 84` and `9 ∣ (84 - s)`. -/
private theorem fmtFpExtractAux_step_spec :
    ∀ (rem k n : Nat), rem = 10 - k → k ≤ 10 →
      0 < n →
      (k = 0 → n < 2 ^ 113) →
      (1 ≤ k → k ≤ 9 → n < BASE * 2 ^ (84 - 9 * k)) →
      (k = 10 → n < BASE) →
      let s := if k ≤ 9 then 84 - 9 * k else 0
      let ls := fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) (mkNormF128 n (-Int.ofNat s))
      ls ≠ [] ∧ ls.length ≤ 11 - k ∧ LimbsLtBase ls ∧
      (ls.getD 0 0#32).toNat = n / 2 ^ s ∧
      ls.getLastD 0#32 ≠ 0#32 ∧
      limbVal ls * BASE ^ (11 - k - ls.length) * 2 ^ s = n * BASE ^ (10 - k) := by
  intro rem
  induction rem with
  | zero =>
    intro k n hrem hk hn_pos _ _ h10
    have hk10 : k = 10 := by omega
    subst hk10
    have hn_lt : n < BASE := h10 rfl
    have hn_lt113 : n < 2 ^ 113 := Nat.lt_trans hn_lt (by decide)
    have hn_lt32 : n < 2 ^ 32 := Nat.lt_trans hn_lt (by decide)
    have hq_eq : f128ToUInt32 (mkNormF128 n (-Int.ofNat 0)) = BitVec.ofNat 32 n := by
      simpa using f128ToUInt32_mkNormF128 n 0 hn_lt113 (by omega) (by simpa using hn_lt32)
    have hsub_eq : f128SubSpecFn (mkNormF128 n (-Int.ofNat 0)) (f128OfUInt32 (BitVec.ofNat 32 n)) = 0#128 := by
      have h0 : mkNormF128 0 (-Int.ofNat 0) = 0#128 := by simp [mkNormF128]
      have h := f128SubSpecFn_intPart n 0 hn_lt113 (by omega) (by simpa using hn_lt32)
      rw [Nat.pow_zero, Nat.div_one, Nat.mod_one, h0] at h
      exact h
    have hmul0 : f128MulSpecFn 0#128 f128OneBillion = 0#128 := by decide
    have hcmp0 : (f128CmpLe 0#128 0#128 == 0#32) = true := by decide
    dsimp only
    simp only [show ¬ (10 ≤ 9) by omega, ↓reduceIte, show 12 - 10 = 2 by decide,
      fmtFpExtractAux, hq_eq, hsub_eq, hmul0, hcmp0]
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32]; exact hn_lt
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32]
    · intro h
      have h' : BitVec.ofNat 32 n = 0#32 := h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32] at this; simp at this; omega
    · simp [limbVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32]
  | succ rem ih =>
    intro k n hrem hk hn_pos h0 h19 _
    have hk9 : k ≤ 9 := by omega
    let s := 84 - 9 * k
    have hs_le : s ≤ 84 := by omega
    have hn_lt113 : n < 2 ^ 113 := by
      by_cases hk0 : k = 0
      · exact h0 hk0
      · have h1 := h19 (by omega) hk9
        have h2 : BASE * 2 ^ (84 - 9 * k) ≤ BASE * 2 ^ 75 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : BASE * 2 ^ 75 < 2 ^ 113 := by decide
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt h3))
    have hq_lt_base : n / 2 ^ s < BASE := by
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : n < 2 ^ 113 := h0 rfl
        have h2 : 2 ^ 113 < BASE * 2 ^ 84 := by decide
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_trans h1 h2)
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h19 (by omega) hk9)
    have hq_lt32 : n / 2 ^ s < 2 ^ 32 := Nat.lt_trans hq_lt_base (by decide)
    have hq_eq : f128ToUInt32 (mkNormF128 n (-Int.ofNat s)) = BitVec.ofNat 32 (n / 2 ^ s) :=
      f128ToUInt32_mkNormF128 n s hn_lt113 hs_le hq_lt32
    have hsub_eq : f128SubSpecFn (mkNormF128 n (-Int.ofNat s))
        (f128OfUInt32 (BitVec.ofNat 32 (n / 2 ^ s))) = mkNormF128 (n % 2 ^ s) (-Int.ofNat s) :=
      f128SubSpecFn_intPart n s hn_lt113 hs_le hq_lt32
    let r := n % 2 ^ s
    have hr_lt : r < 2 ^ s := Nat.mod_lt n (Nat.pow_pos (by omega))
    have hr_lt113 : r < 2 ^ 113 := Nat.lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hr5_lt : r * 5 ^ 9 < 2 ^ 113 := by
      have h1 : r * 5 ^ 9 < 2 ^ s * 5 ^ 9 := Nat.mul_lt_mul_of_pos_right hr_lt (by decide)
      have h2 : 2 ^ s * 5 ^ 9 ≤ 2 ^ 84 * 5 ^ 9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hs_le)
      have h3 : 2 ^ 84 * 5 ^ 9 < 2 ^ 113 := by decide
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt h3))
    have hmul_eq : f128MulSpecFn (mkNormF128 r (-Int.ofNat s)) f128OneBillion =
        mkNormF128 (r * 5 ^ 9) (-Int.ofNat s + 9) := by
      rw [f128OneBillion_eq]
      exact f128MulSpecFn_exact r (5 ^ 9) (-Int.ofNat s) 9 hr_lt113 (by decide) hr5_lt
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hr_nz => by have := log2_le_of_lt_pow2_ext hr_nz hr_lt113; simp only [Int.ofNat_eq_natCast]; omega)
        (fun _ => by decide) (fun _ => by decide)
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by have := log2_le_of_lt_pow2_ext hnz hr5_lt; simp only [Int.ofNat_eq_natCast]; omega)
    have hfuel : 12 - k = (12 - (k + 1)) + 1 := by omega
    dsimp only
    simp only [hk9, ↓reduceIte]
    change (let ls := fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - k) (mkNormF128 n (-Int.ofNat s)); _)
    rw [hfuel, fmtFpExtractAux]
    dsimp only
    rw [hq_eq, hsub_eq, hmul_eq]
    have hcmp_eq : (f128CmpLe (mkNormF128 (r * 5 ^ 9) (-Int.ofNat s + 9)) 0#128 == 0#32) = (r == 0) := by
      rw [f128CmpLe_mkNormF128_zero (r * 5 ^ 9) (-Int.ofNat s + 9) hr5_lt
        (fun _ => by simp only [Int.ofNat_eq_natCast]; omega)
        (fun hnz => by have := log2_le_of_lt_pow2_ext hnz hr5_lt; simp only [Int.ofNat_eq_natCast]; omega)]
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hnz : r * 5 ^ 9 ≠ 0 := Nat.mul_ne_zero hr0 (by decide)
        simp [beq_false_of_ne hr0, beq_false_of_ne hnz]
    rw [hcmp_eq]
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      have hdiv_exact : (n / 2 ^ s) * 2 ^ s = n := by
        have := Nat.div_add_mod n (2 ^ s); dsimp only [r] at hr0; rw [hr0, Nat.add_zero, Nat.mul_comm] at this; exact this
      have hq_pos : 0 < n / 2 ^ s := by
        by_cases h : n / 2 ^ s = 0
        · rw [h, Nat.zero_mul] at hdiv_exact; omega
        · exact Nat.pos_of_ne_zero h
      refine ⟨by simp, by simp; omega, ?_, ?_, ?_, ?_⟩
      · intro l hl; simp only [List.mem_singleton] at hl; subst hl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; exact hq_lt_base
      · simp only [List.getD_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; rfl
      · intro h
        have h' : BitVec.ofNat 32 (n / 2 ^ s) = 0#32 := h
        have := congrArg BitVec.toNat h'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32] at this
        have hz : n / 2 ^ s = 0 := by simpa using this
        exact Nat.ne_of_gt hq_pos hz
      · simp only [limbVal, List.length_singleton, List.length_nil, Nat.pow_zero, Nat.mul_one,
          Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]
        have hsub : 11 - k - 1 = 10 - k := by omega
        rw [hsub, Nat.mul_right_comm, hdiv_exact]
    · simp only [show (r == 0) = false by simp [hr0], Bool.false_eq_true, ↓reduceIte]
      by_cases hk8 : k ≤ 8
      · have hs_next : (-Int.ofNat s + 9) = -Int.ofNat (84 - 9 * (k + 1)) := by
          dsimp only [s]; simp only [Int.ofNat_eq_natCast]; omega
        rw [hs_next]
        have hr5_bd : r * 5 ^ 9 < BASE * 2 ^ (84 - 9 * (k + 1)) := by
          have hbase : BASE = 5 ^ 9 * 2 ^ 9 := by decide
          rw [hbase, Nat.mul_assoc, ← Nat.pow_add]
          have hEq : 9 + (84 - 9 * (k + 1)) = s := by omega
          rw [hEq, Nat.mul_comm (5 ^ 9)]
          exact Nat.mul_lt_mul_of_pos_right hr_lt (by decide)
        have hrec := ih (k + 1) (r * 5 ^ 9) (by omega) (by omega)
          (Nat.mul_pos (by omega) (by decide)) (fun h => by omega)
          (fun _ _ => hr5_bd) (fun h => by omega)
        simp only [show k + 1 ≤ 9 by omega, ↓reduceIte] at hrec
        rcases hrec with ⟨hne, hlen, hltb, _, hlast, hval⟩
        refine ⟨by simp, by simp only [List.length_cons]; omega, ?_, ?_, ?_, ?_⟩
        · intro l hl; simp only [List.mem_cons] at hl
          rcases hl with rfl | hl
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; exact hq_lt_base
          · exact hltb l hl
        · simp only [List.getD_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; rfl
        · cases hr_list : fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1))
            (mkNormF128 (r * 5 ^ 9) (-Int.ofNat (84 - 9 * (k + 1)))) with
          | nil => exact absurd hr_list hne
          | cons hd tl =>
            rw [hr_list] at hlast
            simpa [List.getLastD] using hlast
        · let rest := fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - (k + 1))
            (mkNormF128 (r * 5 ^ 9) (-Int.ofNat (84 - 9 * (k + 1))))
          have hlen' : rest.length ≤ 11 - (k + 1) := hlen
          change limbVal (BitVec.ofNat 32 (n / 2 ^ s) :: rest) * BASE ^ (11 - k - (BitVec.ofNat 32 (n / 2 ^ s) :: rest).length) * 2 ^ s = _
          rw [limbVal_cons, List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]
          have hsub1 : 11 - k - (rest.length + 1) = 11 - (k + 1) - rest.length := by omega
          rw [hsub1, Nat.add_mul, Nat.add_mul]
          have hterm1 : (n / 2 ^ s) * BASE ^ rest.length * BASE ^ (11 - (k + 1) - rest.length) * 2 ^ s =
              (n / 2 ^ s) * 2 ^ s * BASE ^ (10 - k) := by
            rw [Nat.mul_assoc (n / 2 ^ s), ← Nat.pow_add]
            have : rest.length + (11 - (k + 1) - rest.length) = 10 - k := by omega
            rw [this]; ac_rfl
          have hterm2 : limbVal rest * BASE ^ (11 - (k + 1) - rest.length) * 2 ^ s =
              r * BASE ^ (10 - k) := by
            have hs_sp : 2 ^ s = 2 ^ (84 - 9 * (k + 1)) * 2 ^ 9 := by rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
            rw [hs_sp, ← Nat.mul_assoc, hval]
            have h10k : 10 - k = (10 - (k + 1)) + 1 := by omega
            have hbase : BASE = 5 ^ 9 * 2 ^ 9 := by decide
            calc r * 5 ^ 9 * BASE ^ (10 - (k + 1)) * 2 ^ 9
                = r * (BASE ^ (10 - (k + 1)) * (5 ^ 9 * 2 ^ 9)) := by ac_rfl
              _ = r * (BASE ^ (10 - (k + 1)) * BASE) := by rw [← hbase]
              _ = r * BASE ^ (10 - (k + 1) + 1) := by rw [← Nat.pow_succ]
              _ = r * BASE ^ (10 - k) := by rw [← h10k]
          rw [hterm1, hterm2, ← Nat.add_mul]
          have hdm : (n / 2 ^ s) * 2 ^ s + r = n := by
            have := Nat.div_add_mod n (2 ^ s); rw [Nat.mul_comm] at this; exact this
          rw [hdm]
      · have hk9_eq : k = 9 := by omega
        subst hk9_eq
        have hr56_lt : r * 5 ^ 9 * 2 ^ 6 < BASE := by
          have : r < 8 := hr_lt
          have h1 : r * (5 ^ 9 * 2 ^ 6) < 8 * (5 ^ 9 * 2 ^ 6) := Nat.mul_lt_mul_of_pos_right this (by decide)
          have h2 : 8 * (5 ^ 9 * 2 ^ 6) = BASE := by decide
          omega
        have hsc := mkNormF128_scale_pow2 (r * 5 ^ 9) 6 6 (Nat.lt_trans hr56_lt (by decide))
        have hsc_e : (6 - Int.ofNat 6 : Int) = -Int.ofNat 0 := by decide
        rw [hsc_e] at hsc
        have he_eq : (-Int.ofNat s + 9 : Int) = 6 := by decide
        rw [he_eq, ← hsc]
        have hrec := ih 10 (r * 5 ^ 9 * 2 ^ 6) (by omega) (by omega)
          (Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) (by decide))
          (fun h => by omega) (fun _ h => by omega) (fun _ => hr56_lt)
        simp only [show ¬ (10 ≤ 9) by omega, ↓reduceIte] at hrec
        rcases hrec with ⟨hne, hlen, hltb, _, hlast, hval⟩
        rw [show (12 - (9 + 1) : Nat) = 12 - 10 from rfl]
        refine ⟨by simp, by rw [List.length_cons]; exact Nat.succ_le_succ hlen, ?_, ?_, ?_, ?_⟩
        · intro l hl; simp only [List.mem_cons] at hl
          rcases hl with rfl | hl
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; exact hq_lt_base
          · exact hltb l hl
        · simp only [List.getD_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]; rfl
        · cases hr_list : fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 10)
            (mkNormF128 (r * 5 ^ 9 * 2 ^ 6) (-Int.ofNat 0)) with
          | nil => exact absurd hr_list hne
          | cons hd tl =>
            rw [hr_list] at hlast
            simpa [List.getLastD] using hlast
        · let rest := fmtFpExtractAux f128SubSpecFn f128MulSpecFn (12 - 10)
            (mkNormF128 (r * 5 ^ 9 * 2 ^ 6) (-Int.ofNat 0))
          have hlen' : rest.length ≤ 1 := hlen
          have hval' : limbVal rest * BASE ^ (11 - 10 - rest.length) * 2 ^ 0 =
              r * 5 ^ 9 * 2 ^ 6 * BASE ^ (10 - 10) := hval
          change limbVal (BitVec.ofNat 32 (n / 2 ^ s) :: rest) * BASE ^ (11 - 9 - (BitVec.ofNat 32 (n / 2 ^ s) :: rest).length) * 2 ^ s = _
          rw [limbVal_cons, List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt32]
          have hrest1 : rest.length = 1 := by
            have : rest.length ≠ 0 := by intro h; exact hne (List.eq_nil_of_length_eq_zero h)
            omega
          have hval1 : limbVal rest = r * 5 ^ 9 * 2 ^ 6 := by
            simpa [hrest1] using hval'
          have hs3 : s = 3 := rfl
          rw [hrest1, hval1, hs3]
          simp only [show 11 - 9 - (1 + 1) = 0 from rfl, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
          rw [Nat.add_mul]
          have hdm : (n / 2 ^ 3) * 2 ^ 3 + r = n := by
            have := Nat.div_add_mod n (2 ^ 3); rw [Nat.mul_comm] at this; exact this
          have hbase : BASE = 5 ^ 9 * 2 ^ 6 * 2 ^ 3 := by decide
          calc ((n / 2 ^ 3) * BASE * 2 ^ 3 + r * 5 ^ 9 * 2 ^ 6 * 2 ^ 3)
              = ((n / 2 ^ 3) * 2 ^ 3 + r) * BASE := by
                rw [hbase, Nat.add_mul]; ac_rfl
            _ = n * BASE := by rw [hdm]

/-- Master extraction theorem for ALL finite nonzero `binary128` values `y`. -/
theorem fmtFp_extract_exact (y : BitVec 128)
    (hNotSpecial : f128Exp y ≠ 0x7fff#15)
    (hNotZero : f128IsZero y = false) :
    let yAbs := f128Abs y
    let (y1, e2_0) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let e2_1 := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let (y3, e2_2) := if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28) else (y2, e2_1)
    let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
    let rawExp := (f128Exp y).toNat
    let rawSig := (f128Mant y).toNat
    let (m_raw, e_raw) :=
      if rawExp == 0 then (rawSig, (1 - 16383 - Int.ofNat 112 : Int))
      else (2 ^ 112 + rawSig, Int.ofNat rawExp - 16383 - Int.ofNat 112)
    let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
    2 ^ 112 ≤ m_norm ∧ m_norm < 2 ^ 113 ∧
    e2_2 - 84 ≤ e_raw ∧
    m_norm = m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat ∧
    -16522 ≤ e2_2 ∧ e2_2 ≤ 16355 ∧
    limbs0 ≠ [] ∧ limbs0.length ≤ 11 ∧ LimbsLtBase limbs0 ∧
    2 ^ 28 ≤ (limbs0.getD 0 0#32).toNat ∧ (limbs0.getD 0 0#32).toNat < 2 ^ 29 ∧
    limbs0.getLastD 0#32 ≠ 0#32 ∧
    limbVal limbs0 * BASE ^ (11 - limbs0.length) * 2 ^ 84 = m_norm * BASE ^ 10 := by
  intro yAbs
  let rawExp := (f128Exp y).toNat
  let rawSig := (f128Mant y).toNat
  have hExp_lt : rawExp < 32767 := by
    have hlt : (f128Exp y).toNat < 32768 := (f128Exp y).isLt
    have hne : rawExp ≠ 32767 := fun h => hNotSpecial (BitVec.eq_of_toNat_eq h)
    omega
  have hMant_lt : rawSig < 2 ^ 112 := (f128Mant y).isLt
  have hAbs_exp : f128Exp yAbs = f128Exp y := f128Exp_abs y
  have hAbs_mant : f128Mant yAbs = f128Mant y := f128Mant_abs y
  have hAbs_nz : f128IsZero yAbs = false := by
    unfold f128IsZero; rw [hAbs_exp, hAbs_mant]; exact hNotZero
  let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
  have hm_norm_bounds : 2 ^ 112 ≤ m_norm ∧ m_norm < 2 ^ 113 := by
    dsimp only [m_norm]
    by_cases he0 : rawExp = 0
    · have hsig_nz : rawSig ≠ 0 := by
        intro h0
        unfold f128IsZero at hNotZero
        have h1 : f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
        have h2 : f128Mant y = 0#112 := BitVec.eq_of_toNat_eq h0
        simp [h1, h2] at hNotZero
      have hk_lt : Nat.log2 rawSig < 112 := by
        have := log2_le_of_lt_pow2_ext hsig_nz hMant_lt; omega
      simp only [he0, beq_self_eq_true, ↓reduceIte]
      constructor
      · have h1 := Nat.mul_le_mul_right (2 ^ (112 - Nat.log2 rawSig)) (Nat.log2_self_le hsig_nz)
        rw [← Nat.pow_add] at h1
        have : Nat.log2 rawSig + (112 - Nat.log2 rawSig) = 112 := by omega
        rwa [this] at h1
      · have h1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self : rawSig < 2 ^ (Nat.log2 rawSig + 1))
          (Nat.pow_pos (by omega) : 0 < 2 ^ (112 - Nat.log2 rawSig))
        rw [← Nat.pow_add] at h1
        have : Nat.log2 rawSig + 1 + (112 - Nat.log2 rawSig) = 113 := by omega
        rwa [this] at h1
    · simp only [show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
      have : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by rw [Nat.pow_succ, Nat.mul_two]
      omega
  have hlog_mnorm : Nat.log2 m_norm = 112 := by
    apply Nat.le_antisymm
    · exact log2_le_of_lt_pow2_ext (by omega) hm_norm_bounds.2
    · exact (Nat.le_log2 (by omega)).mpr hm_norm_bounds.1
  let e2_exact : Int :=
    if rawExp == 0 then -16381 - Int.ofNat (112 - Nat.log2 rawSig)
    else Int.ofNat rawExp - 16382
  have he2_bounds : -16493 ≤ e2_exact ∧ e2_exact ≤ 16384 := by
    dsimp only [e2_exact]
    by_cases he0 : rawExp = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte]; simp only [Int.ofNat_eq_natCast]; omega
    · simp only [show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
      simp only [Int.ofNat_eq_natCast]; omega
  have hfrexp : f128FrexpNonneg yAbs = (mkNormF128 m_norm (-113), BitVec.ofInt 32 e2_exact) := by
    unfold f128FrexpNonneg mkNormF128
    rw [hAbs_nz, hAbs_exp, hAbs_mant, hlog_mnorm]
    simp only [Bool.false_eq_true, ↓reduceIte, show (m_norm == 0) = false by simp; omega,
      show ((-113 : Int) + Int.ofNat 112 + 16383).toNat = 0x3ffe by decide,
      Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    by_cases he0 : rawExp = 0
    · have hexp0 : f128Exp y = 0#15 := BitVec.eq_of_toNat_eq he0
      simp only [hexp0, he0, beq_self_eq_true, ↓reduceIte, m_norm, e2_exact, rawSig]
    · have hexp_nz : (f128Exp y == 0#15) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; exact he0 (by change (f128Exp y).toNat = 0; rw [h]; rfl)
      simp only [hexp_nz, show (rawExp == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte,
        m_norm, e2_exact, rawExp, rawSig, Nat.add_sub_cancel_left]
  have hy2_eq : f128AddSpecFn (mkNormF128 m_norm (-113)) (mkNormF128 m_norm (-113)) =
      mkNormF128 m_norm (-112) := by
    have := f128AddSpecFn_double m_norm (-113) (by omega) hm_norm_bounds.2
      (by rw [hlog_mnorm]; decide) (by rw [hlog_mnorm]; decide)
    simpa using this
  have hcmp_nz : (f128CmpLe (mkNormF128 m_norm (-112)) 0#128 != 0#32) = true := by
    have h := f128CmpLe_mkNormF128_zero m_norm (-112) hm_norm_bounds.2
      (fun _ => by rw [hlog_mnorm]; decide) (fun _ => by rw [hlog_mnorm]; decide)
    have hne : (m_norm == 0) = false := by simp; omega
    rw [hne] at h
    simp [bne, h]
  have hy3_eq : f128MulSpecFn (mkNormF128 m_norm (-112)) f128Pow2_28 = mkNormF128 m_norm (-Int.ofNat 84) := by
    rw [f128Pow2_28_eq]
    have := f128MulSpecFn_exact m_norm 1 (-112) 28 hm_norm_bounds.2 (by decide)
      (by simpa using hm_norm_bounds.2)
      (fun _ => by rw [hlog_mnorm]; decide) (fun _ => by rw [hlog_mnorm]; decide)
      (fun _ => by decide) (fun _ => by decide)
      (fun _ => by simp only [Nat.mul_one, hlog_mnorm]; decide)
      (fun _ => by simp only [Nat.mul_one, hlog_mnorm]; decide)
    simpa using this
  have he2_toInt : (BitVec.ofInt 32 e2_exact).toInt = e2_exact := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hextr := fmtFpExtractAux_step_spec 10 0 m_norm rfl (by omega) (by omega)
    (fun _ => hm_norm_bounds.2) (fun h => by omega) (fun h => by omega)
  simp only [show (0 : Nat) ≤ 9 by decide, ↓reduceIte, Nat.mul_zero, Nat.sub_zero] at hextr
  dsimp only
  rw [hfrexp]
  dsimp only
  rw [hy2_eq, hcmp_nz]
  simp only [↓reduceIte, hy3_eq, he2_toInt]
  rcases hextr with ⟨hne, hlen, hltb, hhead, hlast, hval⟩
  refine ⟨hm_norm_bounds.1, hm_norm_bounds.2, ?_, ?_, by omega, by omega, hne, hlen, hltb, ?_, ?_, hlast, hval⟩
  · dsimp only [e2_exact, rawExp, rawSig]
    by_cases he0 : (f128Exp y).toNat = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte]; simp only [Int.ofNat_eq_natCast]; omega
    · simp only [show ((f128Exp y).toNat == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
      simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [m_norm, e2_exact, rawExp, rawSig]
    by_cases he0 : (f128Exp y).toNat = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte]
      have hd : (1 - 16383 - Int.ofNat 112 - (-16381 - Int.ofNat (112 - Nat.log2 (f128Mant y).toNat) - 1 - 28 - 84)).toNat =
          112 - Nat.log2 (f128Mant y).toNat := by simp only [Int.ofNat_eq_natCast]; omega
      rw [hd]
    · simp only [show ((f128Exp y).toNat == 0) = false by simp [he0], Bool.false_eq_true, ↓reduceIte]
      have h0 : (Int.ofNat (f128Exp y).toNat - 16383 - Int.ofNat 112 - (Int.ofNat (f128Exp y).toNat - 16382 - 1 - 28 - 84)).toNat = 0 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h0, Nat.pow_zero, Nat.mul_one]
  · rw [hhead]
    exact Nat.le_div_iff_mul_le (Nat.pow_pos (by omega) : 0 < 2 ^ 84) |>.mpr (by
      rw [← Nat.pow_add, show 28 + 84 = 112 from rfl]; exact hm_norm_bounds.1)
  · rw [hhead]
    exact Nat.div_lt_of_lt_mul (by
      rw [← Nat.pow_add, show 84 + 29 = 113 from rfl]; exact hm_norm_bounds.2)

end

end VerifiedLibraries.Musl.Pure.FmtFp
