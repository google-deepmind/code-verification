/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeWiden
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpShrExact
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpMusl
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9Shr
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpExtract
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpBody
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpRound
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpF64Sep

/-!
# End-to-End Musl `fmt_fp` ↔ IEEE-754 Decimal Formatting Bridge (`VerifiedLibraries.Musl.Pure.FmtFp`)

Connects stock musl's `%.*g` decimal formatting model (`fmtFpDecBytes`) to the pure
IEEE-754 decimal formatter (`fmtIeeeAtPrec`):

1. **`fmtFpDecBytes_g_f128_musl`** (re-exported via `FmtFpMusl`): unconditional
   musl-faithful characterization for ALL finite nonzero `y : BitVec 128` and `1 ≤ prec ≤ 36`.
2. **`fmtFpDecBytes_g_f128_of_sep`**: exact equality
   `fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 = fmtIeeeAtPrec y.toNat f128Fmt prec`
   for any `y : BitVec 128` and `1 ≤ prec ≤ 36` satisfying `F128MidpointSep y prec`
   (automatic on all special values, `±0`, `e2_2 ≥ 0`, exact midpoints/powers of 10,
   and all widened `binary32`/`binary64` values).
3. **`fmtFpDecBytes_g_f128_of_ge_zero`**: unconditional `binary128` equality whenever
   `y` is special, `±0`, or `e2_2 ≥ 0`.
4. **`fmtFpDecBytes_g_f64`**: 100% exact unconditional equality for ALL `d : BitVec 64` and `1 ≤ prec ≤ 17`.
5. **`fmtFpDecBytes_g_f32`**: 100% exact unconditional equality for ALL `s : BitVec 32` and `1 ≤ prec ≤ 9`.
6. **`fmtFpDecBytes_alt_f0_one`** and **`fmtFpDecBytes_no_nul`** (re-exported via `FmtFpModel`):
   exact `"%#.0f"` formatting of `1.0` (`"1."`) and NUL-freedom on decimal float conversions.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-- Helper for the truncated negative-shift case (`X < Y` under `F128MidpointSep`):
    proves `roundLimbVal V K2 prec e0 tieForceUp = roundDecimalDigits num den exp10 prec`. -/
private theorem round_eq_of_strict_trunc
    (V K2 prec num den X Y steps dCap : Nat) (e0 exp10 : Int) (tieForceUp : Bool)
    (hp1 : 1 ≤ prec) (hdCap_ge : prec + 37 ≤ 9 * (dCap - 1)) (hsteps_le : steps ≤ 1837)
    (hV_lo : 10 ^ K2 ≤ V) (hV_hi : V < 10 ^ (K2 + 1))
    (hden_pos : 0 < den) (hnum_lo : den ≤ num) (hnum_hi : num < 10 * den)
    (hX_pos : 0 < X) (hX_lt_Y : X < Y)
    (hY_ub : Y * BASE ^ (dCap - 1) ≤ X * BASE ^ (dCap - 1) + steps * Y)
    (hrat_XY : DecimalRatEq (V * Y) (10 ^ K2 * X) e0 num den exp10)
    (hnot_exact_half : ∀ M : Nat, 5 * M < 10 ^ (prec + 1) → 2 * num * 10 ^ (prec - 1) ≠ M * den)
    (hSep_ten : num > den → steps * num < (num - den) * BASE ^ (dCap - 1))
    (hSep_mid : let r := (num * 10 ^ (prec - 1)) % den
                2 * r > den → 2 * steps * num * 10 ^ (prec - 1) < (2 * r - den) * BASE ^ (dCap - 1)) :
    roundLimbVal V K2 prec e0 tieForceUp = roundDecimalDigits num den exp10 prec := by
  have hY_pos : 0 < Y := Nat.lt_trans hX_pos hX_lt_Y
  have hnum_gt_den : num > den := by
    by_cases hgt_nd : num > den
    · exact hgt_nd
    · exfalso
      have hnd_eq : num = den := by omega
      have h5M : 5 * (2 * 10 ^ (prec - 1)) < 10 ^ (prec + 1) := by
        have h1 : 5 * (2 * 10 ^ (prec - 1)) = 10 ^ prec := by
          rw [← Nat.mul_assoc, show 5 * 2 = 10 by rfl]
          conv => rhs; rw [show prec = (prec - 1) + 1 by omega, Nat.pow_succ']
        rw [h1]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      exact hnot_exact_half (2 * 10 ^ (prec - 1)) h5M (by rw [hnd_eq]; ac_rfl)
  have hten_gap : steps * num < (num - den) * BASE ^ (dCap - 1) := hSep_ten hnum_gt_den
  have he0_eq : e0 = exp10 := by
    have hdenY_lt : den * Y < num * X := by
      have h1 : den * (Y * BASE ^ (dCap - 1)) < num * (X * BASE ^ (dCap - 1)) := by
        have h2 : (num - den) * BASE ^ (dCap - 1) * Y > steps * num * Y :=
          Nat.mul_lt_mul_of_pos_right hten_gap hY_pos
        have h3 : num * (Y * BASE ^ (dCap - 1)) ≤ num * (X * BASE ^ (dCap - 1)) + num * (steps * Y) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left num hY_ub
        have h4 : (num - den) * BASE ^ (dCap - 1) * Y + den * (Y * BASE ^ (dCap - 1)) =
            num * (Y * BASE ^ (dCap - 1)) := by
          calc (num - den) * BASE ^ (dCap - 1) * Y + den * (Y * BASE ^ (dCap - 1))
              = ((num - den) + den) * (BASE ^ (dCap - 1) * Y) := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
            _ = num * (Y * BASE ^ (dCap - 1)) := by rw [Nat.sub_add_cancel (Nat.le_of_lt hnum_gt_den)]; ac_rfl
        have h5 : steps * num * Y = num * (steps * Y) := by ac_rfl
        omega
      have : (den * Y) * BASE ^ (dCap - 1) < (num * X) * BASE ^ (dCap - 1) := by
        calc den * Y * BASE ^ (dCap - 1) = den * (Y * BASE ^ (dCap - 1)) := by ac_rfl
          _ < num * (X * BASE ^ (dCap - 1)) := h1
          _ = num * X * BASE ^ (dCap - 1) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right this
    unfold DecimalRatEq at hrat_XY
    by_cases hge : e0 ≥ exp10
    · simp only [hge, ↓reduceIte, Nat.mul_one] at hrat_XY
      by_cases heq : e0 = exp10
      · exact heq
      · have hd_pos : 1 ≤ (e0 - exp10).toNat := by omega
        have h10_ge : 10 ≤ 10 ^ (e0 - exp10).toNat := by
          have := Nat.pow_le_pow_right (n := 10) (by omega) hd_pos; simpa using this
        have h1 : 10 ^ K2 * Y * den * 10 ≤ V * Y * 10 ^ (e0 - exp10).toNat * den := by
          have ha := Nat.mul_le_mul_right (Y * den) hV_lo
          have hb := Nat.mul_le_mul_left (V * Y * den) h10_ge
          calc 10 ^ K2 * Y * den * 10 = (10 ^ K2 * (Y * den)) * 10 := by ac_rfl
            _ ≤ (V * (Y * den)) * 10 := Nat.mul_le_mul_right 10 ha
            _ = V * Y * den * 10 := by ac_rfl
            _ ≤ V * Y * den * 10 ^ (e0 - exp10).toNat := hb
            _ = V * Y * 10 ^ (e0 - exp10).toNat * den := by ac_rfl
        have h2 : num * (10 ^ K2 * X) < 10 * den * (10 ^ K2 * Y) := by
          have h2a := Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.mul_pos (Nat.pow_pos (a := 10) (n := K2) (by omega)) hX_pos)
          have h2b := Nat.mul_le_mul_left (10 * den * 10 ^ K2) (Nat.le_of_lt hX_lt_Y)
          have h2c : 10 * den * (10 ^ K2 * X) = 10 * den * 10 ^ K2 * X := by ac_rfl
          have h2d : 10 * den * (10 ^ K2 * Y) = 10 * den * 10 ^ K2 * Y := by ac_rfl
          omega
        have h3 : 10 ^ K2 * Y * den * 10 = 10 * den * (10 ^ K2 * Y) := by ac_rfl
        have h4 : V * Y * den * 10 ^ (e0 - exp10).toNat = V * Y * 10 ^ (e0 - exp10).toNat * den := by ac_rfl
        omega
    · simp only [hge, ↓reduceIte, Nat.mul_one] at hrat_XY
      have hd_pos : 1 ≤ (exp10 - e0).toNat := by omega
      have h10_ge : 10 ≤ 10 ^ (exp10 - e0).toNat := by
        have := Nat.pow_le_pow_right (n := 10) (by omega) hd_pos; simpa using this
      have hV_hi' : V < 10 * 10 ^ K2 := by
        rw [Nat.pow_succ, Nat.mul_comm] at hV_hi; exact hV_hi
      have h1 : V * Y * den < 10 * 10 ^ K2 * (den * Y) := by
        have := Nat.mul_lt_mul_of_pos_right hV_hi' (Nat.mul_pos hY_pos hden_pos)
        calc V * Y * den = V * (Y * den) := Nat.mul_assoc _ _ _
          _ < 10 * 10 ^ K2 * (Y * den) := this
          _ = 10 * 10 ^ K2 * (den * Y) := by ac_rfl
      have h2 : 10 * 10 ^ K2 * (den * Y) < 10 * 10 ^ K2 * (num * X) :=
        Nat.mul_lt_mul_of_pos_left hdenY_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have h3 : 10 * 10 ^ K2 * (num * X) ≤ num * (10 ^ K2 * X) * 10 ^ (exp10 - e0).toNat := by
        have := Nat.mul_le_mul_left (num * 10 ^ K2 * X) h10_ge
        calc 10 * 10 ^ K2 * (num * X) = num * 10 ^ K2 * X * 10 := by ac_rfl
          _ ≤ num * 10 ^ K2 * X * 10 ^ (exp10 - e0).toNat := this
          _ = num * (10 ^ K2 * X) * 10 ^ (exp10 - e0).toNat := by ac_rfl
      omega
  have hcross_XY : V * den * Y = num * 10 ^ K2 * X := by
    unfold DecimalRatEq at hrat_XY
    simp only [he0_eq, ge_iff_le, Int.le_refl, ↓reduceIte, Int.sub_self,
      Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at hrat_XY
    calc V * den * Y = V * Y * den := by ac_rfl
      _ = num * (10 ^ K2 * X) := hrat_XY
      _ = num * 10 ^ K2 * X := by ac_rfl
  have hrd := roundDecimalDigits_spec num den exp10 prec hden_pos hnum_lo hnum_hi hp1
  rcases hrd with ⟨hlen_rd, hlt_rd, _, hbody_rd⟩
  let q := (num * 10 ^ (prec - 1)) / den
  let r := (num * 10 ^ (prec - 1)) % den
  have hdm : num * 10 ^ (prec - 1) = q * den + r := by
    dsimp only [q, r]; rw [Nat.mul_comm _ den]; exact (Nat.div_add_mod _ _).symm
  have hr_lt : r < den := Nat.mod_lt _ hden_pos
  have hq_lo : 10 ^ (prec - 1) ≤ q := by
    dsimp only [q]; rw [Nat.le_div_iff_mul_le hden_pos, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hnum_lo
  have hq_hi : q < 10 ^ prec := by
    dsimp only [q]; rw [Nat.div_lt_iff_lt_mul hden_pos]
    have h1 := Nat.mul_lt_mul_of_pos_right hnum_hi (Nat.pow_pos (a := 10) (n := prec - 1) (by omega))
    have h2 : 10 * den * 10 ^ (prec - 1) = 10 ^ prec * den := by
      cases prec with | zero => omega | succ p' => rw [Nat.pow_succ']; ac_rfl
    omega
  have hr_not_mid : 2 * r ≠ den := by
    intro hmid
    have h5M : 5 * (2 * q + 1) < 10 ^ (prec + 1) := by
      have h1 : 2 * q + 1 < 2 * 10 ^ prec := by omega
      have h2 : 5 * (2 * q + 1) < 5 * (2 * 10 ^ prec) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3 : 5 * (2 * 10 ^ prec) = 10 ^ (prec + 1) := by
        rw [← Nat.mul_assoc, show 5 * 2 = 10 by rfl, Nat.pow_succ']
      omega
    have hnum_M : 2 * num * 10 ^ (prec - 1) = (2 * q + 1) * den := by
      rw [Nat.mul_assoc, hdm, Nat.mul_add, hmid, Nat.add_mul, Nat.one_mul]; ac_rfl
    exact hnot_exact_half (2 * q + 1) h5M hnum_M
  have hsteps_tiny : 2 * steps * num * 10 ^ (prec - 1) < den * BASE ^ (dCap - 1) := by
    have hBase_ge : 10 ^ (prec + 37) ≤ BASE ^ (dCap - 1) := by
      have h1 : BASE ^ (dCap - 1) = 10 ^ (9 * (dCap - 1)) := by rw [Nat.pow_mul]; rfl
      rw [h1]; exact Nat.pow_le_pow_right (by omega) hdCap_ge
    have h1 : 2 * steps * num * 10 ^ (prec - 1) < 2 * 1838 * (10 * den) * 10 ^ (prec - 1) := by
      have ha : 2 * steps < 2 * 1838 := by omega
      have hb := Nat.mul_lt_mul_of_lt_of_lt ha hnum_hi
      exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))
    have h2 : 2 * 1838 * (10 * den) * 10 ^ (prec - 1) = 3676 * den * 10 ^ prec := by
      have : 10 * 10 ^ (prec - 1) = 10 ^ prec := by
        conv => rhs; rw [show prec = (prec - 1) + 1 by omega, Nat.pow_succ']
      calc 2 * 1838 * (10 * den) * 10 ^ (prec - 1) = 3676 * den * (10 * 10 ^ (prec - 1)) := by
              rw [show 2 * 1838 = 3676 by rfl]; ac_rfl
        _ = 3676 * den * 10 ^ prec := by rw [this]
    have h3 : 3676 * 10 ^ prec ≤ 10 ^ (prec + 37) := by
      have : 10 ^ (prec + 37) = 10 ^ 37 * 10 ^ prec := by rw [Nat.pow_add, Nat.mul_comm]
      rw [this]
      have h37 : 3676 ≤ 10 ^ 37 :=
        Nat.le_trans (by decide : 3676 ≤ 10 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul_right _ h37
    have h4 : 3676 * den * 10 ^ prec ≤ den * BASE ^ (dCap - 1) := by
      calc 3676 * den * 10 ^ prec = den * (3676 * 10 ^ prec) := by ac_rfl
        _ ≤ den * 10 ^ (prec + 37) := Nat.mul_le_mul_left den h3
        _ ≤ den * BASE ^ (dCap - 1) := Nat.mul_le_mul_left den hBase_ge
    omega
  by_cases hgt_r : 2 * r > den
  · have hmid_gap : 2 * steps * num * 10 ^ (prec - 1) < (2 * r - den) * BASE ^ (dCap - 1) := hSep_mid hgt_r
    have hlo_int : (2 * (q + 1) - 1) * 10 ^ K2 < 2 * V * 10 ^ (prec - 1) := by
      suffices h : (2 * (q + 1) - 1) * 10 ^ K2 * (den * Y * BASE ^ (dCap - 1)) <
          2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1)) from
        Nat.lt_of_mul_lt_mul_right h
      have hlhs : 2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1)) =
          (2 * num * 10 ^ (prec - 1)) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by
        calc 2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1))
            = 2 * (V * den * Y) * 10 ^ (prec - 1) * BASE ^ (dCap - 1) := by ac_rfl
          _ = 2 * (num * 10 ^ K2 * X) * 10 ^ (prec - 1) * BASE ^ (dCap - 1) := by rw [hcross_XY]
          _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by ac_rfl
      rw [hlhs]
      have h1 : (2 * num * 10 ^ (prec - 1)) * (Y * BASE ^ (dCap - 1)) ≤
          (2 * num * 10 ^ (prec - 1)) * (X * BASE ^ (dCap - 1)) +
          (2 * steps * num * 10 ^ (prec - 1)) * Y := by
        have := Nat.mul_le_mul_left (2 * num * 10 ^ (prec - 1)) hY_ub
        rw [Nat.mul_add] at this
        have hrew : 2 * num * 10 ^ (prec - 1) * (steps * Y) = 2 * steps * num * 10 ^ (prec - 1) * Y := by ac_rfl
        omega
      have h2 : (2 * q + 1) * den * BASE ^ (dCap - 1) + (2 * r - den) * BASE ^ (dCap - 1) =
          (2 * num * 10 ^ (prec - 1)) * BASE ^ (dCap - 1) := by
        rw [← Nat.add_mul]; apply congrArg (· * BASE ^ (dCap - 1))
        rw [Nat.mul_assoc, hdm, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc 2 q den]; omega
      have h3 : (2 * q + 1) * den * (Y * BASE ^ (dCap - 1)) + (2 * r - den) * BASE ^ (dCap - 1) * Y =
          (2 * num * 10 ^ (prec - 1)) * (Y * BASE ^ (dCap - 1)) := by
        calc (2 * q + 1) * den * (Y * BASE ^ (dCap - 1)) + (2 * r - den) * BASE ^ (dCap - 1) * Y
            = ((2 * q + 1) * den * BASE ^ (dCap - 1) + (2 * r - den) * BASE ^ (dCap - 1)) * Y := by
              conv => rhs; rw [Nat.add_mul]
              congr 1; ac_rfl
          _ = (2 * num * 10 ^ (prec - 1)) * BASE ^ (dCap - 1) * Y := by rw [h2]
          _ = (2 * num * 10 ^ (prec - 1)) * (Y * BASE ^ (dCap - 1)) := by ac_rfl
      have h4 : (2 * steps * num * 10 ^ (prec - 1)) * Y < (2 * r - den) * BASE ^ (dCap - 1) * Y :=
        Nat.mul_lt_mul_of_pos_right hmid_gap hY_pos
      have h5 : (2 * q + 1) * den * (Y * BASE ^ (dCap - 1)) <
          (2 * num * 10 ^ (prec - 1)) * (X * BASE ^ (dCap - 1)) := by omega
      have h6 := Nat.mul_lt_mul_of_pos_right h5 (Nat.pow_pos (a := 10) (n := K2) (by omega))
      have hq1 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
      rw [hq1]
      calc (2 * q + 1) * 10 ^ K2 * (den * Y * BASE ^ (dCap - 1))
          = (2 * q + 1) * den * (Y * BASE ^ (dCap - 1)) * 10 ^ K2 := by ac_rfl
        _ < 2 * num * 10 ^ (prec - 1) * (X * BASE ^ (dCap - 1)) * 10 ^ K2 := h6
        _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by ac_rfl
    have hhi_int : 2 * V * 10 ^ (prec - 1) < (2 * (q + 1) + 1) * 10 ^ K2 := by
      suffices h : 2 * V * 10 ^ (prec - 1) * (den * Y) <
          (2 * (q + 1) + 1) * 10 ^ K2 * (den * Y) from
        Nat.lt_of_mul_lt_mul_right h
      have hlhs : 2 * V * 10 ^ (prec - 1) * (den * Y) =
          (2 * num * 10 ^ (prec - 1)) * 10 ^ K2 * X := by
        calc 2 * V * 10 ^ (prec - 1) * (den * Y)
            = 2 * (V * den * Y) * 10 ^ (prec - 1) := by ac_rfl
          _ = 2 * (num * 10 ^ K2 * X) * 10 ^ (prec - 1) := by rw [hcross_XY]
          _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * X := by ac_rfl
      rw [hlhs]
      have h1 : 2 * num * 10 ^ (prec - 1) < (2 * (q + 1) + 1) * den := by
        rw [Nat.mul_assoc, hdm, Nat.mul_add, Nat.mul_add 2 q 1, Nat.add_mul, Nat.add_mul,
            Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc 2 q den]; omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (Nat.pow_pos (a := 10) (n := K2) (by omega)) hX_pos)
      have h3 := Nat.mul_le_mul_left ((2 * (q + 1) + 1) * den * 10 ^ K2) (Nat.le_of_lt hX_lt_Y)
      calc 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * X = 2 * num * 10 ^ (prec - 1) * (10 ^ K2 * X) := by ac_rfl
        _ < (2 * (q + 1) + 1) * den * (10 ^ K2 * X) := h2
        _ = (2 * (q + 1) + 1) * den * 10 ^ K2 * X := by ac_rfl
        _ ≤ (2 * (q + 1) + 1) * den * 10 ^ K2 * Y := h3
        _ = (2 * (q + 1) + 1) * 10 ^ K2 * (den * Y) := by ac_rfl
    rw [he0_eq, roundLimbVal_of_strict_interval _ K2 prec (q + 1) exp10 tieForceUp
      hp1 hV_hi (by omega) (by omega) hlo_int hhi_int]
    have hru_t : (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = true := by
      simp [hgt_r]
    change (if q + (if (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = true then 1 else 0) < 10 ^ prec
            then decDigitsVal (roundDecimalDigits num den exp10 prec).1 = q + (if (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = true then 1 else 0) ∧ (roundDecimalDigits num den exp10 prec).2 = exp10
            else (roundDecimalDigits num den exp10 prec).1 = 1 :: List.replicate (prec - 1) 0 ∧ decDigitsVal (roundDecimalDigits num den exp10 prec).1 = 10 ^ (prec - 1) ∧ (roundDecimalDigits num den exp10 prec).2 = exp10 + 1) at hbody_rd
    simp only [hru_t, ↓reduceIte] at hbody_rd
    by_cases hco : q + 1 = 10 ^ prec
    · simp only [hco, beq_self_eq_true, ↓reduceIte]
      have hnl : ¬ (q + 1 < 10 ^ prec) := by omega
      simp only [hnl, ↓reduceIte] at hbody_rd
      exact Prod.ext hbody_rd.1.symm hbody_rd.2.2.symm
    · have hlt' : q + 1 < 10 ^ prec := by omega
      simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte]
      simp only [hlt', ↓reduceIte] at hbody_rd
      have hu := natToDecDigitsFixed_unique _ hlt_rd
      rw [hlen_rd, hbody_rd.1] at hu
      exact Prod.ext hu hbody_rd.2.symm
  · have hlo_int : (2 * q - 1) * 10 ^ K2 < 2 * V * 10 ^ (prec - 1) := by
      suffices h : (2 * q - 1) * 10 ^ K2 * (den * Y * BASE ^ (dCap - 1)) <
          2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1)) from
        Nat.lt_of_mul_lt_mul_right h
      have hlhs : 2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1)) =
          (2 * num * 10 ^ (prec - 1)) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by
        calc 2 * V * 10 ^ (prec - 1) * (den * Y * BASE ^ (dCap - 1))
            = 2 * (V * den * Y) * 10 ^ (prec - 1) * BASE ^ (dCap - 1) := by ac_rfl
          _ = 2 * (num * 10 ^ K2 * X) * 10 ^ (prec - 1) * BASE ^ (dCap - 1) := by rw [hcross_XY]
          _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by ac_rfl
      rw [hlhs]
      have h1 : (2 * num * 10 ^ (prec - 1)) * (Y * BASE ^ (dCap - 1)) ≤
          (2 * num * 10 ^ (prec - 1)) * (X * BASE ^ (dCap - 1)) +
          (2 * steps * num * 10 ^ (prec - 1)) * Y := by
        have := Nat.mul_le_mul_left (2 * num * 10 ^ (prec - 1)) hY_ub
        rw [Nat.mul_add] at this
        have hrew : 2 * num * 10 ^ (prec - 1) * (steps * Y) = 2 * steps * num * 10 ^ (prec - 1) * Y := by ac_rfl
        omega
      have h2 : (2 * q - 1) * den + den ≤ 2 * num * 10 ^ (prec - 1) := by
        have hq_pos : 1 ≤ q := Nat.le_trans (Nat.pow_pos (by omega)) hq_lo
        rw [Nat.mul_assoc, hdm, Nat.mul_add]
        have : (2 * q - 1) * den + den = 2 * (q * den) := by
          have : (2 * q - 1) + 1 = 2 * q := by omega
          calc (2 * q - 1) * den + den = ((2 * q - 1) + 1) * den := by rw [Nat.add_mul, Nat.one_mul]
            _ = 2 * (q * den) := by rw [this, Nat.mul_assoc]
        omega
      have h3 : (2 * q - 1) * den * (Y * BASE ^ (dCap - 1)) + den * BASE ^ (dCap - 1) * Y ≤
          (2 * num * 10 ^ (prec - 1)) * (Y * BASE ^ (dCap - 1)) := by
        have := Nat.mul_le_mul_right (Y * BASE ^ (dCap - 1)) h2
        rw [Nat.add_mul] at this
        have hrew : den * (Y * BASE ^ (dCap - 1)) = den * BASE ^ (dCap - 1) * Y := by ac_rfl
        omega
      have h4 : (2 * steps * num * 10 ^ (prec - 1)) * Y < den * BASE ^ (dCap - 1) * Y :=
        Nat.mul_lt_mul_of_pos_right hsteps_tiny hY_pos
      have h5 : (2 * q - 1) * den * (Y * BASE ^ (dCap - 1)) <
          (2 * num * 10 ^ (prec - 1)) * (X * BASE ^ (dCap - 1)) := by omega
      have h6 := Nat.mul_lt_mul_of_pos_right h5 (Nat.pow_pos (a := 10) (n := K2) (by omega))
      calc (2 * q - 1) * 10 ^ K2 * (den * Y * BASE ^ (dCap - 1))
          = (2 * q - 1) * den * (Y * BASE ^ (dCap - 1)) * 10 ^ K2 := by ac_rfl
        _ < 2 * num * 10 ^ (prec - 1) * (X * BASE ^ (dCap - 1)) * 10 ^ K2 := h6
        _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * (X * BASE ^ (dCap - 1)) := by ac_rfl
    have hhi_int : 2 * V * 10 ^ (prec - 1) < (2 * q + 1) * 10 ^ K2 := by
      suffices h : 2 * V * 10 ^ (prec - 1) * (den * Y) <
          (2 * q + 1) * 10 ^ K2 * (den * Y) from
        Nat.lt_of_mul_lt_mul_right h
      have hlhs : 2 * V * 10 ^ (prec - 1) * (den * Y) =
          (2 * num * 10 ^ (prec - 1)) * 10 ^ K2 * X := by
        calc 2 * V * 10 ^ (prec - 1) * (den * Y)
            = 2 * (V * den * Y) * 10 ^ (prec - 1) := by ac_rfl
          _ = 2 * (num * 10 ^ K2 * X) * 10 ^ (prec - 1) := by rw [hcross_XY]
          _ = 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * X := by ac_rfl
      rw [hlhs]
      have h1 : 2 * num * 10 ^ (prec - 1) < (2 * q + 1) * den := by
        rw [Nat.mul_assoc, hdm, Nat.mul_add, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc 2 q den]; omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos (Nat.pow_pos (a := 10) (n := K2) (by omega)) hX_pos)
      have h3 := Nat.mul_le_mul_left ((2 * q + 1) * den * 10 ^ K2) (Nat.le_of_lt hX_lt_Y)
      calc 2 * num * 10 ^ (prec - 1) * 10 ^ K2 * X = 2 * num * 10 ^ (prec - 1) * (10 ^ K2 * X) := by ac_rfl
        _ < (2 * q + 1) * den * (10 ^ K2 * X) := h2
        _ = (2 * q + 1) * den * 10 ^ K2 * X := by ac_rfl
        _ ≤ (2 * q + 1) * den * 10 ^ K2 * Y := h3
        _ = (2 * q + 1) * 10 ^ K2 * (den * Y) := by ac_rfl
    rw [he0_eq, roundLimbVal_of_strict_interval _ K2 prec q exp10 tieForceUp
      hp1 hV_hi hq_lo (Nat.le_of_lt hq_hi) hlo_int hhi_int]
    have hru_f : (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = false := by
      simp [show ¬ (2 * r > den) by omega, hr_not_mid]
    change (if q + (if (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = true then 1 else 0) < 10 ^ prec
            then decDigitsVal (roundDecimalDigits num den exp10 prec).1 = q + (if (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) = true then 1 else 0) ∧ (roundDecimalDigits num den exp10 prec).2 = exp10
            else (roundDecimalDigits num den exp10 prec).1 = 1 :: List.replicate (prec - 1) 0 ∧ decDigitsVal (roundDecimalDigits num den exp10 prec).1 = 10 ^ (prec - 1) ∧ (roundDecimalDigits num den exp10 prec).2 = exp10 + 1) at hbody_rd
    simp only [hru_f, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hq_hi] at hbody_rd
    simp only [beq_false_of_ne (Nat.ne_of_lt hq_hi), Bool.false_eq_true, ↓reduceIte]
    have hu := natToDecDigitsFixed_unique _ hlt_rd
    rw [hlen_rd, hbody_rd.1] at hu
    exact Prod.ext hu hbody_rd.2.symm

/-- Master `f128` exactness bridge under `F128MidpointSep y prec` (`1 ≤ prec ≤ 36`). -/
theorem fmtFpDecBytes_g_f128_of_sep (y : BitVec 128) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp36 : prec ≤ 36)
    (hSep : F128MidpointSep y prec) :
    fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 = fmtIeeeAtPrec y.toNat f128Fmt prec := by
  by_cases hSp : f128Exp y = 0x7fff#15
  · exact fmtFpDecBytes_g_special y prec hSp
  · by_cases hZ : f128IsZero y = true
    · exact fmtFpDecBytes_g_zero y prec hZ hp1 hp36
    · have hNZ : f128IsZero y = false := by cases h : f128IsZero y <;> simp [h] at hZ ⊢
      have hsign_eq : (((y.toNat >>> (1 + f128Fmt.expBits + f128Fmt.sigBits - 1)) &&& 1) != 0) = f128Sign y :=
        (f128Sign_eq y).symm
      have hexp_eq : ((y.toNat >>> f128Fmt.sigBits) &&& ((1 <<< f128Fmt.expBits) - 1)) = (f128Exp y).toNat :=
        (f128Exp_toNat y).symm
      have hmant_eq : (y.toNat &&& ((1 <<< f128Fmt.sigBits) - 1)) = (f128Mant y).toNat :=
        (f128Mant_toNat y).symm
      let rawExp := (f128Exp y).toNat
      let rawSig := (f128Mant y).toNat
      have hExp_ne : rawExp ≠ 32767 := fun h => hSp (BitVec.eq_of_toNat_eq h)
      have hNotBoth0 : ¬ (rawExp = 0 ∧ rawSig = 0) := by
        intro ⟨h1, h2⟩
        unfold f128IsZero at hNZ
        have he0 : f128Exp y = 0#15 := BitVec.eq_of_toNat_eq h1
        have hm0 : f128Mant y = 0#112 := BitVec.eq_of_toNat_eq h2
        simp [he0, hm0] at hNZ
      have hfmt_rhs : fmtIeeeAtPrec y.toNat f128Fmt prec =
          let (m_raw, e_raw) :=
            if rawExp == 0 then (rawSig, (1 - 16383 - Int.ofNat 112 : Int))
            else (2 ^ 112 + rawSig, Int.ofNat rawExp - 16383 - Int.ofNat 112)
          let (num, den, exp10) := normalizeDecimal m_raw e_raw
          let (ds, adjE) := roundDecimalDigits num den exp10 prec
          formatG (f128Sign y) ds adjE prec := by
        rw [fmtIeeeAtPrec_eq_of_unpack y.toNat f128Fmt prec (f128Sign y) rawExp rawSig hsign_eq hexp_eq hmant_eq]
        have hnz_b : ((rawExp == 0) && (rawSig == 0)) = false := by
          by_cases h1 : rawExp = 0
          · have h2 : rawSig ≠ 0 := fun h => hNotBoth0 ⟨h1, h⟩
            simp [h1, beq_false_of_ne h2]
          · simp [beq_false_of_ne h1]
        have hmax_ne : (rawExp == 1 <<< 15 - 1) = false := beq_false_of_ne hExp_ne
        simp only [hnz_b, Bool.false_eq_true, ↓reduceIte, fmtDyadic, f128Fmt, hmax_ne]
        have hor : (1 <<< 112) ||| rawSig = 2 ^ 112 + rawSig := nat_or_pow2_112 rawSig (f128Mant y).isLt
        by_cases h0 : rawExp = 0
        · simp [h0]
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, hor]
      rw [hfmt_rhs]
      have hmusl := fmtFpDecBytes_g_f128_musl y prec hSp hNZ hp1 hp36
      have hext := fmtFp_extract_exact y hSp hNZ
      unfold F128MidpointSep at hSep
      dsimp only [] at hmusl hext hSep ⊢
      generalize f128FrexpNonneg (f128Abs y) = p at hmusl hext hSep
      rcases p with ⟨y1, e2_0⟩
      dsimp only [] at hmusl hext hSep
      let y2 := f128AddSpecFn y1 y1
      let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
      let dCap : Nat := (prec + 45) / 9 + 1
      let y3 := (if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28) else (y2, e2_1)).1
      let e2_2 := (if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28) else (y2, e2_1)).2
      let rIdx : Nat := if e2_2 ≥ 0 then 1728 else 0
      let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
      let aIdx1 := (if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)).1
      let limbs1 := (if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0 else (rIdx, limbs0)).2
      let aIdx2 := (if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)).1
      let limbs2 := (if e2_2 < 0 then shrLoop false rIdx dCap (-e2_2).toNat aIdx1 limbs1 else (aIdx1, limbs1)).2
      let m_raw := if rawExp == 0 then rawSig else 2 ^ 112 + rawSig
      let e_raw : Int := if rawExp == 0 then (1 - 16383 - Int.ofNat 112 : Int) else Int.ofNat rawExp - 16383 - Int.ofNat 112
      let m_norm := if rawExp == 0 then rawSig * 2 ^ (112 - Nat.log2 rawSig) else 2 ^ 112 + rawSig
      have hraw_eq : (if rawExp == 0 then (rawSig, (1 - 16383 - Int.ofNat 112 : Int))
                      else (2 ^ 112 + rawSig, Int.ofNat rawExp - 16383 - Int.ofNat 112)) = (m_raw, e_raw) := by
        dsimp only [m_raw, e_raw]; split <;> rfl
      have he2_eq_if : (if f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1) = e2_2 := by
        dsimp only [e2_2]; split <;> rfl
      rw [hraw_eq] at hext hSep ⊢
      dsimp only [] at hext hSep ⊢
      rcases hext with ⟨hm_lo, hm_hi, he2_le_raw, hm_eq_raw, he2_lo, he2_hi, hne0, hlen0_le, hlt0, hhd0_ge, hhd0_lt, hlast0, hval0⟩
      rcases hmusl with ⟨l2, rest2, tieForceUp, hl2_cons, hlt2, hl2_pos, htie_exact, hbytes_eq⟩
      change 2 ^ 112 ≤ m_norm at hm_lo
      change m_norm < 2 ^ 113 at hm_hi
      change e2_2 - 84 ≤ e_raw at he2_le_raw
      change m_norm = m_raw * 2 ^ (e_raw - (e2_2 - 84)).toNat at hm_eq_raw
      change -16522 ≤ e2_2 at he2_lo
      change e2_2 ≤ 16355 at he2_hi
      change limbs0 ≠ [] at hne0
      change limbs0.length ≤ 11 at hlen0_le
      change LimbsLtBase limbs0 at hlt0
      change 2 ^ 28 ≤ (limbs0.getD 0 0#32).toNat at hhd0_ge
      change (limbs0.getD 0 0#32).toNat < 2 ^ 29 at hhd0_lt
      change limbs0.getLastD 0#32 ≠ 0#32 at hlast0
      change limbVal limbs0 * BASE ^ (11 - limbs0.length) * 2 ^ 84 = m_norm * BASE ^ 10 at hval0
      change limbs2 = l2 :: rest2 at hl2_cons
      change limbs2.getLastD 0#32 ≠ 0#32 → tieForceUp = false at htie_exact
      rw [hbytes_eq]
      let K2 := 9 * rest2.length + floorLog10Limb l2.toNat
      let e0 := fmtFpCalcE aIdx2 rIdx (l2 :: rest2)
      rcases hnorm_eq : normalizeDecimal m_raw e_raw with ⟨num, den, exp10⟩
      rw [hnorm_eq] at hSep
      dsimp only [] at hSep ⊢
      have hm_raw_pos : 1 ≤ m_raw := by
        dsimp only [m_raw]; split
        · rename_i h0; have : rawExp = 0 := by simpa using h0
          have : rawSig ≠ 0 := fun hz => hNotBoth0 ⟨this, hz⟩
          omega
        · exact Nat.le_trans (Nat.pow_pos (by omega)) (Nat.le_add_right _ _)
      have hm_raw_hi : m_raw < 2 ^ 113 := by
        have hlt_s : rawSig < 2 ^ 112 := (f128Mant y).isLt
        dsimp only [m_raw]; split
        · exact Nat.lt_trans hlt_s (Nat.pow_lt_pow_right (by omega) (by omega))
        · rw [show 2 ^ 113 = 2 ^ 112 + 2 ^ 112 by rw [Nat.pow_succ, Nat.mul_two]]
          exact Nat.add_lt_add_left hlt_s _
      have he_raw_lo : -16494 ≤ e_raw := by
        dsimp only [e_raw]; by_cases hre0 : rawExp = 0
        · simp only [hre0, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
        · simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
      have he_raw_hi : e_raw ≤ 16271 := by
        have hlt_e : rawExp < 32767 := by have := (f128Exp y).isLt; omega
        dsimp only [e_raw]; by_cases hre0 : rawExp = 0
        · simp only [hre0, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
        · simp only [beq_false_of_ne hre0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
      have hnorm := normalizeDecimal_spec m_raw e_raw hm_raw_pos hm_raw_hi he_raw_lo he_raw_hi
      rw [hnorm_eq] at hnorm; dsimp only [] at hnorm
      rcases hnorm with ⟨hden_pos, hnum_lo, hnum_hi, hdyad_norm⟩
      have hdyad_mnorm : DyadicEqDecimal m_norm (e2_2 - 84) num den exp10 :=
        dyadicEqDecimal_shift_m_norm m_raw m_norm num den e_raw e2_2 exp10 he2_le_raw hm_eq_raw hdyad_norm
      have hbd2 := limbsToDecDigits_bounds l2 rest2 hlt2 hl2_pos
      dsimp only [] at hbd2
      have hK2_eq := fmtFpCalcE_add_K rIdx aIdx2 l2 rest2
      dsimp only [] at hK2_eq
      have hhd0_pos : 0 < (limbs0.head hne0).toNat := by
        rw [head_eq_getD_zero limbs0 hne0]
        exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hhd0_ge
      suffices hround_eq : roundLimbVal (limbVal (l2 :: rest2)) K2 prec e0 tieForceUp =
          roundDecimalDigits num den exp10 prec by
        change formatG (f128Sign y) (roundLimbVal (limbVal (l2 :: rest2)) K2 prec e0 tieForceUp).1
            (roundLimbVal (limbVal (l2 :: rest2)) K2 prec e0 tieForceUp).2 prec =
          formatG (f128Sign y) (roundDecimalDigits num den exp10 prec).1
            (roundDecimalDigits num den exp10 prec).2 prec
        rw [hround_eq]
      have hval0_red : limbVal limbs0 * 2 ^ 84 = m_norm * BASE ^ (limbs0.length - 1) := by
        have hlen0_pos : 1 ≤ limbs0.length := length_pos_of_ne limbs0 hne0
        have h10 : BASE ^ 10 = BASE ^ (limbs0.length - 1) * BASE ^ (11 - limbs0.length) := by
          rw [← Nat.pow_add]; apply congrArg (BASE ^ ·); omega
        have h1 : (limbVal limbs0 * 2 ^ 84) * BASE ^ (11 - limbs0.length) =
            (m_norm * BASE ^ (limbs0.length - 1)) * BASE ^ (11 - limbs0.length) := by
          calc (limbVal limbs0 * 2 ^ 84) * BASE ^ (11 - limbs0.length)
              = limbVal limbs0 * BASE ^ (11 - limbs0.length) * 2 ^ 84 := by ac_rfl
            _ = m_norm * BASE ^ 10 := hval0
            _ = (m_norm * BASE ^ (limbs0.length - 1)) * BASE ^ (11 - limbs0.length) := by rw [h10, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_right (base_pow_pos _) h1
      by_cases hgt : e2_2 > 0
      · have hge : e2_2 ≥ 0 := by omega
        have hnlt : ¬ (e2_2 < 0) := by omega
        have hr1728 : rIdx = 1728 := by simp [rIdx, hge]
        have ha_ok : (e2_2.toNat + 28) / 29 ≤ 1728 := by omega
        have hshl := shlLoop_spec e2_2.toNat 1728 limbs0 hlt0 ha_ok hne0 hhd0_pos
        have hlast2 : limbs2.getLastD 0#32 ≠ 0#32 := by
          have : limbs2 = (shlLoop e2_2.toNat 1728 limbs0).2 := by simp [limbs2, limbs1, hgt, hnlt, hr1728]
          rw [this]; exact shlLoop_last_ne_zero e2_2.toNat 1728 limbs0 hlt0 ha_ok hne0 hhd0_pos hlast0
        have htf_f : tieForceUp = false := htie_exact hlast2
        have ha2_eq : aIdx2 = (shlLoop e2_2.toNat 1728 limbs0).1 := by simp [aIdx2, aIdx1, hgt, hnlt, hr1728]
        have hl2_eq : limbs2 = (shlLoop e2_2.toNat 1728 limbs0).2 := by simp [limbs2, limbs1, hgt, hnlt, hr1728]
        have hlen_le : aIdx2 + (l2 :: rest2).length ≤ 1728 + limbs0.length := by
          rw [← hl2_cons, ha2_eq, hl2_eq]; exact hshl.2.1
        have hshl_val : limbVal (l2 :: rest2) * BASE ^ (1728 + limbs0.length - (aIdx2 + (l2 :: rest2).length)) =
            limbVal limbs0 * 2 ^ e2_2.toNat := by
          rw [← hl2_cons, ha2_eq, hl2_eq]; exact hshl.2.2.2.2
        have hdyad2 : DyadicEqDecimal m_norm (e2_2 - 84) (limbVal (l2 :: rest2)) (10 ^ K2) e0 := by
          apply dyadicEqDecimal_of_limb_exact m_norm (limbVal (l2 :: rest2)) K2 0 e2_2.toNat
            (1728 + limbs0.length - (aIdx2 + (l2 :: rest2).length)) (limbs0.length - 1) e2_2 e0
          · simp only [Int.ofNat_eq_natCast]; omega
          · have hlen0_p : 1 ≤ limbs0.length := length_pos_of_ne limbs0 hne0
            dsimp only [K2, e0] at hK2_eq ⊢; rw [hr1728] at hK2_eq ⊢
            simp only [Int.ofNat_eq_natCast] at hK2_eq ⊢; omega
          · calc limbVal (l2 :: rest2) * BASE ^ (1728 + limbs0.length - (aIdx2 + (l2 :: rest2).length)) * 2 ^ (84 + 0)
                = (limbVal limbs0 * 2 ^ e2_2.toNat) * 2 ^ 84 := by rw [hshl_val, Nat.add_zero]
              _ = (limbVal limbs0 * 2 ^ 84) * 2 ^ e2_2.toNat := by ac_rfl
              _ = m_norm * BASE ^ (limbs0.length - 1) * 2 ^ e2_2.toNat := by rw [hval0_red]
        have hrat : DecimalRatEq (limbVal (l2 :: rest2)) (10 ^ K2) e0 num den exp10 :=
          dyadicEqDecimal_to_ratEq (by simp) hdyad2 hdyad_mnorm
        rw [htf_f]
        exact roundLimbVal_eq_roundDecimalDigits_exact _ K2 prec num den e0 exp10 hp1 hbd2.1 hbd2.2 hden_pos hnum_lo hnum_hi hrat
      · by_cases hlt_e : e2_2 < 0
        · have hnge : ¬ (e2_2 ≥ 0) := by omega
          have hr0 : rIdx = 0 := by simp [rIdx, hnge]
          have ha1_0 : aIdx1 = 0 := by simp [aIdx1, hgt, hr0]
          have hl1_0 : limbs1 = limbs0 := by simp [limbs1, hgt]
          have hdCap2 : 2 ≤ dCap := by dsimp only [dCap]; omega
          let negE2 := (-e2_2).toNat
          have hnegE2_pos : 1 ≤ negE2 := by dsimp only [negE2]; omega
          have hshr := shrLoop_nonF_spec 0 dCap hdCap2 negE2 0 limbs0 hlt0 hne0 hhd0_pos
          have htail := shrLoop_nonF_exact_tail negE2 0 dCap 0 limbs0 hdCap2 hlt0 hne0 hhd0_pos hlast0
          have ha2_eq : aIdx2 = (shrLoop false 0 dCap negE2 0 limbs0).1 := by
            simp [aIdx2, hlt_e, hr0, ha1_0, hl1_0, negE2]
          have hl2_eq : limbs2 = (shrLoop false 0 dCap negE2 0 limbs0).2 := by
            simp [limbs2, hlt_e, hr0, ha1_0, hl1_0, negE2]
          let steps := (negE2 + 8) / 9
          let zTot := limbs0.length + steps
          have hE_le : aIdx2 + (l2 :: rest2).length ≤ zTot := by
            rw [← hl2_cons, ha2_eq, hl2_eq]; simpa [zTot] using hshr.2.1
          let E := zTot - (aIdx2 + (l2 :: rest2).length)
          let X := limbVal (l2 :: rest2) * BASE ^ E * 2 ^ negE2
          let Y := limbVal limbs0 * BASE ^ steps
          have hX_le_Y : X ≤ Y := by
            dsimp only [X, Y, E, zTot]
            rw [← hl2_cons, ha2_eq, hl2_eq]; simpa using hshr.2.2.2.2.1
          have hY_ub : Y * BASE ^ (dCap - 1) ≤ X * BASE ^ (dCap - 1) + steps * Y := by
            dsimp only [X, Y, E, zTot]
            rw [← hl2_cons, ha2_eq, hl2_eq]; simpa using hshr.2.2.2.2.2
          have hX_pos : 0 < X := by
            have hV_pos : 0 < limbVal (l2 :: rest2) := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hbd2.1
            exact Nat.mul_pos (Nat.mul_pos hV_pos (base_pow_pos E)) (Nat.pow_pos (by omega))
          by_cases hXY_eq : X = Y
          · have hlast2 : limbs2.getLastD 0#32 ≠ 0#32 := by
              rw [hl2_eq]
              apply htail.1
              dsimp only [X, Y, E, zTot] at hXY_eq
              rw [← hl2_cons, ha2_eq, hl2_eq] at hXY_eq
              simpa using hXY_eq
            have htf_f : tieForceUp = false := htie_exact hlast2
            have hdyad2 : DyadicEqDecimal m_norm (e2_2 - 84) (limbVal (l2 :: rest2)) (10 ^ K2) e0 := by
              apply dyadicEqDecimal_of_limb_exact m_norm (limbVal (l2 :: rest2)) K2 negE2 0 E (limbs0.length - 1 + steps) e2_2 e0
              · dsimp only [negE2]; simp only [Int.ofNat_eq_natCast]; omega
              · have hlen0_p : 1 ≤ limbs0.length := length_pos_of_ne limbs0 hne0
                dsimp only [K2, e0] at hK2_eq ⊢; rw [hr0] at hK2_eq ⊢
                dsimp only [E, zTot]; simp only [Int.ofNat_eq_natCast] at hK2_eq ⊢; omega
              · rw [Nat.pow_zero, Nat.mul_one, Nat.pow_add, Nat.pow_add]
                calc limbVal (l2 :: rest2) * BASE ^ E * (2 ^ 84 * 2 ^ negE2)
                    = X * 2 ^ 84 := by dsimp only [X]; rw [Nat.mul_comm (2 ^ 84) (2 ^ negE2), ← Nat.mul_assoc]
                  _ = Y * 2 ^ 84 := by rw [hXY_eq]
                  _ = (limbVal limbs0 * 2 ^ 84) * BASE ^ steps := by
                        dsimp only [Y]; rw [Nat.mul_assoc, Nat.mul_comm (BASE ^ steps) (2 ^ 84), ← Nat.mul_assoc]
                  _ = m_norm * (BASE ^ (limbs0.length - 1) * BASE ^ steps) := by rw [hval0_red, Nat.mul_assoc]
            have hrat : DecimalRatEq (limbVal (l2 :: rest2)) (10 ^ K2) e0 num den exp10 :=
              dyadicEqDecimal_to_ratEq (by simp) hdyad2 hdyad_mnorm
            rw [htf_f]
            exact roundLimbVal_eq_roundDecimalDigits_exact _ K2 prec num den e0 exp10 hp1 hbd2.1 hbd2.2 hden_pos hnum_lo hnum_hi hrat
          · have hX_lt_Y : X < Y := by omega
            have hSep' := hSep hSp hNZ (by rw [he2_eq_if]; exact hlt_e)
            rw [he2_eq_if] at hSep'
            rcases hSep' with ⟨hSep_ten, hSep_mid⟩
            have hdCap_sub : dCap - 1 = (prec + 45) / 9 := by dsimp only [dCap]; omega
            have hdyad_XY : DyadicEqDecimal m_norm (e2_2 - 84) (limbVal (l2 :: rest2) * Y) (10 ^ K2 * X) e0 := by
              have hlen0_p : 1 ≤ limbs0.length := length_pos_of_ne limbs0 hne0
              have hKe0 : Int.ofNat K2 - e0 = 9 * (Int.ofNat (limbs0.length - 1 + steps) - Int.ofNat E) := by
                dsimp only [K2, e0] at hK2_eq ⊢; rw [hr0] at hK2_eq ⊢
                dsimp only [E, zTot]; simp only [Int.ofNat_eq_natCast] at hK2_eq ⊢; omega
              have hBpow : ∀ n, BASE ^ n = 10 ^ (9 * n) := fun n => by rw [Nat.pow_mul]; rfl
              have hmul_XY : (limbVal (l2 :: rest2) * Y) * 10 ^ (9 * E) * 2 ^ (84 + negE2) =
                  m_norm * 10 ^ (9 * (limbs0.length - 1 + steps)) * X := by
                rw [← hBpow E, ← hBpow (limbs0.length - 1 + steps), Nat.pow_add, Nat.pow_add]
                calc limbVal (l2 :: rest2) * Y * BASE ^ E * (2 ^ 84 * 2 ^ negE2)
                    = (limbVal limbs0 * 2 ^ 84) * BASE ^ steps * (limbVal (l2 :: rest2) * BASE ^ E * 2 ^ negE2) := by
                        dsimp only [Y]
                        rw [Nat.mul_assoc (limbVal (l2 :: rest2)) (limbVal limbs0 * BASE ^ steps) (BASE ^ E),
                            Nat.mul_comm (limbVal limbs0 * BASE ^ steps) (BASE ^ E),
                            ← Nat.mul_assoc (limbVal (l2 :: rest2)) (BASE ^ E) (limbVal limbs0 * BASE ^ steps),
                            Nat.mul_assoc (limbVal (l2 :: rest2) * BASE ^ E) (limbVal limbs0 * BASE ^ steps),
                            Nat.mul_comm (limbVal limbs0 * BASE ^ steps) (2 ^ 84 * 2 ^ negE2),
                            Nat.mul_comm (2 ^ 84) (2 ^ negE2),
                            Nat.mul_assoc (2 ^ negE2) (2 ^ 84) (limbVal limbs0 * BASE ^ steps),
                            ← Nat.mul_assoc (limbVal (l2 :: rest2) * BASE ^ E) (2 ^ negE2),
                            Nat.mul_comm (limbVal (l2 :: rest2) * BASE ^ E * 2 ^ negE2),
                            Nat.mul_comm (2 ^ 84) (limbVal limbs0 * BASE ^ steps),
                            Nat.mul_assoc (limbVal limbs0) (BASE ^ steps) (2 ^ 84),
                            Nat.mul_comm (BASE ^ steps) (2 ^ 84),
                            ← Nat.mul_assoc (limbVal limbs0) (2 ^ 84) (BASE ^ steps)]
                  _ = (m_norm * BASE ^ (limbs0.length - 1)) * BASE ^ steps * X := by rw [hval0_red]
                  _ = m_norm * (BASE ^ (limbs0.length - 1) * BASE ^ steps) * X := by
                        rw [Nat.mul_assoc m_norm (BASE ^ (limbs0.length - 1)) (BASE ^ steps)]
              have h2_neg : ¬ (e2_2 - 84 ≥ 0) := by omega
              have h2_toNat : (-(e2_2 - 84)).toNat = 84 + negE2 := by dsimp only [negE2]; omega
              unfold DyadicEqDecimal
              simp only [h2_neg, h2_toNat, ↓reduceIte]
              by_cases h10 : e0 ≥ 0
              · have h10n : ¬ (e0 < 0) := by omega
                simp only [h10, h10n, ↓reduceIte, Nat.mul_one]
                have hp10 : 9 * (limbs0.length - 1 + steps) + e0.toNat = 9 * E + K2 := by
                  simp only [Int.ofNat_eq_natCast] at hKe0; omega
                have h1 : (m_norm * (10 ^ K2 * X)) * 10 ^ (9 * E) =
                    (2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y) * 10 ^ e0.toNat) * 10 ^ (9 * E) := by
                  calc m_norm * (10 ^ K2 * X) * 10 ^ (9 * E)
                      = m_norm * (10 ^ (9 * E) * 10 ^ K2) * X := by
                          rw [← Nat.mul_assoc m_norm (10 ^ K2) X,
                              Nat.mul_assoc (m_norm * 10 ^ K2) X (10 ^ (9 * E)),
                              Nat.mul_comm X (10 ^ (9 * E)),
                              ← Nat.mul_assoc (m_norm * 10 ^ K2) (10 ^ (9 * E)) X,
                              Nat.mul_assoc m_norm (10 ^ K2) (10 ^ (9 * E)),
                              Nat.mul_comm (10 ^ K2) (10 ^ (9 * E))]
                    _ = m_norm * (10 ^ (9 * (limbs0.length - 1 + steps)) * 10 ^ e0.toNat) * X := by
                        rw [← Nat.pow_add, ← hp10, Nat.pow_add]
                    _ = (m_norm * 10 ^ (9 * (limbs0.length - 1 + steps)) * X) * 10 ^ e0.toNat := by
                        rw [← Nat.mul_assoc m_norm (10 ^ (9 * (limbs0.length - 1 + steps))) (10 ^ e0.toNat),
                            Nat.mul_assoc (m_norm * 10 ^ (9 * (limbs0.length - 1 + steps))) (10 ^ e0.toNat) X,
                            Nat.mul_comm (10 ^ e0.toNat) X,
                            ← Nat.mul_assoc (m_norm * 10 ^ (9 * (limbs0.length - 1 + steps))) X (10 ^ e0.toNat)]
                    _ = (limbVal (l2 :: rest2) * Y * 10 ^ (9 * E) * 2 ^ (84 + negE2)) * 10 ^ e0.toNat := by rw [← hmul_XY]
                    _ = 2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y) * 10 ^ e0.toNat * 10 ^ (9 * E) := by
                        rw [Nat.mul_assoc (limbVal (l2 :: rest2) * Y) (10 ^ (9 * E)) (2 ^ (84 + negE2)),
                            Nat.mul_comm (10 ^ (9 * E)) (2 ^ (84 + negE2)),
                            ← Nat.mul_assoc (limbVal (l2 :: rest2) * Y) (2 ^ (84 + negE2)) (10 ^ (9 * E)),
                            Nat.mul_comm (limbVal (l2 :: rest2) * Y) (2 ^ (84 + negE2)),
                            Nat.mul_assoc (2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y)) (10 ^ (9 * E)) (10 ^ e0.toNat),
                            Nat.mul_comm (10 ^ (9 * E)) (10 ^ e0.toNat),
                            ← Nat.mul_assoc (2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y)) (10 ^ e0.toNat) (10 ^ (9 * E))]
                exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
              · have h10lt : e0 < 0 := by omega
                simp only [h10, h10lt, ↓reduceIte, Nat.mul_one]
                have hp10 : 9 * (limbs0.length - 1 + steps) = 9 * E + K2 + (-e0).toNat := by
                  simp only [Int.ofNat_eq_natCast] at hKe0; omega
                have h1 : (m_norm * (10 ^ K2 * X) * 10 ^ (-e0).toNat) * 10 ^ (9 * E) =
                    (2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y)) * 10 ^ (9 * E) := by
                  calc m_norm * (10 ^ K2 * X) * 10 ^ (-e0).toNat * 10 ^ (9 * E)
                      = m_norm * (10 ^ (9 * E) * 10 ^ K2 * 10 ^ (-e0).toNat) * X := by
                          rw [← Nat.mul_assoc m_norm (10 ^ K2) X,
                              Nat.mul_assoc (m_norm * 10 ^ K2) X (10 ^ (-e0).toNat),
                              Nat.mul_comm X (10 ^ (-e0).toNat),
                              ← Nat.mul_assoc (m_norm * 10 ^ K2) (10 ^ (-e0).toNat) X,
                              Nat.mul_assoc (m_norm * 10 ^ K2 * 10 ^ (-e0).toNat) X (10 ^ (9 * E)),
                              Nat.mul_comm X (10 ^ (9 * E)),
                              ← Nat.mul_assoc (m_norm * 10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E)) X,
                              Nat.mul_assoc m_norm (10 ^ K2) (10 ^ (-e0).toNat),
                              Nat.mul_assoc m_norm (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E)),
                              Nat.mul_comm (10 ^ K2 * 10 ^ (-e0).toNat) (10 ^ (9 * E)),
                              ← Nat.mul_assoc (10 ^ (9 * E)) (10 ^ K2) (10 ^ (-e0).toNat)]
                    _ = m_norm * 10 ^ (9 * (limbs0.length - 1 + steps)) * X := by
                        rw [← Nat.pow_add, ← Nat.pow_add, ← hp10]
                    _ = limbVal (l2 :: rest2) * Y * 10 ^ (9 * E) * 2 ^ (84 + negE2) := hmul_XY.symm
                    _ = 2 ^ (84 + negE2) * (limbVal (l2 :: rest2) * Y) * 10 ^ (9 * E) := by
                        rw [Nat.mul_assoc (limbVal (l2 :: rest2) * Y) (10 ^ (9 * E)) (2 ^ (84 + negE2)),
                            Nat.mul_comm (10 ^ (9 * E)) (2 ^ (84 + negE2)),
                            ← Nat.mul_assoc (limbVal (l2 :: rest2) * Y) (2 ^ (84 + negE2)) (10 ^ (9 * E)),
                            Nat.mul_comm (limbVal (l2 :: rest2) * Y) (2 ^ (84 + negE2))]
                exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
            have hrat_XY : DecimalRatEq (limbVal (l2 :: rest2) * Y) (10 ^ K2 * X) e0 num den exp10 :=
              dyadicEqDecimal_to_ratEq (by simp) hdyad_XY hdyad_mnorm
            have hnot_exact_half : ∀ M : Nat, 5 * M < 10 ^ (prec + 1) → 2 * num * 10 ^ (prec - 1) ≠ M * den := by
              intro M h5M hnum_M
              have hm_half := half_dec_eq_of_dyadic m_norm num den prec M negE2 e2_2 exp10
                hp1 hden_pos hlt_e rfl hdyad_mnorm hnum_M
              have hP := exact_half_dec_bounded m_norm negE2 prec M (exp10 - Int.ofNat prec + 1) hm_hi h5M hm_half
              have hdCap_big : (prec + 8) / 9 + 1 < dCap := by dsimp only [dCap]; omega
              have hno_trunc := shrLoop_exact_of_bounded_dec dCap prec m_norm negE2 hdCap_big hP
                negE2 0 limbs0 (Nat.le_refl _) hlt0 hne0 hhd0_pos hlast0
                (by rw [Nat.add_sub_cancel, Nat.zero_add]; exact hval0_red)
              have hXY_eq' : X = Y := by
                dsimp only [X, Y, E, zTot]
                rw [← hl2_cons, ha2_eq, hl2_eq]
                simpa using hno_trunc
              exact hXY_eq hXY_eq'
            exact round_eq_of_strict_trunc (limbVal (l2 :: rest2)) K2 prec num den X Y steps dCap e0 exp10 tieForceUp
              hp1 (by dsimp only [dCap]; omega) (by dsimp only [steps, negE2]; omega)
              hbd2.1 hbd2.2 hden_pos hnum_lo hnum_hi hX_pos hX_lt_Y hY_ub hrat_XY hnot_exact_half
              (by rw [hdCap_sub]; exact hSep_ten)
              (by rw [hdCap_sub]; exact hSep_mid)
        · have he0_z : e2_2 = 0 := by omega
          have hge : e2_2 ≥ 0 := by omega
          have hr1728 : rIdx = 1728 := by simp [rIdx, hge]
          have ha2_eq : aIdx2 = 1728 := by simp [aIdx2, aIdx1, hgt, hlt_e, hr1728]
          have hl2_eq : limbs2 = limbs0 := by simp [limbs2, limbs1, hgt, hlt_e]
          have hlast2 : limbs2.getLastD 0#32 ≠ 0#32 := by rw [hl2_eq]; exact hlast0
          have htf_f : tieForceUp = false := htie_exact hlast2
          have hdyad2 : DyadicEqDecimal m_norm (e2_2 - 84) (limbVal (l2 :: rest2)) (10 ^ K2) e0 := by
            apply dyadicEqDecimal_of_limb_exact m_norm (limbVal (l2 :: rest2)) K2 0 0 0 (limbs0.length - 1) e2_2 e0
            · simp [he0_z]
            · have hlen0_p : 1 ≤ limbs0.length := length_pos_of_ne limbs0 hne0
              dsimp only [K2, e0] at hK2_eq ⊢; rw [hr1728, ha2_eq, ← hl2_cons, hl2_eq] at hK2_eq ⊢
              simp only [Int.ofNat_eq_natCast] at hK2_eq ⊢; omega
            · rw [← hl2_cons, hl2_eq, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
              exact hval0_red
          have hrat : DecimalRatEq (limbVal (l2 :: rest2)) (10 ^ K2) e0 num den exp10 :=
            dyadicEqDecimal_to_ratEq (by simp) hdyad2 hdyad_mnorm
          rw [htf_f]
          exact roundLimbVal_eq_roundDecimalDigits_exact _ K2 prec num den e0 exp10 hp1 hbd2.1 hbd2.2 hden_pos hnum_lo hnum_hi hrat

/-- **Main `binary64` (`f64`) Formatting Bridge**:
    Musl `fmt_fp` (`%.*g`, `fl = 0`, `w = 0`, `1 ≤ prec ≤ 17`) on any widened IEEE-754 `double`
    produces the exact same byte sequence as `fmtIeeeAtPrec d.toNat f64Fmt prec`. -/
theorem fmtFpDecBytes_g_f64 (d : BitVec 64) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp17 : prec ≤ 17) :
    fmtFpDecBytes (f64ToF128 d) 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      fmtIeeeAtPrec d.toNat f64Fmt prec := by
  rw [fmtFpDecBytes_g_f128_of_sep (f64ToF128 d) prec hp1 (by omega)
        (f64_satisfies_midpoint_sep d prec hp1 hp17)]
  exact f64_to_f128_preserves_fmtIeeeAtPrec d prec hp1

/-- **Main `binary32` (`f32`) Formatting Bridge**:
    Musl `fmt_fp` (`%.*g`, `fl = 0`, `w = 0`, `1 ≤ prec ≤ 9`) on any widened IEEE-754 `float`
    produces the exact same byte sequence as `fmtIeeeAtPrec s.toNat f32Fmt prec`. -/
theorem fmtFpDecBytes_g_f32 (s : BitVec 32) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp9 : prec ≤ 9) :
    fmtFpDecBytes (f64ToF128 (f32ToF64 s)) 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      fmtIeeeAtPrec s.toNat f32Fmt prec := by
  rw [fmtFpDecBytes_g_f64 (f32ToF64 s) prec hp1 (by omega)]
  exact f32_to_f64_preserves_fmtIeeeAtPrec s prec hp1

/-- Unconditional `binary128` (`f128`) formatting equality for all non-negative-shift values
    (`f128Exp y = 0x7fff ∨ f128IsZero y = true ∨ e2_2 ≥ 0`), i.e., every `NaN`, `±∞`, `±0`,
    and finite `|y| ≥ 2^27`. -/
theorem fmtFpDecBytes_g_f128_of_ge_zero (y : BitVec 128) (prec : Nat)
    (hp1 : 1 ≤ prec) (hp36 : prec ≤ 36)
    (hGe :
      let yAbs := f128Abs y
      let (y1, e2_0) := f128FrexpNonneg yAbs
      let y2 := f128AddSpecFn y1 y1
      let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
      let e2_2 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
      f128Exp y = 0x7fff#15 ∨ f128IsZero y = true ∨ e2_2 ≥ 0) :
    fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      fmtIeeeAtPrec y.toNat f128Fmt prec := by
  apply fmtFpDecBytes_g_f128_of_sep y prec hp1 hp36
  unfold F128MidpointSep; dsimp only [] at hGe ⊢
  generalize f128FrexpNonneg (f128Abs y) = p at hGe ⊢
  rcases p with ⟨y1, e2_0⟩
  dsimp only [] at hGe ⊢
  intro hNotSp hNotZ he2_neg
  rcases hGe with h1 | h2 | h3
  · exact absurd h1 hNotSp
  · simp [h2] at hNotZ
  · omega

end

end VerifiedLibraries.Musl.Pure.FmtFp
