/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DEquivStep4B

/-!
# Step-3 helpers for the `d2d` bridge (`CaseStudies.Ryu.Proofs.D2DEquivStep3`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic shared by the `e2 ≥ 0` and `e2 < 0`
  branches of `d2dStep3`: the scaled spec interval `ivL/ivC/ivH` (and `ivWl/ivWh` after the
  parity adjustment of `chooseDecimal`), divisibility by `10^n = 5^n · 2^n`, and `mkHyp`, which
  builds `D2DStep4.Hyp` from the branch-specific facts.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DStep3

open D2DStep4

/-! ## 1. The scaled interval -/

/-- `(4m - 1 - sh) · S`. -/
@[expose] def ivL (m sh S : Nat) : Nat := (4 * m - 1 - sh) * S
/-- `4m · S`. -/
@[expose] def ivC (m S : Nat) : Nat := 4 * m * S
/-- `(4m + 2) · S`. -/
@[expose] def ivH (m S : Nat) : Nat := (4 * m + 2) * S
/-- The spec's lower end after the parity adjustment. -/
@[expose] def ivWl (m sh S : Nat) : Nat := if m % 2 == 0 then ivL m sh S else ivL m sh S + 1
/-- The spec's upper end after the parity adjustment. -/
@[expose] def ivWh (m S : Nat) : Nat := if m % 2 == 0 then ivH m S else ivH m S - 1

theorem ivC_eq (m S : Nat) : ivC m S = 4 * (m * S) := by
  unfold ivC; rw [Nat.mul_assoc]

theorem ivH_eq (m S : Nat) : ivH m S = 4 * (m * S) + 2 * S := by
  unfold ivH; rw [Nat.add_mul, Nat.mul_assoc]

theorem ivL_eq (m sh S : Nat) (hm : 1 ≤ m) (hsh : sh ≤ 1) :
    ivL m sh S + (1 + sh) * S = 4 * (m * S) := by
  unfold ivL
  rw [← Nat.mul_assoc, ← Nat.add_mul]
  congr 1; omega

/-! ## 2. Powers of ten -/

theorem ten_pow_eq (n : Nat) : 10 ^ n = 5 ^ n * 2 ^ n := by
  rw [← Nat.mul_pow]

theorem cop52 (n e : Nat) : Nat.Coprime (5 ^ n) (2 ^ e) :=
  Nat.Coprime.pow n e (by decide)

/-- `10^n ∣ X · 2^e ↔ 5^n ∣ X` when `n ≤ e`. -/
theorem dvd_two (X e n : Nat) (hne : n ≤ e) : 10 ^ n ∣ X * 2 ^ e ↔ 5 ^ n ∣ X := by
  rw [ten_pow_eq]
  constructor
  · intro h
    exact (cop52 n e).dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
  · intro h
    exact Nat.mul_dvd_mul h (Nat.pow_dvd_pow 2 hne)

/-- `10^n ∣ X · 2^e → 5^n ∣ X` (no bound on `n`). -/
theorem dvd_two_left (X e n : Nat) (h : 10 ^ n ∣ X * 2 ^ e) : 5 ^ n ∣ X := by
  rw [ten_pow_eq] at h
  exact (cop52 n e).dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)

/-- `10^n ∣ X · 5^e ↔ 2^n ∣ X` when `n ≤ e`. -/
theorem dvd_five (X e n : Nat) (hne : n ≤ e) : 10 ^ n ∣ X * 5 ^ e ↔ 2 ^ n ∣ X := by
  rw [ten_pow_eq, Nat.mul_comm (5 ^ n)]
  constructor
  · intro h
    exact (cop52 e n).symm.dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)
  · intro h
    exact Nat.mul_dvd_mul h (Nat.pow_dvd_pow 5 hne)

/-- `10^n ∣ X · 5^e → 2^n ∣ X` (no bound on `n`). -/
theorem dvd_five_left (X e n : Nat) (h : 10 ^ n ∣ X * 5 ^ e) : 2 ^ n ∣ X := by
  rw [ten_pow_eq, Nat.mul_comm (5 ^ n)] at h
  exact (cop52 e n).symm.dvd_of_dvd_mul_right (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)

/-- An exact tie digit: `10^n ∣ C` and digit `n` is `5` give `5^(n+1) ∣ C` and `2^n ∣ C`. -/
theorem tie_dvd (C n : Nat) (h0 : C % 10 ^ n = 0) (h5 : C / 10 ^ n % 10 = 5) :
    10 ^ n ∣ C ∧ 5 ^ (n + 1) ∣ C := by
  refine ⟨Nat.dvd_of_mod_eq_zero h0, ?_⟩
  have hm := mod_ten_pow_succ C n
  rw [h0, h5] at hm
  have hdm := Nat.div_add_mod C (10 ^ (n + 1))
  have h1 : C = 10 ^ (n + 1) * (C / 10 ^ (n + 1)) + 5 ^ (n + 1) * 2 ^ n := by
    rw [ten_pow_eq n] at hm
    have h55 : 5 ^ (n + 1) * 2 ^ n = 5 ^ n * 2 ^ n * 5 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 5 (2 ^ n), ← Nat.mul_assoc]
    rw [h55]
    omega
  rw [h1]
  refine Nat.dvd_add ?_ (Nat.dvd_mul_right _ _)
  rw [ten_pow_eq]
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-- `5^23 ∣ X` with `0 < X < 2^55` leaves `X ∈ {5^23, 2·5^23, 3·5^23}`. -/
theorem big5 (X N : Nat) (hN : 23 ≤ N) (h : 5 ^ N ∣ X) (hX : X < 2 ^ 55) (hX0 : 0 < X) :
    X = 11920928955078125 ∨ X = 23841857910156250 ∨ X = 35762786865234375 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 5 hN) h
  have h5 : (5 : Nat) ^ 23 = 11920928955078125 := by decide
  have h2 : (2 : Nat) ^ 55 = 36028797018963968 := by decide
  rw [h5] at hX0 ⊢; rw [h5, h2] at hX
  omega

/-- `5^N ∣ X` with `23 ≤ N` and `0 < X < 2^55` is impossible for `X = 4m`. -/
theorem big5_four (m N : Nat) (hN : 23 ≤ N) (h : 5 ^ N ∣ 4 * m) (hm : 4 * m < 2 ^ 55)
    (hm0 : 1 ≤ m) : False := by
  rcases big5 (4 * m) N hN h hm (by omega) with h | h | h <;> omega

/-- `2^N ∣ X` with `55 ≤ N` and `0 < X < 2^55` is impossible. -/
theorem big2 (X N : Nat) (hN : 55 ≤ N) (h : 2 ^ N ∣ X) (hX : X < 2 ^ 55) (hX0 : 0 < X) :
    False := by
  have := Nat.le_of_dvd hX0 (Nat.dvd_trans (Nat.pow_dvd_pow 2 hN) h)
  omega

/-! ## 3. Floors of `H - 1` -/

theorem pred_div_of_dvd (H n : Nat) (h : 10 ^ n ∣ H) (hH : 1 ≤ H) :
    (H - 1) / 10 ^ n = H / 10 ^ n - 1 := by
  obtain ⟨t, rfl⟩ := h
  have hX := ten_pow_pos n
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; omega
    · exact h0
  rw [Nat.mul_div_cancel_left _ hX]
  have hsplit : 10 ^ n * t - 1 = (10 ^ n - 1) + 10 ^ n * (t - 1) := by
    have : 10 ^ n * t = 10 ^ n * (t - 1) + 10 ^ n := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  rw [hsplit, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem pred_div_of_not_dvd (H n : Nat) (h : ¬ 10 ^ n ∣ H) : (H - 1) / 10 ^ n = H / 10 ^ n := by
  have hX := ten_pow_pos n
  have hr : H % 10 ^ n ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hdm := Nat.div_add_mod H (10 ^ n)
  have hlt := Nat.mod_lt H hX
  have hsplit : H - 1 = (H % 10 ^ n - 1) + 10 ^ n * (H / 10 ^ n) := by omega
  rw [hsplit, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- The `vp` comparison: `vp / 10 = wh / 10^(q+1)` from `vp = H / 10^q` (`a`), from
    `vp = H / 10^q - 1` with `10^q ∣ H`, or from `vp = H / 10^q` with `¬ 10^(q+1) ∣ H` (`¬a`). -/
theorem vp_div_a (H q : Nat) : H / 10 ^ q / 10 = H / 10 ^ (q + 1) := div_ten_pow_succ H q

theorem vp_div_na_dvd (H q : Nat) (hH : 1 ≤ H) (hq : 10 ^ q ∣ H) :
    (H / 10 ^ q - 1) / 10 = (H - 1) / 10 ^ (q + 1) := by
  rw [← pred_div_of_dvd H q hq hH, div_ten_pow_succ]

theorem vp_div_na (H q : Nat) (hq1 : ¬ 10 ^ (q + 1) ∣ H) :
    H / 10 ^ q / 10 = (H - 1) / 10 ^ (q + 1) := by
  rw [pred_div_of_not_dvd H (q + 1) hq1, div_ten_pow_succ]

/-! ## 4. Assembling `Hyp` -/

/-- Builds `D2DStep4.Hyp` for the spec interval of `m · 2^e` from the branch-specific facts. -/
theorem mkHyp (s : D2DStep3) (m sh S q n3 : Nat) (k0 : Int)
    (hm1 : 1 ≤ m) (hsh : sh ≤ 1) (hS : 1 ≤ S)
    (hq : q = 0 ∨ q < n3) (hn3 : 10 ^ n3 + 1 ≤ 3 * S)
    (hH64 : ivH m S / 10 ^ q < 2 ^ 64) (hHB : ivH m S < 10 ^ 1200)
    (hvr : s.vr = ivC m S / 10 ^ q) (hvm : s.vm = ivL m sh S / 10 ^ q)
    (hvp : s.vp / 10 = ivWh m S / 10 ^ (q + 1)) (he10 : s.e10 = k0 + q)
    (hvmS : s.vmTz = true → (m % 2 == 0) = true ∧ ivL m sh S % 10 ^ q = 0)
    (hvmC : (m % 2 == 0) = true → ivL m sh S % 10 ^ (q + 1) = 0 → s.vmTz = true)
    (hvrS : s.vrTz = true → ivC m S % 10 ^ q = 0)
    (hvrC : ∀ n, q ≤ n → ivC m S % 10 ^ n = 0 → ivC m S / 10 ^ n % 10 = 5 → s.vrTz = true) :
    Hyp s (m % 2 == 0) (ivL m sh S) (ivC m S) (ivWl m sh S) (ivWh m S) q k0 := by
  have hL := ivL_eq m sh S hm1 hsh
  have hC := ivC_eq m S
  have hH := ivH_eq m S
  have hshS : sh * S ≤ S := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsh with h | h <;> subst h <;> omega
  have hwhH : ivWh m S ≤ ivH m S := by unfold ivWh; split <;> omega
  have hmS : S ≤ m * S := Nat.le_mul_of_pos_left S hm1
  rw [Nat.add_mul, Nat.one_mul] at hL
  refine ⟨?_, ?_, ?_, ?_, ?_, hvr, hvm, hvp, he10, hvmS, hvmC, hvrS, hvrC, ?_, ?_, ?_⟩
  · unfold ivWl; cases m % 2 == 0 <;> rfl
  · omega
  · omega
  · unfold ivWh; split <;> omega
  · unfold ivWl ivWh; split <;> omega
  · rcases hq with h0 | hlt
    · exact Or.inl h0
    · right
      have hp : 10 ^ (q + 1) ≤ 10 ^ n3 := Nat.pow_le_pow_right (by decide) hlt
      unfold ivWl ivWh; split <;> omega
  · exact Nat.lt_of_le_of_lt (Nat.div_le_div_right hwhH) hH64
  · omega

end D2DStep3
end CaseStudies.Ryu
