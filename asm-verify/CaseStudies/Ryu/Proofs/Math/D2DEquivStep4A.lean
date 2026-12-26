/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel

/-!
# Digit loops of `chooseDecimal` and `d2dStep4` in closed form (`CaseStudies.Ryu.Proofs.D2DEquivStep4A`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic: runs the spec's `shrinkInterval10` and
  the loops of `d2dStep4` (`d2dGeneralLoop1`, `d2dGeneralLoop2`, `d2dCommonLoop`) in closed form,
  as functions of the number of removed digits.
- **Key exports** (namespace `CaseStudies.Ryu.D2DStep4`):
  - `lo wl n = ⌈wl / 10^n⌉`, `hi wh n = ⌊wh / 10^n⌋`, `ld C n` (the last removed digit),
    `tz C n` (all earlier removed digits are zero), `tz_iff`.
  - `shrink_run`: `shrinkInterval10` stops after exactly `N` steps when `N` is the first index
    with `lo wl (N+1) > hi wh (N+1)`.
  - `specRound`, `specTail`, `specTail_eq`: the tail of `chooseDecimal` after the scaled interval.
  - `loop1_start`, `loop2_run`, `common_run`: the three `d2dStep4` loops.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DStep4

/-! ## 1. Decimal digit arithmetic -/

theorem ten_pow_pos (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by decide)

theorem div_ten_pow_succ (x n : Nat) : x / 10 ^ n / 10 = x / 10 ^ (n + 1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem mod_ten_pow_succ (x n : Nat) :
    x % 10 ^ (n + 1) = x % 10 ^ n + 10 ^ n * (x / 10 ^ n % 10) := by
  rw [Nat.pow_succ, Nat.mod_mul]

/-- One step of the ceiling division `⌈w / 10^n⌉`. -/
theorem cdiv_step (w n : Nat) :
    ((w + 10 ^ n - 1) / 10 ^ n + 9) / 10 = (w + 10 ^ (n + 1) - 1) / 10 ^ (n + 1) := by
  have hX := ten_pow_pos n
  have h : w + 10 ^ (n + 1) - 1 = (w + 10 ^ n - 1) + 9 * 10 ^ n := by
    rw [Nat.pow_succ]; omega
  rw [h, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hX]

/-! ## 2. The spec side: `shrinkInterval10` in closed form -/

/-- `⌈wl / 10^n⌉`. -/
@[expose] def lo (wl n : Nat) : Nat := (wl + 10 ^ n - 1) / 10 ^ n

/-- `⌊wh / 10^n⌋`. -/
@[expose] def hi (wh n : Nat) : Nat := wh / 10 ^ n

/-- The last digit removed from `C` after `n` steps (`0` before the first step). -/
@[expose] def ld (C : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => C / 10 ^ n % 10

/-- All digits removed from `C` before the last one are zero. -/
@[expose] def tz (C : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => tz C n && (ld C n == 0)

theorem tz_iff (C n : Nat) : tz C (n + 1) = true ↔ C % 10 ^ n = 0 := by
  induction n with
  | zero => simp [tz, ld, Nat.mod_one]
  | succ n ih =>
    have h := mod_ten_pow_succ C n
    have hX := ten_pow_pos n
    simp only [tz, Bool.and_eq_true, beq_iff_eq] at ih ⊢
    rw [ih, h]
    show C % 10 ^ n = 0 ∧ C / 10 ^ n % 10 = 0 ↔ _
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
    · intro h0
      have h3 : 10 ^ n * (C / 10 ^ n % 10) = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with h4 | h4
      · omega
      · exact ⟨by omega, h4⟩

theorem lo_zero (wl : Nat) : lo wl 0 = wl := by simp [lo]

theorem hi_zero (wh : Nat) : hi wh 0 = wh := by simp [hi]

theorem lo_succ (wl n : Nat) : (lo wl n + 9) / 10 = lo wl (n + 1) := cdiv_step wl n

theorem hi_succ (wh n : Nat) : hi wh n / 10 = hi wh (n + 1) := div_ten_pow_succ wh n

/-- `shrinkInterval10` stops after exactly `N` steps. -/
theorem shrink_run (wl C wh : Nat) (k0 : Int) (N : Nat)
    (hcont : ∀ n < N, lo wl (n + 1) ≤ hi wh (n + 1))
    (hstop : ¬ lo wl (N + 1) ≤ hi wh (N + 1)) :
    ∀ d n fuel, n + d = N → d ≤ fuel →
      shrinkInterval10 fuel (lo wl n) (C / 10 ^ n) (hi wh n) (k0 + n) (ld C n) (tz C n) =
        (lo wl N, C / 10 ^ N, hi wh N, k0 + N, ld C N, tz C N) := by
  intro d
  induction d with
  | zero =>
    intro n fuel hn _
    subst hn
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [shrinkInterval10, lo_succ, hi_succ, Nat.add_zero]
      simp only [hstop, ↓reduceIte]
  | succ d ih =>
    intro n fuel hn hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [shrinkInterval10, lo_succ, hi_succ]
    simp only [hcont n (by omega), ↓reduceIte]
    rw [div_ten_pow_succ]
    have hk : k0 + (n : Int) + 1 = k0 + ((n + 1 : Nat) : Int) := by push_cast; omega
    have hld : C / 10 ^ n % 10 = ld C (n + 1) := rfl
    have htz : (tz C n && (ld C n == 0)) = tz C (n + 1) := rfl
    rw [hk, hld, htz]
    exact ih (n + 1) f (by omega) (by omega)

/-- The rounding decision of `chooseDecimal`. -/
@[expose] def specRound (c l h d : Nat) (t : Bool) : Bool :=
  if c < l then true
  else if c ≥ h then false
  else if d > 5 then true
  else if d < 5 then false
  else if !t then true
  else c % 2 == 1

/-- The tail of `chooseDecimal` after the scaled interval `[wl, wh]` and center `vc`. -/
@[expose] def specTail (wl vc wh : Nat) (k0 : Int) : Nat × Int :=
  let (dLow, qc, dHigh, k1, lastDigit, tz) := shrinkInterval10 1200 wl vc wh k0 0 true
  let roundUp : Bool :=
    if qc < dLow then true
    else if qc ≥ dHigh then false
    else if lastDigit > 5 then true
    else if lastDigit < 5 then false
    else if !tz then true
    else qc % 2 == 1
  let d0 := if roundUp then qc + 1 else qc
  stripTrailingZeros10 32 d0 k1

theorem specTail_eq (wl vc wh : Nat) (k0 : Int) (l c h : Nat) (k1 : Int) (d : Nat) (t : Bool)
    (hs : shrinkInterval10 1200 wl vc wh k0 0 true = (l, c, h, k1, d, t)) :
    specTail wl vc wh k0 =
      stripTrailingZeros10 32 (if specRound c l h d t then c + 1 else c) k1 := by
  unfold specTail
  rw [hs]
  rfl

/-- `stripTrailingZeros10` is the identity on a number without trailing zeros. -/
theorem strip_of_mod (d : Nat) (k : Int) (hd : d % 10 ≠ 0) :
    stripTrailingZeros10 32 d k = (d, k) := by
  rw [stripTrailingZeros10.eq_2]
  have h : (decide (d > 0) && d % 10 == 0) = false := by simp [hd]
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. The Ryu side: the loops of `d2dStep4` in closed form -/

theorem loop1_run (R P M : Nat) (b c : Bool) (J : Nat)
    (hcont : ∀ j < J, M / 10 ^ (j + 1) < P / 10 ^ (j + 1))
    (hstop : P / 10 ^ (J + 1) ≤ M / 10 ^ (J + 1)) :
    ∀ d j, j + d = J →
      d2dGeneralLoop1 (R / 10 ^ j) (P / 10 ^ j) (M / 10 ^ j) j (ld R j)
          (b && tz M (j + 1)) (c && tz R j) =
        (R / 10 ^ J, P / 10 ^ J, M / 10 ^ J, J, ld R J, b && tz M (J + 1), c && tz R J) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    subst hj
    simp only [Nat.add_zero] at hstop ⊢
    rw [d2dGeneralLoop1,
      dite_eq_left_of_eq_true (eq_true (by rw [div_ten_pow_succ, div_ten_pow_succ]; exact hstop))]
  | succ d ih =>
    intro j hj
    have hc := hcont j (by omega)
    rw [d2dGeneralLoop1,
      dite_eq_right_of_eq_false (eq_false (by rw [div_ten_pow_succ, div_ten_pow_succ]; omega))]
    have hm : (b && tz M (j + 1) && (M / 10 ^ j % 10 == 0)) = (b && tz M (j + 1 + 1)) := by
      simp only [tz, ld, Bool.and_assoc]
    have hr : (c && tz R j && (ld R j == 0)) = (c && tz R (j + 1)) := by
      simp only [tz, Bool.and_assoc]
    have hld : R / 10 ^ j % 10 = ld R (j + 1) := rfl
    rw [hm, hr, hld, div_ten_pow_succ, div_ten_pow_succ, div_ten_pow_succ]
    exact ih (j + 1) (by omega)

theorem loop1_start (R P M : Nat) (b c : Bool) (J : Nat)
    (hcont : ∀ j < J, M / 10 ^ (j + 1) < P / 10 ^ (j + 1))
    (hstop : P / 10 ^ (J + 1) ≤ M / 10 ^ (J + 1)) :
    d2dGeneralLoop1 R P M 0 0 b c =
      (R / 10 ^ J, P / 10 ^ J, M / 10 ^ J, J, ld R J, b && tz M (J + 1), c && tz R J) := by
  have h := loop1_run R P M b c J hcont hstop J 0 (Nat.zero_add J)
  simpa [tz, ld] using h

theorem loop2_run (R P M : Nat) (c : Bool) (J1 J2 : Nat)
    (hzero : ∀ j, J1 ≤ j → j < J2 → M / 10 ^ j % 10 = 0 ∧ M / 10 ^ j ≠ 0)
    (hstop : M / 10 ^ J2 % 10 ≠ 0 ∨ M / 10 ^ J2 = 0) :
    ∀ d j, J1 ≤ j → j + d = J2 →
      d2dGeneralLoop2 (R / 10 ^ j) (P / 10 ^ j) (M / 10 ^ j) j (ld R j) (c && tz R j) =
        (R / 10 ^ J2, P / 10 ^ J2, M / 10 ^ J2, J2, ld R J2, c && tz R J2) := by
  intro d
  induction d with
  | zero =>
    intro j _ hj
    subst hj
    simp only [Nat.add_zero] at hstop ⊢
    rw [d2dGeneralLoop2, dite_eq_left_of_eq_true (eq_true hstop)]
  | succ d ih =>
    intro j hj1 hj
    have hz := hzero j hj1 (by omega)
    rw [d2dGeneralLoop2, dite_eq_right_of_eq_false (eq_false (by omega))]
    have hr : (c && tz R j && (ld R j == 0)) = (c && tz R (j + 1)) := by
      simp only [tz, Bool.and_assoc]
    have hld : R / 10 ^ j % 10 = ld R (j + 1) := rfl
    rw [hr, hld, div_ten_pow_succ, div_ten_pow_succ, div_ten_pow_succ]
    exact ih (j + 1) (by omega) (by omega)

theorem common_run (R P M : Nat) (j0 J : Nat)
    (hcont : ∀ j, j0 ≤ j → j < J → M / 10 ^ (j + 1) < P / 10 ^ (j + 1))
    (hstop : P / 10 ^ (J + 1) ≤ M / 10 ^ (J + 1)) :
    ∀ d j, j0 ≤ j → j + d = J →
      d2dCommonLoop (R / 10 ^ j) (P / 10 ^ j) (M / 10 ^ j) j (decide (5 ≤ ld R j)) =
        (R / 10 ^ J, P / 10 ^ J, M / 10 ^ J, J, decide (5 ≤ ld R J)) := by
  intro d
  induction d with
  | zero =>
    intro j _ hj
    subst hj
    simp only [Nat.add_zero] at hstop ⊢
    rw [d2dCommonLoop,
      dite_eq_left_of_eq_true (eq_true (by rw [div_ten_pow_succ, div_ten_pow_succ]; exact hstop))]
  | succ d ih =>
    intro j hj1 hj
    have hc := hcont j hj1 (by omega)
    rw [d2dCommonLoop,
      dite_eq_right_of_eq_false (eq_false (by rw [div_ten_pow_succ, div_ten_pow_succ]; omega))]
    have hld : R / 10 ^ j % 10 = ld R (j + 1) := rfl
    rw [hld, div_ten_pow_succ, div_ten_pow_succ, div_ten_pow_succ]
    exact ih (j + 1) (by omega) (by omega)

/-- The fast path removes two digits: `R % 100 ≥ 50 ↔ ld R 2 ≥ 5`. -/
theorem fast_digit (R : Nat) : decide (50 ≤ R % 100) = decide (5 ≤ ld R 2) := by
  simp only [ld, Nat.pow_one, decide_eq_decide]
  omega

/-! ## 4. Interval helpers -/

/-- The first index where a decidable predicate fails, below a known failure. -/
theorem exists_first (P : Nat → Prop) [DecidablePred P] (B : Nat) (hB : ¬ P B) :
    ∃ N ≤ B, (∀ n < N, P n) ∧ ¬ P N := by
  have key : ∀ B, ∃ N ≤ B, (∀ n < N, P n) ∧ (N = B ∨ ¬ P N) := by
    intro B
    induction B with
    | zero => exact ⟨0, Nat.le_refl 0, fun n h => absurd h (Nat.not_lt_zero n), Or.inl rfl⟩
    | succ B ih =>
      obtain ⟨N, hN, hall, hor⟩ := ih
      rcases hor with rfl | hnp
      · by_cases hP : P N
        · refine ⟨N + 1, Nat.le_refl _, fun n hn => ?_, Or.inl rfl⟩
          by_cases h : n < N
          · exact hall n h
          · have : n = N := by omega
            rw [this]; exact hP
        · exact ⟨N, Nat.le_succ N, hall, Or.inr hP⟩
      · exact ⟨N, Nat.le_succ_of_le hN, hall, Or.inr hnp⟩
  obtain ⟨N, hN, hall, hor⟩ := key B
  refine ⟨N, hN, hall, ?_⟩
  rcases hor with rfl | h
  · exact hB
  · exact h

theorem mod_of_mod_le {L m n : Nat} (hmn : m ≤ n) (h : L % 10 ^ n = 0) : L % 10 ^ m = 0 := by
  rw [← Nat.mod_mod_of_dvd L (Nat.pow_dvd_pow 10 hmn), h, Nat.zero_mod]

/-- With `10^q ∣ C`: `10^(q+j) ∣ C ↔ 10^j ∣ C / 10^q`. -/
theorem mod_shift_iff (C q j : Nat) (hq : C % 10 ^ q = 0) :
    C % 10 ^ (q + j) = 0 ↔ C / 10 ^ q % 10 ^ j = 0 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add]
  constructor
  · intro h; rw [h, Nat.zero_div]
  · intro h
    have h1 : C % 10 ^ (q + j) % 10 ^ q = 0 := by
      rw [Nat.pow_add, Nat.mod_mul_right_mod]; exact hq
    have h2 := Nat.div_add_mod (C % 10 ^ (q + j)) (10 ^ q)
    rw [h, h1] at h2
    omega

theorem div_shift (C q j : Nat) : C / 10 ^ q / 10 ^ j = C / 10 ^ (q + j) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

theorem ld_shift (C q N : Nat) (h : q < N ∨ q = 0) (hqN : q ≤ N) :
    ld (C / 10 ^ q) (N - q) = ld C N := by
  rcases h with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, N = q + j + 1 := ⟨N - q - 1, by omega⟩
    rw [show q + j + 1 - q = j + 1 by omega]
    simp only [ld, div_shift]
  · subst h; simp

theorem tz_shift (C q N : Nat) (hq : C % 10 ^ q = 0) (h : q < N ∨ q = 0) (hqN : q ≤ N)
    (ht : tz (C / 10 ^ q) (N - q) = true) : tz C N = true := by
  rcases h with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, N = q + j + 1 := ⟨N - q - 1, by omega⟩
    rw [show q + j + 1 - q = j + 1 by omega, tz_iff, ← mod_shift_iff C q j hq] at ht
    exact (tz_iff C (q + j)).mpr ht
  · subst h; simpa using ht

theorem tz_shift_rev (C q N : Nat) (h : q < N ∨ q = 0) (hqN : q ≤ N)
    (ht : tz C N = true) : tz (C / 10 ^ q) (N - q) = true := by
  rcases h with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, N = q + j + 1 := ⟨N - q - 1, by omega⟩
    rw [tz_iff] at ht
    have hq : C % 10 ^ q = 0 := mod_of_mod_le (by omega) ht
    rw [show q + j + 1 - q = j + 1 by omega, tz_iff, ← mod_shift_iff C q j hq]
    exact ht
  · subst h; simpa using ht

/-- `⌈L / 10^N⌉` and `⌈(L + 1) / 10^N⌉` in terms of `⌊L / 10^N⌋`. -/
theorem lo_eq (a : Bool) (L N : Nat) :
    lo (if a then L else L + 1) N =
      if a = true ∧ L % 10 ^ N = 0 then L / 10 ^ N else L / 10 ^ N + 1 := by
  unfold lo
  have hX := ten_pow_pos N
  have hdm := Nat.div_add_mod L (10 ^ N)
  have hm := Nat.mod_lt L hX
  cases a
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rw [show L + 1 + 10 ^ N - 1 = L + 10 ^ N by omega, Nat.add_div_right _ hX]
  · simp only [true_and, ↓reduceIte]
    split
    · rename_i h0
      rw [show L + 10 ^ N - 1 = (10 ^ N - 1) + 10 ^ N * (L / 10 ^ N) by omega,
        Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · rename_i h0
      rw [show L + 10 ^ N - 1 = (L % 10 ^ N - 1) + 10 ^ N * (L / 10 ^ N + 1) by
          rw [Nat.mul_add, Nat.mul_one]; omega,
        Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem sc_of_rc (a : Bool) (L wh n : Nat) (h : L / 10 ^ (n + 1) < wh / 10 ^ (n + 1)) :
    lo (if a then L else L + 1) (n + 1) ≤ hi wh (n + 1) := by
  rw [lo_eq]; unfold hi; split <;> omega

theorem div_of_sc (a : Bool) (L wh n : Nat)
    (hsc : lo (if a then L else L + 1) (n + 1) ≤ hi wh (n + 1))
    (hrc : ¬ L / 10 ^ (n + 1) < wh / 10 ^ (n + 1)) :
    a = true ∧ L % 10 ^ (n + 1) = 0 := by
  rw [lo_eq] at hsc; unfold hi at hsc
  split at hsc
  · assumption
  · omega

theorem sc_of_div (L wh n : Nat) (hLwh : L ≤ wh) (h : L % 10 ^ (n + 1) = 0) :
    lo L (n + 1) ≤ hi wh (n + 1) := by
  have := lo_eq true L (n + 1)
  simp only [↓reduceIte, true_and, h] at this
  rw [this]; exact Nat.div_le_div_right hLwh

theorem sc_of_width (wl wh n : Nat) (h : 10 ^ (n + 1) + wl ≤ wh + 1) :
    lo wl (n + 1) ≤ hi wh (n + 1) := by
  unfold lo hi
  apply Nat.div_le_div_right; omega

theorem sc_succ (wl wh n : Nat) (h : lo wl (n + 1 + 1) ≤ hi wh (n + 1 + 1)) :
    lo wl (n + 1) ≤ hi wh (n + 1) := by
  rw [← lo_succ, ← hi_succ] at h; omega

theorem sc_anti (wl wh : Nat) {n m : Nat} (hnm : n ≤ m) :
    lo wl (m + 1) ≤ hi wh (m + 1) → lo wl (n + 1) ≤ hi wh (n + 1) := by
  induction hnm with
  | refl => exact id
  | step _ ih => exact fun h => ih (sc_succ wl wh _ h)

theorem rc_anti (L W : Nat) {n m : Nat} (hnm : n ≤ m) :
    L / 10 ^ (m + 1) < W / 10 ^ (m + 1) → L / 10 ^ (n + 1) < W / 10 ^ (n + 1) := by
  induction hnm with
  | refl => exact id
  | step _ ih =>
    intro h
    rw [← div_ten_pow_succ L, ← div_ten_pow_succ W] at h
    exact ih (by omega)

theorem lo_pos (wl n : Nat) (h : 1 ≤ wl) : 1 ≤ lo wl n := by
  unfold lo
  exact (Nat.le_div_iff_mul_le (ten_pow_pos n)).mpr (by omega)

theorem not_sc_of_lt (wl wh n : Nat) (hwl : 1 ≤ wl) (hwh : wh < 10 ^ n) :
    ¬ lo wl (n + 1) ≤ hi wh (n + 1) := by
  have h1 := lo_pos wl (n + 1) hwl
  have h2 : hi wh (n + 1) = 0 := by
    unfold hi; apply Nat.div_eq_of_lt
    have : 10 ^ n ≤ 10 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

/-! ## 5. Rounding helpers -/

/-- Ryu's rounding decision agrees with `specRound` under the four interval facts. -/
theorem round_eq (c l h d : Nat) (t E T : Bool)
    (hE : decide (c < l) = E) (hhi : h ≤ c → d < 5) (hT : T = true → t = true)
    (htie : t = true → d = 5 → c < h → T = true) :
    specRound c l h d t =
      (E || decide (5 ≤ if (T && d == 5 && c % 2 == 0) then 4 else d)) := by
  unfold specRound
  by_cases hcl : c < l
  · subst hE; simp [hcl]
  · have hE' : E = false := by rw [← hE]; simp [hcl]
    subst hE'
    simp only [hcl, ↓reduceIte, Bool.false_or]
    by_cases hch : h ≤ c
    · have hd := hhi hch
      have : ¬ (5 ≤ if (T && d == 5 && c % 2 == 0) = true then 4 else d) := by
        split <;> omega
      simp only [ge_iff_le, hch, ↓reduceIte, this, decide_false]
    · have hch' : c < h := by omega
      simp only [ge_iff_le, hch, ↓reduceIte]
      by_cases hd5 : d = 5
      · subst hd5
        cases t
        · have hT' : T = false := by cases T <;> simp_all
          subst hT'; simp
        · have hT' : T = true := htie rfl rfl hch'
          subst hT'
          by_cases hc : c % 2 = 0 <;> simp [hc]
          omega
      · have h1 : (T && d == 5 && c % 2 == 0) = false := by simp [hd5]
        rw [h1]
        by_cases h6 : d > 5
        · simp only [h6, ↓reduceIte]; simp; omega
        · have h7 : d < 5 := by omega
          simp only [h6, h7, ↓reduceIte]; simp; omega

/-- The "round up towards the interval" condition `c < lo`. -/
theorem round_E (a : Bool) (L C N : Nat) (v : Bool) (hLC : L < C)
    (hV1 : v = true → a = true ∧ L % 10 ^ N = 0)
    (hV2 : v = false → a = true → L % 10 ^ N = 0 → N = 0) :
    decide (C / 10 ^ N < lo (if a then L else L + 1) N) =
      (C / 10 ^ N == L / 10 ^ N && (!a || !v)) := by
  have hdiv : L / 10 ^ N ≤ C / 10 ^ N := Nat.div_le_div_right (Nat.le_of_lt hLC)
  rw [lo_eq]
  split
  · rename_i h
    obtain ⟨ha, h0⟩ := h
    subst ha
    cases v
    · have hN := hV2 rfl rfl h0
      subst hN
      simp only [Nat.pow_zero, Nat.div_one] at hdiv ⊢
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.not_true, Bool.not_false, Bool.or_true,
        Bool.and_true, beq_iff_eq]
      omega
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.not_true, Bool.or_false, Bool.and_false,
        Bool.false_eq_true, iff_false]
      omega
  · rename_i h
    cases v
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.not_false, Bool.or_true, Bool.and_true, beq_iff_eq]
      omega
    · exact absurd (hV1 rfl) h

/-- The rounded digit stays inside `[lo, hi]`. -/
theorem d0_range (wl C wh N d : Nat) (t : Bool) (hwlC : wl ≤ C) (hCwh : C ≤ wh)
    (hlh : lo wl N ≤ hi wh N) :
    lo wl N ≤ (if specRound (C / 10 ^ N) (lo wl N) (hi wh N) d t then C / 10 ^ N + 1
      else C / 10 ^ N) ∧
    (if specRound (C / 10 ^ N) (lo wl N) (hi wh N) d t then C / 10 ^ N + 1
      else C / 10 ^ N) ≤ hi wh N := by
  have hX := ten_pow_pos N
  have hch : C / 10 ^ N ≤ hi wh N := Nat.div_le_div_right hCwh
  have hlc : lo wl N ≤ C / 10 ^ N + 1 := by
    unfold lo
    calc (wl + 10 ^ N - 1) / 10 ^ N ≤ (C + 10 ^ N) / 10 ^ N := Nat.div_le_div_right (by omega)
      _ = C / 10 ^ N + 1 := Nat.add_div_right _ hX
  have key : ∀ b : Bool, lo wl N ≤ C / 10 ^ N → C / 10 ^ N < hi wh N →
      lo wl N ≤ (if b then C / 10 ^ N + 1 else C / 10 ^ N) ∧
      (if b then C / 10 ^ N + 1 else C / 10 ^ N) ≤ hi wh N := by
    intro b h1 h2; cases b <;> simp <;> omega
  unfold specRound
  by_cases h1 : C / 10 ^ N < lo wl N
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : C / 10 ^ N ≥ hi wh N
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [h1, h2, ↓reduceIte]
      exact key _ (by omega) (by omega)

/-- A digit inside `[lo N, hi N]` has no trailing zero when the shrink stopped at `N`. -/
theorem d0_mod (wl wh N d0 : Nat) (hl : lo wl N ≤ d0) (hh : d0 ≤ hi wh N)
    (hstop : ¬ lo wl (N + 1) ≤ hi wh (N + 1)) : d0 % 10 ≠ 0 := by
  rw [← lo_succ, ← hi_succ] at hstop; omega

/-- At an exact tie (`…5000`) that still has room below `wh`. -/
theorem tie_facts (C wh N : Nat) (ht : tz C N = true) (hd : ld C N = 5)
    (hch : C / 10 ^ N < hi wh N) :
    1 ≤ N ∧ C % 10 ^ N = 5 * 10 ^ (N - 1) ∧ C + 5 * 10 ^ (N - 1) ≤ wh := by
  cases N with
  | zero => simp [ld] at hd
  | succ n =>
    rw [tz_iff] at ht
    simp only [ld] at hd
    have hmod := mod_ten_pow_succ C n
    rw [ht, hd] at hmod
    have hX := ten_pow_pos (n + 1)
    have hdm := Nat.div_add_mod C (10 ^ (n + 1))
    unfold hi at hch
    have h1 : (C / 10 ^ (n + 1) + 1) * 10 ^ (n + 1) ≤ wh :=
      (Nat.le_div_iff_mul_le hX).mp (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h1
    have hp : 10 ^ (n + 1) = 10 ^ n * 10 := by rw [Nat.pow_succ]
    refine ⟨by omega, by simp only [Nat.add_sub_cancel]; omega, ?_⟩
    simp only [Nat.add_sub_cancel]; omega

/-- `c ≥ hi` forces the last digit below `5` (the interval is at least as wide below `C`). -/
theorem digit_lt_five (wl C wh N : Nat) (hsym : C - wl ≤ wh - C) (hwlC : wl ≤ C) (hCwh : C ≤ wh)
    (hcont : ∀ n < N, lo wl (n + 1) ≤ hi wh (n + 1))
    (hhi : hi wh N ≤ C / 10 ^ N) : ld C N < 5 := by
  cases N with
  | zero => simp [ld]
  | succ n =>
    simp only [ld]
    have hsc := hcont n (by omega)
    refine Nat.lt_of_not_le fun hd5 => ?_
    have hY := ten_pow_pos n
    have hX := ten_pow_pos (n + 1)
    have hmod := mod_ten_pow_succ C n
    have hdm := Nat.div_add_mod C (10 ^ (n + 1))
    have hp : 10 ^ (n + 1) = 10 ^ n * 10 := by rw [Nat.pow_succ]
    have h5 : 10 ^ n * 5 ≤ 10 ^ n * (C / 10 ^ n % 10) := Nat.mul_le_mul_left _ hd5
    unfold hi at hhi hsc; unfold lo at hsc
    have hwh : wh < (C / 10 ^ (n + 1) + 1) * 10 ^ (n + 1) :=
      (Nat.div_lt_iff_lt_mul hX).mp (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hwh
    have hlo : (C / 10 ^ (n + 1) + 1) * 10 ^ (n + 1) ≤ wl + 10 ^ (n + 1) - 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    have := (Nat.le_div_iff_mul_le hX).mpr hlo
    omega

end D2DStep4
end CaseStudies.Ryu
