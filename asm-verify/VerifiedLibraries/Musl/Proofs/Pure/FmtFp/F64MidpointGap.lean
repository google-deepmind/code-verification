/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel

/-!
# IEEE-754 `binary64` Midpoint Separation Bound (`VerifiedLibraries.Musl.Pure.FmtFp`)

Proves via kernel-checked continued-fraction gap certificates that no finite nonzero
IEEE-754 `binary64` value (`2^52 ≤ m < 2^53`, `25 ≤ k ≤ 1126`) can lie strictly within
musl `fmt_fp`'s `shrLoop` relative truncation error (`125 / BASE^((prec + 45) / 9)`)
of any `prec`-digit decimal midpoint `(M / 2) * 10^(exp10 - prec + 1)` (`1 ≤ prec ≤ 17`).

This is the sole number-theoretic ingredient proving musl `fmt_fp`'s `%.*g` formatting
is 100% exact on all `binary32` and `binary64` values (while explaining why `binary128`
can differ on `e2_2 < 0` values with `> 37` zeros/nines after a midpoint).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. Pure Modular Exponentiation & Continued-Fraction Gap Checker -/

/-- Fast binary modular exponentiation `base ^ exp % m`. -/
private def powMod (base exp m : Nat) : Nat :=
  go base exp 1
where
  go (b e acc : Nat) : Nat :=
    if h : e = 0 then acc % m
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      go ((b * b) % m) (e / 2) acc'
  termination_by e
  decreasing_by omega

private theorem powMod_go_spec (m : Nat) :
    ∀ (e b acc : Nat), powMod.go m b e acc = (acc * b ^ e) % m := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro b acc
    rw [powMod.go]
    cases e with
    | zero => simp
    | succ e' =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (by omega) (by omega)
      rw [ih ((e' + 1) / 2) hlt]
      have he_eq : e' + 1 = 2 * ((e' + 1) / 2) + (e' + 1) % 2 := (Nat.div_add_mod (e' + 1) 2).symm
      by_cases hodd : (e' + 1) % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        have hpow : b ^ (e' + 1) = b * (b * b) ^ ((e' + 1) / 2) := by
          conv => lhs; rw [he_eq, hodd, Nat.pow_add, Nat.pow_one, Nat.pow_mul, Nat.pow_two, Nat.mul_comm]
        rw [hpow, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
            ← Nat.mul_mod, Nat.mul_assoc]
      · have hev : (e' + 1) % 2 = 0 := by omega
        simp only [hev, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hpow : b ^ (e' + 1) = (b * b) ^ ((e' + 1) / 2) := by
          conv => lhs; rw [he_eq, hev, Nat.add_zero, Nat.pow_mul, Nat.pow_two]
        rw [hpow, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem powMod_spec (base exp m : Nat) :
    powMod base exp m = base ^ exp % m := by
  unfold powMod
  rw [powMod_go_spec, Nat.one_mul]

/-- Check whether convergent `(t, r)` certifies `∀ 1 ≤ m < M, ∀ q, m*A ≠ q*B → B < 10^23 * |m*A - q*B|`. -/
private def cfCheckStep (B M t r : Nat) : Bool :=
  let scale : Nat := 10 ^ 23
  decide (M * r < B) &&
  (decide (M ≤ t) || decide (B < scale * r)) &&
  decide (t * B < scale * (B - M * r))

/-- Euclidean continued-fraction search for a valid gap convergent `(t1, s1, r1)` of `A / B`. -/
private def checkCfLoop (B M : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, t0, r0, t1, r1 =>
    if r1 == 0 then false
    else if cfCheckStep B M t1 r1 then true
    else if M ≤ t1 then false
    else
      let q := r0 / r1
      checkCfLoop B M fuel t1 r1 (q * t1 + t0) (r0 % r1)

private def f64ExpLbNeg (k : Nat) : Nat := (28 * (k - 52) + 92) / 93

private def checkOneF64K (k : Nat) : Bool :=
  let negElb := f64ExpLbNeg k
  -- Verify `2^(k - 53) * 10^(2 - negElb) > 1`, i.e. when `negElb ≥ 2`, `10^(negElb - 2) < 2^(k - 53)`
  let hSlackOk : Bool :=
    if negElb ≥ 2 then decide (10 ^ (negElb - 2) < 2 ^ (k - 53))
    else true
  let uMax := 16 + negElb
  let bExp := k - uMax - 1
  let hCfOk : Bool :=
    if k < uMax + 2 || bExp ≤ 76 then true
    else
      let B := 1 <<< bExp
      let A := powMod 5 uMax B
      checkCfLoop B (2 ^ 53) 200 0 B 1 A
  hSlackOk && hCfOk

private def checkAllF64Ks : Nat → Bool
  | 0 => true
  | i + 1 => checkOneF64K (53 + i) && checkAllF64Ks i

/-! ## 2. Soundness of Continued-Fraction Gap Certificates -/

/-- Unimodular determinant implies divisibility: if `|t0 * s1 - t1 * s0| = 1` and
    `m * s1 = q * t1`, then `t1 ∣ m`. -/
private theorem dvd_of_unimodular {t0 s0 t1 s1 m q : Nat}
    (hunim : t0 * s1 + 1 = t1 * s0 ∨ t1 * s0 + 1 = t0 * s1)
    (heq : m * s1 = q * t1) : t1 ∣ m := by
  rcases hunim with h | h
  · refine ⟨m * s0 - q * t0, ?_⟩
    have h1 : m * (t0 * s1) + m = m * (t1 * s0) := by
      calc m * (t0 * s1) + m = m * (t0 * s1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = m * (t1 * s0) := by rw [h]
    have h2 : m * (t0 * s1) = t1 * (q * t0) := by
      calc m * (t0 * s1) = (m * s1) * t0 := by ac_rfl
        _ = (q * t1) * t0 := by rw [heq]
        _ = t1 * (q * t0) := by ac_rfl
    have h3 : m * (t1 * s0) = t1 * (m * s0) := by ac_rfl
    rw [h2, h3] at h1
    rw [Nat.mul_sub]; omega
  · refine ⟨q * t0 - m * s0, ?_⟩
    have h1 : m * (t1 * s0) + m = m * (t0 * s1) := by
      calc m * (t1 * s0) + m = m * (t1 * s0 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = m * (t0 * s1) := by rw [h]
    have h2 : m * (t0 * s1) = t1 * (q * t0) := by
      calc m * (t0 * s1) = (m * s1) * t0 := by ac_rfl
        _ = (q * t1) * t0 := by rw [heq]
        _ = t1 * (q * t0) := by ac_rfl
    have h3 : m * (t1 * s0) = t1 * (m * s0) := by ac_rfl
    rw [h2, h3] at h1
    rw [Nat.mul_sub]; omega

/-- Core algebraic gap lemma for a single convergent `(t1, s1, r1)` of `A / B`. -/
private theorem cf_step_sound (A B M t0 s0 t1 s1 r1 : Nat)
    (ht1_pos : 1 ≤ t1)
    (hunim : t0 * s1 + 1 = t1 * s0 ∨ t1 * s0 + 1 = t0 * s1)
    (hrem : t1 * A = s1 * B + r1 ∨ s1 * B = t1 * A + r1)
    (hchk : cfCheckStep B M t1 r1 = true) :
    ∀ (m q : Nat), 1 ≤ m → m < M → m * A ≠ q * B →
      B < 10 ^ 23 * (if m * A ≥ q * B then m * A - q * B else q * B - m * A) := by
  simp only [cfCheckStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hMr_lt, ht_or_r⟩, hgap⟩
  intro m q hm1 hmM _hne
  let d : Nat := if m * A ≥ q * B then m * A - q * B else q * B - m * A
  have hd_eq_cases : m * A = q * B + d ∨ q * B = m * A + d := by
    by_cases hge : m * A ≥ q * B
    · left; dsimp only [d]; simp only [hge, ↓reduceIte]; omega
    · right; dsimp only [d]; simp only [hge, ↓reduceIte]; omega
  by_cases hdet : m * s1 = q * t1
  · have hdvd : t1 ∣ m := dvd_of_unimodular hunim hdet
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp at hk; omega
      | succ _ => omega
    rcases ht_or_r with hM_le | hr_big
    · have : t1 ≤ m := by rw [hk]; exact Nat.le_mul_of_pos_right t1 hk_pos
      omega
    · have hq_eq : q = k * s1 := by
        have h1 : q * t1 = (k * s1) * t1 := by rw [← hdet, hk]; ac_rfl
        exact Nat.eq_of_mul_eq_mul_right ht1_pos h1
      have hd_eq : d = k * r1 := by
        have hmA : m * A = k * (t1 * A) := by rw [hk]; ac_rfl
        have hqB : q * B = k * (s1 * B) := by rw [hq_eq]; ac_rfl
        rcases hrem with hr | hr
        · have h1 : m * A = q * B + k * r1 := by rw [hmA, hqB, hr, Nat.mul_add]
          have hge : m * A ≥ q * B := by omega
          dsimp only [d]; simp only [hge, ↓reduceIte]; omega
        · have h1 : q * B = m * A + k * r1 := by rw [hmA, hqB, hr, Nat.mul_add]
          dsimp only [d]
          by_cases hge : m * A ≥ q * B
          · simp only [hge, ↓reduceIte]; omega
          · simp only [hge, ↓reduceIte]; omega
      have : r1 ≤ d := by rw [hd_eq]; exact Nat.le_mul_of_pos_left r1 hk_pos
      have : 10 ^ 23 * r1 ≤ 10 ^ 23 * d := Nat.mul_le_mul_left _ this
      omega
  · -- `m * s1 ≠ q * t1`: pure `Nat` identity gives `B ≤ t1 * d + M * r1`
    have hmr_le : m * r1 ≤ M * r1 := Nat.mul_le_mul_right r1 (Nat.le_of_lt hmM)
    have ht1_mA : t1 * (m * A) = m * (t1 * A) := by ac_rfl
    have ht1_qB : t1 * (q * B) = (q * t1) * B := by ac_rfl
    have hms1_B : m * (s1 * B) = (m * s1) * B := by ac_rfl
    have hB_le : B ≤ t1 * d + M * r1 := by
      have hc_le : ∃ c : Nat, 1 ≤ c ∧ ((m * s1) * B = (q * t1) * B + c * B ∨ (q * t1) * B = (m * s1) * B + c * B) := by
        by_cases hge : m * s1 ≥ q * t1
        · refine ⟨m * s1 - q * t1, by omega, Or.inl ?_⟩
          rw [← Nat.add_mul, show q * t1 + (m * s1 - q * t1) = m * s1 by omega]
        · refine ⟨q * t1 - m * s1, by omega, Or.inr ?_⟩
          rw [← Nat.add_mul, show m * s1 + (q * t1 - m * s1) = q * t1 by omega]
      rcases hc_le with ⟨c, hc1, hcb⟩
      have hB_cB : B ≤ c * B := Nat.le_mul_of_pos_left B hc1
      have htd : t1 * (m * A) = t1 * (q * B) + t1 * d ∨ t1 * (q * B) = t1 * (m * A) + t1 * d := by
        rcases hd_eq_cases with h | h
        · left; rw [h, Nat.mul_add]
        · right; rw [h, Nat.mul_add]
      have hmr_eq : m * (t1 * A) = (m * s1) * B + m * r1 ∨ (m * s1) * B = m * (t1 * A) + m * r1 := by
        rcases hrem with hr | hr
        · left; rw [hr, Nat.mul_add, hms1_B]
        · right; rw [← hms1_B, hr, Nat.mul_add]
      rw [← ht1_mA] at hmr_eq
      rw [← ht1_qB] at hcb
      rcases hcb with hcb | hcb <;> rcases hmr_eq with hmr | hmr <;> rcases htd with htd | htd <;> omega
    have hmul_le : 10 ^ 23 * (B - M * r1) ≤ 10 ^ 23 * (t1 * d) :=
      Nat.mul_le_mul_left _ (by omega)
    have hlt_t1 : t1 * B < t1 * (10 ^ 23 * d) := by
      have : 10 ^ 23 * (t1 * d) = t1 * (10 ^ 23 * d) := by ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt_t1

private theorem checkCfLoop_sound (A B M : Nat) :
    ∀ (fuel t0 s0 r0 t1 s1 r1 : Nat),
      1 ≤ t1 →
      r1 ≤ r0 →
      (t0 * s1 + 1 = t1 * s0 ∨ t1 * s0 + 1 = t0 * s1) →
      ((s0 * B = t0 * A + r0 ∧ t1 * A = s1 * B + r1) ∨
       (t0 * A = s0 * B + r0 ∧ s1 * B = t1 * A + r1)) →
      checkCfLoop B M fuel t0 r0 t1 r1 = true →
      ∀ (m q : Nat), 1 ≤ m → m < M → m * A ≠ q * B →
        B < 10 ^ 23 * (if m * A ≥ q * B then m * A - q * B else q * B - m * A) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [checkCfLoop] at h
  | succ fuel ih =>
    intro t0 s0 r0 t1 s1 r1 ht1 hrle hunim hrem hchk
    unfold checkCfLoop at hchk
    by_cases hr1z : r1 = 0
    · simp [hr1z] at hchk
    · simp only [beq_false_of_ne hr1z, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hstep : cfCheckStep B M t1 r1 = true
      · exact cf_step_sound A B M t0 s0 t1 s1 r1 ht1 hunim
          (hrem.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)) hstep
      · have hstep_f : cfCheckStep B M t1 r1 = false := by
          cases h : cfCheckStep B M t1 r1 <;> simp [h] at hstep ⊢
        simp only [hstep_f, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hMt : M ≤ t1
        · simp [hMt] at hchk
        · simp only [hMt, ↓reduceIte] at hchk
          let q := r0 / r1
          let t2 := q * t1 + t0
          let s2 := q * s1 + s0
          let r2 := r0 % r1
          have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have ht2_pos : 1 ≤ t2 := by
            have := Nat.mul_le_mul hq_pos ht1; dsimp only [t2]; omega
          have hr2_le : r2 ≤ r1 := Nat.le_of_lt (Nat.mod_lt r0 (by omega))
          have hunim2 : t1 * s2 + 1 = t2 * s1 ∨ t2 * s1 + 1 = t1 * s2 := by
            have hid : t1 * s2 + t0 * s1 = t2 * s1 + t1 * s0 := by
              dsimp only [t2, s2]
              rw [Nat.mul_add, Nat.add_mul]
              have : t1 * (q * s1) = q * t1 * s1 := by ac_rfl
              omega
            rcases hunim with h | h
            · right; omega
            · left; omega
          have hrem2 : (s1 * B = t1 * A + r1 ∧ t2 * A = s2 * B + r2) ∨
              (t1 * A = s1 * B + r1 ∧ s2 * B = t2 * A + r2) := by
            have hdm : q * r1 + r2 = r0 := by dsimp only [q, r2]; rw [Nat.mul_comm]; exact Nat.div_add_mod r0 r1
            rcases hrem with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · right
              refine ⟨h1, ?_⟩
              have hq1 : q * (t1 * A) = q * (s1 * B) + q * r1 := by rw [h1, Nat.mul_add]
              dsimp only [t2, s2]; rw [Nat.add_mul, Nat.add_mul]
              have e1 : q * t1 * A = q * (t1 * A) := Nat.mul_assoc _ _ _
              have e2 : q * s1 * B = q * (s1 * B) := Nat.mul_assoc _ _ _
              omega
            · left
              refine ⟨h1, ?_⟩
              have hq1 : q * (s1 * B) = q * (t1 * A) + q * r1 := by rw [h1, Nat.mul_add]
              dsimp only [t2, s2]; rw [Nat.add_mul, Nat.add_mul]
              have e1 : q * t1 * A = q * (t1 * A) := Nat.mul_assoc _ _ _
              have e2 : q * s1 * B = q * (s1 * B) := Nat.mul_assoc _ _ _
              omega
          exact ih t1 s1 r1 t2 s2 r2 ht2_pos hr2_le hunim2 hrem2 hchk

/-! ## 3. Kernel-Verified Certificate for All `binary64` Exponents `53 ≤ k ≤ 1126` -/

private theorem checkAllF64Ks_ok : checkAllF64Ks 1074 = true := by decide +kernel

private theorem checkOneF64K_ok (k : Nat) (hk_lo : 53 ≤ k) (hk_hi : k ≤ 1126) :
    checkOneF64K k = true := by
  have hgen : ∀ n, checkAllF64Ks n = true → ∀ j < n, checkOneF64K (53 + j) = true := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro h j hj
      simp only [checkAllF64Ks, Bool.and_eq_true] at h
      by_cases hj' : j = n
      · subst hj'; exact h.1
      · exact ih h.2 j (by omega)
  have := hgen 1074 checkAllF64Ks_ok (k - 53) (by omega)
  rwa [show 53 + (k - 53) = k by omega] at this

/-! ## 4. Main `binary64` Midpoint Separation Theorem -/

/-- `pow2_bounds_pow10` helper: `2 ^ n ≤ 10 ^ ((28 * n + 92) / 93)` for all `n`. -/
private theorem pow2_le_pow10_upper (n : Nat) : 2 ^ n ≤ 10 ^ ((28 * n + 92) / 93) := by
  have h1 : 2 ^ 93 ≤ 10 ^ 28 := by decide
  let q := n / 93
  let r := n % 93
  have hn : n = 93 * q + r := (Nat.div_add_mod n 93).symm
  have hr : r < 93 := Nat.mod_lt n (by omega)
  have hrem : ∀ r' < 93, 2 ^ r' ≤ 10 ^ ((28 * r' + 92) / 93) := by decide
  have hq_eq : (28 * n + 92) / 93 = 28 * q + (28 * r + 92) / 93 := by
    rw [hn]; omega
  rw [hq_eq, Nat.pow_add, Nat.pow_mul]
  conv => lhs; rw [hn, Nat.pow_add, Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 q) (hrem r hr)

/-- Power of 2 is coprime to power of 5: if `2^a ∣ d * 5^b`, then `2^a ∣ d`. -/
private theorem pow2_dvd_of_mul_pow5 {a b d : Nat} (h : 2 ^ a ∣ d * 5 ^ b) : 2 ^ a ∣ d := by
  have hcop : Nat.Coprime (2 ^ a) (5 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 5)
  exact hcop.dvd_of_dvd_mul_right h

/-- **Main `binary64` Midpoint Separation Theorem (Negative `t`)**:
    For any `binary64` dyadic value `m / 2^k` (`2^52 ≤ m < 2^53`, `25 ≤ k ≤ 1126`),
    precision `1 ≤ prec ≤ 17`, decimal exponent `exp10` with `10^exp10 ≤ m / 2^k < 10^(exp10 + 1)`,
    and `u = prec - 1 - exp10 ≥ 1` with `k ≥ u + 2`, if `m * 5^u ≠ M * 2^(k - u - 1)`, then
    `125 * (m * 5^u) < |m * 5^u - M * 2^(k - u - 1)| * BASE ^ ((prec + 45) / 9)`. -/
theorem f64_midpoint_gap_neg (m k prec u M : Nat) (exp10 : Int)
    (hm_lo : 2 ^ 52 ≤ m) (hm_hi : m < 2 ^ 53)
    (hk_lo : 25 ≤ k) (hk_hi : k ≤ 1126)
    (hp_lo : 1 ≤ prec) (hp_hi : prec ≤ 17)
    (hu_eq : Int.ofNat u = Int.ofNat prec - 1 - exp10)
    (hu_pos : 1 ≤ u) (hku : u + 2 ≤ k)
    (hexp_lo : (if exp10 ≥ 0 then 10 ^ exp10.toNat * 2 ^ k else 2 ^ k) ≤
               (if exp10 ≥ 0 then m else m * 10 ^ (-exp10).toNat))
    (hexp_hi : (if exp10 + 1 ≥ 0 then m else m * 10 ^ (-(exp10 + 1)).toNat) <
               (if exp10 + 1 ≥ 0 then 10 ^ (exp10 + 1).toNat * 2 ^ k else 2 ^ k))
    (hne : m * 5 ^ u ≠ M * 2 ^ (k - u - 1)) :
    let B := 2 ^ (k - u - 1)
    let d := if m * 5 ^ u ≥ M * B then m * 5 ^ u - M * B else M * B - m * 5 ^ u
    125 * (m * 5 ^ u) < d * BASE ^ ((prec + 45) / 9) := by
  intro B d
  have hd_pos : 1 ≤ d := by dsimp only [d, B]; split <;> omega
  -- First show `m * 5^u < 2 * 10^prec * B` from `hexp_hi`
  have hm5u_lt : m * 5 ^ u < 2 * 10 ^ prec * B := by
    have h2B : 2 ^ k = 2 * 2 ^ u * B := by
      dsimp only [B]
      have : 2 * 2 ^ u * 2 ^ (k - u - 1) = 2 ^ (1 + u + (k - u - 1)) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [this]; apply congrArg (2 ^ ·); omega
    have h10u : 10 ^ u = 2 ^ u * 5 ^ u := by rw [← Nat.mul_pow]
    by_cases he1 : exp10 + 1 ≥ 0
    · simp only [he1, ↓reduceIte] at hexp_hi
      have hu_add : u + (exp10 + 1).toNat = prec := by
        simp only [Int.ofNat_eq_natCast] at hu_eq; omega
      have hmul := Nat.mul_lt_mul_of_pos_right hexp_hi (Nat.pow_pos (a := 5) (n := u) (by omega))
      have hrhs : 10 ^ (exp10 + 1).toNat * 2 ^ k * 5 ^ u = 2 * 10 ^ prec * B := by
        rw [h2B, ← hu_add, Nat.pow_add, h10u]; ac_rfl
      omega
    · simp only [he1, ↓reduceIte] at hexp_hi
      have hu_eq' : u = prec + (-(exp10 + 1)).toNat := by
        simp only [Int.ofNat_eq_natCast] at hu_eq; omega
      have h5split : 5 ^ u = 5 ^ prec * 5 ^ (-(exp10 + 1)).toNat := by rw [hu_eq', Nat.pow_add]
      have h2split : 2 ^ u = 2 ^ prec * 2 ^ (-(exp10 + 1)).toNat := by rw [hu_eq', Nat.pow_add]
      have h10neg : 10 ^ (-(exp10 + 1)).toNat = 2 ^ (-(exp10 + 1)).toNat * 5 ^ (-(exp10 + 1)).toNat := by
        rw [← Nat.mul_pow]
      have h10p : 10 ^ prec = 2 ^ prec * 5 ^ prec := by rw [← Nat.mul_pow]
      have hmul := Nat.mul_lt_mul_of_pos_right hexp_hi (Nat.pow_pos (a := 5) (n := prec) (by omega))
      have hlhs : m * 10 ^ (-(exp10 + 1)).toNat * 5 ^ prec = (m * 5 ^ u) * 2 ^ (-(exp10 + 1)).toNat := by
        rw [h10neg, h5split]; ac_rfl
      have hrhs : 2 ^ k * 5 ^ prec = (2 * 10 ^ prec * B) * 2 ^ (-(exp10 + 1)).toNat := by
        rw [h2B, h2split, h10p]; ac_rfl
      rw [hlhs, hrhs] at hmul
      exact Nat.lt_of_mul_lt_mul_right hmul
  -- It suffices to prove `B < 10 ^ (42 - prec) * d` (since `BASE^((prec+45)/9) ≥ 10^45`)
  have hBase_ge : 10 ^ 45 ≤ BASE ^ ((prec + 45) / 9) := by
    have h5 : 5 ≤ (prec + 45) / 9 := by omega
    have h1 : BASE ^ 5 ≤ BASE ^ ((prec + 45) / 9) := Nat.pow_le_pow_right base_pos h5
    have h2 : BASE ^ 5 = 10 ^ 45 := by decide
    omega
  suffices hB_gap : B < 10 ^ (42 - prec) * d by
    have h1 : 125 * (m * 5 ^ u) < 125 * (2 * 10 ^ prec * B) :=
      Nat.mul_lt_mul_of_pos_left hm5u_lt (by omega)
    have h2 : 125 * (2 * 10 ^ prec * B) < 10 ^ (prec + 3) * B := by
      have h10 : 10 ^ (prec + 3) = 1000 * 10 ^ prec := by
        rw [Nat.pow_add, Nat.mul_comm]
      rw [h10]
      have hpos : 0 < 10 ^ prec * B := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have hl : 125 * (2 * 10 ^ prec * B) = 250 * (10 ^ prec * B) := by
        rw [Nat.mul_assoc 2, ← Nat.mul_assoc 125 2]
      have hr : 1000 * 10 ^ prec * B = 1000 * (10 ^ prec * B) := Nat.mul_assoc _ _ _
      omega
    have h3 : 10 ^ (prec + 3) * B < 10 ^ 45 * d := by
      have hmul := Nat.mul_lt_mul_of_pos_left hB_gap (Nat.pow_pos (a := 10) (n := prec + 3) (by omega))
      have hpow : 10 ^ (prec + 3) * 10 ^ (42 - prec) = 10 ^ 45 := by
        rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
      rw [← Nat.mul_assoc, hpow] at hmul; exact hmul
    have h4 : 10 ^ 45 * d ≤ d * BASE ^ ((prec + 45) / 9) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d hBase_ge
    omega
  -- Now prove `B < 10 ^ (42 - prec) * d`
  by_cases htriv : k - u - 1 ≤ 76
  · have hB_le : B ≤ 2 ^ 76 := Nat.pow_le_pow_right (by omega) htriv
    have h2_76 : 2 ^ 76 < 10 ^ 23 := by decide
    have h10_le : 10 ^ 23 ≤ 10 ^ (42 - prec) := Nat.pow_le_pow_right (by omega) (by omega)
    have h10_d : 10 ^ (42 - prec) ≤ 10 ^ (42 - prec) * d := Nat.le_mul_of_pos_right _ hd_pos
    omega
  · -- `k - u - 1 > 76`, so `k ≥ 79 ≥ 53`!
    have hk53 : 53 ≤ k := by omega
    have hchk := checkOneF64K_ok k hk53 hk_hi
    simp only [checkOneF64K, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hSlackChk, hCfChk⟩
    let negElb := f64ExpLbNeg k
    let uMax := 16 + negElb
    -- Show `-Int.ofNat negElb ≤ exp10` using `pow2_le_pow10_upper`
    have hexp_ge_lb : -Int.ofNat negElb ≤ exp10 := by
      by_cases he0 : exp10 ≥ 0
      · simp only [Int.ofNat_eq_natCast]; omega
      · by_cases he1 : exp10 + 1 ≥ 0
        · have : 1 ≤ negElb := by dsimp only [negElb, f64ExpLbNeg]; omega
          simp only [Int.ofNat_eq_natCast]; omega
        · simp only [he1, ↓reduceIte] at hexp_hi
          have h1 : 2 ^ 52 * 10 ^ (-(exp10 + 1)).toNat < 2 ^ k := by
            have := Nat.mul_le_mul_right (10 ^ (-(exp10 + 1)).toNat) hm_lo; omega
          have h2 : 2 ^ k = 2 ^ 52 * 2 ^ (k - 52) := by
            rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
          rw [h2] at h1
          have h3 : 10 ^ (-(exp10 + 1)).toNat < 2 ^ (k - 52) := Nat.lt_of_mul_lt_mul_left h1
          have h4 : 2 ^ (k - 52) ≤ 10 ^ negElb := pow2_le_pow10_upper (k - 52)
          have h5 : (-(exp10 + 1)).toNat < negElb := by
            by_cases hlt : (-(exp10 + 1)).toNat < negElb
            · exact hlt
            · have : 10 ^ negElb ≤ 10 ^ (-(exp10 + 1)).toNat := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          simp only [Int.ofNat_eq_natCast]; omega
    -- Show `exp10 ≤ -Int.ofNat negElb + 1` using `hSlackChk`
    have hexp_le_lb1 : exp10 ≤ -Int.ofNat negElb + 1 := by
      by_cases hneg2 : negElb ≥ 2
      · have hneg2' : f64ExpLbNeg k ≥ 2 := hneg2
        simp only [hneg2', ↓reduceIte, decide_eq_true_eq] at hSlackChk
        have hm_pow : m * 10 ^ (negElb - 2) < 2 ^ k := by
          have h1 : m * 10 ^ (negElb - 2) < 2 ^ 53 * 2 ^ (k - 53) :=
            Nat.mul_lt_mul_of_lt_of_lt hm_hi hSlackChk
          have h2 : 2 ^ 53 * 2 ^ (k - 53) = 2 ^ k := by
            rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
          omega
        by_cases he0 : exp10 ≥ 0
        · simp only [he0, ↓reduceIte] at hexp_lo
          have : 2 ^ k ≤ m := by
            have := Nat.pow_pos (a := 10) (n := exp10.toNat) (by omega)
            have := Nat.le_mul_of_pos_left (2 ^ k) this
            omega
          have : m ≤ m * 10 ^ (negElb - 2) := Nat.le_mul_of_pos_right m (Nat.pow_pos (by omega))
          omega
        · simp only [he0, ↓reduceIte] at hexp_lo
          have hlt_exp : negElb - 2 < (-exp10).toNat := by
            by_cases hlt : negElb - 2 < (-exp10).toNat
            · exact hlt
            · have : 10 ^ (-exp10).toNat ≤ 10 ^ (negElb - 2) := Nat.pow_le_pow_right (by omega) (by omega)
              have : m * 10 ^ (-exp10).toNat ≤ m * 10 ^ (negElb - 2) := Nat.mul_le_mul_left m this
              omega
          simp only [Int.ofNat_eq_natCast]; omega
      · dsimp only [negElb, f64ExpLbNeg] at hneg2; omega
    -- Therefore `u ≤ uMax` and `delta = uMax - u ≤ 18 - prec`!
    have hu_le : u ≤ uMax := by
      dsimp only [uMax]; simp only [Int.ofNat_eq_natCast] at hu_eq hexp_ge_lb; omega
    let delta := uMax - u
    have hdelta_le : delta ≤ 18 - prec := by
      dsimp only [delta, uMax]; simp only [Int.ofNat_eq_natCast] at hu_eq hexp_le_lb1; omega
    -- Check `k ≥ uMax + 2` (otherwise `k - u - 1 ≤ delta ≤ 17`, contradicting `¬ htriv`!)
    have hkuMax : uMax + 2 ≤ k := by omega
    let bExp' := k - uMax - 1
    let B' := 2 ^ bExp'
    have hB_eq : B = B' * 2 ^ delta := by
      dsimp only [B, B', bExp']
      rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
    by_cases hdvd : B' ∣ d
    · rcases hdvd with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by cases c with | zero => simp at hc; omega | succ _ => omega
      have hd_ge : B' ≤ d := by rw [hc]; exact Nat.le_mul_of_pos_right B' hc_pos
      have h2d_lt : 2 ^ delta < 10 ^ (42 - prec) := by
        have h1 : 2 ^ delta ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ 17 < 10 ^ 25 := by decide
        have h3 : 10 ^ 25 ≤ 10 ^ (42 - prec) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hB_eq, Nat.mul_comm B' (2 ^ delta)]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2d_lt (Nat.pow_pos (by omega)))
        (Nat.mul_le_mul_left _ hd_ge)
    · -- `¬ (B' ∣ d)` -> `¬ (B' ∣ d * 5^delta)` -> apply `checkCfLoop_sound`!
      have hnot_dvd5 : ¬ (B' ∣ d * 5 ^ delta) := fun h => hdvd (pow2_dvd_of_mul_pow5 h)
      have hB'_pos : 0 < B' := Nat.pow_pos (by omega)
      have hB'_eq_shl : (1 <<< bExp') = B' := by
        dsimp only [B']; rw [Nat.shiftLeft_eq, Nat.one_mul]
      by_cases hbExp_le : bExp' ≤ 76
      · have hB'_le : B' ≤ 2 ^ 76 := Nat.pow_le_pow_right (by omega) hbExp_le
        have h2_76 : 2 ^ 76 < 10 ^ 23 := by decide
        have h2d_le : 2 ^ delta ≤ 10 ^ delta := Nat.pow_le_pow_left (by omega) delta
        have h10_sum : 10 ^ 23 * 10 ^ delta ≤ 10 ^ (42 - prec) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : B' * 2 ^ delta < 10 ^ 23 * 10 ^ delta :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) h2d_le (Nat.pow_pos (by omega))
        rw [hB_eq]
        have h2 : 10 ^ (42 - prec) ≤ 10 ^ (42 - prec) * d := Nat.le_mul_of_pos_right _ hd_pos
        omega
      · have hcond_f : (decide (k < uMax + 2) || decide (bExp' ≤ 76)) = false := by
          simp [show ¬ (k < uMax + 2) by omega, hbExp_le]
        dsimp only [negElb, uMax, bExp'] at hCfChk hcond_f ⊢
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte] at hCfChk
        rw [hB'_eq_shl, powMod_spec] at hCfChk
        let A := 5 ^ uMax % B'
        have hA_lt : A < B' := Nat.mod_lt _ hB'_pos
        have hcf := checkCfLoop_sound A B' (2 ^ 53) 200 0 1 B' 1 0 A
          (by omega) (Nat.le_of_lt hA_lt) (Or.inl (by simp)) (Or.inl ⟨by simp, by simp⟩) hCfChk
        -- Connect `d * 5^delta` to `|m * A - q' * B'|`
        have huMax_eq : u + delta = uMax := by dsimp only [delta]; omega
        have h5max : 5 ^ uMax = (5 ^ uMax / B') * B' + A := by
          dsimp only [A]; rw [Nat.mul_comm _ B']; exact (Nat.div_add_mod (5 ^ uMax) B').symm
        -- Let `X = m * 5^uMax`, `Y = M * 10^delta * B'`, note `|X - Y| = d * 5^delta`
        have hXY : (m * 5 ^ uMax ≥ M * 10 ^ delta * B' ∧ m * 5 ^ uMax - M * 10 ^ delta * B' = d * 5 ^ delta) ∨
            (M * 10 ^ delta * B' ≥ m * 5 ^ uMax ∧ M * 10 ^ delta * B' - m * 5 ^ uMax = d * 5 ^ delta) := by
          have hmul_eq : m * 5 ^ uMax = (m * 5 ^ u) * 5 ^ delta := by
            rw [← huMax_eq, Nat.pow_add, Nat.mul_assoc]
          have hMB_eq : M * 10 ^ delta * B' = (M * B) * 5 ^ delta := by
            rw [hB_eq, show 10 ^ delta = 2 ^ delta * 5 ^ delta by rw [← Nat.mul_pow]]; ac_rfl
          rw [hmul_eq, hMB_eq]
          dsimp only [d]
          split
          · left; refine ⟨Nat.mul_le_mul_right _ (by assumption), ?_⟩; rw [Nat.sub_mul]
          · right; refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩; rw [Nat.sub_mul]
        -- Express `m * A` modulo `B'`: let `rMod = (m * A) % B'`, `qMod = (m * A) / B'`
        -- Either `m * A - qMod * B' = rMod` or `(qMod + 1) * B' - m * A = B' - rMod`,
        -- and `d * 5^delta` is congruent to `± rMod (mod B')`, hence `d * 5^delta ≥ min rMod (B' - rMod)`!
        let rMod := (m * A) % B'
        let qMod := (m * A) / B'
        have hrMod_lt : rMod < B' := Nat.mod_lt _ hB'_pos
        have hdm_mA : qMod * B' + rMod = m * A := by
          dsimp only [qMod, rMod]; rw [Nat.mul_comm _ B']; exact Nat.div_add_mod (m * A) B'
        have hmA_mod : (m * 5 ^ uMax) % B' = rMod := by
          dsimp only [rMod]
          rw [h5max, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
        have hrMod_nz : rMod ≠ 0 := by
          intro hz
          have hdvd_m5 : B' ∣ m * 5 ^ uMax := Nat.dvd_of_mod_eq_zero (by rw [hmA_mod, hz])
          rcases hXY with ⟨hge, hsub⟩ | ⟨hge, hsub⟩
          · have : B' ∣ m * 5 ^ uMax - M * 10 ^ delta * B' :=
              Nat.dvd_sub hdvd_m5 (Nat.dvd_mul_left B' _)
            rw [hsub] at this; exact hnot_dvd5 this
          · have : B' ∣ M * 10 ^ delta * B' - m * 5 ^ uMax :=
              Nat.dvd_sub (Nat.dvd_mul_left B' _) hdvd_m5
            rw [hsub] at this; exact hnot_dvd5 this
        have hgap_lo : B' < 10 ^ 23 * rMod := by
          have h1 := hcf m qMod (by omega) hm_hi (by omega)
          have hge : m * A ≥ qMod * B' := by omega
          have h2 : (if m * A ≥ qMod * B' then m * A - qMod * B' else qMod * B' - m * A) = rMod := by
            simp only [hge, ↓reduceIte]; omega
          rwa [h2] at h1
        have hgap_hi : B' < 10 ^ 23 * (B' - rMod) := by
          have h1 := hcf m (qMod + 1) (by omega) hm_hi (by rw [Nat.add_mul, Nat.one_mul]; omega)
          have hnge : ¬ (m * A ≥ (qMod + 1) * B') := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (if m * A ≥ (qMod + 1) * B' then m * A - (qMod + 1) * B' else (qMod + 1) * B' - m * A) = B' - rMod := by
            simp only [hnge, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]; omega
          rwa [h2] at h1
        have hd5_ge : rMod ≤ d * 5 ^ delta ∨ B' - rMod ≤ d * 5 ^ delta := by
          rcases hXY with ⟨hge, hsub⟩ | ⟨hge, hsub⟩
          · left
            have hm_eq : (d * 5 ^ delta) % B' = rMod := by
              rw [← hsub, ← hmA_mod]
              have : m * 5 ^ uMax = (m * 5 ^ uMax - M * 10 ^ delta * B') + (M * 10 ^ delta) * B' := by omega
              conv => rhs; rw [this, Nat.add_mul_mod_self_right]
            rw [← hm_eq]; exact Nat.mod_le _ _
          · right
            have hm_eq : (d * 5 ^ delta) % B' = B' - rMod := by
              have hadd : (d * 5 ^ delta) + m * 5 ^ uMax = (M * 10 ^ delta) * B' := by omega
              have hmod0 : ((d * 5 ^ delta) % B' + rMod) % B' = 0 := by
                rw [← hmA_mod, ← Nat.add_mod, hadd, Nat.mul_mod_left]
              have hlt1 : (d * 5 ^ delta) % B' < B' := Nat.mod_lt _ hB'_pos
              by_cases hsum : (d * 5 ^ delta) % B' + rMod < B'
              · rw [Nat.mod_eq_of_lt hsum] at hmod0; omega
              · have hsub' : ((d * 5 ^ delta) % B' + rMod) - B' < B' := by omega
                have hmod' : ((d * 5 ^ delta) % B' + rMod) % B' = ((d * 5 ^ delta) % B' + rMod) - B' := by
                  have : (d * 5 ^ delta) % B' + rMod = ((d * 5 ^ delta) % B' + rMod - B') + 1 * B' := by omega
                  conv => lhs; rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub']
                omega
            rw [← hm_eq]; exact Nat.mod_le _ _
        have hB'_lt : B' < 10 ^ 23 * (d * 5 ^ delta) := by
          rcases hd5_ge with h | h
          · exact Nat.lt_of_lt_of_le hgap_lo (Nat.mul_le_mul_left _ h)
          · exact Nat.lt_of_lt_of_le hgap_hi (Nat.mul_le_mul_left _ h)
        -- Multiply by `2^delta`: `B = B' * 2^delta < 10^(23 + delta) * d ≤ 10^(42 - prec) * d`!
        have hmul2 := Nat.mul_lt_mul_of_pos_right hB'_lt (Nat.pow_pos (a := 2) (n := delta) (by omega))
        have hrhs_eq : 10 ^ 23 * (d * 5 ^ delta) * 2 ^ delta = 10 ^ (23 + delta) * d := by
          rw [Nat.pow_add, show 10 ^ delta = 2 ^ delta * 5 ^ delta by rw [← Nat.mul_pow]]; ac_rfl
        have hpow_le : 10 ^ (23 + delta) ≤ 10 ^ (42 - prec) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle_fin : 10 ^ (23 + delta) * d ≤ 10 ^ (42 - prec) * d := Nat.mul_le_mul_right d hpow_le
        rw [hB_eq]; omega

end

end VerifiedLibraries.Musl.Pure.FmtFp
