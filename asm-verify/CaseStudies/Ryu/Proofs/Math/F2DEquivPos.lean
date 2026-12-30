/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DEquivCore
public import CaseStudies.Ryu.Proofs.Math.F2DTable

/-!
# Step 3 of `f2d` for `e2 ≥ 0` (`CaseStudies.Ryu.Proofs.F2DEquivPos`)

- **Role**: `Role::Proof` (untrusted). Establishes `F2DEq.Hyp` for `f2dStep3Pos`: the scale is
  `S = 2^e2`, the entry level `q = log10Pow2 e2` and the base exponent `k0 = 0`.
- **Key export**: `F2DEq.pos_hyp`.
- **Generic tie lemmas** (also usable for `e2 < 0`): `F2DEq.tie_decomp`, `F2DEq.tie_pow5`,
  `F2DEq.tie_not_pow2`, `F2DEq.tz_of_dvd`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace F2DEq

/-! ## 1. Divisibility helpers -/

theorem ten_pow_eq (k : Nat) : 10 ^ k = 5 ^ k * 2 ^ k := by
  rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]

theorem pow5_dvd_mul_pow2 (k x e : Nat) : 5 ^ k ∣ x * 2 ^ e ↔ 5 ^ k ∣ x :=
  ⟨fun h => Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow k e (by decide)) h,
   fun h => Nat.dvd_mul_right_of_dvd h _⟩

theorem pow5_of_ten {k x e : Nat} (h : 10 ^ k ∣ x * 2 ^ e) : 5 ^ k ∣ x :=
  (pow5_dvd_mul_pow2 k x e).1 (Nat.dvd_trans ⟨2 ^ k, ten_pow_eq k⟩ h)

theorem ten_dvd_iff (k x e : Nat) (hk : k ≤ e) : 10 ^ k ∣ x * 2 ^ e ↔ 5 ^ k ∣ x := by
  refine ⟨pow5_of_ten, ?_⟩
  rintro ⟨t, rfl⟩
  refine ⟨t * 2 ^ (e - k), ?_⟩
  have h2 : 2 ^ e = 2 ^ k * 2 ^ (e - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [h2, ten_pow_eq]
  ac_rfl

theorem five_dvd_of_pow {n x : Nat} (hn : n ≠ 0) (h : 5 ^ n ∣ x) : 5 ∣ x :=
  Nat.dvd_trans (by simpa using Nat.pow_dvd_pow 5 (Nat.one_le_iff_ne_zero.2 hn)) h

theorem not_dvd_succ {k x : Nat} (h : ¬ 10 ^ k ∣ x) : ¬ 10 ^ (k + 1) ∣ x :=
  fun h' => h (Nat.dvd_trans (Nat.pow_dvd_pow 10 (Nat.le_succ k)) h')

theorem mult5_iff (x k : Nat) : multipleOfPowerOf5 x k = true ↔ 5 ^ k ∣ x := by
  unfold multipleOfPowerOf5
  rw [beq_iff_eq]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem mult5_false (x k : Nat) : multipleOfPowerOf5 x k = false ↔ ¬ 5 ^ k ∣ x := by
  rw [← mult5_iff, Bool.not_eq_true]

/-- A non-zero `x < 2^26` with `x % 4 ≠ 1` is not a multiple of `5^n` for `n ≥ 11`. -/
theorem not_pow5_dvd (x n : Nat) (hn : 11 ≤ n) (hx : x < 2 ^ 26) (h0 : x ≠ 0)
    (h4 : x % 4 ≠ 1) : ¬ 5 ^ n ∣ x := by
  rintro ⟨t, rfl⟩
  have h11 : (2 : Nat) ^ 26 < 5 ^ n * 2 :=
    Nat.lt_of_lt_of_le (by decide : (2 : Nat) ^ 26 < 5 ^ 11 * 2)
      (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) hn))
  have hm : 5 ^ n % 4 = 1 := by rw [Nat.pow_mod]; simp
  obtain rfl | rfl | ht : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
  · exact h0 (Nat.mul_zero _)
  · rw [Nat.mul_one] at h4; exact h4 hm
  · have : 5 ^ n * 2 ≤ 5 ^ n * t := Nat.mul_le_mul_left _ ht
    omega

theorem wsub32_zero (a : Nat) (h : a < 2 ^ 32) : wsub32 a 0 = a := by
  unfold wsub32; rw [Nat.sub_zero, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem wsub32_one (a : Nat) (h1 : 1 ≤ a) (h : a < 2 ^ 32) : wsub32 a 1 = a - 1 := by
  unfold wsub32
  rw [show 2 ^ 32 - 1 + a = (a - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Ties: a digit `5` above a run of zeros -/

theorem tz_of_dvd (C q : Nat) (h : 10 ^ q ∣ C) : tzAt C q = true ∧ ldAt C q = 0 := by
  obtain ⟨t, rfl⟩ := h
  rcases q with _ | q
  · simp [tzAt, ldAt, Nat.mod_one]
  · have hP : 0 < 10 ^ q := Nat.pow_pos (by decide)
    have h10 : 10 ^ (q + 1) * t = 10 ^ q * (10 * t) := by rw [Nat.pow_succ]; ac_rfl
    refine ⟨?_, ?_⟩
    · simp only [tzAt, Nat.add_sub_cancel, h10, Nat.mul_mod_right, beq_self_eq_true]
    · simp only [ldAt, Nat.add_sub_cancel, h10, Nat.mul_div_cancel_left _ hP,
        Nat.add_one_ne_zero, ↓reduceIte, Nat.mul_mod_right]

theorem tie_decomp (C f : Nat) (hf : f ≠ 0) (h5 : ldAt C f = 5) (htz : tzAt C f = true) :
    C = 10 ^ (f - 1) * (C / 10 ^ (f - 1)) ∧ C / 10 ^ (f - 1) % 10 = 5 := by
  unfold tzAt at htz
  unfold ldAt at h5
  rw [beq_iff_eq] at htz
  simp only [hf, ↓reduceIte] at h5
  exact ⟨(Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htz)).symm, h5⟩

theorem tie_pow5 (C f : Nat) (hf : f ≠ 0) (h5 : ldAt C f = 5) (htz : tzAt C f = true) :
    5 ^ f ∣ C := by
  obtain ⟨hC, hX⟩ := tie_decomp C f hf h5 htz
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hC hX
  generalize C / 10 ^ g = X at hC hX
  subst hC
  obtain ⟨u, rfl⟩ : 5 ∣ X := ⟨X / 5, by omega⟩
  refine ⟨2 ^ g * u, ?_⟩
  rw [ten_pow_eq, Nat.pow_succ]
  ac_rfl

theorem tie_not_pow2 (C f : Nat) (hf : f ≠ 0) (h5 : ldAt C f = 5) (htz : tzAt C f = true) :
    ¬ 2 ^ f ∣ C := by
  obtain ⟨hC, hX⟩ := tie_decomp C f hf h5 htz
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hC hX
  generalize C / 10 ^ g = X at hC hX
  subst hC
  intro h
  rw [ten_pow_eq, Nat.pow_succ, Nat.mul_comm (5 ^ g), Nat.mul_assoc] at h
  have h2 := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) h)
  have hx : X % 2 = 1 := by omega
  rw [Nat.mul_mod, Nat.pow_mod, hx] at h2
  simp at h2

/-! ## 3. The model, restated -/

/-- Step 3's shift for `e2 ≥ 0`. -/
@[expose] def pI (e2 : Nat) : Nat := 61 + pow5bits (log10Pow2 e2) - 1 + log10Pow2 e2 - e2

/-- Step 3's products for `e2 ≥ 0`. -/
@[expose] def pP (e2 v : Nat) : Nat := mulPow5InvDivPow2 v (log10Pow2 e2) (pI e2)

/-- Step 3's `last_removed_digit` for `e2 ≥ 0`. -/
@[expose] def pLrd (e2 m sh : Nat) : Nat :=
  if log10Pow2 e2 ≠ 0 ∧ wsub32 (pP e2 (4 * m + 2)) 1 / 10 ≤ pP e2 (4 * m - 1 - sh) / 10 then
    mulPow5InvDivPow2 (4 * m) (log10Pow2 e2 - 1)
      (61 + pow5bits (log10Pow2 e2 - 1) - 1 + log10Pow2 e2 - 1 - e2) % 10
  else 0

theorem pos_unfold (e2 m sh : Nat) (ab : Bool) :
    f2dStep3Pos e2 m sh ab =
      if log10Pow2 e2 ≤ 9 then
        if 4 * m % 5 = 0 then
          ⟨pP e2 (4 * m), pP e2 (4 * m + 2), pP e2 (4 * m - 1 - sh), log10Pow2 e2, false,
            multipleOfPowerOf5 (4 * m) (log10Pow2 e2), pLrd e2 m sh⟩
        else if ab then
          ⟨pP e2 (4 * m), pP e2 (4 * m + 2), pP e2 (4 * m - 1 - sh), log10Pow2 e2,
            multipleOfPowerOf5 (4 * m - 1 - sh) (log10Pow2 e2), false, pLrd e2 m sh⟩
        else
          ⟨pP e2 (4 * m), wsub32 (pP e2 (4 * m + 2))
              (if multipleOfPowerOf5 (4 * m + 2) (log10Pow2 e2) then 1 else 0),
            pP e2 (4 * m - 1 - sh), log10Pow2 e2, false, false, pLrd e2 m sh⟩
      else
        ⟨pP e2 (4 * m), pP e2 (4 * m + 2), pP e2 (4 * m - 1 - sh), log10Pow2 e2, false, false,
          pLrd e2 m sh⟩ := rfl

/-- `10^q ≤ 2^e2 < 10^(q+1)`, `q ≤ e2` and `q < 32` for every `e2 < 103`. -/
@[expose] def posRange (e2 : Nat) : Bool :=
  withNat (log10Pow2 e2) fun q =>
  withNat (2 ^ e2) fun p2 =>
  Nat.ble (10 ^ q) p2 && Nat.blt p2 (10 ^ (q + 1)) &&
    Nat.ble q e2 && Nat.blt q 32

private theorem posRange_c1 : checkRange posRange 0 35 = true := by decide +kernel
private theorem posRange_c2 : checkRange posRange 35 35 = true := by decide +kernel
private theorem posRange_c3 : checkRange posRange 70 33 = true := by decide +kernel

theorem posRange_all : allBelow posRange 103 = true :=
  allBelow_of_checkRange <|
    checkRange_add posRange 0 70 33
      (checkRange_add posRange 0 35 35 posRange_c1 posRange_c2)
      posRange_c3

theorem pos_range (e2 : Nat) (he : e2 < 103) :
    10 ^ log10Pow2 e2 ≤ 2 ^ e2 ∧ 2 ^ e2 < 10 ^ (log10Pow2 e2 + 1) ∧ log10Pow2 e2 ≤ e2 ∧
      log10Pow2 e2 < 32 := by
  have h := allBelow_spec posRange_all he
  simp only [posRange, withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem pP_eq (e2 v : Nat) (he : e2 < 103) (hv : v ≤ 2 ^ 26) :
    pP e2 v = v * 2 ^ e2 / 10 ^ log10Pow2 e2 := f2d_pos_exact e2 v he hv

theorem pLrd_eq {e2 m sh : Nat} (he : e2 < 103) (hm : m < 2 ^ 24) :
    pLrd e2 m sh = lrdOf m sh (2 ^ e2) (log10Pow2 e2) := by
  unfold pLrd lrdOf
  rw [pP_eq e2 (4 * m + 2) he (by omega), pP_eq e2 (4 * m - 1 - sh) he (by omega)]
  by_cases hq0 : log10Pow2 e2 = 0
  · simp [hq0]
  · rw [f2d_pos_lrd_exact e2 (4 * m) he (by omega) hq0]; rfl

/-! ## 4. The branch obligations -/

section Branches

variable {e2 m sh q : Nat}

theorem lo_false (h : m % 2 = 0 → ¬ 10 ^ (q + 1) ∣ fL m sh (2 ^ e2)) :
    LoOk m sh (2 ^ e2) q false :=
  ⟨fun hm => ⟨(fun h' => by cases h'), fun _ h0 => h hm (Nat.dvd_of_mod_eq_zero h0)⟩,
   fun _ => rfl⟩

theorem lo_five (h5 : 4 * m % 5 = 0) (hm1 : 1 ≤ m) (hsh : sh ≤ 1) :
    LoOk m sh (2 ^ e2) q false :=
  lo_false fun _ hd => by
    have := five_dvd_of_pow (Nat.succ_ne_zero q)
      (pow5_of_ten (x := 4 * m - 1 - sh) hd)
    omega

theorem lo_even (hqe : q ≤ e2) (hab : m % 2 = 0) :
    LoOk m sh (2 ^ e2) q (multipleOfPowerOf5 (4 * m - 1 - sh) q) := by
  refine ⟨fun _ => ⟨fun h => ?_, fun h h0 => ?_⟩, fun h => absurd hab h⟩
  · exact Nat.mod_eq_zero_of_dvd ((ten_dvd_iff q (4 * m - 1 - sh) e2 hqe).2 ((mult5_iff _ _).1 h))
  · exact not_dvd_succ (fun hd => (mult5_false _ _).1 h ((ten_dvd_iff q _ e2 hqe).1 hd))
      (Nat.dvd_of_mod_eq_zero h0)

theorem lo_odd (hab : m % 2 ≠ 0) : LoOk m sh (2 ^ e2) q false :=
  ⟨fun h => absurd h hab, fun _ => rfl⟩

theorem lo_big (hq : 10 ≤ q) (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) (hsh : sh ≤ 1) :
    LoOk m sh (2 ^ e2) q false :=
  lo_false fun _ hd =>
    not_pow5_dvd (4 * m - 1 - sh) (q + 1) (by omega) (by omega) (by omega) (by omega)
      (pow5_of_ten hd)

theorem vp_exact {vp : Nat} (hv : vp = fH m (2 ^ e2) / 10 ^ q)
    (hodd : m % 2 ≠ 0 → ¬ 5 ^ (q + 1) ∣ 4 * m + 2) : VpOk vp m (2 ^ e2) q := by
  by_cases hm2 : m % 2 = 0
  · exact Or.inl ⟨hm2, hv⟩
  · exact Or.inr (Or.inr ⟨hm2, fun hd => hodd hm2 (pow5_of_ten hd), hv⟩)

theorem vp_wsub (hm2 : m % 2 ≠ 0) (hqe : q ≤ e2) (hm : m < 2 ^ 24) (hSl : 10 ^ q ≤ 2 ^ e2)
    (hSh : 2 ^ e2 < 10 ^ (q + 1)) {a : Nat} (ha : a = fH m (2 ^ e2) / 10 ^ q) :
    VpOk (wsub32 a (if multipleOfPowerOf5 (4 * m + 2) q then 1 else 0)) m (2 ^ e2) q := by
  have h1 : 1 ≤ a := ha ▸ Nat.div_pos (Nat.le_trans hSl (S_le_fH _ _)) (Nat.pow_pos (by decide))
  have h2 : a < 2 ^ 26 * 10 := ha ▸ fH_div_lt hm hSh
  have h32 : (2 : Nat) ^ 26 * 10 < 2 ^ 32 := by decide
  cases hb : multipleOfPowerOf5 (4 * m + 2) q
  · show VpOk (wsub32 a 0) m (2 ^ e2) q
    rw [wsub32_zero a (by omega)]
    exact Or.inr (Or.inr ⟨hm2, not_dvd_succ fun hd =>
      (mult5_false _ _).1 hb ((ten_dvd_iff q (4 * m + 2) e2 hqe).1 hd), ha⟩)
  · show VpOk (wsub32 a 1) m (2 ^ e2) q
    rw [wsub32_one a h1 (by omega)]
    exact Or.inr (Or.inl ⟨hm2, (ten_dvd_iff q (4 * m + 2) e2 hqe).2 ((mult5_iff _ _).1 hb),
      by rw [ha]⟩)

theorem tie_m {f : Nat} (hf : f ≠ 0) (h5 : ldAt (fC m (2 ^ e2)) f = 5)
    (htz : tzAt (fC m (2 ^ e2)) f = true) : 5 ^ f ∣ m ∧ ¬ 2 ^ f ∣ 4 * m * 2 ^ e2 := by
  refine ⟨?_, tie_not_pow2 _ f hf h5 htz⟩
  have h := (pow5_dvd_mul_pow2 f (4 * m) e2).1 (tie_pow5 _ f hf h5 htz)
  rw [show 4 * m = m * 2 ^ 2 by omega] at h
  exact (pow5_dvd_mul_pow2 f m 2).1 h

theorem ld_ne_zero {C f : Nat} (h5 : ldAt C f = 5) : f ≠ 0 := by
  rintro rfl; simp [ldAt] at h5

theorem tz_mult (hqe : q ≤ e2) : TzOk (fC m (2 ^ e2)) q (multipleOfPowerOf5 (4 * m) q) := by
  refine ⟨fun h => ?_, fun h f hf h5 => ?_⟩
  · have := tz_of_dvd _ q ((ten_dvd_iff q (4 * m) e2 hqe).2 ((mult5_iff _ _).1 h))
    exact ⟨this.1, Or.inl this.2⟩
  · cases ht : tzAt (fC m (2 ^ e2)) f
    · rfl
    · exfalso
      have h5f := (tie_m (ld_ne_zero h5) h5 ht).1
      exact (mult5_false _ _).1 h
        (Nat.dvd_trans (Nat.pow_dvd_pow 5 hf) (Nat.dvd_trans h5f (Nat.dvd_mul_left m 4)))

theorem tz_no5 (h5m : 4 * m % 5 ≠ 0) : TzOk (fC m (2 ^ e2)) q false := by
  refine ⟨(fun h => by cases h), fun _ f _ h5 => ?_⟩
  cases ht : tzAt (fC m (2 ^ e2)) f
  · rfl
  · exfalso
    have hf0 := ld_ne_zero h5
    have := five_dvd_of_pow hf0 (tie_m hf0 h5 ht).1
    omega

theorem tz_big (hq : 10 ≤ q) (hqe : q ≤ e2) (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) :
    TzOk (fC m (2 ^ e2)) q false := by
  refine ⟨(fun h => by cases h), fun _ f hf h5 => ?_⟩
  cases ht : tzAt (fC m (2 ^ e2)) f
  · rfl
  · exfalso
    obtain ⟨h5m, h2⟩ := tie_m (ld_ne_zero h5) h5 ht
    by_cases hfe : f ≤ e2
    · exact h2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 hfe) (Nat.dvd_mul_left _ _))
    · have hle := Nat.le_of_dvd (by omega) h5m
      have h11 : (5 : Nat) ^ 11 ≤ 5 ^ f := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 24 < 5 ^ 11 := by decide
      omega

end Branches

/-! ## 5. Assembly -/

theorem pos_mk {e2 m sh : Nat} (he : e2 ≤ 102) (hm1 : 1 ≤ m) (hm : m < 2 ^ 24) (hsh : sh ≤ 1)
    (vp : Nat) (vmTz vrTz : Bool) (hvp : VpOk vp m (2 ^ e2) (log10Pow2 e2))
    (hlo : LoOk m sh (2 ^ e2) (log10Pow2 e2) vmTz)
    (htz : TzOk (fC m (2 ^ e2)) (log10Pow2 e2) vrTz) :
    Hyp ⟨pP e2 (4 * m), vp, pP e2 (4 * m - 1 - sh), log10Pow2 e2, vmTz, vrTz, pLrd e2 m sh⟩
      m sh (2 ^ e2) (log10Pow2 e2) 0 := by
  obtain ⟨hSl, hSh, _, hq32⟩ := pos_range e2 (by omega)
  exact
    { m_pos := hm1, m_lt := hm, sh_le := hsh, S_lo := hSl, S_hi := hSh, q_lt := by omega,
      vr := pP_eq e2 (4 * m) (by omega) (by omega),
      vm := pP_eq e2 (4 * m - 1 - sh) (by omega) (by omega), vp := hvp,
      lrd := pLrd_eq (by omega) hm, e10 := by simp, lo := hlo, tz := htz }

/-- **Step 3 for `e2 ≥ 0`** satisfies the generic Step 4 entry hypotheses. -/
theorem pos_hyp (e2 m sh : Nat) (he : e2 ≤ 102) (hm1 : 1 ≤ m) (hm : m < 2 ^ 24)
    (hsh : sh ≤ 1) :
    Hyp (f2dStep3Pos e2 m sh (m % 2 == 0)) m sh (2 ^ e2) (log10Pow2 e2) 0 := by
  obtain ⟨hSl, hSh, hqe, _⟩ := pos_range e2 (by omega)
  have hvp := pP_eq e2 (4 * m + 2) (by omega) (by omega)
  rw [pos_unfold]
  split
  · split
    · rename_i h5
      exact pos_mk he hm1 hm hsh _ _ _
        (vp_exact hvp fun _ hd => by
          have := five_dvd_of_pow (Nat.succ_ne_zero _) hd
          omega)
        (lo_five h5 hm1 hsh) (tz_mult hqe)
    · rename_i h5
      split
      · rename_i hab
        have hab' : m % 2 = 0 := by simpa using hab
        exact pos_mk he hm1 hm hsh _ _ _ (vp_exact hvp fun h => absurd hab' h)
          (lo_even hqe hab') (tz_no5 h5)
      · rename_i hab
        have hab' : m % 2 ≠ 0 := by simpa using hab
        exact pos_mk he hm1 hm hsh _ _ _ (vp_wsub hab' hqe hm hSl hSh hvp) (lo_odd hab')
          (tz_no5 h5)
  · rename_i hq9
    exact pos_mk he hm1 hm hsh _ _ _
      (vp_exact hvp fun _ =>
        not_pow5_dvd (4 * m + 2) _ (by omega) (by omega) (by omega) (by omega))
      (lo_big (by omega) hm1 hm hsh) (tz_big (by omega) hqe hm1 hm)

end F2DEq
end CaseStudies.Ryu
