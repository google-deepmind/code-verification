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
# Step 3 of `f2d` for `e2 < 0` (`CaseStudies.Ryu.Proofs.F2DEquivNeg`)

- **Role**: `Role::Proof` (untrusted). For `me2 = -e2 ∈ [1, 151]` the state
  `f2dStep3Neg me2 m sh (m % 2 == 0)` satisfies `F2DEq.Hyp` for the scale `S = 5^me2`, entry
  level `q = log10Pow5 me2` and offset `k0 = -me2` (`F2DEq.neg_hyp`).
- The table products are exact by `F2DTable.f2d_neg_exact` / `f2d_neg_lrd_exact`; the bounds
  `10^q ≤ 5^me2 < 10^(q+1)`, `q < me2` are a kernel-checked table (`negQOk_all`).
- The small divisibility helpers are restated here to keep this module independent of the
  `d2d` proof chain.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace F2DEq

/-! ## 1. Divisibility helpers -/

private theorem ten_pow_52 (n : Nat) : 10 ^ n = 5 ^ n * 2 ^ n := by
  rw [← Nat.mul_pow]

/-- `10^n ∣ X · 5^e → 2^n ∣ X`. -/
theorem nd_dvd_five_left (X e n : Nat) (h : 10 ^ n ∣ X * 5 ^ e) : 2 ^ n ∣ X := by
  rw [ten_pow_52, Nat.mul_comm (5 ^ n)] at h
  exact (Nat.Coprime.pow e n (by decide : Nat.Coprime 5 2)).symm.dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)

/-- `2^n ∣ X → 10^n ∣ X · 5^e` when `n ≤ e`. -/
theorem nd_dvd_five (X e n : Nat) (hne : n ≤ e) (h : 2 ^ n ∣ X) : 10 ^ n ∣ X * 5 ^ e := by
  rw [ten_pow_52, Nat.mul_comm (5 ^ n)]
  exact Nat.mul_dvd_mul h (Nat.pow_dvd_pow 5 hne)

theorem nd_mop2_iff (v p : Nat) : multipleOfPowerOf2 v p = true ↔ 2 ^ p ∣ v := by
  unfold multipleOfPowerOf2; rw [beq_iff_eq]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem nd_pow_dvd_of_le (X a b : Nat) (hab : a ≤ b) (h : 2 ^ b ∣ X) : 2 ^ a ∣ X :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 hab) h

/-- `4 ∤ 4m + 2`, `4 ∤ 4m - 1 - sh` (`sh ≤ 1`, `m ≥ 1`). -/
theorem nd_not4 (X k : Nat) (hk : 2 ≤ k) (h : 2 ^ k ∣ X) : 4 ∣ X :=
  Nat.dvd_trans (by simpa using Nat.pow_dvd_pow 2 hk) h

/-! ## 2. The level table -/

/-- `q = log10Pow5 me2` satisfies `q < me2` and `10^q ≤ 5^me2 < 10^(q+1)`. -/
@[expose] def negQOk (me2 : Nat) : Bool :=
  Nat.beq me2 0 ||
    (withNat (log10Pow5 me2) fun q =>
     withNat (5 ^ me2) fun p5 =>
     Nat.blt q me2 && Nat.ble (10 ^ q) p5 && Nat.blt p5 (10 ^ (q + 1)))

private theorem negQOk_c1 : checkRange negQOk 0 38 = true := by decide +kernel
private theorem negQOk_c2 : checkRange negQOk 38 38 = true := by decide +kernel
private theorem negQOk_c3 : checkRange negQOk 76 38 = true := by decide +kernel
private theorem negQOk_c4 : checkRange negQOk 114 38 = true := by decide +kernel

theorem negQOk_all : allBelow negQOk 152 = true :=
  allBelow_of_checkRange <|
    checkRange_add negQOk 0 76 76
      (checkRange_add negQOk 0 38 38 negQOk_c1 negQOk_c2)
      (checkRange_add negQOk 76 38 38 negQOk_c3 negQOk_c4)

theorem neg_q (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 < 152) :
    log10Pow5 me2 < me2 ∧ 10 ^ log10Pow5 me2 ≤ 5 ^ me2 ∧ 5 ^ me2 < 10 ^ (log10Pow5 me2 + 1) := by
  have h := allBelow_spec negQOk_all h2
  simp only [negQOk, withNat_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq,
    Nat.ble_eq] at h
  rcases h with h | ⟨⟨a, b⟩, c⟩
  · omega
  · exact ⟨a, b, c⟩

/-! ## 3. Step 3 in closed form -/

/-- `f2dStep3Neg` with the table products replaced by exact floors. -/
theorem neg_step (me2 m sh q : Nat) (hq : log10Pow5 me2 = q) (h2 : me2 < 152)
    (hm : m < 2 ^ 24) (hsh : sh ≤ 1) :
    f2dStep3Neg me2 m sh (m % 2 == 0) =
      if q ≤ 1 then
        if (m % 2 == 0) = true then
          ⟨fC m (5 ^ me2) / 10 ^ q, fH m (5 ^ me2) / 10 ^ q, fL m sh (5 ^ me2) / 10 ^ q,
            (q : Int) - (me2 : Int), sh == 1, true, lrdOf m sh (5 ^ me2) q⟩
        else
          ⟨fC m (5 ^ me2) / 10 ^ q, wsub32 (fH m (5 ^ me2) / 10 ^ q) 1,
            fL m sh (5 ^ me2) / 10 ^ q, (q : Int) - (me2 : Int), false, true,
            lrdOf m sh (5 ^ me2) q⟩
      else if q < 31 then
        ⟨fC m (5 ^ me2) / 10 ^ q, fH m (5 ^ me2) / 10 ^ q, fL m sh (5 ^ me2) / 10 ^ q,
          (q : Int) - (me2 : Int), false, multipleOfPowerOf2 (4 * m) (q - 1),
          lrdOf m sh (5 ^ me2) q⟩
      else
        ⟨fC m (5 ^ me2) / 10 ^ q, fH m (5 ^ me2) / 10 ^ q, fL m sh (5 ^ me2) / 10 ^ q,
          (q : Int) - (me2 : Int), false, false, lrdOf m sh (5 ^ me2) q⟩ := by
  subst hq
  have hlrd :
      (if log10Pow5 me2 ≠ 0 ∧
          wsub32 ((4 * m + 2) * 5 ^ me2 / 10 ^ log10Pow5 me2) 1 / 10 ≤
            (4 * m - 1 - sh) * 5 ^ me2 / 10 ^ log10Pow5 me2 / 10 then
        mulPow5DivPow2 (4 * m) (me2 - log10Pow5 me2 + 1)
          (log10Pow5 me2 + 60 - pow5bits (me2 - log10Pow5 me2 + 1)) % 10
      else 0) = lrdOf m sh (5 ^ me2) (log10Pow5 me2) := by
    unfold lrdOf fH fL fC
    split
    · rename_i h
      rw [f2d_neg_lrd_exact me2 m h2 hm h.1]
    · rfl
  unfold f2dStep3Neg
  simp only []
  rw [f2d_neg_exact me2 (4 * m) h2 (by omega), f2d_neg_exact me2 (4 * m + 2) h2 (by omega),
    f2d_neg_exact me2 (4 * m - 1 - sh) h2 (by omega), hlrd]
  rfl

/-! ## 4. The branch obligations -/

/-- `wsub32 X 1 = X - 1` for `1 ≤ X < 2^32`. -/
theorem nd_wsub_one (X : Nat) (h1 : 1 ≤ X) (h2 : X < 2 ^ 32) : wsub32 X 1 = X - 1 := by
  unfold wsub32
  rw [show (2 : Nat) ^ 32 - 1 + X = (X - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- **Step 3, `e2 = -me2 < 0`.** -/
theorem neg_hyp (me2 m sh : Nat) (h1 : 1 ≤ me2) (he : me2 ≤ 151) (hm1 : 1 ≤ m)
    (hm : m < 2 ^ 24) (hsh : sh ≤ 1) :
    Hyp (f2dStep3Neg me2 m sh (m % 2 == 0)) m sh (5 ^ me2) (log10Pow5 me2) (-(me2 : Int)) := by
  obtain ⟨hqm, hSl, hSh⟩ := neg_q me2 h1 (by omega)
  generalize hq : log10Pow5 me2 = q at hqm hSl hSh ⊢
  rw [neg_step me2 m sh q hq (by omega) hm hsh]
  have hC : fC m (5 ^ me2) = 4 * m * 5 ^ me2 := rfl
  have hH : fH m (5 ^ me2) = (4 * m + 2) * 5 ^ me2 := rfl
  have hL : fL m sh (5 ^ me2) = (4 * m - 1 - sh) * 5 ^ me2 := rfl
  have hP : 0 < 10 ^ q := Nat.pow_pos (by decide)
  have hb : fH m (5 ^ me2) / 10 ^ q < 2 ^ 32 := by
    have := fH_div_lt (q := q) hm hSh
    have h32 : (2 : Nat) ^ 26 * 10 < 2 ^ 32 := by decide
    omega
  have hb1 : 1 ≤ fH m (5 ^ me2) / 10 ^ q :=
    Nat.div_pos (Nat.le_trans hSl (S_le_fH _ m)) hP
  -- exact ties of the centre at or above level `q` force `2^(f-1) ∣ 4m`
  have htie : ∀ f, q ≤ f → ldAt (fC m (5 ^ me2)) f = 5 → tzAt (fC m (5 ^ me2)) f = true →
      2 ^ (f - 1) ∣ 4 * m := by
    intro f _ h5 htz
    rcases f with _ | f
    · simp [ldAt] at h5
    · rw [tzAt_succ_eq, beq_iff_eq] at htz
      rw [Nat.add_sub_cancel]
      rw [hC] at htz
      exact nd_dvd_five_left (4 * m) me2 f (Nat.dvd_of_mod_eq_zero htz)
  have hnt : ∀ f, q ≤ f → ldAt (fC m (5 ^ me2)) f = 5 → ¬ 2 ^ (f - 1) ∣ 4 * m →
      tzAt (fC m (5 ^ me2)) f = false := by
    intro f hf h5 hnd
    cases htz : tzAt (fC m (5 ^ me2)) f with
    | false => rfl
    | true => exact absurd (htie f hf h5 htz) hnd
  -- `q ≤ 1`: `vrTz = true`
  have htz_small : q ≤ 1 → TzOk (fC m (5 ^ me2)) q true := by
    intro hq1
    refine ⟨fun _ => ⟨?_, Or.inl ?_⟩, fun h => absurd h (by decide)⟩
    · unfold tzAt; rw [show q - 1 = 0 by omega, Nat.pow_zero, Nat.mod_one]; rfl
    · unfold ldAt
      split
      · rfl
      · rw [show q - 1 = 0 by omega, Nat.pow_zero, Nat.div_one, hC]
        have : 10 ∣ 4 * m * 5 ^ me2 := by
          have := nd_dvd_five (4 * m) me2 1 (by omega) (by simp; omega)
          simpa using this
        omega
  -- `q ≥ 2`: `vm` is never trailing-zero and `vp` is never a multiple of `10^(q+1)`
  have hlo_big : 2 ≤ q → LoOk m sh (5 ^ me2) q false := by
    intro hq2
    refine ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ hz => ?_⟩, fun _ => rfl⟩
    rw [hL] at hz
    have := nd_not4 _ _ (by omega) (nd_dvd_five_left _ _ _ (Nat.dvd_of_mod_eq_zero hz))
    omega
  have hvp_big : 2 ≤ q → VpOk (fH m (5 ^ me2) / 10 ^ q) m (5 ^ me2) q := by
    intro hq2
    by_cases hpar : m % 2 = 0
    · exact Or.inl ⟨hpar, rfl⟩
    · refine Or.inr (Or.inr ⟨hpar, fun hd => ?_, rfl⟩)
      rw [hH] at hd
      have := nd_not4 _ _ (by omega) (nd_dvd_five_left _ _ _ hd)
      omega
  have hlt : q < 200 := by omega
  have he10 : ((q : Int) - (me2 : Int)) = -(me2 : Int) + q := by omega
  split
  · rename_i hq1
    split
    · rename_i hpar
      have hpar' : m % 2 = 0 := by simpa using hpar
      refine ⟨hm1, hm, hsh, hSl, hSh, hlt, rfl, rfl, Or.inl ⟨hpar', rfl⟩, rfl, he10, ?_,
        htz_small hq1⟩
      refine ⟨fun _ => ⟨fun hs => ?_, fun h => ?_⟩, fun h => absurd hpar' h⟩
      · have hs1 : sh = 1 := by simpa using hs
        subst hs1
        apply Nat.mod_eq_zero_of_dvd
        rw [hL]
        exact nd_dvd_five _ _ _ (by omega) (nd_pow_dvd_of_le _ _ 1 hq1 (by simp; omega))
      · have hs0 : sh ≠ 1 := by simpa using h
        have hs0' : sh = 0 := by omega
        subst hs0'
        intro hz
        rw [hL] at hz
        have := nd_dvd_five_left _ _ _ (Nat.dvd_of_mod_eq_zero hz)
        have := nd_pow_dvd_of_le _ 1 (q + 1) (by omega) this
        simp at this
        omega
    · rename_i hpar
      have hpar' : m % 2 ≠ 0 := by simpa using hpar
      have hd : 10 ^ q ∣ fH m (5 ^ me2) := by
        rw [hH]
        exact nd_dvd_five _ _ _ (by omega) (nd_pow_dvd_of_le _ _ 1 hq1 (by simp; omega))
      refine ⟨hm1, hm, hsh, hSl, hSh, hlt, rfl, rfl,
        Or.inr (Or.inl ⟨hpar', hd, nd_wsub_one _ hb1 hb⟩), rfl, he10,
        ⟨fun h => absurd h hpar', fun _ => rfl⟩, htz_small hq1⟩
  · rename_i hq1
    split
    · rename_i hq31
      refine ⟨hm1, hm, hsh, hSl, hSh, hlt, rfl, rfl, hvp_big (by omega), rfl, he10,
        hlo_big (by omega), ⟨fun h => ⟨?_, Or.inr ⟨by omega, ?_⟩⟩,
          fun h f hf h5 => hnt f hf h5 (fun hd => ?_)⟩⟩
      · have h2 := (nd_mop2_iff _ _).mp h
        unfold tzAt
        rw [beq_iff_eq, hC]
        exact Nat.mod_eq_zero_of_dvd (nd_dvd_five _ _ _ (by omega) h2)
      · have h2 := (nd_mop2_iff _ _).mp h
        rw [hC]
        obtain ⟨t, ht⟩ := h2
        obtain ⟨u, hu⟩ : 25 ∣ 5 ^ (me2 - (q - 1)) :=
          Nat.dvd_trans (by decide : 25 ∣ 5 ^ 2)
            (Nat.pow_dvd_pow 5 (show 2 ≤ me2 - (q - 1) by omega))
        refine ⟨t * u, ?_⟩
        have hsplit : 5 ^ me2 = 5 ^ (q - 1) * 5 ^ (me2 - (q - 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hsplit, hu, ht, ten_pow_52]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      · have h' : multipleOfPowerOf2 (4 * m) (q - 1) = false := h
        have := (nd_mop2_iff _ _).mpr (nd_pow_dvd_of_le _ (q - 1) (f - 1) (by omega) hd)
        exact absurd (this.symm.trans h') (by decide)
    · rename_i hq31
      refine ⟨hm1, hm, hsh, hSl, hSh, hlt, rfl, rfl, hvp_big (by omega), rfl, he10,
        hlo_big (by omega), ⟨fun h => absurd (show false = true from h) (by decide),
          fun _ f hf h5 => hnt f hf h5 (fun hd => ?_)⟩⟩
      have := Nat.le_of_dvd (by omega) (nd_pow_dvd_of_le _ 30 (f - 1) (by omega) hd)
      have h30 : (2 : Nat) ^ 30 = 1073741824 := by decide
      omega

end F2DEq
end CaseStudies.Ryu
