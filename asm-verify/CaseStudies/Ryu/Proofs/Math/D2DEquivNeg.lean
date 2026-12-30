/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DEquivPos

/-!
# Step 3 of `d2d` for `e2 < 0` (`CaseStudies.Ryu.Proofs.D2DEquivNeg`)

- **Role**: `Role::Proof` (untrusted). Given the per-exponent facts `negFacts me2`, the state
  `d2dStep3Neg me2 m sh (m % 2 == 0)` satisfies `D2DStep4.Hyp` for the spec interval
  `[(4m - 1 - sh) · 5^me2, (4m + 2) · 5^me2] · 10^(-me2)` at offset `q = negQ me2` (`neg_hyp`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DStep3

open D2DStep4

theorem mop2_iff (v p : Nat) : multipleOfPowerOf2 v p = true ↔ 2 ^ p ∣ v := by
  unfold multipleOfPowerOf2; rw [beq_iff_eq]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

/-- `mulShift64` is the exact floor `⌊u · 5^me2 / 10^q⌋`. -/
theorem neg_exact (me2 u : Nat) (hc : negCheck me2 = true) (hu : u ≤ d2dU) :
    mulShift64 u (pow5Split (me2 - negQ me2)) (negJ me2) = u * 5 ^ me2 / 10 ^ negQ me2 ∧
      u * 5 ^ me2 / 10 ^ negQ me2 < 2 ^ 64 := by
  obtain ⟨hq, he, hlt⟩ := negCheck_sound hc hu
  have key : u * 5 ^ me2 / 10 ^ negQ me2 = u * 5 ^ (me2 - negQ me2) / 2 ^ negQ me2 := by
    have h5 : 5 ^ me2 = 5 ^ (me2 - negQ me2) * 5 ^ negQ me2 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hq]
    rw [h5, ten_pow_eq, Nat.mul_comm (5 ^ negQ me2), ← Nat.mul_assoc,
      Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  rw [key]; exact ⟨he, hlt⟩

theorem negQ_le (me2 : Nat) (hc : negCheck me2 = true) : negQ me2 ≤ me2 :=
  (negCheck_sound hc (Nat.zero_le d2dU)).1

theorem p2_le1 (q X : Nat) (hq : q ≤ 1) (h : 2 ∣ X) : 2 ^ q ∣ X :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 hq) (by simpa using h)

theorem two_dvd_of (X k : Nat) (h : 2 ^ (k + 1) ∣ X) : 2 ∣ X :=
  Nat.dvd_trans (by simpa using Nat.pow_dvd_pow 2 (Nat.succ_pos k)) h

theorem four_dvd_of (X k : Nat) (hk : 1 ≤ k) (h : 2 ^ (k + 1) ∣ X) : 4 ∣ X :=
  Nat.dvd_trans (by simpa using Nat.pow_dvd_pow 2 (show 2 ≤ k + 1 by omega)) h

set_option exponentiation.threshold 2000 in
/-- **Step 3, `e2 = -me2 < 0`.** -/
theorem neg_hyp (m sh me2 : Nat) (hm1 : 1 ≤ m) (hm : m < 2 ^ 53) (hsh : sh ≤ 1)
    (hf : negFacts me2 = true) :
    Hyp (d2dStep3Neg me2 m sh (m % 2 == 0)) (m % 2 == 0) (ivL m sh (5 ^ me2)) (ivC m (5 ^ me2))
      (ivWl m sh (5 ^ me2)) (ivWh m (5 ^ me2)) (negQ me2) (-(me2 : Int)) := by
  simp only [negFacts, Bool.and_eq_true] at hf
  obtain ⟨hnc, hsc⟩ := hf
  obtain ⟨n3, _, hq, _, _, hn3, _, _, _, hmax, hnmax⟩ := scaleCheck_sound hsc
  have hqm := negQ_le me2 hnc
  have h53 : (2 : Nat) ^ 55 = 2 ^ 53 * 4 := by decide
  have hU : 4 * m + 2 ≤ d2dU := by unfold d2dU; omega
  have hX := neg_exact me2 (4 * m) hnc (by omega)
  have hY := neg_exact me2 (4 * m + 2) hnc hU
  have hZ := neg_exact me2 (4 * m - 1 - sh) hnc (by omega)
  have hS : 1 ≤ 5 ^ me2 := Nat.one_le_pow _ _ (by decide)
  have hHB : ivH m (5 ^ me2) < 10 ^ 1200 := by
    have hp : ∀ a b : Nat, a ≤ b → 10 ^ a ≤ 10 ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
    unfold ivH
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hmax)
      (hp _ _ hnmax)
  have hqn : negQ me2 = 0 ∨ negQ me2 < n3 := by omega
  have hH1 : 1 ≤ (4 * m + 2) * 5 ^ me2 := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  -- the upper end is never a multiple of `10^(q+1)` once `q ≥ 1`
  have hYn : ∀ n, 1 ≤ n → ¬ 10 ^ (n + 1) ∣ (4 * m + 2) * 5 ^ me2 := fun n hn hd => by
    have := four_dvd_of _ n hn (dvd_five_left _ _ _ hd); omega
  have hZn : ∀ n, 1 ≤ n → ¬ 10 ^ (n + 1) ∣ (4 * m - 1 - sh) * 5 ^ me2 := fun n hn hd => by
    have := four_dvd_of _ n hn (dvd_five_left _ _ _ hd); omega
  simp only [d2dStep3Neg]
  rw [show log10Pow5 me2 - (if 1 < me2 then 1 else 0) = negQ me2 from rfl,
    show negQ me2 + 125 - pow5bits (me2 - negQ me2) = negJ me2 from rfl, hX.1, hY.1, hZ.1]
  split
  · rename_i hq1
    have hdC : 10 ^ negQ me2 ∣ 4 * m * 5 ^ me2 :=
      (dvd_five _ _ _ hqm).mpr (p2_le1 _ _ hq1 (by omega))
    split
    · -- `acceptBounds`
      rename_i ha
      refine mkHyp _ m sh (5 ^ me2) (negQ me2) n3 (-(me2 : Int)) hm1 hsh hS hqn hn3 hY.2 hHB
        rfl rfl ?_ (by (try dsimp only); omega) (fun h => ⟨ha, ?_⟩) (fun _ hL => ?_)
        (fun _ => Nat.mod_eq_zero_of_dvd hdC) (fun _ _ _ _ => rfl)
      · show (4 * m + 2) * 5 ^ me2 / 10 ^ negQ me2 / 10 = ivWh m (5 ^ me2) / 10 ^ (negQ me2 + 1)
        unfold ivWh ivH; simp only [ha, ↓reduceIte]; exact vp_div_a _ _
      · have hs1 : sh = 1 := by simpa using h
        subst hs1
        exact Nat.mod_eq_zero_of_dvd ((dvd_five _ _ _ hqm).mpr (p2_le1 _ _ hq1 (by omega)))
      · have := two_dvd_of _ _ (dvd_five_left _ _ _ (Nat.dvd_of_mod_eq_zero hL))
        exact beq_iff_eq.mpr (by omega)
    · rename_i ha
      refine mkHyp _ m sh (5 ^ me2) (negQ me2) n3 (-(me2 : Int)) hm1 hsh hS hqn hn3 hY.2 hHB
        rfl rfl ?_ (by (try dsimp only); omega) (fun h => by cases h) (fun h => absurd h ha)
        (fun _ => Nat.mod_eq_zero_of_dvd hdC) (fun _ _ _ _ => rfl)
      show wsub64 ((4 * m + 2) * 5 ^ me2 / 10 ^ negQ me2) 1 / 10 =
        ivWh m (5 ^ me2) / 10 ^ (negQ me2 + 1)
      unfold ivWh ivH; simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hd : 10 ^ negQ me2 ∣ (4 * m + 2) * 5 ^ me2 :=
        (dvd_five _ _ _ hqm).mpr (p2_le1 _ _ hq1 (by omega))
      have hv1 : 1 ≤ (4 * m + 2) * 5 ^ me2 / 10 ^ negQ me2 :=
        (Nat.le_div_iff_mul_le (ten_pow_pos _)).mpr
          (by rw [Nat.one_mul]; exact Nat.le_of_dvd (by omega) hd)
      rw [wsub64_one _ hY.2 hv1]
      exact vp_div_na_dvd _ _ hH1 hd
  · rename_i hq1
    have hvp : ((4 * m + 2) * 5 ^ me2 / 10 ^ negQ me2) / 10 =
        ivWh m (5 ^ me2) / 10 ^ (negQ me2 + 1) := by
      unfold ivWh ivH; split
      · exact vp_div_a _ _
      · exact vp_div_na _ _ (hYn _ (by omega))
    have hvmC : (m % 2 == 0) = true → ivL m sh (5 ^ me2) % 10 ^ (negQ me2 + 1) = 0 → False :=
      fun _ hL => hZn _ (by omega) (Nat.dvd_of_mod_eq_zero hL)
    split
    · rename_i hq63
      refine mkHyp _ m sh (5 ^ me2) (negQ me2) n3 (-(me2 : Int)) hm1 hsh hS hqn hn3 hY.2 hHB
        rfl rfl hvp (by (try dsimp only); omega) (fun h => by cases h)
        (fun ha hL => (hvmC ha hL).elim) (fun h => ?_) (fun n hn h0 h5 => ?_)
      · exact Nat.mod_eq_zero_of_dvd ((dvd_five _ _ _ hqm).mpr ((mop2_iff _ _).mp h))
      · have h2 := dvd_five_left _ _ _ (tie_dvd _ n h0 h5).1
        exact (mop2_iff _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow 2 hn) h2)
    · rename_i hq63
      refine mkHyp _ m sh (5 ^ me2) (negQ me2) n3 (-(me2 : Int)) hm1 hsh hS hqn hn3 hY.2 hHB
        rfl rfl hvp (by (try dsimp only); omega) (fun h => by cases h)
        (fun ha hL => (hvmC ha hL).elim) (fun h => by cases h) (fun n hn h0 h5 => ?_)
      have h2 := dvd_five_left _ _ _ (tie_dvd _ n h0 h5).1
      exact (big2 (4 * m) n (by omega) h2 (by omega) (by omega)).elim

end D2DStep3
end CaseStudies.Ryu
