/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DEquivStep3
public import CaseStudies.Ryu.Proofs.Math.D2DTable

/-!
# Step 3 of `d2d` for `e2 ≥ 0` (`CaseStudies.Ryu.Proofs.D2DEquivPos`)

- **Role**: `Role::Proof` (untrusted). Given the per-exponent facts `posFacts e2`, the state
  `d2dStep3Pos e2 m sh (m % 2 == 0)` satisfies `D2DStep4.Hyp` for the spec interval
  `[(4m - 1 - sh) · 2^e2, (4m + 2) · 2^e2]` at offset `q = posQ e2` (`pos_hyp`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DStep3

open D2DStep4

theorem mop5_iff (v p : Nat) : multipleOfPowerOf5 v p = true ↔ 5 ^ p ∣ v := by
  unfold multipleOfPowerOf5; rw [beq_iff_eq]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem dvd5_of (X e k : Nat) (h : 5 ^ k ∣ X * 2 ^ e) : 5 ^ k ∣ X :=
  (cop52 k e).dvd_of_dvd_mul_right h

theorem five_dvd_of (X k : Nat) (h : 5 ^ (k + 1) ∣ X) : 5 ∣ X :=
  Nat.dvd_trans (by simpa using Nat.pow_dvd_pow 5 (Nat.succ_pos k)) h

/-- `mulShift64` is the exact floor `⌊u · 2^e2 / 10^q⌋`. -/
theorem pos_exact (e2 u : Nat) (hc : posCheck e2 = true) (hu : u ≤ d2dU) :
    mulShift64 u (pow5InvSplit (posQ e2)) (posI e2) = u * 2 ^ e2 / 10 ^ posQ e2 ∧
      u * 2 ^ e2 / 10 ^ posQ e2 < 2 ^ 64 := by
  obtain ⟨hq, he, hlt⟩ := posCheck_sound hc hu
  have key : u * 2 ^ e2 / 10 ^ posQ e2 = u * 2 ^ (e2 - posQ e2) / 5 ^ posQ e2 := by
    have h2 : 2 ^ e2 = 2 ^ (e2 - posQ e2) * 2 ^ posQ e2 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hq]
    rw [h2, ten_pow_eq, Nat.mul_comm (5 ^ posQ e2), ← Nat.mul_assoc, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  rw [key]; exact ⟨he, hlt⟩

theorem posQ_le (e2 : Nat) (hc : posCheck e2 = true) : posQ e2 ≤ e2 :=
  (posCheck_sound hc (Nat.zero_le d2dU)).1

theorem wsub64_zero (v : Nat) (hv : v < 2 ^ 64) : wsub64 v 0 = v := by
  unfold wsub64; rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hv]

theorem wsub64_one (v : Nat) (hv : v < 2 ^ 64) (h1 : 1 ≤ v) : wsub64 v 1 = v - 1 := by
  unfold wsub64
  rw [show 2 ^ 64 - 1 + v = (v - 1) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

set_option exponentiation.threshold 2000 in
/-- **Step 3, `e2 ≥ 0`.** -/
theorem pos_hyp (m sh e2 : Nat) (hm1 : 1 ≤ m) (hm : m < 2 ^ 53) (hsh : sh ≤ 1)
    (hsh0 : sh = 0 → m = 2 ^ 52) (hf : posFacts e2 = true) :
    Hyp (d2dStep3Pos e2 m sh (m % 2 == 0)) (m % 2 == 0) (ivL m sh (2 ^ e2)) (ivC m (2 ^ e2))
      (ivWl m sh (2 ^ e2)) (ivWh m (2 ^ e2)) (posQ e2) 0 := by
  simp only [posFacts, Bool.and_eq_true] at hf
  obtain ⟨hpc, hsc⟩ := hf
  obtain ⟨n3, _, hq, _, _, hn3, _, _, _, hmax, _⟩ := scaleCheck_sound hsc
  have hqe := posQ_le e2 hpc
  have h53 : (2 : Nat) ^ 55 = 2 ^ 53 * 4 := by decide
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have hU : 4 * m + 2 ≤ d2dU := by unfold d2dU; omega
  have hX := pos_exact e2 (4 * m) hpc (by omega)
  have hY := pos_exact e2 (4 * m + 2) hpc hU
  have hZ := pos_exact e2 (4 * m - 1 - sh) hpc (by omega)
  have hS : 1 ≤ 2 ^ e2 := Nat.one_le_two_pow
  have hHB : ivH m (2 ^ e2) < 10 ^ 1200 := by
    have hp : ∀ a b : Nat, a ≤ b → 10 ^ a ≤ 10 ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
    unfold ivH
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hmax)
      (hp _ _ (by omega))
  have hqn : posQ e2 = 0 ∨ posQ e2 < n3 := by omega
  have hH1 : 1 ≤ (4 * m + 2) * 2 ^ e2 := Nat.mul_pos (by omega) (Nat.two_pow_pos e2)
  -- divisibility of the three scaled values
  have hdC : ∀ n, 10 ^ n ∣ 4 * m * 2 ^ e2 → 5 ^ n ∣ 4 * m := fun n h => dvd_two_left _ e2 n h
  have hdY : ∀ n, 10 ^ n ∣ (4 * m + 2) * 2 ^ e2 → 5 ^ n ∣ 4 * m + 2 :=
    fun n h => dvd_two_left _ e2 n h
  have hdZ : ∀ n, 10 ^ n ∣ (4 * m - 1 - sh) * 2 ^ e2 → 5 ^ n ∣ 4 * m - 1 - sh :=
    fun n h => dvd_two_left _ e2 n h
  have htie : ∀ n, ivC m (2 ^ e2) % 10 ^ n = 0 → ivC m (2 ^ e2) / 10 ^ n % 10 = 5 →
      5 ^ n ∣ 4 * m ∧ 5 ^ (n + 1) ∣ 4 * m := fun n h0 h5 => by
    obtain ⟨h1, h2⟩ := tie_dvd _ n h0 h5
    exact ⟨hdC n h1, dvd5_of _ e2 _ h2⟩
  simp only [d2dStep3Pos]
  rw [show log10Pow2 e2 - (if 3 < e2 then 1 else 0) = posQ e2 from rfl,
    show 125 + pow5bits (posQ e2) - 1 + posQ e2 - e2 = posI e2 from rfl, hX.1, hY.1, hZ.1]
  split
  · rename_i hq21
    split
    · -- `mv % 5 = 0`
      rename_i hmv
      refine mkHyp _ m sh (2 ^ e2) (posQ e2) n3 0 hm1 hsh hS hqn hn3 hY.2 hHB rfl rfl ?_
        (by simp) (fun h => by cases h) (fun _ hL => ?_) (fun h => ?_) (fun n hn h0 h5 => ?_)
      · show (4 * m + 2) * 2 ^ e2 / 10 ^ posQ e2 / 10 = ivWh m (2 ^ e2) / 10 ^ (posQ e2 + 1)
        unfold ivWh ivH; split
        · exact vp_div_a _ _
        · refine vp_div_na _ _ fun hd => ?_
          have := five_dvd_of _ _ (hdY _ hd); omega
      · have := five_dvd_of _ _ (hdZ _ (Nat.dvd_of_mod_eq_zero hL)); omega
      · exact Nat.mod_eq_zero_of_dvd ((dvd_two _ e2 _ hqe).mpr ((mop5_iff _ _).mp h))
      · exact (mop5_iff _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow 5 hn) (htie n h0 h5).1)
    · rename_i hmv
      split
      · -- `acceptBounds`
        rename_i ha
        refine mkHyp _ m sh (2 ^ e2) (posQ e2) n3 0 hm1 hsh hS hqn hn3 hY.2 hHB rfl rfl ?_
          (by simp) (fun h => ⟨ha, ?_⟩) (fun _ hL => ?_) (fun h => by cases h)
          (fun n _ h0 h5 => ?_)
        · show (4 * m + 2) * 2 ^ e2 / 10 ^ posQ e2 / 10 = ivWh m (2 ^ e2) / 10 ^ (posQ e2 + 1)
          unfold ivWh ivH; simp only [ha, ↓reduceIte]; exact vp_div_a _ _
        · exact Nat.mod_eq_zero_of_dvd ((dvd_two _ e2 _ hqe).mpr ((mop5_iff _ _).mp h))
        · exact (mop5_iff _ _).mpr (Nat.dvd_trans (Nat.pow_dvd_pow 5 (Nat.le_succ _))
            (hdZ _ (Nat.dvd_of_mod_eq_zero hL)))
        · have := five_dvd_of _ _ (htie n h0 h5).2; omega
      · rename_i ha
        refine mkHyp _ m sh (2 ^ e2) (posQ e2) n3 0 hm1 hsh hS hqn hn3 hY.2 hHB rfl rfl ?_
          (by simp) (fun h => by cases h) (fun h => absurd h ha) (fun h => by cases h)
          (fun n _ h0 h5 => ?_)
        · show wsub64 ((4 * m + 2) * 2 ^ e2 / 10 ^ posQ e2)
              (if multipleOfPowerOf5 (4 * m + 2) (posQ e2) = true then 1 else 0) / 10 =
            ivWh m (2 ^ e2) / 10 ^ (posQ e2 + 1)
          unfold ivWh ivH; simp only [ha, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i h5
            have hd : 10 ^ posQ e2 ∣ (4 * m + 2) * 2 ^ e2 :=
              (dvd_two _ e2 _ hqe).mpr ((mop5_iff _ _).mp h5)
            have hv1 : 1 ≤ (4 * m + 2) * 2 ^ e2 / 10 ^ posQ e2 :=
              (Nat.le_div_iff_mul_le (ten_pow_pos _)).mpr
                (by rw [Nat.one_mul]; exact Nat.le_of_dvd (by omega) hd)
            rw [wsub64_one _ hY.2 hv1]
            exact vp_div_na_dvd _ _ hH1 hd
          · rename_i h5
            rw [wsub64_zero _ hY.2]
            refine vp_div_na _ _ fun hd => h5 ((mop5_iff _ _).mpr ?_)
            exact Nat.dvd_trans (Nat.pow_dvd_pow 5 (Nat.le_succ _)) (hdY _ hd)
        · have := five_dvd_of _ _ (htie n h0 h5).2; omega
  · rename_i hq21
    have h5 : (5 : Nat) ^ 23 = 11920928955078125 := by decide
    refine mkHyp _ m sh (2 ^ e2) (posQ e2) n3 0 hm1 hsh hS hqn hn3 hY.2 hHB rfl rfl ?_
      (by simp) (fun h => by cases h) (fun ha hL => ?_) (fun h => by cases h)
      (fun n hn h0 h5 => ?_)
    · show (4 * m + 2) * 2 ^ e2 / 10 ^ posQ e2 / 10 = ivWh m (2 ^ e2) / 10 ^ (posQ e2 + 1)
      unfold ivWh ivH; split
      · exact vp_div_a _ _
      · rename_i ha
        refine vp_div_na _ _ fun hd => ?_
        have ha' : m % 2 ≠ 0 := by simpa using ha
        rcases big5 _ (posQ e2 + 1) (by omega) (hdY _ hd) (by omega) (by omega) with h | h | h <;>
          omega
    · have ha' : m % 2 = 0 := by simpa using ha
      rcases big5 _ (posQ e2 + 1) (by omega) (hdZ _ (Nat.dvd_of_mod_eq_zero hL)) (by omega)
        (by omega) with h | h | h <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsh with hs | hs <;> subst hs <;>
        first | omega | (have := hsh0 rfl; omega)
    · exact (big5_four m (n + 1) (by omega) (htie n h0 h5).2 (by omega) hm1).elim

end D2DStep3
end CaseStudies.Ryu
