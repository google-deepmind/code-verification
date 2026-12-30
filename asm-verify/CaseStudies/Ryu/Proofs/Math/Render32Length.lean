/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.Declarative

/-!
# Length bound of `render32` (`CaseStudies.Ryu.Proofs.Render32Length`)

- **Role**: untrusted proof. Pure mathematics, no machine code.
- **Key exports**:
  - `RyuMath.chooseDecimal32_range`: for finite non-zero `x`, `chooseDecimal32 x = (d, k)` has
    `1 ≤ d < 10^9`, `-47 ≤ k ≤ 39`, and never `10^8 ≤ d ∧ k = -14`.
  - `RyuMath.ryuLayout32_length_le_16`: the layout of such a pair has at most `16` bytes.
  - `render32_length_le_16 : Render32LengthBound`.
- **Proof idea**: the abstract core (`CoreHyps`) says no multiple of `10^(k1+1)` lies in the
  rounding interval, so the interval width `(3 + mmShift) · 2^(e-2)` is at most `10^(k1+1)`
  (`gap_bound`). Together with `d · 10^k1 ≤ (4m+2) · 2^(e-2)` (`in_bound`) this bounds the digit
  count by `9` and the exponent range; the boundary case `9` digits at `k = -14` is excluded by
  exact arithmetic on `5^13` and `2^32`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.RyuMath

open AsmCore

/-! ## 1. Width and value bounds from the core hypotheses -/

theorem width_eq (m sh S : Nat) (hm : 1 ≤ m) (hsh : sh ≤ 1) :
    (4 * m + 2) * S = (4 * m - 1 - sh) * S + (3 + sh) * S := by
  rw [← Nat.add_mul]; congr 1; omega

/-- No admissible multiple of `10^K` forces `K = k0 + s` with `(3 + sh) · S ≤ 10^s`. -/
theorem gap_bound {m sh : Nat} {e2 K : Int} (hm : 1 ≤ m) (hsh : sh ≤ 1)
    (hgap : ∀ c, ¬ ryuI m sh e2 (decimalVal c K)) :
    ∃ s : Nat, K = scaleExp e2 + s ∧ (3 + sh) * scaleNat e2 ≤ 10 ^ s := by
  have hS := scaleNat_pos e2
  have hW := width_eq m sh (scaleNat e2) hm hsh
  have h3 : 3 * scaleNat e2 ≤ (3 + sh) * scaleNat e2 := Nat.mul_le_mul_right _ (by omega)
  by_cases hk : scaleExp e2 ≤ K
  · obtain ⟨s, rfl⟩ : ∃ s : Nat, K = scaleExp e2 + s := ⟨(K - scaleExp e2).toNat, by omega⟩
    refine ⟨s, rfl, Nat.not_lt.mp fun hlt => ?_⟩
    have hB : 0 < 10 ^ s := Nat.pow_pos (by decide)
    have hdm := Nat.div_add_mod (wlOf m sh e2 + 10 ^ s - 1) (10 ^ s)
    have hr := Nat.mod_lt (wlOf m sh e2 + 10 ^ s - 1) hB
    have hc : 10 ^ s * ((wlOf m sh e2 + 10 ^ s - 1) / 10 ^ s) =
        (wlOf m sh e2 + 10 ^ s - 1) / 10 ^ s * 10 ^ s := Nat.mul_comm _ _
    refine hgap ((wlOf m sh e2 + 10 ^ s - 1) / 10 ^ s) ((ryuI_iff m sh e2 _ s).mpr ⟨?_, ?_⟩)
    · omega
    · unfold wlOf whOf at *; split <;> split at hdm <;> split at hr <;> split at hc <;> omega
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t : Nat, scaleExp e2 = K + t := ⟨(scaleExp e2 - K).toNat, by omega⟩
    apply hgap (wlOf m sh e2 * 10 ^ t)
    rw [← decimalVal_shift, ← ht]
    have h := (ryuI_iff m sh e2 (wlOf m sh e2) 0).mpr
      ⟨by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _,
       by rw [Nat.pow_zero, Nat.mul_one]; unfold wlOf whOf; split <;> omega⟩
    have h0 : scaleExp e2 + ((0 : Nat) : Int) = scaleExp e2 := by omega
    rw [h0] at h
    exact h

/-- An admissible `d · 10^k1` with `k1 + 1 = k0 + s` satisfies `d · 10^s ≤ 10 · (4m+2) · S`. -/
theorem in_bound {m sh d s : Nat} {e2 k1 : Int} (hI : ryuI m sh e2 (decimalVal d k1))
    (hk : k1 + 1 = scaleExp e2 + s) :
    d * 10 ^ s ≤ 10 * ((4 * m + 2) * scaleNat e2) := by
  have hup : decimalVal d k1 ≤ decimalVal ((4 * m + 2) * scaleNat e2) (scaleExp e2) := by
    unfold ryuI at hI
    rw [natCast_mul_two_zpow, natCast_mul_two_zpow] at hI
    split at hI
    · exact hI.2
    · exact Rat.le_of_lt hI.2
  have key : decimalVal (d * 10 ^ s) (scaleExp e2) ≤
      decimalVal (10 * ((4 * m + 2) * scaleNat e2)) (scaleExp e2) := by
    calc decimalVal (d * 10 ^ s) (scaleExp e2) = decimalVal d (scaleExp e2 + s) :=
          (decimalVal_shift _ _ _).symm
      _ = decimalVal (d * 10) k1 := by rw [decimalVal_ten_mul, hk]
      _ = 10 * decimalVal d k1 := by unfold decimalVal; push_cast; grind
      _ ≤ 10 * decimalVal ((4 * m + 2) * scaleNat e2) (scaleExp e2) :=
          Rat.mul_le_mul_of_nonneg_left hup (by decide)
      _ = decimalVal (10 * ((4 * m + 2) * scaleNat e2)) (scaleExp e2) := by
          unfold decimalVal; push_cast; grind
  exact (decimalVal_le_iff _).mp key

/-! ## 2. Range of the `binary32` decimal -/

theorem ten_pow_eq (T : Nat) : 10 ^ T = 2 ^ T * 5 ^ T := by
  rw [← Nat.mul_pow]

/-- Range of the core decimal for `binary32` parameters. -/
theorem range32_of_core {R : Nat → Int → Prop} {v : Rat} {m sh d0 : Nat} {e k1 : Int}
    (H : CoreHyps R (ryuI m sh (e - 2)) v d0 k1) (hm : 1 ≤ m) (hsh : sh ≤ 1)
    (hm24 : m < 16777216) (he1 : -149 ≤ e) (he2 : e ≤ 104) (hsh0 : sh = 0 → m = 8388608) :
    d0 < 10 ^ 9 ∧ -47 ≤ k1 ∧ k1 ≤ 39 ∧ ¬ (10 ^ 8 ≤ d0 ∧ k1 = -14) := by
  obtain ⟨s, hk, hgs⟩ := gap_bound hm hsh H.hgap
  have hd := in_bound H.hin hk
  have hd0 := H.hd0
  clear H
  have hS := scaleNat_pos (e - 2)
  have h3 : 3 * scaleNat (e - 2) ≤ (3 + sh) * scaleNat (e - 2) := Nat.mul_le_mul_right _ (by omega)
  have hM : 10 * ((4 * m + 2) * scaleNat (e - 2)) ≤ 10 * (67108866 * scaleNat (e - 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hds : 10 ^ s ≤ d0 * 10 ^ s := Nat.le_mul_of_pos_left _ hd0
  have h109 : (10 : Nat) ^ 9 = 1000000000 := by decide
  have h108 : (10 : Nat) ^ 8 = 100000000 := by decide
  rw [h109, h108]
  -- digit count
  have hdig : d0 < 1000000000 := by
    refine Nat.not_le.mp fun hge => ?_
    have h1 : 1000000000 * 10 ^ s ≤ d0 * 10 ^ s := Nat.mul_le_mul_right _ hge
    have h2 : (3 + sh) * scaleNat (e - 2) * 1000000000 ≤ 10 ^ s * 1000000000 :=
      Nat.mul_le_mul_right _ hgs
    omega
  refine ⟨hdig, ?_⟩
  by_cases he : e - 2 ≥ 0
  · have hk0 : scaleExp (e - 2) = 0 := by unfold scaleExp; split <;> omega
    have hSv : scaleNat (e - 2) ≤ 2 ^ 102 := by
      unfold scaleNat; simp only [he, ↓reduceIte]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hQ : 10 * (67108866 * scaleNat (e - 2)) ≤ 10 * (67108866 * 2 ^ 102) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSv)
    have hnum : 10 * (67108866 * 2 ^ 102) < 10 ^ 41 := by decide +kernel
    have hs : s ≤ 40 := by
      refine Nat.not_lt.mp fun hlt => ?_
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show 41 ≤ s by omega)
      omega
    omega
  · obtain ⟨T, hT⟩ : ∃ T : Nat, e - 2 = -(T : Int) := ⟨(2 - e).toNat, by omega⟩
    have hk0 : scaleExp (e - 2) = -(T : Int) := by unfold scaleExp; split <;> omega
    have hSv : scaleNat (e - 2) = 5 ^ T := by rw [hT, scaleNat_neg]
    rw [hk0] at hk
    rw [hSv] at hgs hd h3 hM hS
    have hT151 : T ≤ 151 := by omega
    have hF0 : 0 < 5 ^ T := Nat.pow_pos (by decide)
    -- lower bound on `k1`
    have hlo : T ≤ s + 46 := by
      refine Nat.not_lt.mp fun hlt => ?_
      have hc : 3 * 10 ^ 47 * 5 ^ T ≤ 2 ^ 151 * 5 ^ T :=
        calc 3 * 10 ^ 47 * 5 ^ T = 3 * 5 ^ T * 10 ^ 47 := Nat.mul_right_comm _ _ _
          _ ≤ (3 + sh) * 5 ^ T * 10 ^ 47 := Nat.mul_le_mul_right _ h3
          _ ≤ 10 ^ s * 10 ^ 47 := Nat.mul_le_mul_right _ hgs
          _ = 10 ^ (s + 47) := (Nat.pow_add _ _ _).symm
          _ ≤ 10 ^ T := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ T * 5 ^ T := ten_pow_eq T
          _ ≤ 2 ^ 151 * 5 ^ T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hT151)
      have := Nat.le_of_mul_le_mul_right hc hF0
      have hn : ¬ (3 * 10 ^ 47 ≤ 2 ^ 151) := by decide +kernel
      exact hn this
    -- upper bound on `k1`
    have hhi : s ≤ T + 8 := by
      refine Nat.not_lt.mp fun hlt => ?_
      have hc : 1000000000 * 5 ^ T ≤ 671088660 * 5 ^ T :=
        calc 1000000000 * 5 ^ T ≤ 1000000000 * (2 ^ T * 5 ^ T) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos T))
          _ = 10 ^ (T + 9) := by rw [← ten_pow_eq, Nat.pow_add, h109, Nat.mul_comm]
          _ ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ 10 * ((4 * m + 2) * 5 ^ T) := Nat.le_trans hds hd
          _ ≤ 10 * (67108866 * 5 ^ T) := hM
          _ = 671088660 * 5 ^ T := by omega
      have := Nat.le_of_mul_le_mul_right hc hF0
      omega
    refine ⟨by omega, by omega, ?_⟩
    -- the boundary case `10^8 ≤ d0`, `k1 = -14`
    rintro ⟨hge, hk14⟩
    obtain rfl : T = s + 13 := by omega
    have h5 : (5 : Nat) ^ (s + 13) = 5 ^ s * 1220703125 := by rw [Nat.pow_add]
    have h10 := ten_pow_eq s
    have hs0 : 0 < 5 ^ s := Nat.pow_pos (by decide)
    -- `(3 + sh) · 5^13 ≤ 2^s`
    have hG : (3 + sh) * 1220703125 ≤ 2 ^ s := by
      refine Nat.le_of_mul_le_mul_right (c := 5 ^ s) ?_ hs0
      calc (3 + sh) * 1220703125 * 5 ^ s = (3 + sh) * 5 ^ (s + 13) := by
            rw [h5, Nat.mul_assoc, Nat.mul_comm 1220703125]
        _ ≤ 10 ^ s := hgs
        _ = 2 ^ s * 5 ^ s := h10
    -- `10^8 · 2^s ≤ 10 · (4m+2) · 5^13`
    have hH : 100000000 * 2 ^ s ≤ 10 * ((4 * m + 2) * 1220703125) := by
      refine Nat.le_of_mul_le_mul_right (c := 5 ^ s) ?_ hs0
      calc 100000000 * 2 ^ s * 5 ^ s = 100000000 * 10 ^ s := by rw [h10, Nat.mul_assoc]
        _ ≤ d0 * 10 ^ s := Nat.mul_le_mul_right _ hge
        _ ≤ 10 * ((4 * m + 2) * 5 ^ (s + 13)) := hd
        _ = 10 * ((4 * m + 2) * 1220703125) * 5 ^ s := by
            rw [h5, Nat.mul_comm (5 ^ s), ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 10]
    have hs32 : s = 32 := by
      have hlt : ¬ s ≤ 31 := fun h => by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
        have h31 : (2 : Nat) ^ 31 = 2147483648 := by decide
        omega
      have hgt : ¬ 33 ≤ s := fun h => by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
        have h33 : (2 : Nat) ^ 33 = 8589934592 := by decide
        omega
      omega
    subst hs32
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [h32] at hG hH
    have := hsh0 (by omega)
    subst this
    omega

/-! ## 3. Layout length -/

theorem decimalLength_le_of_lt {n t : Nat} (h : n < 10 ^ t) (ht : 1 ≤ t) : decimalLength n ≤ t := by
  refine Nat.not_lt.mp fun hlt => ?_
  by_cases hn : n = 0
  · subst hn
    have : decimalLength 0 = 1 := by decide
    omega
  · have h1 := pow_le_of_decimalLength (n := n) (by omega)
    have h2 := Nat.pow_le_pow_right (show 0 < 10 by decide) (show t ≤ decimalLength n - 1 by omega)
    omega

theorem digitsToAscii_length (d : Nat) :
    (digitsToAscii (natToDigits10 d)).length = decimalLength d := by
  simp [digitsToAscii, decimalLength]

theorem ryuLayout32_length_le_16 (sign : Bool) (d : Nat) (k : Int)
    (hd1 : 1 ≤ d) (hd2 : d < 10 ^ 9) (hk_lo : -47 ≤ k) (hk_hi : k ≤ 39)
    (hnot : ¬ (10 ^ 8 ≤ d ∧ k = -14)) :
    (ryuLayout ryuFormat32 sign d k).length ≤ 16 := by
  have hn1 := one_le_decimalLength d
  have hn9 : decimalLength d ≤ 9 := decimalLength_le_of_lt hd2 (by decide)
  have hn_not : ¬ (decimalLength d = 9 ∧ k = -14) := by
    rintro ⟨h9, hk⟩
    have := pow_le_of_decimalLength hd1
    rw [h9] at this
    exact hnot ⟨this, hk⟩
  have hsign : (if sign then ascii!"-" else ([] : List (BitVec 8))).length ≤ 1 := by
    cases sign <;> decide
  unfold ryuLayout ryuFormat32
  dsimp only
  generalize hds : digitsToAscii (natToDigits10 d) = ds
  have hlen : ds.length = decimalLength d := by rw [← hds, digitsToAscii_length]
  split
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  · split
    · simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_nil]
      omega
    · split
      · rename_i _ _ h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      · have hes : (if ((ds.length : Int) + k - 1) < 0 then ascii!"-"
            else ([] : List (BitVec 8))).length ≤ 1 := by split <;> decide
        have hed : (digitsToAscii (natToDigits10 ((ds.length : Int) + k - 1).natAbs)).length ≤ 2 := by
          rw [digitsToAscii_length]
          exact decimalLength_le_of_lt (by omega) (by decide)
        simp only [List.length_append, List.length_cons, List.length_nil]
        generalize (if sign then ascii!"-" else ([] : List (BitVec 8))).length = ls at hsign ⊢
        generalize (if ((ds.length : Int) + k - 1) < 0 then ascii!"-"
          else ([] : List (BitVec 8))).length = les at hes ⊢
        generalize (digitsToAscii (natToDigits10 ((ds.length : Int) + k - 1).natAbs)).length =
          led at hed ⊢
        rcases ds with _ | ⟨d0, _ | ⟨d1, rest⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hlen ⊢ <;> omega

/-! ## 4. `binary32` instance -/

theorem chooseDecimal32_range (x : BitVec 32) (hnan : !fpFormat32.isNaNRaw x.toNat)
    (hinf : !fpFormat32.isInfRaw x.toNat) (hzero : !fpFormat32.isZeroRaw x.toNat) :
    1 ≤ (chooseDecimal fpFormat32 x.toNat).1 ∧ (chooseDecimal fpFormat32 x.toNat).1 < 10 ^ 9 ∧
      -47 ≤ (chooseDecimal fpFormat32 x.toNat).2 ∧ (chooseDecimal fpFormat32 x.toNat).2 ≤ 39 ∧
      ¬ (10 ^ 8 ≤ (chooseDecimal fpFormat32 x.toNat).1 ∧
        (chooseDecimal fpFormat32 x.toNat).2 = -14) := by
  obtain ⟨hm, he1, he2, hsub⟩ := params_bounds fpFormat32 hnan hinf hzero
  have hF : fpFormat32.fracBits = 23 := rfl
  have hE : fpFormat32.expBits = 8 := rfl
  have hμ : fpFormat32.minExp2 = -149 := by decide
  have hQ : ((2 ^ 8 - 3 : Nat) : Int) = 253 := by decide
  rw [hF] at hm hsub
  rw [hE, hμ, hQ] at he2
  rw [hμ] at he1 hsub
  have h10 : (10 : Nat) ≤ 2 ^ 23 := by decide
  have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
  have hm1 : 1 ≤ mOf fpFormat32 x.toNat :=
    gridSig_pos (Nat.two_pow_pos _) (finiteNonzero_facts fpFormat32 hnan hinf hzero).1
  have hsh : shOf fpFormat32 x.toNat ≤ 1 := by unfold shOf; split <;> omega
  have hsmall : mOf fpFormat32 x.toNat < 10 → ∀ s : Nat,
      ¬ (80 * mOf fpFormat32 x.toNat * scaleNat (eOf fpFormat32 x.toNat - 2) ≤ 19 * 10 ^ s ∧
        10 ^ s ≤ (4 * mOf fpFormat32 x.toNat + 2) * scaleNat (eOf fpFormat32 x.toNat - 2)) := by
    intro hm10 s
    have he : eOf fpFormat32 x.toNat - 2 = -((151 : Nat) : Int) := by
      have := hsub (by omega); omega
    rw [he, scaleNat_neg]
    by_cases h1 : mOf fpFormat32 x.toNat ≤ 6
    · exact small_of 106 1 6 hm1 h1 (by decide +kernel) (by decide +kernel) s
    · exact small_of 107 7 9 (by omega) (by omega) (by decide +kernel) (by decide +kernel) s
  have H := core_of_params (R := RoundsTo fpFormat32 x.toNat) (v := floatVal fpFormat32 x.toNat)
    (roundsTo_iff_ryuI fpFormat32 hnan hinf hzero) (floatVal_eq_m fpFormat32 x.toNat) hm1 hsh
    (fuel_of hm (scaleNat_le 102 151 (by omega) (by omega) (by decide)) (by decide +kernel))
    hsmall
  have hsh0 : shOf fpFormat32 x.toNat = 0 → mOf fpFormat32 x.toNat = 8388608 := by
    unfold shOf mOf gridSig
    rw [hF, h23]
    intro h
    split at h
    · rename_i hc
      have hq : absRaw fpFormat32 x.toNat / 8388608 ≠ 0 := by omega
      simp only [hq, ↓reduceIte]; omega
    · omega
  rw [chooseDecimal_eq]
  have hr := range32_of_core H hm1 hsh (by omega) he1 (by omega) hsh0
  exact ⟨H.hd0, hr⟩

end CaseStudies.Ryu.RyuMath

namespace CaseStudies.Ryu

open AsmCore

/-- **Length bound of `render32`**: at most `ryuMaxF32Len = 16` bytes. -/
theorem render32_length_le_16 : ∀ x : BitVec 32, (render32 x).length ≤ 16 := by
  intro x
  show (render32 x).length ≤ 16
  unfold render32 renderFloat
  generalize hp : chooseDecimal ryuFormat32.fp x.toNat = p
  obtain ⟨d, k⟩ := p
  generalize ryuFormat32.fp.unpackRaw x.toNat = u
  obtain ⟨sign, _, _⟩ := u
  dsimp only
  by_cases h1 : ryuFormat32.fp.isNaNRaw x.toNat
  · simp only [h1, ↓reduceIte]; decide
  by_cases h2 : ryuFormat32.fp.isInfRaw x.toNat
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; cases sign <;> decide
  by_cases h3 : ryuFormat32.fp.isZeroRaw x.toNat
  · simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]; cases sign <;> decide
  simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
  have hp' : chooseDecimal fpFormat32 x.toNat = (d, k) := hp
  have h1' : (!ryuFormat32.fp.isNaNRaw x.toNat) = true := by simpa using h1
  have h2' : (!ryuFormat32.fp.isInfRaw x.toNat) = true := by simpa using h2
  have h3' : (!ryuFormat32.fp.isZeroRaw x.toNat) = true := by simpa using h3
  have hr := RyuMath.chooseDecimal32_range x h1' h2' h3'
  rw [hp'] at hr
  obtain ⟨hd1, hd2, hk1, hk2, hnot⟩ := hr
  exact RyuMath.ryuLayout32_length_le_16 sign d k hd1 hd2 hk1 hk2 hnot

end CaseStudies.Ryu
