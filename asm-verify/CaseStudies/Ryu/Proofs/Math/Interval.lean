/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Core

/-!
# Option A ⇔ Option B for Ryu (`CaseStudies.Ryu.Proofs.Interval`)

- **Role**: untrusted proof. Pure mathematics, no machine code.
- **Key exports**:
  - `RyuMath.gridVal` / `RyuMath.gridVal_succ` / `RyuMath.gridVal_strictMono`: the non-negative
    float grid of any IEEE-754 format as an explicit function of the bit pattern.
  - `RyuMath.floatVal_eq_gridVal`, `RyuMath.finiteNonzero_facts`: bit-level unpacking facts
    for any `FpFormat`.
  - `RyuMath.roundsTo_iff_inRyuInterval`: format-generic Option A ⇔ Option B.
  - `ryuIntervalIffRoundsTo64_ok`, `ryuIntervalIffRoundsTo32_ok`: the headline statements.
- **Proof idea**: the float grid `y ↦ floatVal fmt y` is strictly increasing on
  `[0, packInf]`, so `xMag` is a nearest grid point iff it beats both neighbours, i.e. iff the
  decimal lies between the two neighbour midpoints, which are exactly the interval endpoints
  `(4m - 1 - mmShift) · 2^(e-2)` and `(4m + 2) · 2^(e-2)`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.RyuMath

open AsmCore

/-! ## 1. Rational powers of two -/

theorem two_zpow_pos (z : Int) : (0 : Rat) < (2 : Rat) ^ z := Rat.zpow_pos (by decide)

theorem two_zpow_succ (z : Int) : (2 : Rat) ^ (z + 1) = (2 : Rat) ^ z * 2 :=
  Rat.zpow_add_one (by decide) z

theorem two_zpow_eq_two_mul (z : Int) : (2 : Rat) ^ z = 2 * (2 : Rat) ^ (z - 1) := by
  have h := two_zpow_succ (z - 1)
  rw [show z - 1 + 1 = z by omega] at h
  rw [h]; grind

theorem two_zpow_eq_four_mul (z : Int) : (2 : Rat) ^ z = 4 * (2 : Rat) ^ (z - 2) := by
  rw [two_zpow_eq_two_mul z, two_zpow_eq_two_mul (z - 1), show z - 1 - 1 = z - 2 by omega]
  grind

/-! ## 2. The abstract float grid -/

/-- Significand of grid point `y` (`P = 2^fracBits`): `y % P`, plus the hidden bit when
    `y / P ≠ 0`. -/
@[expose] def gridSig (P y : Nat) : Nat := if y / P = 0 then y % P else P + y % P

/-- Binary exponent of grid point `y` (`μ` = minimum ULP exponent). -/
@[expose] def gridExp (P : Nat) (μ : Int) (y : Nat) : Int :=
  if y / P = 0 then μ else μ + ((y / P : Nat) : Int) - 1

/-- Exact value of grid point `y`. -/
@[expose] def gridVal (P : Nat) (μ : Int) (y : Nat) : Rat :=
  (gridSig P y : Rat) * (2 : Rat) ^ gridExp P μ y

theorem gridVal_succ (P : Nat) (μ : Int) (y : Nat) (hP : 0 < P) :
    gridVal P μ (y + 1) = gridVal P μ y + (2 : Rat) ^ gridExp P μ y := by
  have hdm := Nat.div_add_mod y P
  have hr := Nat.mod_lt y hP
  unfold gridVal gridSig gridExp
  generalize y / P = q at hdm
  generalize y % P = r at hdm hr
  subst hdm
  by_cases hr1 : r + 1 < P
  · have h1 : (P * q + r + 1) / P = q := by
      rw [Nat.add_assoc, Nat.mul_add_div hP, Nat.div_eq_of_lt hr1, Nat.add_zero]
    have h2 : (P * q + r + 1) % P = r + 1 := by
      rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
    rw [h1, h2]
    split <;> push_cast <;> grind
  · have hrP : P * q + r + 1 = P * (q + 1) := by rw [Nat.mul_succ]; omega
    rw [hrP, Nat.mul_div_cancel_left _ hP, Nat.mul_mod_right]
    by_cases hq : q = 0
    · subst hq
      have hr' : r = P - 1 := by omega
      subst hr'
      simp only [Nat.zero_add, ↓reduceIte, Nat.one_ne_zero, Nat.add_zero]
      rw [show μ + ((1 : Nat) : Int) - 1 = μ by omega]
      have hc : (((P - 1 : Nat) : Rat)) + 1 = (P : Rat) := by
        have : P - 1 + 1 = P := by omega
        exact_mod_cast this
      grind
    · have hq1 : q + 1 ≠ 0 := by omega
      simp only [hq, hq1, ↓reduceIte, Nat.add_zero]
      rw [show μ + ((q + 1 : Nat) : Int) - 1 = (μ + (q : Int) - 1) + 1 by omega, two_zpow_succ]
      have hc : (r : Rat) + 1 = (P : Rat) := by exact_mod_cast (show r + 1 = P by omega)
      grind

theorem gridVal_lt_succ (P : Nat) (μ : Int) (y : Nat) (hP : 0 < P) :
    gridVal P μ y < gridVal P μ (y + 1) := by
  rw [gridVal_succ P μ y hP]
  have := two_zpow_pos (gridExp P μ y)
  grind

theorem gridVal_strictMono {P : Nat} {μ : Int} (hP : 0 < P) {a b : Nat} (h : a < b) :
    gridVal P μ a < gridVal P μ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Std.lt_trans (ih h) (gridVal_lt_succ P μ b hP)
    · subst h; exact gridVal_lt_succ P μ a hP

theorem gridSig_pos {P y : Nat} (hP : 0 < P) (hy : 1 ≤ y) : 1 ≤ gridSig P y := by
  unfold gridSig
  split
  · rename_i h
    have := Nat.div_add_mod y P
    rw [h, Nat.mul_zero, Nat.zero_add] at this; omega
  · omega

theorem gridExp_pred {P : Nat} {μ : Int} (hP : 0 < P) {x : Nat} (hx : 1 ≤ x) :
    gridExp P μ (x - 1) =
      if x % P = 0 ∧ x / P > 1 then gridExp P μ x - 1 else gridExp P μ x := by
  have hdm := Nat.div_add_mod x P
  have hr := Nat.mod_lt x hP
  unfold gridExp
  generalize x / P = q at hdm ⊢
  generalize x % P = r at hdm hr ⊢
  subst hdm
  by_cases hr0 : r = 0
  · subst hr0
    have hq : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hx
      · exact h
    have h1 : P * q + 0 - 1 = P * (q - 1) + (P - 1) := by
      have : P * q = P * (q - 1) + P := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : P - 1 < P), Nat.add_zero]
    by_cases hq1 : q > 1
    · simp only [hq1, and_self, ↓reduceIte, show q - 1 ≠ 0 by omega, show q ≠ 0 by omega]
      omega
    · have : q = 1 := by omega
      subst this
      simp
  · have h1 : P * q + r - 1 = P * q + (r - 1) := by omega
    rw [h1, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : r - 1 < P), Nat.add_zero]
    simp [hr0]

/-- Upper neighbour midpoint: `2 · (4m + 2) · 2^(e-2) = v(x) + v(x+1)`. -/
theorem gridVal_upper_mid {P : Nat} {μ : Int} (hP : 0 < P) (x : Nat) :
    2 * (((4 * gridSig P x + 2 : Nat) : Rat) * (2 : Rat) ^ (gridExp P μ x - 2)) =
      gridVal P μ x + gridVal P μ (x + 1) := by
  rw [gridVal_succ P μ x hP]
  unfold gridVal
  rw [two_zpow_eq_four_mul (gridExp P μ x)]
  push_cast
  grind

/-- Lower neighbour midpoint: `2 · (4m - 1 - mmShift) · 2^(e-2) = v(x-1) + v(x)`. -/
theorem gridVal_lower_mid {P : Nat} {μ : Int} (hP : 0 < P) {x : Nat} (hx : 1 ≤ x) :
    2 * (((4 * gridSig P x - 1 - (if x % P = 0 ∧ x / P > 1 then 0 else 1) : Nat) : Rat) *
        (2 : Rat) ^ (gridExp P μ x - 2)) =
      gridVal P μ (x - 1) + gridVal P μ x := by
  have hs := gridSig_pos hP hx
  have hsucc := gridVal_succ P μ (x - 1) hP
  rw [Nat.sub_add_cancel hx] at hsucc
  have hpred := gridExp_pred (μ := μ) hP hx
  have hval : gridVal P μ (x - 1) = gridVal P μ x - (2 : Rat) ^ gridExp P μ (x - 1) := by
    rw [hsucc]; grind
  rw [hval]
  unfold gridVal
  rw [two_zpow_eq_four_mul (gridExp P μ x)]
  split
  · rename_i h
    simp only [h, and_self, ↓reduceIte] at hpred
    rw [hpred, show gridExp P μ x - 1 = (gridExp P μ x - 2) + 1 by omega, two_zpow_succ]
    have hc : ((4 * gridSig P x - 1 - 0 : Nat) : Rat) = 4 * (gridSig P x : Rat) - 1 := by
      have : 4 * gridSig P x - 1 - 0 + 1 = 4 * gridSig P x := by omega
      have h2 : ((4 * gridSig P x - 1 - 0 : Nat) : Rat) + 1 = 4 * (gridSig P x : Rat) := by
        exact_mod_cast this
      grind
    rw [hc]; grind
  · rename_i h
    simp only [h, ↓reduceIte] at hpred
    rw [hpred, two_zpow_eq_four_mul (gridExp P μ x)]
    have hc : ((4 * gridSig P x - 1 - 1 : Nat) : Rat) = 4 * (gridSig P x : Rat) - 2 := by
      have : 4 * gridSig P x - 1 - 1 + 2 = 4 * gridSig P x := by omega
      have h2 : ((4 * gridSig P x - 1 - 1 : Nat) : Rat) + 2 = 4 * (gridSig P x : Rat) := by
        exact_mod_cast this
      grind
    rw [hc]; grind

/-! ## 3. Bit-level unpacking for any `FpFormat` -/

theorem one_shiftLeft (n : Nat) : 1 <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]

theorem absRaw_eq_mod (fmt : FpFormat) (raw : Nat) :
    absRaw fmt raw = raw % 2 ^ (fmt.expBits + fmt.fracBits) := by
  unfold absRaw
  rw [one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem absRaw_lt (fmt : FpFormat) (raw : Nat) :
    absRaw fmt raw < 2 ^ (fmt.expBits + fmt.fracBits) := by
  rw [absRaw_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem absRaw_of_lt (fmt : FpFormat) {y : Nat} (hy : y < 2 ^ (fmt.expBits + fmt.fracBits)) :
    absRaw fmt y = y := by
  rw [absRaw_eq_mod]; exact Nat.mod_eq_of_lt hy

theorem div_two_pow_lt (fmt : FpFormat) {y : Nat} (hy : y < 2 ^ (fmt.expBits + fmt.fracBits)) :
    y / 2 ^ fmt.fracBits < 2 ^ fmt.expBits := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hy

theorem unpackRaw_eq_of_lt (fmt : FpFormat) {y : Nat}
    (hy : y < 2 ^ (fmt.expBits + fmt.fracBits)) :
    fmt.unpackRaw y = (false, y / 2 ^ fmt.fracBits, y % 2 ^ fmt.fracBits) := by
  have h2 := div_two_pow_lt fmt hy
  unfold FpFormat.unpackRaw
  simp only [Nat.shiftRight_eq_div_pow, one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
    Nat.div_eq_of_lt hy, Nat.zero_and, Nat.mod_eq_of_lt h2]
  rfl

theorem unpackRaw_absRaw_snd (fmt : FpFormat) (raw : Nat) :
    (fmt.unpackRaw (absRaw fmt raw)).2 = (fmt.unpackRaw raw).2 := by
  rw [unpackRaw_eq_of_lt fmt (absRaw_lt fmt raw), absRaw_eq_mod]
  unfold FpFormat.unpackRaw
  simp only [Nat.shiftRight_eq_div_pow, one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.add_comm, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

theorem unpackFinite_eq_of_lt (fmt : FpFormat) {y : Nat}
    (hy : y < 2 ^ (fmt.expBits + fmt.fracBits)) :
    fmt.unpackFinite y =
      (false, gridSig (2 ^ fmt.fracBits) y, gridExp (2 ^ fmt.fracBits) fmt.minExp2 y) := by
  unfold FpFormat.unpackFinite
  rw [unpackRaw_eq_of_lt fmt hy]
  unfold gridSig gridExp
  by_cases h0 : y / 2 ^ fmt.fracBits = 0
  · simp [h0]
  · have hor : 1 <<< fmt.fracBits ||| y % 2 ^ fmt.fracBits = 2 ^ fmt.fracBits + y % 2 ^ fmt.fracBits := by
      rw [one_shiftLeft, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
        Nat.add_comm]
    simp only [h0, beq_iff_eq, ↓reduceIte, hor, FpFormat.minExp2]
    congr 2
    simp only [Int.ofNat_eq_natCast]
    omega

theorem floatVal_eq_gridVal (fmt : FpFormat) {y : Nat}
    (hy : y < 2 ^ (fmt.expBits + fmt.fracBits)) :
    floatVal fmt y = gridVal (2 ^ fmt.fracBits) fmt.minExp2 y := by
  unfold floatVal
  rw [absRaw_of_lt fmt hy, unpackFinite_eq_of_lt fmt hy]
  rfl

theorem packInf_eq (fmt : FpFormat) :
    fmt.packInf false = (2 ^ fmt.expBits - 1) * 2 ^ fmt.fracBits := by
  unfold FpFormat.packInf FpFormat.packNat FpFormat.maxExp
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.zero_or, Nat.or_zero,
    Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)]

/-- Bit-level facts about a finite non-zero float: its magnitude `x = absRaw fmt raw` lies in
    `[1, packInf)` and its fields are `x / 2^F`, `x % 2^F`. -/
theorem finiteNonzero_facts (fmt : FpFormat) {raw : Nat}
    (hnan : !fmt.isNaNRaw raw) (hinf : !fmt.isInfRaw raw) (hzero : !fmt.isZeroRaw raw) :
    1 ≤ absRaw fmt raw ∧ absRaw fmt raw < fmt.packInf false := by
  have hlt := absRaw_lt fmt raw
  have hsnd := unpackRaw_absRaw_snd fmt raw
  rw [unpackRaw_eq_of_lt fmt hlt] at hsnd
  unfold FpFormat.isNaNRaw at hnan
  unfold FpFormat.isInfRaw at hinf
  unfold FpFormat.isZeroRaw at hzero
  rcases h : fmt.unpackRaw raw with ⟨s, ex, fr⟩
  rw [h] at hsnd hnan hinf hzero
  simp only [Prod.mk.injEq] at hsnd
  obtain ⟨hex, hfr⟩ := hsnd
  subst hex hfr
  generalize hP : 2 ^ fmt.fracBits = P at *
  have hP0 : 0 < P := by rw [← hP]; exact Nat.two_pow_pos _
  have hq := div_two_pow_lt fmt hlt
  rw [hP] at hq
  rw [packInf_eq, hP]
  unfold FpFormat.maxExp at hnan hinf
  rw [one_shiftLeft] at hnan hinf
  generalize absRaw fmt raw = x at *
  have hdm := Nat.div_add_mod x P
  have hr := Nat.mod_lt x hP0
  have hne : x / P ≠ 2 ^ fmt.expBits - 1 := by
    intro he
    by_cases hf : x % P = 0
    · simp [he, hf] at hinf
    · simp [he, hf] at hnan
  have hnz : ¬ (x / P = 0 ∧ x % P = 0) := by
    rintro ⟨he, hf⟩
    simp [he, hf] at hzero
  generalize x / P = q at *
  generalize x % P = r at *
  have hq' : q + 1 ≤ 2 ^ fmt.expBits - 1 := by omega
  have hmul : P * (q + 1) ≤ P * (2 ^ fmt.expBits - 1) := Nat.mul_le_mul_left P hq'
  rw [Nat.mul_succ] at hmul
  rw [Nat.mul_comm (2 ^ fmt.expBits - 1) P]
  constructor
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; omega
    · have := Nat.le_mul_of_pos_right P h0; omega
  · omega

/-! ## 4. Nearest grid point ⇔ between neighbour midpoints -/

theorem abs_le_iff_ge_mid {dec a b mid : Rat} (hab : a < b) (hmid : 2 * mid = a + b) :
    (dec - b).abs ≤ (dec - a).abs ↔ mid ≤ dec := by
  rw [Rat.abs, Rat.abs]; grind

theorem abs_lt_iff_gt_mid {dec a b mid : Rat} (hab : a < b) (hmid : 2 * mid = a + b) :
    (dec - b).abs < (dec - a).abs ↔ mid < dec := by
  rw [Rat.abs, Rat.abs]; grind

theorem abs_le_iff_le_mid {dec a b mid : Rat} (hab : a < b) (hmid : 2 * mid = a + b) :
    (dec - a).abs ≤ (dec - b).abs ↔ dec ≤ mid := by
  rw [Rat.abs, Rat.abs]; grind

theorem abs_lt_iff_lt_mid {dec a b mid : Rat} (hab : a < b) (hmid : 2 * mid = a + b) :
    (dec - a).abs < (dec - b).abs ↔ dec < mid := by
  rw [Rat.abs, Rat.abs]; grind

theorem abs_lt_of_beyond_lower {dec v vL vy : Rat} (hy : vy < vL) (hL : vL < v)
    (h : (dec - v).abs ≤ (dec - vL).abs) : (dec - v).abs < (dec - vy).abs := by
  rw [Rat.abs, Rat.abs] at h; rw [Rat.abs, Rat.abs]; grind

theorem abs_lt_of_beyond_upper {dec v vH vy : Rat} (hH : v < vH) (hy : vH < vy)
    (h : (dec - v).abs ≤ (dec - vH).abs) : (dec - v).abs < (dec - vy).abs := by
  rw [Rat.abs, Rat.abs] at h; rw [Rat.abs, Rat.abs]; grind

/-- Abstract nearest-point lemma for a strictly increasing grid `f` on `[0, N]`. -/
theorem nearest_iff_midpoints (f : Nat → Rat) {N x m : Nat} {dec low high : Rat}
    (hmono : ∀ a b, a < b → b ≤ N → f a < f b) (hx1 : 1 ≤ x) (hxN : x < N)
    (hlow : 2 * low = f (x - 1) + f x) (hhigh : 2 * high = f x + f (x + 1)) :
    (∀ y ≤ N, (dec - f x).abs ≤ (dec - f y).abs ∧
        ((dec - f y).abs ≤ (dec - f x).abs → y = x ∨ m % 2 = 0)) ↔
      (if m % 2 = 0 then low ≤ dec ∧ dec ≤ high else low < dec ∧ dec < high) := by
  have hL : f (x - 1) < f x := hmono _ _ (by omega) (by omega)
  have hH : f x < f (x + 1) := hmono _ _ (by omega) (by omega)
  -- every other grid point is at least as far as the nearer neighbour
  have hfar : ∀ y ≤ N, y ≠ x → y ≠ x - 1 → y ≠ x + 1 →
      (dec - f x).abs ≤ (dec - f (x - 1)).abs → (dec - f x).abs ≤ (dec - f (x + 1)).abs →
      (dec - f x).abs < (dec - f y).abs := by
    intro y hy h0 h1 h2 hdL hdH
    by_cases hlt : y < x
    · exact abs_lt_of_beyond_lower (hmono _ _ (by omega) (by omega)) hL hdL
    · exact abs_lt_of_beyond_upper hH (hmono _ _ (by omega) hy) hdH
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte, or_true, implies_true, and_true]
    rw [← abs_le_iff_ge_mid hL hlow, ← abs_le_iff_le_mid hH hhigh]
    constructor
    · intro h; exact ⟨h (x - 1) (by omega), h (x + 1) (by omega)⟩
    · rintro ⟨hdL, hdH⟩ y hy
      by_cases h0 : y = x
      · subst h0; exact Rat.le_refl
      by_cases h1 : y = x - 1
      · subst h1; exact hdL
      by_cases h2 : y = x + 1
      · subst h2; exact hdH
      exact Rat.le_of_lt (hfar y hy h0 h1 h2 hdL hdH)
  · simp only [hm, ↓reduceIte, or_false]
    rw [← abs_lt_iff_gt_mid hL hlow, ← abs_lt_iff_lt_mid hH hhigh]
    constructor
    · intro h
      refine ⟨Rat.not_le.mp fun hle => ?_, Rat.not_le.mp fun hle => ?_⟩
      · have := (h (x - 1) (by omega)).2 hle; omega
      · have := (h (x + 1) (by omega)).2 hle; omega
    · rintro ⟨hdL, hdH⟩ y hy
      by_cases h0 : y = x
      · subst h0; exact ⟨Rat.le_refl, fun _ => rfl⟩
      have hlt : (dec - f x).abs < (dec - f y).abs := by
        by_cases h1 : y = x - 1
        · subst h1; exact hdL
        by_cases h2 : y = x + 1
        · subst h2; exact hdH
        exact hfar y hy h0 h1 h2 (Rat.le_of_lt hdL) (Rat.le_of_lt hdH)
      exact ⟨Rat.le_of_lt hlt, fun hle => absurd hle (Rat.not_le.mpr hlt)⟩

/-! ## 5. Option A ⇔ Option B for any format -/

/-- **Option A ⇔ Option B**, generic over the IEEE-754 format. -/
theorem roundsTo_iff_inRyuInterval (fmt : FpFormat) (raw d : Nat) (k : Int)
    (hnan : !fmt.isNaNRaw raw) (hinf : !fmt.isInfRaw raw) (hzero : !fmt.isZeroRaw raw) :
    RoundsTo fmt raw d k ↔ InRyuInterval fmt raw d k := by
  obtain ⟨hx1, hxN⟩ := finiteNonzero_facts fmt hnan hinf hzero
  have hP : 0 < 2 ^ fmt.fracBits := Nat.two_pow_pos _
  have hN : fmt.packInf false < 2 ^ (fmt.expBits + fmt.fracBits) := by
    have := absRaw_lt fmt raw
    rw [packInf_eq, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ fmt.expBits := Nat.one_le_two_pow
    have : (2 ^ fmt.expBits - 1) * 2 ^ fmt.fracBits < 2 ^ fmt.expBits * 2 ^ fmt.fracBits :=
      Nat.mul_lt_mul_of_pos_right (by omega) hP
    exact this
  have hxlt : absRaw fmt raw < 2 ^ (fmt.expBits + fmt.fracBits) := absRaw_lt fmt raw
  have hmono : ∀ a b, a < b → b ≤ fmt.packInf false → floatVal fmt a < floatVal fmt b := by
    intro a b hab hb
    rw [floatVal_eq_gridVal fmt (by omega), floatVal_eq_gridVal fmt (by omega)]
    exact gridVal_strictMono hP hab
  unfold RoundsTo InRyuInterval
  dsimp only
  rw [unpackRaw_eq_of_lt fmt hxlt, unpackFinite_eq_of_lt fmt hxlt]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  generalize absRaw fmt raw = x at *
  refine and_congr_right fun _ => ?_
  apply nearest_iff_midpoints (floatVal fmt) hmono hx1 hxN
  · rw [floatVal_eq_gridVal fmt (by omega), floatVal_eq_gridVal fmt (by omega)]
    exact gridVal_lower_mid hP hx1
  · rw [floatVal_eq_gridVal fmt (by omega), floatVal_eq_gridVal fmt (by omega)]
    exact gridVal_upper_mid hP x

end CaseStudies.Ryu.RyuMath

namespace CaseStudies.Ryu

open AsmCore

/-- **Option A ⇔ Option B (`f64`)**. -/
theorem ryuIntervalIffRoundsTo64_ok : RyuIntervalIffRoundsTo64Stmt :=
  fun x d k hnan hinf hzero =>
    RyuMath.roundsTo_iff_inRyuInterval fpFormat64 x.toNat d k hnan hinf hzero

/-- **Option A ⇔ Option B (`f32`)**. -/
theorem ryuIntervalIffRoundsTo32_ok : RyuIntervalIffRoundsTo32Stmt :=
  fun x d k hnan hinf hzero =>
    RyuMath.roundsTo_iff_inRyuInterval fpFormat32 x.toNat d k hnan hinf hzero

end CaseStudies.Ryu
