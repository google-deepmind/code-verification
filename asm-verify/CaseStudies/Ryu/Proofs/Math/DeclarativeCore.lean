/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Core

/-!
# Shortest-closest decimal core for Ryu (`CaseStudies.Ryu.Proofs.DeclarativeCore`)

- **Role**: untrusted proof. Pure mathematics, no machine code.
- **Key exports**:
  - `RyuMath.lt_pow_decimalLength`, `RyuMath.pow_le_of_decimalLength`: digit length of a
    natural number versus powers of ten.
  - `RyuMath.decimalVal_shift`, `RyuMath.decimalVal_le_of_scale`: comparing decimals at
    different scales.
  - `RyuMath.ShortestR`, `RyuMath.ClosestR`: the spec's `IsShortest` / `IsClosestAmongShortest`
    over an abstract round-trip predicate `R`.
  - `RyuMath.CoreHyps.shortest`, `.closest`, `.unique`: a decimal `d0 · 10^k1` in a convex
    acceptance set `I`, with no candidate at scale `10^(k1+1)`, nearest to `v` among the
    candidates at scale `10^k1`, is the unique closest-among-shortest decimal.
- **Proof idea**: every candidate with at most `decimalLength d0` digits is at most
  `10^(n-1) · 10^k1 ≤ d0 · 10^k1` (or lives at scale `≥ k1 + 1`), so by convexity a multiple of
  `10^(k1+1)` would be accepted, contradicting the gap hypothesis. The one exception is a
  single-digit `d0`, where a candidate `≤ 0.9 · 10^k1` is beaten by `10^k1` itself (`hprox`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.RyuMath

open AsmCore

/-! ## 1. Decimal digit length -/

theorem natToDigits10Aux_length (fuel : Nat) : ∀ (n : Nat) (acc : List Nat), n < fuel →
    ∃ j, (natToDigits10Aux fuel n acc).length = acc.length + j + 1 ∧
      n < 10 ^ (j + 1) ∧ (j = 0 ∨ 10 ^ j ≤ n) := by
  induction fuel with
  | zero => intro n acc h; omega
  | succ f ih =>
    intro n acc hn
    simp only [natToDigits10Aux]
    by_cases h10 : n < 10
    · refine ⟨0, ?_, ?_, Or.inl rfl⟩
      · simp [h10]
      · rw [Nat.pow_one]; exact h10
    · simp only [h10, ↓reduceIte]
      obtain ⟨j, hlen, hlt, hge⟩ := ih (n / 10) _ (by omega)
      refine ⟨j + 1, ?_, ?_, Or.inr ?_⟩
      · rw [hlen]; simp only [List.length_cons]; omega
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]
        rcases hge with h | h
        · subst h; rw [Nat.pow_zero]; omega
        · omega

theorem decimalLength_spec (n : Nat) :
    n < 10 ^ decimalLength n ∧ 1 ≤ decimalLength n ∧
      (decimalLength n = 1 ∨ 10 ^ (decimalLength n - 1) ≤ n) := by
  obtain ⟨j, hlen, hlt, hge⟩ := natToDigits10Aux_length (n + 1) n [] (by omega)
  unfold decimalLength natToDigits10
  rw [hlen]
  simp only [List.length_nil, Nat.zero_add, Nat.add_sub_cancel]
  refine ⟨hlt, by omega, ?_⟩
  rcases hge with h | h
  · left; omega
  · right; exact h

theorem lt_pow_decimalLength (n : Nat) : n < 10 ^ decimalLength n := (decimalLength_spec n).1

theorem one_le_decimalLength (n : Nat) : 1 ≤ decimalLength n := (decimalLength_spec n).2.1

theorem pow_le_of_decimalLength {n : Nat} (hn : 1 ≤ n) : 10 ^ (decimalLength n - 1) ≤ n := by
  rcases (decimalLength_spec n).2.2 with h | h
  · rw [h, Nat.sub_self, Nat.pow_zero]; exact hn
  · exact h

theorem lt_pow_of_decimalLength_le {n t : Nat} (h : decimalLength n ≤ t) : n < 10 ^ t :=
  Nat.lt_of_lt_of_le (lt_pow_decimalLength n) (Nat.pow_le_pow_right (by decide) h)

/-! ## 2. Rational powers of ten and decimal values -/

theorem ten_zpow_pos (z : Int) : (0 : Rat) < (10 : Rat) ^ z := Rat.zpow_pos (by decide)

theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

theorem ten_zpow_nat (t : Nat) : (10 : Rat) ^ (t : Int) = ((10 ^ t : Nat) : Rat) := by
  rw [Rat.zpow_natCast]; push_cast; rfl

theorem decimalVal_shift (c : Nat) (k : Int) (t : Nat) :
    decimalVal c (k + t) = decimalVal (c * 10 ^ t) k := by
  unfold decimalVal
  rw [ten_zpow_add, ten_zpow_nat]
  push_cast
  grind

theorem decimalVal_ten_mul (c : Nat) (k : Int) : decimalVal (c * 10) k = decimalVal c (k + 1) := by
  have h := decimalVal_shift c k 1
  rw [Nat.pow_one] at h
  simpa using h.symm

theorem decimalVal_pos {c : Nat} (hc : 0 < c) (k : Int) : 0 < decimalVal c k := by
  unfold decimalVal
  have h : (0 : Rat) < (c : Rat) := by exact_mod_cast hc
  exact Rat.mul_pos h (ten_zpow_pos k)

theorem decimalVal_mono {a b : Nat} (k : Int) (h : a ≤ b) : decimalVal a k ≤ decimalVal b k := by
  unfold decimalVal
  have h' : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h
  have := Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt (ten_zpow_pos k))
  grind

theorem decimalVal_strictMono {a b : Nat} (k : Int) (h : a < b) :
    decimalVal a k < decimalVal b k := by
  unfold decimalVal
  have h' : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr h
  have := Rat.mul_lt_mul_of_pos_left h' (ten_zpow_pos k)
  grind

theorem decimalVal_inj {a b : Nat} (k : Int) (h : decimalVal a k = decimalVal b k) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := decimalVal_strictMono k hab; grind
  · exact hab
  · have := decimalVal_strictMono k hab; grind

theorem decimalVal_add (a b : Nat) (k : Int) :
    decimalVal (a + b) k = decimalVal a k + decimalVal b k := by
  unfold decimalVal; push_cast; grind

theorem decimalVal_two_mul (a : Nat) (k : Int) : decimalVal (2 * a) k = 2 * decimalVal a k := by
  unfold decimalVal; push_cast; grind

/-- Comparing decimals at scales `k' ≤ k = k' + t`. -/
theorem decimalVal_le_of_scale {d' Y : Nat} {k' k : Int} (a t : Nat) (hk : k = k' + t)
    (h : a * d' ≤ Y * 10 ^ t) :
    (a : Rat) * decimalVal d' k' ≤ decimalVal Y k := by
  subst hk
  rw [decimalVal_shift]
  unfold decimalVal
  have h' : ((a * d' : Nat) : Rat) ≤ ((Y * 10 ^ t : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  have := Rat.mul_le_mul_of_nonneg_left h' (Rat.le_of_lt (ten_zpow_pos k'))
  push_cast at this ⊢
  grind

/-- A decimal at scale `k' ≥ k + 1` is a decimal at scale `k + 1`. -/
theorem decimalVal_above (d' : Nat) {k k' : Int} (hk : k + 1 ≤ k') :
    decimalVal d' k' = decimalVal (d' * 10 ^ (k' - (k + 1)).toNat) (k + 1) := by
  rw [← decimalVal_shift]
  congr 1
  omega

/-! ## 3. Abstract shortest / closest core -/

/-- The spec's `IsShortest` over an abstract round-trip predicate `R`. -/
@[expose] def ShortestR (R : Nat → Int → Prop) (d : Nat) (k : Int) : Prop :=
  R d k ∧ ∀ d' k', R d' k' → decimalLength d ≤ decimalLength d'

/-- The spec's `IsClosestAmongShortest` over an abstract round-trip predicate `R`. -/
@[expose] def ClosestR (R : Nat → Int → Prop) (v : Rat) (d : Nat) (k : Int) : Prop :=
  ShortestR R d k ∧ ∀ d' k', ShortestR R d' k' →
    (decimalVal d k - v).abs ≤ (decimalVal d' k' - v).abs ∧
    ((decimalVal d' k' - v).abs ≤ (decimalVal d k - v).abs →
      decimalVal d k = decimalVal d' k' ∨ d % 2 = 0)

/-- Hypotheses of the abstract core: `R d k` means `d · 10^k` (with `d > 0`) lies in the convex
    set `I`; `d0 · 10^k1` is accepted, no multiple of `10^(k1+1)` is, `d0` is nearest to `v`
    among the accepted multiples of `10^k1` (ties to even), and `10^k1`, if accepted, is close
    to `v` (`hprox`). -/
structure CoreHyps (R : Nat → Int → Prop) (I : Rat → Prop) (v : Rat) (d0 : Nat) (k1 : Int) :
    Prop where
  hR : ∀ d k, R d k ↔ (0 < d ∧ I (decimalVal d k))
  hconv : ∀ a b q, I a → I b → a ≤ q → q ≤ b → I q
  hd0 : 0 < d0
  hin : I (decimalVal d0 k1)
  hgap : ∀ c, ¬ I (decimalVal c (k1 + 1))
  hnear : ∀ c, I (decimalVal c k1) →
    (decimalVal d0 k1 - v).abs ≤ (decimalVal c k1 - v).abs ∧
    ((decimalVal c k1 - v).abs ≤ (decimalVal d0 k1 - v).abs → c = d0 ∨ d0 % 2 = 0)
  hprox : I (decimalVal 1 k1) → 19 * decimalVal 1 k1 < 20 * v

theorem prox_strict {v P q : Rat} (hP : 0 < P) (hprox : 19 * P < 20 * v)
    (hq : 10 * q ≤ 9 * P) : (P - v).abs < (q - v).abs := by
  rw [Rat.abs, Rat.abs]; grind

theorem abs_eq_abs_sum {a b v : Rat} (hne : a ≠ b) (h1 : (a - v).abs ≤ (b - v).abs)
    (h2 : (b - v).abs ≤ (a - v).abs) : a + b = 2 * v := by
  rw [Rat.abs, Rat.abs] at h1 h2; grind

namespace CoreHyps

variable {R : Nat → Int → Prop} {I : Rat → Prop} {v : Rat} {d0 : Nat} {k1 : Int}

theorem R_d0 (H : CoreHyps R I v d0 k1) : R d0 k1 := (H.hR _ _).mpr ⟨H.hd0, H.hin⟩

/-- Nothing accepted at a scale `k' ≥ k1 + 1`. -/
theorem not_above (H : CoreHyps R I v d0 k1) {d' : Nat} {k' : Int} (hk : k1 + 1 ≤ k')
    (hI : I (decimalVal d' k')) : False := by
  rw [decimalVal_above d' hk] at hI
  exact H.hgap _ hI

/-- Nothing accepted below a multiple `X ≤ d0` of `10` at scale `k1`. -/
theorem not_le_mul10 (H : CoreHyps R I v d0 k1) {X : Nat} (hX : X ≤ d0) (hX10 : X % 10 = 0)
    {q : Rat} (hq : I q) (hle : q ≤ decimalVal X k1) : False := by
  have hI : I (decimalVal X k1) := H.hconv _ _ _ hq H.hin hle (decimalVal_mono k1 hX)
  have h := H.hgap (X / 10)
  rw [← decimalVal_ten_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hX10)] at h
  exact h hI

/-- An accepted candidate whose leading digit sits below that of `d0 · 10^k1` forces a
    single-digit `d0` and lies below `0.9 · 10^k1`. -/
theorem lowerScale (H : CoreHyps R I v d0 k1) {d' : Nat} {k' : Int} (hd' : 0 < d')
    (hlen : (decimalLength d' : Int) + k' < decimalLength d0 + k1)
    (hlen' : decimalLength d' ≤ decimalLength d0) (hI : I (decimalVal d' k')) :
    decimalLength d0 = 1 ∧ 10 * decimalVal d' k' ≤ 9 * decimalVal 1 k1 := by
  by_cases hk : k1 + 1 ≤ k'
  · exact (H.not_above hk hI).elim
  obtain ⟨t, rfl⟩ : ∃ t : Nat, k1 = k' + t := ⟨(k1 - k').toNat, by omega⟩
  have hn1 := one_le_decimalLength d0
  have hlt : d' < 10 ^ (decimalLength d0 - 1) * 10 ^ t := by
    rw [← Nat.pow_add]
    exact lt_pow_of_decimalLength_le (by omega)
  by_cases hn : decimalLength d0 = 1
  · refine ⟨hn, ?_⟩
    have hd10 : d' < 10 ^ 1 := lt_pow_of_decimalLength_le (by omega)
    have hl1 := one_le_decimalLength d'
    have h10 : 10 * d' ≤ 9 * 10 ^ t := by
      cases t with
      | zero => omega
      | succ t =>
        have := Nat.one_le_pow t 10 (by decide)
        rw [Nat.pow_succ]; omega
    have h := decimalVal_le_of_scale (d' := d') (Y := 9) (k' := k') (k := k' + t) 10 t rfl h10
    have h9 : decimalVal 9 (k' + t) = 9 * decimalVal 1 (k' + t) := by
      unfold decimalVal; push_cast; grind
    rw [h9] at h
    push_cast at h
    exact h
  · exfalso
    have hX10 : 10 ^ (decimalLength d0 - 1) % 10 = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, decimalLength d0 - 1 = j + 1 := ⟨decimalLength d0 - 2, by omega⟩
      rw [hj, Nat.pow_succ, Nat.mul_mod_left]
    have hle := decimalVal_le_of_scale (d' := d') (Y := 10 ^ (decimalLength d0 - 1))
      (k' := k') (k := k' + t) 1 t rfl (by omega)
    have hle' : decimalVal d' k' ≤ decimalVal (10 ^ (decimalLength d0 - 1)) (k' + t) := by
      push_cast at hle; grind
    exact H.not_le_mul10 (pow_le_of_decimalLength H.hd0) hX10 hI hle'

/-- Such a lower candidate is strictly farther from `v` than `d0 · 10^k1`. -/
theorem beats_lower (H : CoreHyps R I v d0 k1) {d' : Nat} {k' : Int} (hd' : 0 < d')
    (hlen : (decimalLength d' : Int) + k' < decimalLength d0 + k1)
    (hlen' : decimalLength d' ≤ decimalLength d0) (hI : I (decimalVal d' k')) :
    (decimalVal d0 k1 - v).abs < (decimalVal d' k' - v).abs := by
  obtain ⟨_, h10⟩ := H.lowerScale hd' hlen hlen' hI
  have hP := decimalVal_pos Nat.one_pos k1
  have hd0P : decimalVal 1 k1 ≤ decimalVal d0 k1 := decimalVal_mono k1 H.hd0
  have hIP : I (decimalVal 1 k1) := H.hconv _ _ _ hI H.hin (by grind) hd0P
  have h1 := (H.hnear 1 hIP).1
  have h2 := prox_strict hP (H.hprox hIP) h10
  grind

theorem shortest (H : CoreHyps R I v d0 k1) : ShortestR R d0 k1 := by
  refine ⟨H.R_d0, fun d' k' hR' => ?_⟩
  obtain ⟨hd', hI⟩ := (H.hR _ _).mp hR'
  refine Nat.not_lt.mp fun hlt => ?_
  by_cases hk : k' ≤ k1
  · have ⟨hn, _⟩ := H.lowerScale hd' (by omega) (by omega) hI
    have := one_le_decimalLength d'
    omega
  · exact H.not_above (by omega) hI

theorem closest (H : CoreHyps R I v d0 k1) : ClosestR R v d0 k1 := by
  refine ⟨H.shortest, fun d' k' hS' => ?_⟩
  obtain ⟨hR', hmin'⟩ := hS'
  obtain ⟨hd', hI⟩ := (H.hR _ _).mp hR'
  have hlen1 := hmin' d0 k1 H.R_d0
  have hlen2 := H.shortest.2 d' k' hR'
  by_cases hk1 : k' < k1
  · have hlt := H.beats_lower hd' (by omega) (by omega) hI
    exact ⟨Rat.le_of_lt hlt, fun hle => absurd hle (Rat.not_le.mpr hlt)⟩
  by_cases hk2 : k1 + 1 ≤ k'
  · exact (H.not_above hk2 hI).elim
  have hk : k' = k1 := by omega
  subst hk
  obtain ⟨h1, h2⟩ := H.hnear d' hI
  refine ⟨h1, fun hle => ?_⟩
  rcases h2 hle with h | h
  · left; rw [h]
  · right; exact h

theorem unique (H : CoreHyps R I v d0 k1) {d' : Nat} {k' : Int} (hC : ClosestR R v d' k') :
    d' = d0 ∧ k' = k1 := by
  obtain ⟨⟨hR', hmin'⟩, hcl'⟩ := hC
  obtain ⟨hd', hI⟩ := (H.hR _ _).mp hR'
  have hlen1 := hmin' d0 k1 H.R_d0
  have hlen2 := H.shortest.2 d' k' hR'
  have hA := (hcl' d0 k1 H.shortest).1
  have hB := H.closest.2 d' k' ⟨hR', hmin'⟩
  by_cases hk1 : k' < k1
  · exact absurd hA (Rat.not_le.mpr (H.beats_lower hd' (by omega) (by omega) hI))
  by_cases hk2 : k1 + 1 ≤ k'
  · exact (H.not_above hk2 hI).elim
  have hk : k' = k1 := by omega
  subst hk
  refine ⟨?_, rfl⟩
  rcases hB.2 hA with h | h0
  · exact (decimalVal_inj _ h).symm
  rcases (hcl' d0 k' H.shortest).2 hB.1 with h | h'
  · exact decimalVal_inj _ h
  refine Classical.byContradiction fun hne => ?_
  have hne' : decimalVal d0 k' ≠ decimalVal d' k' := fun h => hne (decimalVal_inj _ h).symm
  have hsum := abs_eq_abs_sum hne' hB.1 hA
  have h2m : 2 * ((d0 + d') / 2) = d0 + d' := by omega
  have hmidv : decimalVal ((d0 + d') / 2) k' = v := by
    have := decimalVal_two_mul ((d0 + d') / 2) k'
    rw [h2m, decimalVal_add] at this
    grind
  have hImid : I (decimalVal ((d0 + d') / 2) k') := by
    by_cases hle : d0 ≤ d'
    · exact H.hconv _ _ _ H.hin hI (decimalVal_mono _ (by omega)) (decimalVal_mono _ (by omega))
    · exact H.hconv _ _ _ hI H.hin (decimalVal_mono _ (by omega)) (decimalVal_mono _ (by omega))
  have hn := (H.hnear _ hImid).1
  rw [hmidv] at hn
  rw [Rat.abs, Rat.abs] at hn
  apply hne'
  grind

end CoreHyps

/-! ## 4. The `shrinkInterval10` invariant -/

/-- State invariant of `shrinkInterval10` at scale `10^s` for the integer interval `[wl, wh]`
    and centre `V`: `dl` / `dh` are the least / greatest admissible multipliers of `10^s`,
    `qc = V / 10^s`, and `ld` / `tz` are the last removed digit of `V` and whether all digits
    below it are zero. -/
structure ShrinkInv (wl V wh : Nat) (k0 : Int) (s dl qc dh : Nat) (k : Int) (ld : Nat)
    (tz : Bool) : Prop where
  hdl : ∀ c, wl ≤ c * 10 ^ s ↔ dl ≤ c
  hdh : ∀ c, c * 10 ^ s ≤ wh ↔ c ≤ dh
  hqc : qc = V / 10 ^ s
  hk : k = k0 + s
  hld : (s = 0 ∧ ld = 0 ∧ tz = true) ∨
    (∃ j, s = j + 1 ∧ ld = V / 10 ^ j % 10 ∧ (tz = true ↔ V % 10 ^ j = 0))
  hle : dl ≤ dh

theorem ShrinkInv.init {wl V wh : Nat} (k0 : Int) (h : wl ≤ wh) :
    ShrinkInv wl V wh k0 0 wl V wh k0 0 true where
  hdl c := by rw [Nat.pow_zero, Nat.mul_one]
  hdh c := by rw [Nat.pow_zero, Nat.mul_one]
  hqc := by rw [Nat.pow_zero, Nat.div_one]
  hk := by omega
  hld := Or.inl ⟨rfl, rfl, rfl⟩
  hle := h

theorem ShrinkInv.step {wl V wh : Nat} {k0 : Int} {s dl qc dh : Nat} {k : Int} {ld : Nat}
    {tz : Bool} (H : ShrinkInv wl V wh k0 s dl qc dh k ld tz)
    (hgo : (dl + 9) / 10 ≤ dh / 10) :
    ShrinkInv wl V wh k0 (s + 1) ((dl + 9) / 10) (qc / 10) (dh / 10) (k + 1) (qc % 10)
      (tz && ld == 0) where
  hdl c := by
    rw [Nat.pow_succ, Nat.mul_comm (10 ^ s) 10, ← Nat.mul_assoc, H.hdl]; omega
  hdh c := by
    rw [Nat.pow_succ, Nat.mul_comm (10 ^ s) 10, ← Nat.mul_assoc, H.hdh]; omega
  hqc := by rw [H.hqc, Nat.div_div_eq_div_mul, Nat.pow_succ]
  hk := by rw [H.hk]; push_cast; omega
  hld := by
    right
    refine ⟨s, rfl, by rw [H.hqc], ?_⟩
    rcases H.hld with ⟨hs, hld0, htz0⟩ | ⟨j, hs, hldj, htzj⟩
    · subst hs hld0 htz0; simp [Nat.mod_one]
    · subst hs
      have hp : 10 ^ j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
      rw [Nat.pow_succ, Nat.mod_mul, ← hldj, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ← htzj]
      cases tz <;> simp
  hle := hgo

/-- `shrinkInterval10` preserves `ShrinkInv` and, given enough fuel, stops because the next
    scale has no admissible multiplier. -/
theorem shrink_spec (fuel : Nat) {wl V wh : Nat} {k0 : Int} :
    ∀ {s dl qc dh : Nat} {k : Int} {ld : Nat} {tz : Bool},
    ShrinkInv wl V wh k0 s dl qc dh k ld tz → 1 ≤ wl → wh < 10 ^ (s + fuel) →
    ∀ {dl' qc' dh' : Nat} {k' : Int} {ld' : Nat} {tz' : Bool},
    shrinkInterval10 fuel dl qc dh k ld tz = (dl', qc', dh', k', ld', tz') →
    ∃ s', ShrinkInv wl V wh k0 s' dl' qc' dh' k' ld' tz' ∧ dh' / 10 < (dl' + 9) / 10 := by
  induction fuel with
  | zero =>
    intro s dl qc dh k ld tz H hwl hwh dl' qc' dh' k' ld' tz' heq
    simp only [shrinkInterval10, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
    refine ⟨s, H, ?_⟩
    have h1 : dh * 10 ^ s ≤ wh := (H.hdh dh).mpr (Nat.le_refl _)
    have h3 : ¬ dl ≤ 0 := fun h => by have := (H.hdl 0).mpr h; omega
    rw [Nat.add_zero] at hwh
    have hdh0 : dh = 0 := by
      rcases Nat.eq_zero_or_pos dh with h | h
      · exact h
      · have := Nat.le_mul_of_pos_left (10 ^ s) h; omega
    have := H.hle
    omega
  | succ f ih =>
    intro s dl qc dh k ld tz H hwl hwh dl' qc' dh' k' ld' tz' heq
    simp only [shrinkInterval10] at heq
    split at heq
    · rename_i hgo
      exact ih (H.step hgo) hwl (by rw [show s + 1 + f = s + (f + 1) by omega]; exact hwh) heq
    · rename_i hstop
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      exact ⟨s, H, by omega⟩

/-! ## 5. Rounding the centre inside the final interval -/

/-- Distance between natural numbers. -/
@[expose] def distN (a b : Nat) : Nat := (a - b) + (b - a)

theorem abs_natCast_sub (a b : Nat) : ((a : Rat) - (b : Rat)).abs = (distN a b : Rat) := by
  unfold distN
  by_cases h : a ≤ b
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left, Rat.abs]; push_cast; grind
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le h), Nat.add_sub_cancel_left, Rat.abs]
    push_cast; grind

/-- What the last removed digit and the trailing-zero flag say about `V % 10^s`. -/
theorem digit_cmp {s V ld : Nat} {tz : Bool}
    (hld : (s = 0 ∧ ld = 0 ∧ tz = true) ∨
      (∃ j, s = j + 1 ∧ ld = V / 10 ^ j % 10 ∧ (tz = true ↔ V % 10 ^ j = 0))) :
    (5 < ld → 10 ^ s < 2 * (V % 10 ^ s)) ∧ (ld < 5 → 2 * (V % 10 ^ s) < 10 ^ s) ∧
    (ld = 5 → tz = false → 10 ^ s < 2 * (V % 10 ^ s)) ∧
    (ld = 5 → tz = true → 2 * (V % 10 ^ s) = 10 ^ s) := by
  rcases hld with ⟨rfl, rfl, rfl⟩ | ⟨j, rfl, hldj, htz⟩
  · simp [Nat.mod_one]
  · have ht : 0 < 10 ^ j := Nat.pow_pos (by decide)
    have hr0 : V % 10 ^ j < 10 ^ j := Nat.mod_lt _ ht
    have hld10 : ld < 10 := hldj ▸ Nat.mod_lt _ (by decide)
    rw [Nat.pow_succ, Nat.mod_mul, ← hldj]
    generalize V % 10 ^ j = r0 at *
    generalize 10 ^ j = t at *
    refine ⟨fun h => ?_, fun h => ?_, fun h hf => ?_, fun h htt => ?_⟩
    · have := Nat.mul_le_mul_left t (show 6 ≤ ld by omega); omega
    · have := Nat.mul_le_mul_left t (show ld ≤ 4 by omega); omega
    · subst h hf
      have : r0 ≠ 0 := fun h0 => absurd (htz.mpr h0) (by decide)
      omega
    · subst h htt
      have := htz.mp rfl
      omega

/-- The rounding decision of `chooseDecimal` in arithmetic terms. -/
theorem round_cases {p qc r dl dh ld : Nat} {tz roundUp : Bool} {d0 : Nat}
    (h5a : 5 < ld → p < 2 * r) (h5b : ld < 5 → 2 * r < p)
    (h5c : ld = 5 → tz = false → p < 2 * r) (h5d : ld = 5 → tz = true → 2 * r = p)
    (hru : roundUp =
      if qc < dl then true
      else if qc ≥ dh then false
      else if ld > 5 then true
      else if ld < 5 then false
      else if !tz then true
      else qc % 2 == 1)
    (hd0 : d0 = if roundUp then qc + 1 else qc) :
    (qc < dl ∧ d0 = qc + 1) ∨ (dh ≤ qc ∧ d0 = qc) ∨
      (dl ≤ qc ∧ qc < dh ∧ (p < 2 * r ∨ (p = 2 * r ∧ qc % 2 = 1)) ∧ d0 = qc + 1) ∨
      (dl ≤ qc ∧ qc < dh ∧ (2 * r < p ∨ (p = 2 * r ∧ qc % 2 = 0)) ∧ d0 = qc) := by
  by_cases hA : qc < dl
  · simp only [hA, ↓reduceIte] at hru; subst hru; simp at hd0; omega
  simp only [hA, ↓reduceIte] at hru
  by_cases hB : qc ≥ dh
  · simp only [hB, ↓reduceIte] at hru; subst hru; simp at hd0; omega
  simp only [hB, ↓reduceIte] at hru
  by_cases hC : ld > 5
  · simp only [hC, ↓reduceIte] at hru; subst hru; simp at hd0; have := h5a hC; omega
  simp only [hC, ↓reduceIte] at hru
  by_cases hD : ld < 5
  · simp only [hD, ↓reduceIte] at hru; subst hru; simp at hd0; have := h5b hD; omega
  simp only [hD, ↓reduceIte] at hru
  have h5 : ld = 5 := by omega
  cases tz
  · simp at hru; subst hru; simp at hd0; have := h5c h5 rfl; omega
  · simp at hru; subst hru
    have := h5d h5 rfl
    by_cases hq : qc % 2 = 1 <;> simp [hq] at hd0 <;> omega

/-- Nearest admissible multiplier, from the case split of `round_cases`. -/
theorem near_of_cases {p qc r dl dh d0 : Nat} (hp : 0 < p) (hr : r < p)
    (hdq : dl ≤ qc + 1) (hqd : qc ≤ dh) (hle : dl ≤ dh) (hstop : dh / 10 < (dl + 9) / 10)
    (hcase : (qc < dl ∧ d0 = qc + 1) ∨ (dh ≤ qc ∧ d0 = qc) ∨
      (dl ≤ qc ∧ qc < dh ∧ (p < 2 * r ∨ (p = 2 * r ∧ qc % 2 = 1)) ∧ d0 = qc + 1) ∨
      (dl ≤ qc ∧ qc < dh ∧ (2 * r < p ∨ (p = 2 * r ∧ qc % 2 = 0)) ∧ d0 = qc)) :
    (dl ≤ d0 ∧ d0 ≤ dh ∧ 0 < d0 ∧ d0 % 10 ≠ 0) ∧
    ∀ c, dl ≤ c → c ≤ dh →
      distN (d0 * p) (qc * p + r) ≤ distN (c * p) (qc * p + r) ∧
      (distN (c * p) (qc * p + r) ≤ distN (d0 * p) (qc * p + r) → c = d0 ∨ d0 % 2 = 0) := by
  have hd : dl ≤ d0 ∧ d0 ≤ dh := by omega
  refine ⟨⟨hd.1, hd.2, by omega, by omega⟩, fun c hc1 hc2 => ?_⟩
  have e1 : (qc + 1) * p = qc * p + p := by rw [Nat.add_mul, Nat.one_mul]
  have hc' : (c + 1 ≤ qc ∧ c * p + p ≤ qc * p) ∨ c = qc ∨ c = qc + 1 ∨
      (qc + 2 ≤ c ∧ qc * p + 2 * p ≤ c * p) := by
    rcases Nat.lt_or_ge c qc with hc | hc
    · left
      have := Nat.mul_le_mul_right p (show c + 1 ≤ qc by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact ⟨by omega, this⟩
    · rcases Nat.lt_or_ge c (qc + 2) with hc2 | hc2
      · omega
      · right; right; right
        have := Nat.mul_le_mul_right p hc2
        rw [Nat.add_mul] at this; exact ⟨hc2, this⟩
  unfold distN
  rcases hcase with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;>
    rcases hc' with ⟨h0, h⟩ | rfl | rfl | ⟨h0, h⟩ <;> (try rw [e1]) <;> (try rw [e1]) <;>
    refine ⟨?_, fun hle => ?_⟩ <;> omega

/-- The final rounding step of `chooseDecimal`: the rounded centre `d0` is admissible, not a
    multiple of `10`, and nearest to `V` among admissible multipliers (ties to even). -/
theorem round_spec {wl V wh : Nat} {k0 : Int} {s dl qc dh : Nat} {k : Int} {ld : Nat}
    {tz : Bool} (H : ShrinkInv wl V wh k0 s dl qc dh k ld tz)
    (hstop : dh / 10 < (dl + 9) / 10) (hwlV : wl ≤ V + 1) (hVwh : V ≤ wh)
    {roundUp : Bool} {d0 : Nat}
    (hru : roundUp =
      if qc < dl then true
      else if qc ≥ dh then false
      else if ld > 5 then true
      else if ld < 5 then false
      else if !tz then true
      else qc % 2 == 1)
    (hd0 : d0 = if roundUp then qc + 1 else qc) :
    (dl ≤ d0 ∧ d0 ≤ dh ∧ 0 < d0 ∧ d0 % 10 ≠ 0) ∧
    ∀ c, dl ≤ c → c ≤ dh →
      distN (d0 * 10 ^ s) V ≤ distN (c * 10 ^ s) V ∧
      (distN (c * 10 ^ s) V ≤ distN (d0 * 10 ^ s) V → c = d0 ∨ d0 % 2 = 0) := by
  have hp : 0 < 10 ^ s := Nat.pow_pos (by decide)
  have hr := Nat.mod_lt V hp
  have hV : qc * 10 ^ s + V % 10 ^ s = V := by
    rw [H.hqc, Nat.mul_comm]; exact Nat.div_add_mod V _
  have hdq : dl ≤ qc + 1 := (H.hdl _).mp (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hqd : qc ≤ dh := (H.hdh _).mp (by omega)
  obtain ⟨h5a, h5b, h5c, h5d⟩ := digit_cmp H.hld
  have hc := round_cases h5a h5b h5c h5d hru hd0
  rw [← hV]
  exact near_of_cases hp hr hdq hqd H.hle hstop hc

end CaseStudies.Ryu.RyuMath
