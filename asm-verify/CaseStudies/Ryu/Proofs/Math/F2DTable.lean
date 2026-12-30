/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DModel
public import CaseStudies.Ryu.Proofs.Math.D2DTableGap

/-!
# Exactness of the `f2d` table multiplications (`CaseStudies.Ryu.Proofs.F2DTable`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic.
- **Content**:
  - `mulShift32_eq_div`: `mulShift32 m f s = m * f / 2 ^ s % 2 ^ 32` for `32 ≤ s`.
  - `div_eq_of_over`, `div_eq_of_under`: `m * f / 2 ^ j = m * c / D` when `f / 2 ^ j`
    approximates `c / D` from above / below with a small enough error.
  - `sb_gap_lower`, `sb_gap_upper`: Stern–Brocot (Farey neighbour) lower bounds on
    `u * C % B` and `B - u * C % B` for all `u ≤ U`.
  - `exactCheck` / `exactCheck_spec`: a kernel-checkable certificate for
    `∀ m ≤ U, m * f / 2 ^ j = m * c / D`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. `mulShift32` as one division -/

theorem mulShift32_eq_div (m f s : Nat) (hs : 32 ≤ s) :
    mulShift32 m f s = m * f / 2 ^ s % 2 ^ 32 := by
  unfold mulShift32
  congr 1
  have h1 : m * (f % 2 ^ 32) / 2 ^ 32 + m * (f / 2 ^ 32)
      = (m * (f % 2 ^ 32) + m * (f / 2 ^ 32) * 2 ^ 32) / 2 ^ 32 := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32)]
  have h2 : m * (f % 2 ^ 32) + m * (f / 2 ^ 32) * 2 ^ 32 = m * f := by
    have hf := Nat.mod_add_div f (2 ^ 32)
    conv => rhs; rw [← hf]
    rw [Nat.mul_add, Nat.mul_comm (2 ^ 32) (f / 2 ^ 32), Nat.mul_assoc]
  rw [h1, h2, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hs]

/-! ## 2. Transfer of floors between two fractions -/

/-- `f / 2^j` over-approximates `c / D` by `δ / (D 2^j)`. -/
theorem div_eq_of_over (m f c D j δ : Nat) (hD : 0 < D) (hδ : f * D = c * 2 ^ j + δ)
    (hgap : m * δ < (D - m * c % D) * 2 ^ j) : m * f / 2 ^ j = m * c / D := by
  have hdm := Nat.div_add_mod (m * c) D
  have hrD := Nat.mod_lt (m * c) hD
  generalize m * c / D = t at hdm
  generalize m * c % D = r at hdm hrD hgap
  have hP := Nat.two_pow_pos j
  generalize 2 ^ j = P at hδ hgap hP ⊢
  have e1 : m * f * D = (D * t + r) * P + m * δ := by
    rw [hdm, Nat.mul_assoc, hδ]; grind
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hD
    rw [e1]
    have : t * P * D = D * t * P := by grind
    rw [this, Nat.add_mul]; omega
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    rw [e1]
    have h3 : (t + 1) * P * D = D * t * P + D * P := by grind
    have h4 : (D - r) * P = D * P - r * P := Nat.sub_mul _ _ _
    have h5 : r * P ≤ D * P := Nat.mul_le_mul_right _ (by omega)
    rw [h3, Nat.add_mul]; omega

/-- `f / 2^j` under-approximates `c / D` by `δ / (D 2^j)`. -/
theorem div_eq_of_under (m f c D j δ : Nat) (hD : 0 < D) (hδ : f * D + δ = c * 2 ^ j)
    (hgap : m * δ ≤ (m * c % D) * 2 ^ j) : m * f / 2 ^ j = m * c / D := by
  have hdm := Nat.div_add_mod (m * c) D
  have hrD := Nat.mod_lt (m * c) hD
  generalize m * c / D = t at hdm
  generalize m * c % D = r at hdm hrD hgap
  have hP := Nat.two_pow_pos j
  generalize 2 ^ j = P at hδ hgap hP ⊢
  have e1 : m * f * D + m * δ = (D * t + r) * P := by
    rw [hdm, Nat.mul_assoc, ← Nat.mul_add, hδ]; grind
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hD
    have : t * P * D = D * t * P := by grind
    rw [this]
    rw [Nat.add_mul] at e1; omega
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    have h3 : (t + 1) * P * D = D * t * P + D * P := by grind
    have h5 : r * P < D * P := Nat.mul_lt_mul_of_pos_right hrD hP
    rw [h3]
    rw [Nat.add_mul] at e1; omega

/-! ## 3. Stern–Brocot gap lemmas -/

private theorem sb_lower_int (B C u k r up kp uq kq U : Int)
    (hdet : up * kq = uq * kp + 1) (hdiv : B * k + r = u * C)
    (hp : kp * B ≤ up * C) (hq : uq * C < kq * B) (hU : U < up + uq) (hu : u ≤ U)
    (hu1 : 1 ≤ u) (hB : 0 < B) (hr : 0 ≤ r) (hup : 0 ≤ up) (huq : 0 ≤ uq) :
    u * (up * C - kp * B) ≤ r * up := by
  -- α = kq u - uq k ≥ 1
  have hα : k * uq < kq * u := by
    have h1 : B * (k * uq) ≤ u * C * uq := by
      rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right (by omega) huq
    have h2 : u * C * uq < u * (kq * B) := by
      rw [Int.mul_assoc, Int.mul_comm C uq]
      exact Int.mul_lt_mul_of_pos_left hq (by omega)
    have h3 : B * (k * uq) < B * (kq * u) := by
      have : u * (kq * B) = B * (kq * u) := by grind
      omega
    exact Int.lt_of_mul_lt_mul_left h3 (by omega)
  have hid : u = (kq * u - uq * k) * up - (kp * u - up * k) * uq := by grind
  -- β = kp u - up k ≥ 0
  have hβ : 0 ≤ kp * u - up * k := by
    apply Classical.byContradiction
    intro hneg
    have h1 : up ≤ (kq * u - uq * k) * up := by
      have : 0 ≤ (kq * u - uq * k - 1) * up := Int.mul_nonneg (by grind) hup
      grind
    have h2 : uq ≤ -(kp * u - up * k) * uq := by
      have : 0 ≤ (-(kp * u - up * k) - 1) * uq := Int.mul_nonneg (by omega) huq
      grind
    grind
  have hfin : r * up = u * (up * C - kp * B) +
      (kp * u - up * k) * (uq * (up * C - kp * B) + (kq * B - uq * C) * up) := by grind
  have : 0 ≤ (kp * u - up * k) * (uq * (up * C - kp * B) + (kq * B - uq * C) * up) :=
    Int.mul_nonneg hβ (Int.add_nonneg (Int.mul_nonneg huq (by omega))
      (Int.mul_nonneg (by omega) hup))
  omega

/-- Farey-neighbour lower bound: if `kp/up ≤ C/B < kq/uq` are neighbours and `U < up + uq`,
    then `u * (up C - kp B) ≤ (u C % B) up` for all `u ≤ U`. -/
theorem sb_gap_lower (B C U up kp uq kq u : Nat)
    (hdet : up * kq = uq * kp + 1)
    (hp : kp * B ≤ up * C) (hq : uq * C < kq * B) (hU : U < up + uq) (hu : u ≤ U) :
    u * (up * C - kp * B) ≤ (u * C % B) * up := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hq
    · exact h
  have hdm := Nat.div_add_mod (u * C) B
  generalize u * C / B = k at hdm
  generalize u * C % B = r at hdm ⊢
  have := sb_lower_int B C u k r up kp uq kq U (by exact_mod_cast hdet) (by exact_mod_cast hdm)
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hU) (by exact_mod_cast hu)
    (by exact_mod_cast hu0) (by exact_mod_cast hB) (by omega) (by omega) (by omega)
  have hsub : ((up * C - kp * B : Nat) : Int) = (up : Int) * C - kp * B := by
    rw [Int.ofNat_sub hp]; push_cast; rfl
  have : ((u * (up * C - kp * B) : Nat) : Int) ≤ ((r * up : Nat) : Int) := by
    push_cast [hsub]; exact this
  exact_mod_cast this

private theorem sb_upper_int (B C u k s up kp uq kq U : Int)
    (hdet : up * kq = uq * kp + 1) (hdiv : u * C + s = B * k)
    (hp : kp * B < up * C) (hq : uq * C ≤ kq * B) (hU : U < up + uq) (hu : u ≤ U)
    (hu0 : 0 ≤ u) (hB : 0 < B) (hs : 0 < s) (hup : 0 < up) (huq : 0 ≤ uq) :
    u * (kq * B - uq * C) ≤ s * uq := by
  -- β = kp u - up k ≤ -1
  have hβ : kp * u < up * k := by
    have h1 : kp * B * u ≤ up * C * u := Int.mul_le_mul_of_nonneg_right (by omega) hu0
    have h2 : up * (u * C) < up * (B * k) := Int.mul_lt_mul_of_pos_left (by omega) hup
    have h3 : B * (kp * u) < B * (up * k) := by
      have e1 : kp * B * u = B * (kp * u) := by grind
      have e2 : up * C * u = up * (u * C) := by grind
      have e3 : up * (B * k) = B * (up * k) := by grind
      omega
    exact Int.lt_of_mul_lt_mul_left h3 (by omega)
  have hid : u = (kq * u - uq * k) * up - (kp * u - up * k) * uq := by grind
  have hα : kq * u - uq * k ≤ 0 := by
    apply Classical.byContradiction
    intro hpos
    have h1 : up ≤ (kq * u - uq * k) * up := by
      have : 0 ≤ (kq * u - uq * k - 1) * up := Int.mul_nonneg (by omega) (by omega)
      grind
    have h2 : uq ≤ -(kp * u - up * k) * uq := by
      have : 0 ≤ (-(kp * u - up * k) - 1) * uq := Int.mul_nonneg (by omega) huq
      grind
    grind
  have hfin : s * uq = u * (kq * B - uq * C) +
      (-(kq * u - uq * k)) * ((up * C - kp * B) * uq + up * (kq * B - uq * C)) := by grind
  have : 0 ≤ (-(kq * u - uq * k)) * ((up * C - kp * B) * uq + up * (kq * B - uq * C)) :=
    Int.mul_nonneg (by omega) (Int.add_nonneg (Int.mul_nonneg (by omega) huq)
      (Int.mul_nonneg (by omega) (by omega)))
  omega

/-- Farey-neighbour upper bound: if `kp/up < C/B ≤ kq/uq` are neighbours and `U < up + uq`,
    then `u * (kq B - uq C) ≤ (B - u C % B) uq` for all `u ≤ U`. -/
theorem sb_gap_upper (B C U up kp uq kq u : Nat) (hB : 0 < B)
    (hdet : up * kq = uq * kp + 1)
    (hp : kp * B < up * C) (hq : uq * C ≤ kq * B) (hU : U < up + uq) (hu : u ≤ U) :
    u * (kq * B - uq * C) ≤ (B - u * C % B) * uq := by
  have hup : 0 < up := by
    rcases Nat.eq_zero_or_pos up with h | h
    · subst h; simp at hp
    · exact h
  have hdm := Nat.div_add_mod (u * C) B
  have hrB := Nat.mod_lt (u * C) hB
  generalize u * C / B = k at hdm
  generalize u * C % B = r at hdm hrB ⊢
  have := sb_upper_int B C u (k + 1) (B - r) up kp uq kq U (by exact_mod_cast hdet)
    (by push_cast [Int.ofNat_sub (Nat.le_of_lt hrB)]; grind)
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hU) (by exact_mod_cast hu)
    (by omega) (by exact_mod_cast hB) (by omega) (by exact_mod_cast hup) (by omega)
  have hsub : ((kq * B - uq * C : Nat) : Int) = (kq : Int) * B - uq * C := by
    rw [Int.ofNat_sub hq]; push_cast; rfl
  have : ((u * (kq * B - uq * C) : Nat) : Int) ≤ (((B - r) * uq : Nat) : Int) := by
    push_cast [hsub, Int.ofNat_sub (Nat.le_of_lt hrB)]; exact this
  exact_mod_cast this

/-! ## 4. Certificates -/

/-- Batched Stern–Brocot descent toward `C / B` from neighbours `kp/up ≤ C/B < kq/uq`,
    stopping once `U < up + uq`. Untrusted: its output is re-checked by `exactCheck`. -/
@[expose] def sbSearch : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, _, _, up, kp, uq, kq => (up, kp, uq, kq)
  | fuel + 1, B, C, U, up, kp, uq, kq =>
    if Nat.blt U (up + uq) then (up, kp, uq, kq)
    else
      withNat (up * C - kp * B) fun p =>
      withNat (kq * B - uq * C) fun q =>
      if Nat.ble q p then
        withNat (p / q) fun d1 =>
        withNat ((U - up) / uq) fun d2 =>
        withNat (if Nat.ble d1 d2 then d1 else d2) fun t0 =>
        withNat (if Nat.beq t0 0 then 1 else t0) fun t =>
        withNat (up + t * uq) fun up' =>
        withNat (kp + t * kq) fun kp' =>
        sbSearch fuel B C U up' kp' uq kq
      else
        withNat (if Nat.beq p 0 then U else (q - 1) / p) fun d1 =>
        withNat ((U - uq) / up) fun d2 =>
        withNat (if Nat.ble d1 d2 then d1 else d2) fun t0 =>
        withNat (if Nat.beq t0 0 then 1 else t0) fun t =>
        withNat (uq + t * up) fun uq' =>
        withNat (kq + t * kp) fun kq' =>
        sbSearch fuel B C U up kp uq' kq'

/-- Certificate that `m * f / 2 ^ j = m * c / D` for all `m ≤ U`. -/
@[expose] def exactCheck (U f c D j : Nat) : Bool :=
  withNat U fun U =>
  withNat f fun f =>
  withNat c fun c =>
  withNat D fun D =>
  withNat j fun j =>
  withNat (2 ^ j) fun p2j =>
  withNat (c * p2j) fun cp2j =>
  withNat (f * D) fun fD =>
  match sbSearch 1000 D c U 1 (c / D) 0 1 with
  | (up, kp, uq, kq) =>
    Nat.blt 0 D && Nat.beq (up * kq) (uq * kp + 1) && Nat.blt U (up + uq) &&
    if Nat.ble cp2j fD then
      withNat (fD - cp2j) fun δ =>
      Nat.blt (U * δ) p2j ||
        (Nat.blt 0 uq && Nat.blt (kp * D) (up * c) && Nat.ble (uq * c) (kq * D) &&
          Nat.blt (δ * uq) ((kq * D - uq * c) * p2j))
    else
      withNat (cp2j - fD) fun δ =>
      Nat.blt 0 up && Nat.ble (kp * D) (up * c) && Nat.blt (uq * c) (kq * D) &&
        Nat.ble (δ * up) ((up * c - kp * D) * p2j)

theorem exactCheck_spec {U f c D j : Nat} (h : exactCheck U f c D j = true) {m : Nat}
    (hm : m ≤ U) : m * f / 2 ^ j = m * c / D := by
  unfold exactCheck at h
  simp only [withNat_eq] at h
  generalize sbSearch 1000 D c U 1 (c / D) 0 1 = r at h
  obtain ⟨up, kp, uq, kq⟩ := r
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hD, hdet⟩, hU⟩, h⟩ := h
  have hP := Nat.two_pow_pos j
  split at h
  · rename_i hle
    rw [Nat.ble_eq] at hle
    apply div_eq_of_over m f c D j (f * D - c * 2 ^ j) hD (by omega)
    have hrD := Nat.mod_lt (m * c) hD
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    rcases h with h | ⟨⟨⟨⟨huq, hp⟩, hq⟩, hδ⟩⟩
    · calc m * (f * D - c * 2 ^ j) ≤ U * (f * D - c * 2 ^ j) := Nat.mul_le_mul_right _ hm
        _ < 2 ^ j := h
        _ ≤ (D - m * c % D) * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
    · have hg := sb_gap_upper D c U up kp uq kq m hD hdet hp hq hU hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp; exact Nat.mul_pos hD hP
      apply Nat.lt_of_mul_lt_mul_right (a := uq)
      calc m * (f * D - c * 2 ^ j) * uq = m * ((f * D - c * 2 ^ j) * uq) := by
            rw [Nat.mul_assoc]
        _ < m * ((kq * D - uq * c) * 2 ^ j) := Nat.mul_lt_mul_of_pos_left hδ hm0
        _ = m * (kq * D - uq * c) * 2 ^ j := by rw [Nat.mul_assoc]
        _ ≤ (D - m * c % D) * uq * 2 ^ j := Nat.mul_le_mul_right _ hg
        _ = (D - m * c % D) * 2 ^ j * uq := by
            rw [Nat.mul_assoc, Nat.mul_comm uq, ← Nat.mul_assoc]
  · rename_i hle
    rw [Nat.ble_eq] at hle
    apply div_eq_of_under m f c D j (c * 2 ^ j - f * D) hD (by omega)
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨hup, hp⟩, hq⟩, hδ⟩ := h
    have hg := sb_gap_lower D c U up kp uq kq m hdet hp hq hU hm
    refine Nat.le_of_mul_le_mul_right ?_ hup
    calc m * (c * 2 ^ j - f * D) * up = m * ((c * 2 ^ j - f * D) * up) := by
          rw [Nat.mul_assoc]
      _ ≤ m * ((up * c - kp * D) * 2 ^ j) := Nat.mul_le_mul_left _ hδ
      _ = m * (up * c - kp * D) * 2 ^ j := by rw [Nat.mul_assoc]
      _ ≤ m * c % D * up * 2 ^ j := Nat.mul_le_mul_right _ hg
      _ = m * c % D * 2 ^ j * up := by
          rw [Nat.mul_assoc, Nat.mul_comm up, ← Nat.mul_assoc]

/-- `p k` for all `k < n`. -/
@[expose] def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec {p : Nat → Bool} {n : Nat} (h : allBelow p n = true) {k : Nat}
    (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h.2 hk
    · exact h.1

theorem checkRange_add (f : Nat → Bool) (lo n1 n2 : Nat)
    (h1 : checkRange f lo n1 = true) (h2 : checkRange f (lo + n1) n2 = true) :
    checkRange f lo (n1 + n2) = true := by
  induction n1 generalizing lo with
  | zero => simpa [Nat.zero_add] using h2
  | succ n1 ih =>
    have heq : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [heq, checkRange, withNat_eq]
    simp only [checkRange, withNat_eq, Bool.and_eq_true] at h1
    exact Bool.and_eq_true_iff.mpr ⟨h1.1, ih (lo + 1) h1.2 (by rwa [Nat.add_right_comm])⟩

theorem allBelow_of_checkRange {p : Nat → Bool} {n : Nat} (h : checkRange p 0 n = true) :
    allBelow p n = true := by
  suffices ∀ m, m ≤ n → allBelow p m = true from this n (Nat.le_refl _)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true]
    exact ⟨checkRange_spec h (Nat.zero_le _) (by omega), ih (Nat.le_of_lt hm)⟩

/-! ## 5. Per-exponent checks -/

/-- Bound on the scaled mantissa endpoints `u ≤ 4 m2 + 2 < 2 ^ 26`. -/
abbrev f2dU : Nat := 2 ^ 26

/-- Exactness of Step 3 for `e2 ≥ 0` (main and `lrd` computations). -/
@[expose] def f2dPosCheck (e2 : Nat) : Bool :=
  withNat (log10Pow2 e2) fun q =>
  withNat (61 + pow5bits q - 1 + q - e2) fun i =>
  withNat ((pow5InvSplit q).2 + 1) fun f =>
  Nat.ble q e2 && Nat.ble 32 i &&
    Nat.blt (f2dU * 2 ^ e2) (2 ^ 32 * 10 ^ q) &&
    exactCheck f2dU f (2 ^ (e2 - q)) (5 ^ q) i &&
    (Nat.beq q 0 ||
      (withNat (61 + pow5bits (q - 1) - 1 + q - 1 - e2) fun l =>
       Nat.ble 32 l &&
        exactCheck f2dU ((pow5InvSplit (q - 1)).2 + 1) (2 ^ (e2 - (q - 1))) (5 ^ (q - 1)) l))

/-- Exactness of Step 3 for `e2 < 0`, `me2 = -e2` (main and `lrd` computations). The `lrd`
    product only sees `mv = 4 m2`, which allows the finer check over `m2 ≤ 2 ^ 24`. -/
@[expose] def f2dNegCheck (me2 : Nat) : Bool :=
  withNat (log10Pow5 me2) fun q =>
  withNat (me2 - q) fun i =>
  withNat (q + 61 - pow5bits i) fun j =>
  Nat.ble q me2 && Nat.ble 32 j &&
    Nat.blt (f2dU * 5 ^ me2) (2 ^ 32 * 10 ^ q) &&
    exactCheck f2dU (pow5Split i).2 (5 ^ i) (2 ^ q) j &&
    (Nat.beq q 0 ||
      (withNat (q + 60 - pow5bits (i + 1)) fun j' =>
       Nat.ble 32 j' &&
        (exactCheck f2dU (pow5Split (i + 1)).2 (5 ^ (i + 1)) (2 ^ (q - 1)) j' ||
          (Nat.ble 3 q &&
            exactCheck (2 ^ 24) (pow5Split (i + 1)).2 (5 ^ (i + 1)) (2 ^ (q - 3)) (j' - 2)))))

private theorem f2dPosCheck_c1 : checkRange f2dPosCheck 0 35 = true := by decide +kernel
private theorem f2dPosCheck_c2 : checkRange f2dPosCheck 35 35 = true := by decide +kernel
private theorem f2dPosCheck_c3 : checkRange f2dPosCheck 70 33 = true := by decide +kernel

theorem f2dPosCheck_all : allBelow f2dPosCheck 103 = true :=
  allBelow_of_checkRange <|
    checkRange_add f2dPosCheck 0 70 33
      (checkRange_add f2dPosCheck 0 35 35 f2dPosCheck_c1 f2dPosCheck_c2)
      f2dPosCheck_c3

private theorem f2dNegCheck_c1 : checkRange f2dNegCheck 0 38 = true := by decide +kernel
private theorem f2dNegCheck_c2 : checkRange f2dNegCheck 38 38 = true := by decide +kernel
private theorem f2dNegCheck_c3 : checkRange f2dNegCheck 76 38 = true := by decide +kernel
private theorem f2dNegCheck_c4 : checkRange f2dNegCheck 114 38 = true := by decide +kernel

theorem f2dNegCheck_all : allBelow f2dNegCheck 152 = true :=
  allBelow_of_checkRange <|
    checkRange_add f2dNegCheck 0 76 76
      (checkRange_add f2dNegCheck 0 38 38 f2dNegCheck_c1 f2dNegCheck_c2)
      (checkRange_add f2dNegCheck 76 38 38 f2dNegCheck_c3 f2dNegCheck_c4)

/-! ## 6. Exactness theorems -/

private theorem div_cancel_pow (m p a b r : Nat) (hp : 0 < p) (hab : a ≤ b) :
    m * p ^ b / (p ^ a * r) = m * p ^ (b - a) / r := by
  have : m * p ^ b = m * p ^ (b - a) * p ^ a := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hab]
  rw [this, Nat.mul_comm (p ^ a) r, Nat.mul_div_mul_right _ _ (Nat.pow_pos hp)]

private theorem ten_pow (q : Nat) : 10 ^ q = 5 ^ q * 2 ^ q := by
  rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow]

private theorem lt_of_bound {m U a b : Nat} (hm : m ≤ U) (h : U * a < 2 ^ 32 * b) :
    m * a / b < 2 ^ 32 := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.mul_comm b]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm) h

/-- Step 3 products for `e2 ≥ 0`: `mulPow5InvDivPow2 m q i = ⌊m 2^e2 / 10^q⌋`. -/
theorem f2d_pos_exact (e2 m : Nat) (he2 : e2 < 103) (hm : m ≤ 2 ^ 26) :
    mulPow5InvDivPow2 m (log10Pow2 e2) (61 + pow5bits (log10Pow2 e2) - 1 + log10Pow2 e2 - e2) =
      m * 2 ^ e2 / 10 ^ log10Pow2 e2 := by
  have h := allBelow_spec f2dPosCheck_all he2
  simp only [f2dPosCheck, withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hq, hi⟩, hb⟩, hx⟩, _⟩ := h
  unfold mulPow5InvDivPow2
  rw [mulShift32_eq_div _ _ _ hi, exactCheck_spec hx hm]
  have : m * 2 ^ e2 / 10 ^ log10Pow2 e2 = m * 2 ^ (e2 - log10Pow2 e2) / 5 ^ log10Pow2 e2 := by
    rw [ten_pow, Nat.mul_comm (5 ^ _), div_cancel_pow _ _ _ _ _ (by decide) hq]
  rw [← this]
  exact Nat.mod_eq_of_lt (lt_of_bound hm hb)

/-- The `lrd` product for `e2 ≥ 0` at `q - 1`. -/
theorem f2d_pos_lrd_exact (e2 m : Nat) (he2 : e2 < 103) (hm : m ≤ 2 ^ 26)
    (hq0 : log10Pow2 e2 ≠ 0) :
    mulPow5InvDivPow2 m (log10Pow2 e2 - 1)
        (61 + pow5bits (log10Pow2 e2 - 1) - 1 + log10Pow2 e2 - 1 - e2) =
      m * 2 ^ e2 / 10 ^ (log10Pow2 e2 - 1) % 2 ^ 32 := by
  have h := allBelow_spec f2dPosCheck_all he2
  simp only [f2dPosCheck, withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hq, _⟩, _⟩, _⟩, h⟩ := h
  rcases h with h | ⟨hl, hx⟩
  · exact absurd h hq0
  unfold mulPow5InvDivPow2
  rw [mulShift32_eq_div _ _ _ hl, exactCheck_spec hx hm]
  congr 1
  rw [ten_pow, Nat.mul_comm (5 ^ _), div_cancel_pow _ _ _ _ _ (by decide) (by omega)]

/-- Step 3 products for `e2 < 0` (`me2 = -e2`): `mulPow5DivPow2 m i j = ⌊m 5^me2 / 10^q⌋`. -/
theorem f2d_neg_exact (me2 m : Nat) (h2 : me2 < 152) (hm : m ≤ 2 ^ 26) :
    mulPow5DivPow2 m (me2 - log10Pow5 me2)
        (log10Pow5 me2 + 61 - pow5bits (me2 - log10Pow5 me2)) =
      m * 5 ^ me2 / 10 ^ log10Pow5 me2 := by
  have h := allBelow_spec f2dNegCheck_all h2
  simp only [f2dNegCheck, withNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hq, hj⟩, hb⟩, hx⟩, _⟩ := h
  unfold mulPow5DivPow2
  rw [mulShift32_eq_div _ _ _ hj, exactCheck_spec hx hm]
  have : m * 5 ^ me2 / 10 ^ log10Pow5 me2 =
      m * 5 ^ (me2 - log10Pow5 me2) / 2 ^ log10Pow5 me2 := by
    rw [ten_pow, div_cancel_pow _ _ _ _ _ (by decide) hq]
  rw [← this]
  exact Nat.mod_eq_of_lt (lt_of_bound hm hb)

/-- The `lrd` product for `e2 < 0` at `i + 1`, `q - 1` (on `mv = 4 m2`). -/
theorem f2d_neg_lrd_exact (me2 m2 : Nat) (h2 : me2 < 152) (hm : m2 < 2 ^ 24)
    (hq0 : log10Pow5 me2 ≠ 0) :
    mulPow5DivPow2 (4 * m2) (me2 - log10Pow5 me2 + 1)
        (log10Pow5 me2 + 60 - pow5bits (me2 - log10Pow5 me2 + 1)) =
      4 * m2 * 5 ^ me2 / 10 ^ (log10Pow5 me2 - 1) % 2 ^ 32 := by
  have h := allBelow_spec f2dNegCheck_all h2
  simp only [f2dNegCheck, withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hq, _⟩, _⟩, _⟩, h⟩ := h
  rcases h with h | ⟨hj, hx⟩
  · exact absurd h hq0
  generalize hQ : log10Pow5 me2 = q at *
  generalize hI : me2 - q = i at *
  generalize hJ : q + 60 - pow5bits (i + 1) = j at *
  have hme : me2 = i + 1 + (q - 1) := by omega
  unfold mulPow5DivPow2
  rw [mulShift32_eq_div _ _ _ hj]
  have key : 4 * m2 * (pow5Split (i + 1)).2 / 2 ^ j = 4 * m2 * 5 ^ (i + 1) / 2 ^ (q - 1) := by
    rcases hx with hx | ⟨hq3, hx⟩
    · exact exactCheck_spec hx (show 4 * m2 ≤ 2 ^ 26 by omega)
    · have e1 := exactCheck_spec hx (Nat.le_of_lt hm)
      have hj2 : 2 ^ j = 2 ^ (j - 2) * 4 := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hq2 : 2 ^ (q - 1) = 2 ^ (q - 3) * 4 := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
      rw [hj2, hq2, Nat.mul_comm 4 m2, Nat.mul_assoc, Nat.mul_comm 4, ← Nat.mul_assoc,
        Nat.mul_div_mul_right _ _ (by decide), Nat.mul_assoc m2 4, Nat.mul_comm 4,
        ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (by decide), e1]
  rw [key]
  congr 1
  rw [hme, ten_pow, div_cancel_pow _ _ _ _ _ (by decide) (by omega),
    show i + 1 + (q - 1) - (q - 1) = i + 1 by omega]

end CaseStudies.Ryu
