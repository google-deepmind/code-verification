/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Model

/-!
# Modular gaps and exact floor products (`CaseStudies.Ryu.Proofs.D2DTableGap`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic, independent of any float format.
- **Key exports**:
  - `GapCert`, `GapCert.ok`, `GapCert.le_mod`: a Bezout-style certificate that
    `pMin ≤ (u * C) % B` for every `1 ≤ u ≤ U` (two lattice vectors `(up, kp)`, `(uq, kq)` of
    determinant `1` with `up * C - kp * B ≥ pMin`, `kq * B - uq * C ≥ 1` and `up + uq > U`).
  - `gapCertGen`: a continued-fraction search producing such certificates (only its output is
    checked, never its correctness).
  - `floor_mul_inv_eq`: if `M * D = 2^K + T` and `X * T < (D - X % D) * 2^K` then
    `X * M / 2^K = X / D` (multiplication by a rounded-up reciprocal).
  - `floor_mul_trunc_eq`: if `Y = 2^t * S + R` and `X * R ≤ (X * Y) % 2^(t+j)` then
    `X * S / 2^j = X * Y / 2^(t+j)` (multiplication by a truncated power).
  - `compl_mod_eq`: `D - (u * A) % D = (u * (D - A % D)) % D` when the right side is positive.
  - `checkRange`, `checkRange_spec`: kernel-checkable `∀ n ∈ [lo, lo + cnt)` loops.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. Range checks -/

/-- Force `n` to a kernel `Nat` literal before substituting into `k`, avoiding call-by-name
    re-evaluation of `let`-bound expressions during `decide +kernel` reduction. -/
@[expose] def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun m => k (Nat.succ m))

@[simp] theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

/-- `f n = true` for all `n ∈ [lo, lo + cnt)`. -/
@[expose] def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, cnt + 1 => f lo && withNat (lo + 1) fun lo' => checkRange f lo' cnt

theorem checkRange_spec {f : Nat → Bool} {lo cnt n : Nat} (h : checkRange f lo cnt = true)
    (hlo : lo ≤ n) (hhi : n < lo + cnt) : f n = true := by
  induction cnt generalizing lo with
  | zero => omega
  | succ cnt ih =>
    simp only [checkRange, withNat_eq, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

/-! ## 2. Bezout gap certificates -/

/-- Two lattice vectors `(up, kp)` and `(uq, kq)` witnessing a lower bound on `(u * C) % B`. -/
structure GapCert where
  up : Nat
  kp : Nat
  uq : Nat
  kq : Nat
  deriving Repr

/-- The certificate conditions for `pMin ≤ (u * C) % B` on `1 ≤ u ≤ U`.
    Destructures `c` via `match` (`GapCert.casesOn`) so `decide +kernel` evaluates `c` once
    instead of substituting `c` ten times call-by-name. -/
@[expose] def GapCert.ok (c : GapCert) (C B U pMin : Nat) : Bool :=
  match c with
  | ⟨up, kp, uq, kq⟩ =>
    (up * kq == uq * kp + 1) && (kp * B + pMin ≤ up * C) &&
      (uq * C < kq * B) && (U < up + uq)

private theorem int_mul_le_mul_of_one_le {a b : Int} (ha : 1 ≤ a) (hb : 0 ≤ b) : b ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_right ha hb
  simpa using this

/-- Integer core of `GapCert.le_mod`: `u = α * up - β * uq`, `r = α * p + β * q` with
    `p ≥ pMin`, `q ≥ 1`, `r ≥ 0`, `1 ≤ u ≤ U < up + uq` forces `r ≥ pMin`. -/
private theorem gap_core (α β p q up uq u r : Int) (pMin U : Int)
    (hp : pMin ≤ p) (hpMin : 0 ≤ pMin) (hq : 1 ≤ q) (hup : 0 ≤ up) (huq : 0 ≤ uq) (hr : 0 ≤ r)
    (hu1 : 1 ≤ u) (huU : u ≤ U) (hUlt : U < up + uq)
    (hu_eq : α * up - β * uq = u) (hr_eq : α * p + β * q = r) : pMin ≤ r := by
  -- `β ≥ 0`: otherwise `α ≥ 1` (from `r ≥ 0`) and then `u ≥ up + uq > U`.
  have hβ : 0 ≤ β := by
    refine Classical.byContradiction fun hβ => ?_
    have hβ1 : 1 ≤ -β := by omega
    have hα : 1 ≤ α := by
      refine Classical.byContradiction fun hα => ?_
      have hα0 : α ≤ 0 := by omega
      have h1 : α * p ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hα0 (by omega)
      have h2 : q ≤ (-β) * q := int_mul_le_mul_of_one_le hβ1 (by omega)
      have h3 : (-β) * q = -(β * q) := Int.neg_mul _ _
      omega
    have h1 : up ≤ α * up := int_mul_le_mul_of_one_le hα hup
    have h2 : uq ≤ (-β) * uq := int_mul_le_mul_of_one_le hβ1 huq
    have h3 : (-β) * uq = -(β * uq) := Int.neg_mul _ _
    omega
  -- `α ≥ 1`: from `u ≥ 1` and `β ≥ 0`.
  have hα : 1 ≤ α := by
    refine Classical.byContradiction fun hα => ?_
    have hα0 : α ≤ 0 := by omega
    have h1 : α * up ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hα0 hup
    have h2 : 0 ≤ β * uq := Int.mul_nonneg hβ huq
    omega
  have h1 : p ≤ α * p := int_mul_le_mul_of_one_le hα (by omega)
  have h2 : 0 ≤ β * q := Int.mul_nonneg hβ (by omega)
  omega

theorem GapCert.le_mod {c : GapCert} {C B U pMin : Nat} (h : c.ok C B U pMin = true)
    {u : Nat} (hu1 : 1 ≤ u) (huU : u ≤ U) : pMin ≤ (u * C) % B := by
  obtain ⟨up, kp, uq, kq⟩ := c
  simp only [GapCert.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hdet, hp⟩, hq⟩, hU⟩ := h
  have hdiv := Nat.div_add_mod (u * C) B
  generalize (u * C) / B = k at hdiv
  generalize (u * C) % B = r at hdiv ⊢
  -- Work in `Int`.
  have hdetZ : (up : Int) * kq - (uq : Int) * kp = 1 := by
    have := congrArg (fun n : Nat => (n : Int)) hdet; push_cast at this; omega
  have hrZ : (u : Int) * C - (B : Int) * k = r := by
    have := congrArg (fun n : Nat => (n : Int)) hdiv; push_cast at this; omega
  have hpZ : (kp : Int) * B + pMin ≤ (up : Int) * C := by exact_mod_cast hp
  have hqZ : (uq : Int) * C + 1 ≤ (kq : Int) * B := by exact_mod_cast hq
  have hu_eq : ((kq : Int) * u - (uq : Int) * k) * up - ((kp : Int) * u - (up : Int) * k) * uq =
      u := by
    have : ((kq : Int) * u - (uq : Int) * k) * up - ((kp : Int) * u - (up : Int) * k) * uq =
        ((up : Int) * kq - (uq : Int) * kp) * u := by grind
    rw [this, hdetZ, Int.one_mul]
  have hr_eq : ((kq : Int) * u - (uq : Int) * k) * ((up : Int) * C - (kp : Int) * B) +
      ((kp : Int) * u - (up : Int) * k) * ((kq : Int) * B - (uq : Int) * C) = r := by
    have : ((kq : Int) * u - (uq : Int) * k) * ((up : Int) * C - (kp : Int) * B) +
        ((kp : Int) * u - (up : Int) * k) * ((kq : Int) * B - (uq : Int) * C) =
        ((up : Int) * kq - (uq : Int) * kp) * ((u : Int) * C - (B : Int) * k) := by grind
    rw [this, hdetZ, Int.one_mul, hrZ]
  have := gap_core _ _ _ _ (up : Int) uq u r pMin U (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hu_eq hr_eq
  omega

/-- Continued-fraction search for a `GapCert` for `(u * C) % B` on `u ≤ U`. Starts from the
    vectors `(1, 0)` and `(0, 1)` and repeatedly subtracts the smaller of `p = up * C - kp * B`,
    `q = kq * B - uq * C` from the larger (in batches) while `up + uq ≤ U`. -/
@[expose] def gapCertGen (C B U : Nat) : Nat → GapCert → GapCert
  | 0, c => c
  | fuel + 1, c =>
    withNat c.up fun up =>
    withNat c.kp fun kp =>
    withNat c.uq fun uq =>
    withNat c.kq fun kq =>
    if U < up + uq then ⟨up, kp, uq, kq⟩
    else
      withNat (up * C - kp * B) fun p =>
      withNat (kq * B - uq * C) fun q =>
      if q < p then
        -- lower `p` by adding `t` copies of `(uq, kq)` to `(up, kp)` (`p ↦ p - t * q`)
        withNat (if uq = 0 then (p - 1) / q else min ((p - 1) / q) ((U - up) / uq)) fun t0 =>
        withNat (max t0 1) fun t =>
        withNat (up + t * uq) fun up' =>
        withNat (kp + t * kq) fun kp' =>
        gapCertGen C B U fuel ⟨up', kp', uq, kq⟩
      else if p < q then
        -- lower `q` by adding `t` copies of `(up, kp)` to `(uq, kq)` (`q ↦ q - t * p`)
        withNat (if up = 0 then (q - 1) / p else min ((q - 1) / p) ((U - uq) / up)) fun t0 =>
        withNat (max t0 1) fun t =>
        withNat (uq + t * up) fun uq' =>
        withNat (kq + t * kp) fun kq' =>
        gapCertGen C B U fuel ⟨up, kp, uq', kq'⟩
      else ⟨up, kp, uq, kq⟩

/-- `gapCertGen` from the initial vectors `(1, 0)`, `(0, 1)` with fuel `200`. -/
@[expose] def gapCert (C B U : Nat) : GapCert :=
  withNat C fun C =>
  withNat B fun B =>
  withNat U fun U =>
  gapCertGen C B U 200 ⟨1, 0, 0, 1⟩

@[expose] def gapCertOkB (up kp uq kq C B U pMin : Nat) : Bool :=
  Nat.beq (up * kq) (uq * kp + 1) && Nat.ble (kp * B + pMin) (up * C) &&
    Nat.blt (uq * C) (kq * B) && Nat.blt U (up + uq)

theorem gapCertOkB_sound {up kp uq kq C B U pMin : Nat}
    (h : gapCertOkB up kp uq kq C B U pMin = true) :
    (GapCert.mk up kp uq kq).ok C B U pMin = true := by
  simp only [gapCertOkB, GapCert.ok, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq, beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact h

/-- Continuation-passing certificate search + check on unboxed `Nat` coordinates using primitive
    `Nat.blt` / `Nat.ble` / `Nat.beq` and memoized divisions so `decide +kernel` avoids
    `Decidable` typeclass overhead and duplicate bignum divisions. -/
@[expose] def gapCertCheck (C B U pMin : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, up, kp, uq, kq => gapCertOkB up kp uq kq C B U pMin
  | fuel + 1, up, kp, uq, kq =>
    if Nat.blt U (up + uq) then gapCertOkB up kp uq kq C B U pMin
    else
      withNat (up * C - kp * B) fun p =>
      withNat (kq * B - uq * C) fun q =>
      if Nat.blt q p then
        withNat ((p - 1) / q) fun d1 =>
        withNat (if Nat.beq uq 0 then d1 else
          withNat ((U - up) / uq) fun d2 => if Nat.ble d1 d2 then d1 else d2) fun t0 =>
        withNat (if Nat.beq t0 0 then 1 else t0) fun t =>
        withNat (up + t * uq) fun up' =>
        withNat (kp + t * kq) fun kp' =>
        gapCertCheck C B U pMin fuel up' kp' uq kq
      else if Nat.blt p q then
        withNat ((q - 1) / p) fun d1 =>
        withNat (if Nat.beq up 0 then d1 else
          withNat ((U - uq) / up) fun d2 => if Nat.ble d1 d2 then d1 else d2) fun t0 =>
        withNat (if Nat.beq t0 0 then 1 else t0) fun t =>
        withNat (uq + t * up) fun uq' =>
        withNat (kq + t * kp) fun kq' =>
        gapCertCheck C B U pMin fuel up kp uq' kq'
      else gapCertOkB up kp uq kq C B U pMin

@[expose] def gapCertOk (C B U pMin : Nat) : Bool :=
  withNat C fun C =>
  withNat B fun B =>
  withNat U fun U =>
  withNat pMin fun pMin =>
  gapCertCheck C B U pMin 200 1 0 0 1

theorem gapCertCheck_sound {C B U pMin : Nat} :
    ∀ {fuel up kp uq kq},
      gapCertCheck C B U pMin fuel up kp uq kq = true →
      ∃ c : GapCert, c.ok C B U pMin = true
  | 0, up, kp, uq, kq, h => ⟨⟨up, kp, uq, kq⟩, gapCertOkB_sound h⟩
  | fuel + 1, up, kp, uq, kq, h => by
    simp only [gapCertCheck, withNat_eq] at h
    split at h
    · exact ⟨_, gapCertOkB_sound h⟩
    · split at h
      · exact gapCertCheck_sound h
      · split at h
        · exact gapCertCheck_sound h
        · exact ⟨_, gapCertOkB_sound h⟩

theorem gapCertOk_le_mod {C B U pMin : Nat} (h : gapCertOk C B U pMin = true)
    {u : Nat} (hu1 : 1 ≤ u) (huU : u ≤ U) : pMin ≤ (u * C) % B := by
  simp only [gapCertOk, withNat_eq] at h
  obtain ⟨c, hc⟩ := gapCertCheck_sound h
  exact GapCert.le_mod hc hu1 huU

/-! ## 3. Exact floors of products -/

/-- `D - (u * A) % D = (u * (D - A % D)) % D` when the right side is positive. -/
theorem compl_mod_eq (u A D : Nat) (hpos : 0 < (u * (D - A % D)) % D) :
    D - (u * A) % D = (u * (D - A % D)) % D := by
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp at hpos
    · exact h
  have hAm : A % D < D := Nat.mod_lt A hD
  have h1 : (u * (A % D) + u * (D - A % D)) % D = 0 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hAm), Nat.mul_mod_left]
  have h2 : (u * A) % D = (u * (A % D)) % D := by
    rw [Nat.mul_mod u A D, Nat.mul_mod u (A % D) D, Nat.mod_mod]
  have h3 : ((u * A) % D + (u * (D - A % D)) % D) % D = 0 := by
    rw [h2, ← Nat.add_mod, h1]
  have hlt1 := Nat.mod_lt (u * A) hD
  have hlt2 := Nat.mod_lt (u * (D - A % D)) hD
  generalize (u * A) % D = x at h3 hlt1 ⊢
  generalize (u * (D - A % D)) % D = y at h3 hlt2 hpos ⊢
  have hdiv := Nat.div_add_mod (x + y) D
  rw [h3, Nat.add_zero] at hdiv
  -- the sum is a positive multiple of `D` below `2 * D`, hence `D`
  generalize (x + y) / D = t at hdiv
  rcases t with _ | _ | t
  · omega
  · omega
  · have : D * (t + 1 + 1) = D * t + 2 * D := by rw [Nat.mul_add, Nat.mul_add]; omega
    omega

/-- Multiplication by a rounded-up reciprocal: if `M * D = 2^K + T` and
    `X * T < (D - X % D) * 2^K`, then `X * M / 2^K = X / D`. -/
theorem floor_mul_inv_eq (X D M K T : Nat) (hD : 0 < D) (hM : M * D = 2 ^ K + T)
    (hT : X * T < (D - X % D) * 2 ^ K) : X * M / 2 ^ K = X / D := by
  have hK : 0 < 2 ^ K := Nat.two_pow_pos K
  have hX := Nat.div_add_mod X D
  have hxm := Nat.mod_lt X hD
  generalize X / D = a at hX
  generalize X % D = ρ at hX hxm hT
  -- D * (X * M) = X * 2^K + X * T, and X = D * a + ρ
  have hDXM : D * (X * M) = (D * a) * 2 ^ K + (ρ * 2 ^ K + X * T) := by
    have : D * (X * M) = X * (M * D) := by ac_rfl
    rw [this, hM, Nat.mul_add, ← hX, Nat.add_mul]; omega
  apply Nat.div_eq_of_lt_le
  · -- a * 2^K ≤ X * M
    refine Nat.le_of_mul_le_mul_left ?_ hD
    have : D * (a * 2 ^ K) = (D * a) * 2 ^ K := by ac_rfl
    omega
  · -- X * M < (a + 1) * 2^K
    refine Nat.lt_of_mul_lt_mul_left (a := D) ?_
    have h1 : D * ((a + 1) * 2 ^ K) = (D * a) * 2 ^ K + D * 2 ^ K := by
      rw [Nat.add_mul, Nat.mul_add]; ac_rfl
    have h2 : (D - ρ) * 2 ^ K + ρ * 2 ^ K = D * 2 ^ K := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hxm)]
    omega

/-- Multiplication by a truncated multiplier: if `Y = 2^t * S + R` and
    `X * R ≤ (X * Y) % 2^(t + j)`, then `X * S / 2^j = X * Y / 2^(t + j)`. -/
theorem floor_mul_trunc_eq (X Y S R t j : Nat) (hY : Y = 2 ^ t * S + R)
    (hR : X * R ≤ (X * Y) % 2 ^ (t + j)) : X * S / 2 ^ j = X * Y / 2 ^ (t + j) := by
  have hρ := Nat.mod_lt (X * Y) (Nat.two_pow_pos (t + j))
  have hdm := Nat.div_add_mod (X * Y) (2 ^ (t + j))
  have hXY : X * Y = 2 ^ t * (X * S) + X * R := by rw [hY, Nat.mul_add]; ac_rfl
  rw [Nat.pow_add] at hdm hρ hR ⊢
  have ht : 0 < 2 ^ t := Nat.two_pow_pos t
  generalize X * Y / (2 ^ t * 2 ^ j) = a at hdm ⊢
  generalize (X * Y) % (2 ^ t * 2 ^ j) = ρ at hdm hR hρ
  generalize X * Y = Z at hdm hXY
  generalize X * S = W at hXY ⊢
  generalize X * R = V at hXY hR
  generalize 2 ^ j = Q at hdm hρ ⊢
  generalize 2 ^ t = P at hdm hρ hXY ht ⊢
  generalize hPQ : P * Q = PQ at hdm hρ
  apply Nat.div_eq_of_lt_le
  · refine Nat.le_of_mul_le_mul_left ?_ ht
    have : P * (a * Q) = PQ * a := by rw [← hPQ]; ac_rfl
    omega
  · refine Nat.lt_of_mul_lt_mul_left (a := P) ?_
    have : P * ((a + 1) * Q) = PQ * a + PQ := by
      rw [← hPQ, Nat.add_mul, Nat.mul_add, Nat.one_mul]; ac_rfl
    omega

end CaseStudies.Ryu
