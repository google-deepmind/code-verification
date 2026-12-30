/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel
public import CaseStudies.Ryu.Proofs.Math.D2DTableGap

/-!
# Per-exponent exactness certificates for `d2d` (`CaseStudies.Ryu.Proofs.D2DTable`)

- **Role**: `Role::Proof` (untrusted). Pure arithmetic about the `d2d` multiplier tables.
- **Key exports**:
  - `d2dU` (`2^55`): bound on the scaled significands `4 * m2 + 2`.
  - `posQ`, `posI`, `posCheck`, `posCheck_sound`: for `e2 ≥ 0`, if `posCheck e2` then
    `mulShift64 u (pow5InvSplit q) i = u * 2^(e2 - q) / 5^q` for all `u ≤ d2dU`.
  - `negQ`, `negJ`, `negCheck`, `negCheck_sound`: for `e2 = -me2 < 0`, if `negCheck me2` then
    `mulShift64 u (pow5Split (me2 - q)) j = u * 5^(me2 - q) / 2^q` for all `u ≤ d2dU`.
  - `mulShift64_eq`: `mulShift64 m (V % 2^64, V / 2^64) j = (m * V / 2^j) % 2^64` for `j ≥ 64`.
  - `scaleCheck`, `scaleCheck_sound`, `posFacts`, `negFacts`: interval-width, output-size and
    fuel facts per exponent, bundled with the multiplier checks.
- The checks are evaluated for every exponent by `decide +kernel` in `D2DTablePosA`,
  `D2DTablePosB`, `D2DTableNegA`, `D2DTableNegB`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## 1. `mulShift64` as one division -/

theorem mulShift64_eq (m V j : Nat) (hj : 64 ≤ j) :
    mulShift64 m (V % 2 ^ 64, V / 2 ^ 64) j = (m * V / 2 ^ j) % 2 ^ 64 := by
  unfold mulShift64
  simp only
  congr 1
  have hV : V = V % 2 ^ 64 + 2 ^ 64 * (V / 2 ^ 64) := (Nat.mod_add_div V (2 ^ 64)).symm
  have h1 : m * V = m * (V % 2 ^ 64) + 2 ^ 64 * (m * (V / 2 ^ 64)) := by
    conv => lhs; rw [hV]
    rw [Nat.mul_add]; ac_rfl
  have h2 : m * (V % 2 ^ 64) / 2 ^ 64 + m * (V / 2 ^ 64) = m * V / 2 ^ 64 := by
    rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64)]
  rw [h2, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hj]

/-- Upper bound on the scaled significands (`4 * m2 + 2 ≤ 4 * (2^53 - 1) + 2 < 2^55`). -/
@[expose] def d2dU : Nat := 2 ^ 55

/-! ## 2. Positive exponents (`e2 ≥ 0`) -/

/-- `q = log10Pow2 e2 - [e2 > 3]` (`d2dStep3Pos`). -/
@[expose] def posQ (e2 : Nat) : Nat := log10Pow2 e2 - (if 3 < e2 then 1 else 0)

/-- `i = 125 + pow5bits q - 1 + q - e2` (`d2dStep3Pos`). -/
@[expose] def posI (e2 : Nat) : Nat := 125 + pow5bits (posQ e2) - 1 + posQ e2 - e2

/-- Certificate check for `e2 ≥ 0`. With `D = 5^q`, `K = pow5bits q - 1 + 125`, `s = e2 - q`,
    `T = D - 2^K % D` (so `pow5InvSplitVal q * D = 2^K + T`), it checks `q ≤ e2`, `s ≤ K`,
    `64 ≤ K - s`, the output bound, and either a crude bound or a gap certificate for
    `(u * (D - 2^s % D)) % D` that makes `floor_mul_inv_eq` applicable. -/
@[expose] def posCheck (e2 : Nat) : Bool :=
  withNat (posQ e2) fun q =>
  withNat (pow5bits q - 1 + 125) fun K =>
  withNat (e2 - q) fun s =>
  withNat (5 ^ q) fun D =>
  withNat (2 ^ K) fun p2K =>
  withNat (2 ^ s) fun p2s =>
  withNat (D - p2K % D) fun T =>
  Nat.ble q e2 && Nat.ble s K && Nat.ble (64 + s) K && Nat.blt (d2dU * p2s) (2 ^ 64 * D) &&
    (Nat.blt (d2dU * p2s * T) p2K ||
      (withNat (D - p2s % D) fun C =>
       withNat (d2dU * p2s * T / p2K + 1) fun pMin =>
       gapCertOk C D d2dU pMin))

theorem pow5InvSplitVal_mul (q : Nat) :
    pow5InvSplitVal q * 5 ^ q =
      2 ^ (pow5bits q - 1 + 125) + (5 ^ q - 2 ^ (pow5bits q - 1 + 125) % 5 ^ q) := by
  unfold pow5InvSplitVal
  have hD : 0 < 5 ^ q := Nat.pow_pos (by decide)
  have h := Nat.div_add_mod (2 ^ (pow5bits q - 1 + 125)) (5 ^ q)
  have hm := Nat.mod_lt (2 ^ (pow5bits q - 1 + 125)) hD
  generalize 2 ^ (pow5bits q - 1 + 125) / 5 ^ q = a at h ⊢
  generalize 2 ^ (pow5bits q - 1 + 125) % 5 ^ q = r at h hm ⊢
  generalize 2 ^ (pow5bits q - 1 + 125) = P at h ⊢
  generalize 5 ^ q = D at h hm hD ⊢
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

theorem posCheck_sound {e2 : Nat} (hc : posCheck e2 = true) {u : Nat} (hu : u ≤ d2dU) :
    posQ e2 ≤ e2 ∧
    mulShift64 u (pow5InvSplit (posQ e2)) (posI e2) = u * 2 ^ (e2 - posQ e2) / 5 ^ posQ e2 ∧
    u * 2 ^ (e2 - posQ e2) / 5 ^ posQ e2 < 2 ^ 64 := by
  have hI : posI e2 = 125 + pow5bits (posQ e2) - 1 + posQ e2 - e2 := rfl
  have hsplit : ∀ q, pow5InvSplit q = (pow5InvSplitVal q % 2 ^ 64, pow5InvSplitVal q / 2 ^ 64) :=
    fun _ => rfl
  rw [hI, hsplit]
  unfold posCheck at hc
  simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  have hM := pow5InvSplitVal_mul (posQ e2)
  generalize posQ e2 = q at hc hM ⊢
  generalize pow5InvSplitVal q = V at hM ⊢
  obtain ⟨⟨⟨⟨hqe, hsK⟩, h64⟩, hout⟩, hgap⟩ := hc
  have hD : 0 < 5 ^ q := Nat.pow_pos (by decide)
  have hb : 1 ≤ pow5bits q := by unfold pow5bits; omega
  have hi : 125 + pow5bits q - 1 + q - e2 = (pow5bits q - 1 + 125) - (e2 - q) := by omega
  rw [hi]
  generalize pow5bits q - 1 + 125 = K at hsK h64 hgap hM ⊢
  generalize e2 - q = s at hsK h64 hgap hout ⊢
  have hlt : u * 2 ^ s / 5 ^ q < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right (2 ^ s) hu
    rw [Nat.mul_comm (5 ^ q)]
    omega
  refine ⟨hqe, ?_, hlt⟩
  have hK64 : 64 ≤ K - s := by omega
  rw [mulShift64_eq _ _ _ hK64]
  have hKs : 2 ^ K = 2 ^ s * 2 ^ (K - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hshift : u * V / 2 ^ (K - s) = u * 2 ^ s * V / 2 ^ K := by
    rw [hKs, Nat.mul_right_comm, Nat.mul_comm (u * V), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s)]
  rw [hshift, floor_mul_inv_eq (u * 2 ^ s) (5 ^ q) V K _ hD hM, Nat.mod_eq_of_lt hlt]
  -- the error bound
  generalize 5 ^ q - 2 ^ K % 5 ^ q = T at hgap ⊢
  have hX : u * 2 ^ s * T ≤ d2dU * 2 ^ s * T :=
    Nat.mul_le_mul_right T (Nat.mul_le_mul_right _ hu)
  have hρ := Nat.mod_lt (u * 2 ^ s) hD
  rcases hgap with hcrude | hcert
  · have : 1 * 2 ^ K ≤ (5 ^ q - u * 2 ^ s % 5 ^ q) * 2 ^ K :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · subst hu0
      simp only [Nat.zero_mul, Nat.zero_mod, Nat.sub_zero]
      exact Nat.mul_pos hD (Nat.two_pow_pos K)
    have hle := gapCertOk_le_mod hcert hu0 hu
    have hpos : 0 < (u * (5 ^ q - 2 ^ s % 5 ^ q)) % 5 ^ q :=
      Nat.lt_of_lt_of_le (Nat.succ_pos _) hle
    rw [compl_mod_eq u (2 ^ s) (5 ^ q) hpos]
    have hmul := Nat.mul_le_mul_right (2 ^ K) hle
    have hdm := Nat.div_add_mod (d2dU * 2 ^ s * T) (2 ^ K)
    have hml := Nat.mod_lt (d2dU * 2 ^ s * T) (Nat.two_pow_pos K)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (2 ^ K)] at hdm
    omega

/-! ## 3. Negative exponents (`e2 = -me2 < 0`) -/

/-- `q = log10Pow5 me2 - [me2 > 1]` (`d2dStep3Neg`). -/
@[expose] def negQ (me2 : Nat) : Nat := log10Pow5 me2 - (if 1 < me2 then 1 else 0)

/-- `j = q + 125 - pow5bits (me2 - q)` (`d2dStep3Neg`). -/
@[expose] def negJ (me2 : Nat) : Nat := negQ me2 + 125 - pow5bits (me2 - negQ me2)

/-- Certificate check for `e2 = -me2 < 0`. With `i = me2 - q`, `b = pow5bits i`: checks `q ≤ me2`,
    `b + 64 ≤ q + 125`, the output bound, and (when `b > 125`, `t = b - 125`,
    `R = 5^i % 2^t ≠ 0`) a gap certificate for `(u * (5^i % 2^q)) % 2^q ≥ U * R`. -/
@[expose] def negCheck (me2 : Nat) : Bool :=
  withNat (negQ me2) fun q =>
  withNat (me2 - q) fun i =>
  withNat (pow5bits i) fun b =>
  withNat (5 ^ i) fun p5i =>
  withNat (2 ^ q) fun p2q =>
  Nat.ble q me2 && Nat.ble (b + 64) (q + 125) && Nat.blt (d2dU * p5i) (2 ^ 64 * p2q) &&
    (Nat.ble b 125 ||
      (withNat (b - 125) fun t =>
       withNat (p5i % 2 ^ t) fun R =>
       Nat.beq R 0 ||
         (withNat (p5i % p2q) fun C =>
          gapCertOk C p2q d2dU (d2dU * R))))

theorem negCheck_sound {me2 : Nat} (hc : negCheck me2 = true) {u : Nat} (hu : u ≤ d2dU) :
    negQ me2 ≤ me2 ∧
    mulShift64 u (pow5Split (me2 - negQ me2)) (negJ me2) =
      u * 5 ^ (me2 - negQ me2) / 2 ^ negQ me2 ∧
    u * 5 ^ (me2 - negQ me2) / 2 ^ negQ me2 < 2 ^ 64 := by
  have hJ : negJ me2 = negQ me2 + 125 - pow5bits (me2 - negQ me2) := rfl
  have hsplit : ∀ i, pow5Split i = (pow5SplitVal i % 2 ^ 64, pow5SplitVal i / 2 ^ 64) :=
    fun _ => rfl
  rw [hJ, hsplit]
  unfold negCheck at hc
  simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
    Nat.beq_eq] at hc
  generalize negQ me2 = q at hc ⊢
  generalize me2 - q = i at hc ⊢
  obtain ⟨⟨⟨hqe, hbj⟩, hout⟩, hbr⟩ := hc
  have hlt : u * 5 ^ i / 2 ^ q < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right (5 ^ i) hu
    rw [Nat.mul_comm (2 ^ q)]
    omega
  refine ⟨hqe, ?_, hlt⟩
  have hj64 : 64 ≤ q + 125 - pow5bits i := by omega
  have heq : u * pow5SplitVal i / 2 ^ (q + 125 - pow5bits i) = u * 5 ^ i / 2 ^ q := by
    unfold pow5SplitVal
    split
    · rename_i hb
      have hq' : q = (pow5bits i - 125) + (q + 125 - pow5bits i) := by omega
      have hY : 5 ^ i = 2 ^ (pow5bits i - 125) * (5 ^ i / 2 ^ (pow5bits i - 125)) +
          5 ^ i % 2 ^ (pow5bits i - 125) := (Nat.div_add_mod _ _).symm
      conv => rhs; rw [hq']
      refine floor_mul_trunc_eq u (5 ^ i) _ _ _ _ hY ?_
      rw [← hq']
      rcases hbr with hb' | hR0 | hcert
      · have h125 : pow5bits i - 125 = 0 := by omega
        rw [h125, Nat.pow_zero, Nat.mod_one, Nat.mul_zero]; exact Nat.zero_le _
      · rw [hR0, Nat.mul_zero]; exact Nat.zero_le _
      · rcases Nat.eq_zero_or_pos u with hu0 | hu0
        · subst hu0; simp
        have hle := gapCertOk_le_mod hcert hu0 hu
        have hmod : (u * (5 ^ i % 2 ^ q)) % 2 ^ q = (u * 5 ^ i) % 2 ^ q := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [← hmod]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hu) hle
    · rename_i hb
      have hj' : q + 125 - pow5bits i = q + (125 - pow5bits i) := by omega
      rw [hj', Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  rw [mulShift64_eq _ _ _ hj64, heq, Nat.mod_eq_of_lt hlt]

/-! ## 4. Per-exponent interval facts -/

/-- One binary-search step for `log10Floor`: if `p10 ≤ w`, divide `w` by `p10` and add `bit`. -/
@[expose] def log10Step (w acc bit p10 : Nat) (k : Nat → Nat → Nat) : Nat :=
  if Nat.ble p10 w then
    withNat (w / p10) fun w' =>
    withNat (acc + bit) fun acc' =>
    k w' acc'
  else
    k w acc

/-- `⌊log10 w⌋` via 16-digit (`10^16`) chunks followed by 4 binary-search steps (zero bignum
    `10^k` exponentiations; only its output is checked, never its correctness). -/
@[expose] def log10FloorAux16 : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if Nat.blt w 10000000000000000 then
      log10Step w acc 8 100000000 fun w acc =>
      log10Step w acc 4 10000 fun w acc =>
      log10Step w acc 2 100 fun w acc =>
      log10Step w acc 1 10 fun _ acc => acc
    else
      withNat (w / 10000000000000000) fun w' =>
      withNat (acc + 16) fun acc' =>
      log10FloorAux16 fuel w' acc'

@[expose] def log10Floor (w : Nat) : Nat :=
  withNat w fun w => log10FloorAux16 128 w 0

@[expose] def log10FloorNear (w q pq : Nat) : Nat :=
  withNat w fun w =>
  if Nat.ble pq w then
    withNat (w / pq) fun w' => log10FloorAux16 128 w' q
  else
    log10FloorAux16 128 w 0

/-- Interval facts for scale `S` (`2^e2` or `5^me2`), table index `q`, an exponent cap `nMax`
    and a lower bound `kLow` on `nmin` (the exponent floor): with `n3 = ⌊log10 (3S - 1)⌋` and
    `n4 = ⌊log10 (4S - 1)⌋`, at least `n3` (resp. `n4`) digits are removed and the output has at
    most 17 digits; `q` is below both unless `q = 0`; `2^55 · S < 10^nMax`. -/
@[expose] def scaleCheck (S q nMax kLow : Nat) : Bool :=
  withNat S fun S =>
  withNat q fun q =>
  withNat (10 ^ q) fun pq =>
  withNat (log10FloorNear (3 * S - 1) q pq) fun n3 =>
  withNat (log10FloorNear (4 * S - 1) q pq) fun n4 =>
  withNat (10 ^ n3) fun p3 =>
  withNat (10 ^ n4) fun p4 =>
  (Nat.beq q 0 || (Nat.blt q n3 && Nat.blt q n4)) && Nat.ble kLow n3 && Nat.ble kLow n4 &&
    Nat.ble (p3 + 1) (3 * S) && Nat.blt (18014398509481986 * S) (100000000000000000 * p3) &&
    Nat.ble (p4 + 1) (4 * S) && Nat.blt (36028797018963968 * S) (100000000000000000 * p4) &&
    Nat.blt (36028797018963968 * S) (10 ^ nMax) && Nat.ble nMax 1200

/-- All per-exponent facts for `e2 ≥ 0`. -/
@[expose] def posFacts (e2 : Nat) : Bool := posCheck e2 && scaleCheck (2 ^ e2) (posQ e2) 309 0

/-- All per-exponent facts for `e2 = -me2 < 0`. -/
@[expose] def negFacts (me2 : Nat) : Bool :=
  negCheck me2 && scaleCheck (5 ^ me2) (negQ me2) (17 + me2) (me2 - 324)

theorem scaleCheck_sound {S q nMax kLow : Nat} (h : scaleCheck S q nMax kLow = true) :
    ∃ n3 n4, (q = 0 ∨ (q < n3 ∧ q < n4)) ∧ kLow ≤ n3 ∧ kLow ≤ n4 ∧
      10 ^ n3 + 1 ≤ 3 * S ∧ (2 ^ 54 + 2) * S < 10 ^ (17 + n3) ∧
      10 ^ n4 + 1 ≤ 4 * S ∧ 2 ^ 55 * S < 10 ^ (17 + n4) ∧
      2 ^ 55 * S < 10 ^ nMax ∧ nMax ≤ 1200 := by
  unfold scaleCheck at h
  simp only [withNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq] at h
  generalize log10FloorNear (3 * S - 1) q (10 ^ q) = n3 at h
  generalize log10FloorNear (4 * S - 1) q (10 ^ q) = n4 at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have hp17_3 : (100000000000000000 : Nat) * 10 ^ n3 = 10 ^ (17 + n3) := by
    rw [Nat.pow_add]
  have hp17_4 : (100000000000000000 : Nat) * 10 ^ n4 = 10 ^ (17 + n4) := by
    rw [Nat.pow_add]
  rw [hp17_3] at h4
  rw [hp17_4] at h6
  exact ⟨n3, n4, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩

end CaseStudies.Ryu
