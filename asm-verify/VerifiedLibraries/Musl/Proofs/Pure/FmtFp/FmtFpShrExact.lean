/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9Shr
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpModel
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.FmtFpRound

/-!
# Rounding-Interval & Zero-Truncation Lemmas (`VerifiedLibraries.Musl.Pure.FmtFp`)

Pure mathematical bridges connecting `roundLimbVal` to `roundDecimalDigits`, and proving
that musl's `shrLoop false` incurs zero truncation on every exact decimal midpoint and
power of 10 (for all IEEE precisions, including `binary128`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. `roundLimbVal` ↔ `roundDecimalDigits` -/

/-- Exact-equality bridge: when `V / 10^K * 10^e0 = num / den * 10^exp10` and `tieForceUp = false`,
    `roundLimbVal V K prec e0 false = roundDecimalDigits num den exp10 prec`. -/
theorem roundLimbVal_eq_roundDecimalDigits_exact
    (V K prec num den : Nat) (e0 exp10 : Int)
    (hp : 1 ≤ prec)
    (hV_lo : 10 ^ K ≤ V) (hV_hi : V < 10 ^ (K + 1))
    (hden : 0 < den) (hnum_lo : den ≤ num) (hnum_hi : num < 10 * den)
    (heq : DecimalRatEq V (10 ^ K) e0 num den exp10) :
    roundLimbVal V K prec e0 false = roundDecimalDigits num den exp10 prec := by
  have h10K_pos : 0 < 10 ^ K := Nat.pow_pos (by omega)
  have hV_hi' : V < 10 * 10 ^ K := by rw [Nat.pow_succ, Nat.mul_comm] at hV_hi; exact hV_hi
  have ⟨hexp, hcross⟩ := normalized_decimal_unique h10K_pos hV_lo hV_hi' hden hnum_lo hnum_hi heq
  subst hexp
  have hrd := roundDecimalDigits_spec num den e0 prec hden hnum_lo hnum_hi hp
  rcases hrd with ⟨hlen_rd, hlt_rd, _, hbody_rd⟩
  let q := (num * 10 ^ (prec - 1)) / den
  let r := (num * 10 ^ (prec - 1)) % den
  let ru := decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))
  let q' := q + if ru then 1 else 0
  have hdm : num * 10 ^ (prec - 1) = q * den + r := by
    dsimp only [q, r]; rw [Nat.mul_comm _ den]; exact (Nat.div_add_mod _ _).symm
  have hr_lt : r < den := Nat.mod_lt _ hden
  unfold roundLimbVal
  by_cases hK : K < prec
  · simp only [hK, ↓reduceIte]
    have hmul : V * 10 ^ (prec - 1 - K) * den = num * 10 ^ (prec - 1) := by
      calc V * 10 ^ (prec - 1 - K) * den = (V * den) * 10 ^ (prec - 1 - K) := by ac_rfl
        _ = (num * 10 ^ K) * 10 ^ (prec - 1 - K) := by rw [hcross]
        _ = num * (10 ^ K * 10 ^ (prec - 1 - K)) := Nat.mul_assoc _ _ _
        _ = num * 10 ^ (prec - 1) := by rw [← Nat.pow_add, show K + (prec - 1 - K) = prec - 1 by omega]
    have hq_val : q = V * 10 ^ (prec - 1 - K) := by
      dsimp only [q]; rw [← hmul]; exact Nat.mul_div_cancel _ hden
    have hr_val : r = 0 := by
      dsimp only [r]; rw [← hmul]; exact Nat.mul_mod_left _ _
    have hru_f : ru = false := by simp [ru, hr_val]; omega
    have hq'_val : q' = V * 10 ^ (prec - 1 - K) := by simp [q', hru_f, hq_val]
    have hq'_lt : q' < 10 ^ prec := by
      rw [hq'_val]
      have h1 := Nat.mul_lt_mul_of_pos_right hV_hi (Nat.pow_pos (a := 10) (n := prec - 1 - K) (by omega))
      rw [← Nat.pow_add, show K + 1 + (prec - 1 - K) = prec by omega] at h1
      exact h1
    change (if q' < 10 ^ prec then decDigitsVal (roundDecimalDigits num den e0 prec).1 = q' ∧ (roundDecimalDigits num den e0 prec).2 = e0 else _) at hbody_rd
    simp only [hq'_lt, ↓reduceIte] at hbody_rd
    rcases hbody_rd with ⟨hval_rd, he_rd⟩
    have hds_eq : natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0 =
        (roundDecimalDigits num den e0 prec).1 := by
      have h1_len : (natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0).length = prec := by
        simp [natToDecDigitsFixed_length]; omega
      have h1_lt : ∀ d ∈ natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0, d < 10 := by
        intro d hd; simp only [List.mem_append, List.mem_replicate] at hd
        rcases hd with hd | ⟨_, rfl⟩
        · exact natToDecDigitsFixed_lt10 _ _ d hd
        · omega
      have h1_val : decDigitsVal (natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0) = q' := by
        rw [decDigitsVal_append, List.length_replicate, decDigitsVal_natToDecDigitsFixed _ _ hV_hi]
        have hz : ∀ n, decDigitsVal (List.replicate n 0) = 0 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [List.replicate_succ, decDigitsVal_cons, ihn]; simp
        rw [hz, Nat.add_zero, hq'_val, show prec - (K + 1) = prec - 1 - K by omega]
      have hu1 := natToDecDigitsFixed_unique _ h1_lt
      have hu2 := natToDecDigitsFixed_unique _ hlt_rd
      rw [h1_len, h1_val] at hu1
      rw [hlen_rd, hval_rd] at hu2
      rw [← hu1, hu2]
    exact Prod.ext hds_eq he_rd.symm
  · simp only [hK, ↓reduceIte]
    let s := K + 1 - prec
    have hs_pos : 1 ≤ s := by omega
    have h10s_pos : 0 < 10 ^ s := Nat.pow_pos (by omega)
    have h10s_even : 10 ^ s = 2 * (10 ^ s / 2) := by
      have : 10 ^ s = 10 ^ (s - 1) * 10 := by
        conv => lhs; rw [show s = (s - 1) + 1 by omega, Nat.pow_succ]
      omega
    let qV := V / 10 ^ s
    let rV := V % 10 ^ s
    have hdmV : V = qV * 10 ^ s + rV := by
      dsimp only [qV, rV]; rw [Nat.mul_comm _ (10 ^ s)]; exact (Nat.div_add_mod _ _).symm
    have hrV_lt : rV < 10 ^ s := Nat.mod_lt _ h10s_pos
    have h10K_sp : 10 ^ K = 10 ^ (prec - 1) * 10 ^ s := by
      rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
    have hqr_eq : qV * (10 ^ s * den) + rV * den = q * (10 ^ s * den) + r * 10 ^ s := by
      calc qV * (10 ^ s * den) + rV * den = (qV * 10 ^ s + rV) * den := by rw [Nat.add_mul, Nat.mul_assoc]
        _ = V * den := by rw [← hdmV]
        _ = num * 10 ^ K := hcross
        _ = (num * 10 ^ (prec - 1)) * 10 ^ s := by rw [h10K_sp, Nat.mul_assoc]
        _ = (q * den + r) * 10 ^ s := by rw [hdm]
        _ = q * (10 ^ s * den) + r * 10 ^ s := by rw [Nat.add_mul]; congr 1; ac_rfl
    have hrVd_lt : rV * den < 10 ^ s * den := Nat.mul_lt_mul_of_pos_right hrV_lt hden
    have hr10_lt : r * 10 ^ s < 10 ^ s * den := by
      rw [Nat.mul_comm (10 ^ s) den]; exact Nat.mul_lt_mul_of_pos_right hr_lt h10s_pos
    have hq_eq : qV = q := by
      have h1 : (qV * (10 ^ s * den) + rV * den) / (10 ^ s * den) = qV := by
        rw [Nat.mul_comm qV, Nat.mul_add_div (Nat.mul_pos h10s_pos hden), Nat.div_eq_of_lt hrVd_lt, Nat.add_zero]
      have h2 : (q * (10 ^ s * den) + r * 10 ^ s) / (10 ^ s * den) = q := by
        rw [Nat.mul_comm q, Nat.mul_add_div (Nat.mul_pos h10s_pos hden), Nat.div_eq_of_lt hr10_lt, Nat.add_zero]
      rw [← h1, hqr_eq, h2]
    have hr_cross : rV * den = r * 10 ^ s := by rw [hq_eq] at hqr_eq; omega
    have hru_eq :
        (if rV > 10 ^ s / 2 then true
         else if rV < 10 ^ s / 2 then false
         else if false = true then true
         else qV % 2 == 1) = ru := by
      dsimp only [ru]
      rw [hq_eq]
      by_cases hgt : 2 * r > den
      · have hgtV : rV > 10 ^ s / 2 := by
          have h1 : den * 10 ^ s < (2 * r) * 10 ^ s := Nat.mul_lt_mul_of_pos_right hgt h10s_pos
          have h2 : (2 * r) * 10 ^ s = (2 * rV) * den := by rw [Nat.mul_assoc, ← hr_cross]; ac_rfl
          have h3 : 10 ^ s < 2 * rV := Nat.lt_of_mul_lt_mul_right (a := den) (by rw [Nat.mul_comm (10 ^ s) den, ← h2]; exact h1)
          omega
        simp [hgt, hgtV]
      · by_cases hlt : 2 * r < den
        · have hltV : rV < 10 ^ s / 2 := by
            have h1 : (2 * r) * 10 ^ s < den * 10 ^ s := Nat.mul_lt_mul_of_pos_right hlt h10s_pos
            have h2 : (2 * r) * 10 ^ s = (2 * rV) * den := by rw [Nat.mul_assoc, ← hr_cross]; ac_rfl
            have h3 : 2 * rV < 10 ^ s := Nat.lt_of_mul_lt_mul_right (a := den) (by rw [Nat.mul_comm (10 ^ s) den, ← h2]; exact h1)
            omega
          have hngtV : ¬ (rV > 10 ^ s / 2) := by omega
          have hne : 2 * r ≠ den := by omega
          simp [hgt, hne, hngtV, hltV]
        · have heq2 : 2 * r = den := by omega
          have heqV : rV = 10 ^ s / 2 := by
            have h1 : (2 * rV) * den = 10 ^ s * den := by
              calc (2 * rV) * den = 2 * (rV * den) := Nat.mul_assoc _ _ _
                _ = 2 * (r * 10 ^ s) := by rw [hr_cross]
                _ = (2 * r) * 10 ^ s := (Nat.mul_assoc _ _ _).symm
                _ = den * 10 ^ s := by rw [heq2]
                _ = 10 ^ s * den := Nat.mul_comm _ _
            have h2 : 2 * rV = 10 ^ s := Nat.eq_of_mul_eq_mul_right hden h1
            omega
          have hngtV : ¬ (rV > 10 ^ s / 2) := by omega
          have hnltV : ¬ (rV < 10 ^ s / 2) := by omega
          simp only [heq2, hngtV, hnltV, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and]
          have hgt_f : decide (den > den) = false := by simp
          rw [hgt_f, Bool.false_or]
          cases Nat.mod_two_eq_zero_or_one q with
          | inl h0 => simp [h0]
          | inr h1 => simp [h1]
    change (if (if (if rV > 10 ^ s / 2 then true else if rV < 10 ^ s / 2 then false else if false = true then true else qV % 2 == 1) = true then qV + 1 else qV) == 10 ^ prec
            then (1 :: List.replicate (prec - 1) 0, e0 + 1)
            else (natToDecDigitsFixed prec (if (if rV > 10 ^ s / 2 then true else if rV < 10 ^ s / 2 then false else if false = true then true else qV % 2 == 1) = true then qV + 1 else qV), e0)) = _
    rw [hru_eq, hq_eq]
    have hq'_eq : (if ru = true then q + 1 else q) = q' := by dsimp only [q']; cases ru <;> simp
    rw [hq'_eq]
    change (if q' < 10 ^ prec then decDigitsVal (roundDecimalDigits num den e0 prec).1 = q' ∧ (roundDecimalDigits num den e0 prec).2 = e0
            else (roundDecimalDigits num den e0 prec).1 = 1 :: List.replicate (prec - 1) 0 ∧ _ ∧ (roundDecimalDigits num den e0 prec).2 = e0 + 1) at hbody_rd
    have hq_lt : q < 10 ^ prec := by
      have : V < 10 ^ prec * 10 ^ s := by
        rw [← Nat.pow_add, show prec + s = K + 1 by omega]; exact hV_hi
      rw [← hq_eq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    by_cases hco : q' = 10 ^ prec
    · have hnl : ¬ (q' < 10 ^ prec) := by omega
      simp only [hco, beq_self_eq_true, ↓reduceIte]
      simp only [hnl, ↓reduceIte] at hbody_rd
      exact Prod.ext hbody_rd.1.symm hbody_rd.2.2.symm
    · have hlt' : q' < 10 ^ prec := by
        by_cases hru_b : ru = true <;> simp [q', hru_b] at hco ⊢ <;> omega
      simp only [beq_false_of_ne hco, Bool.false_eq_true, ↓reduceIte]
      simp only [hlt', ↓reduceIte] at hbody_rd
      have hu := natToDecDigitsFixed_unique _ hlt_rd
      rw [hlen_rd, hbody_rd.1] at hu
      exact Prod.ext hu hbody_rd.2.symm

/-- Strict-interval rounding theorem: if `2 * V * 10^(prec - 1)` lies strictly inside
    `((2 * Q' - 1) * 10^K, (2 * Q' + 1) * 10^K)`, then `roundLimbVal V K prec e0 tieForceUp`
    always rounds to `Q'` (with carry-overflow if `Q' = 10^prec`), for ANY `tieForceUp : Bool`. -/
theorem roundLimbVal_of_strict_interval (V K prec Q' : Nat) (e0 : Int) (tieForceUp : Bool)
    (hp : 1 ≤ prec) (hV_hi : V < 10 ^ (K + 1))
    (hQ'_lo : 10 ^ (prec - 1) ≤ Q') (_hQ'_hi : Q' ≤ 10 ^ prec)
    (hlo : (2 * Q' - 1) * 10 ^ K < 2 * V * 10 ^ (prec - 1))
    (hhi : 2 * V * 10 ^ (prec - 1) < (2 * Q' + 1) * 10 ^ K) :
    roundLimbVal V K prec e0 tieForceUp =
      if Q' == 10 ^ prec then (1 :: List.replicate (prec - 1) 0, e0 + 1)
      else (natToDecDigitsFixed prec Q', e0) := by
  have hQ'_pos : 1 ≤ Q' := Nat.le_trans (Nat.pow_pos (by omega)) hQ'_lo
  unfold roundLimbVal
  by_cases hK : K < prec
  · simp only [hK, ↓reduceIte]
    have hpow : 10 ^ (prec - 1) = 10 ^ K * 10 ^ (prec - 1 - K) := by
      rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
    rw [hpow] at hlo hhi
    have hlo' : 2 * Q' - 1 < 2 * (V * 10 ^ (prec - 1 - K)) := by
      have : 2 * V * (10 ^ K * 10 ^ (prec - 1 - K)) = (2 * (V * 10 ^ (prec - 1 - K))) * 10 ^ K := by ac_rfl
      rw [this] at hlo; exact Nat.lt_of_mul_lt_mul_right hlo
    have hhi' : 2 * (V * 10 ^ (prec - 1 - K)) < 2 * Q' + 1 := by
      have : 2 * V * (10 ^ K * 10 ^ (prec - 1 - K)) = (2 * (V * 10 ^ (prec - 1 - K))) * 10 ^ K := by ac_rfl
      rw [this] at hhi; exact Nat.lt_of_mul_lt_mul_right hhi
    have hQ'_eq : Q' = V * 10 ^ (prec - 1 - K) := by omega
    have hQ'_lt : Q' < 10 ^ prec := by
      rw [hQ'_eq]
      have h1 := Nat.mul_lt_mul_of_pos_right hV_hi (Nat.pow_pos (a := 10) (n := prec - 1 - K) (by omega))
      rw [← Nat.pow_add, show K + 1 + (prec - 1 - K) = prec by omega] at h1
      exact h1
    simp only [beq_false_of_ne (Nat.ne_of_lt hQ'_lt), Bool.false_eq_true, ↓reduceIte]
    congr 1
    have h1_len : (natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0).length = prec := by
      simp [natToDecDigitsFixed_length]; omega
    have h1_lt : ∀ d ∈ natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0, d < 10 := by
      intro d hd; simp only [List.mem_append, List.mem_replicate] at hd
      rcases hd with hd | ⟨_, rfl⟩
      · exact natToDecDigitsFixed_lt10 _ _ d hd
      · omega
    have h1_val : decDigitsVal (natToDecDigitsFixed (K + 1) V ++ List.replicate (prec - (K + 1)) 0) = Q' := by
      rw [decDigitsVal_append, List.length_replicate, decDigitsVal_natToDecDigitsFixed _ _ hV_hi]
      have hz : ∀ n, decDigitsVal (List.replicate n 0) = 0 := by
        intro n; induction n with | zero => rfl | succ n ihn => rw [List.replicate_succ, decDigitsVal_cons, ihn]; simp
      rw [hz, Nat.add_zero, hQ'_eq, show prec - (K + 1) = prec - 1 - K by omega]
    have hu := natToDecDigitsFixed_unique _ h1_lt
    rw [h1_len, h1_val] at hu; exact hu.symm
  · simp only [hK, ↓reduceIte]
    let s := K + 1 - prec
    have hs_pos : 1 ≤ s := by omega
    have h10s_pos : 0 < 10 ^ s := Nat.pow_pos (by omega)
    have h10s_even : 10 ^ s = 2 * (10 ^ s / 2) := by
      have : 10 ^ s = 10 ^ (s - 1) * 10 := by
        conv => lhs; rw [show s = (s - 1) + 1 by omega, Nat.pow_succ]
      omega
    have hpow : 10 ^ K = 10 ^ (prec - 1) * 10 ^ s := by
      rw [← Nat.pow_add]; apply congrArg (10 ^ ·); omega
    rw [hpow] at hlo hhi
    have hlo' : (2 * Q' - 1) * 10 ^ s < 2 * V := by
      have : (2 * Q' - 1) * (10 ^ (prec - 1) * 10 ^ s) = ((2 * Q' - 1) * 10 ^ s) * 10 ^ (prec - 1) := by ac_rfl
      rw [this] at hlo; exact Nat.lt_of_mul_lt_mul_right hlo
    have hhi' : 2 * V < (2 * Q' + 1) * 10 ^ s := by
      have : (2 * Q' + 1) * (10 ^ (prec - 1) * 10 ^ s) = ((2 * Q' + 1) * 10 ^ s) * 10 ^ (prec - 1) := by ac_rfl
      rw [this] at hhi; exact Nat.lt_of_mul_lt_mul_right hhi
    let qV := V / 10 ^ s
    let rV := V % 10 ^ s
    have hdmV : V = qV * 10 ^ s + rV := by
      dsimp only [qV, rV]; rw [Nat.mul_comm _ (10 ^ s)]; exact (Nat.div_add_mod _ _).symm
    have hrV_lt : rV < 10 ^ s := Nat.mod_lt _ h10s_pos
    have hq'_eq : (if (if rV > 10 ^ s / 2 then true else if rV < 10 ^ s / 2 then false else if tieForceUp = true then true else qV % 2 == 1) = true then qV + 1 else qV) = Q' := by
      by_cases hge : Q' ≤ qV
      · have hq_eq : qV = Q' := by
          by_cases hgt : Q' < qV
          · have h1 : (2 * Q' + 2) * 10 ^ s ≤ 2 * (qV * 10 ^ s) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul] at h1 hhi'
            omega
          · omega
        have hr_lt : rV < 10 ^ s / 2 := by
          rw [hdmV, hq_eq, Nat.mul_add, ← Nat.mul_assoc] at hhi'
          rw [Nat.add_mul, Nat.one_mul] at hhi'
          omega
        have hngt : ¬ (rV > 10 ^ s / 2) := by omega
        simp [hngt, hr_lt, hq_eq]
      · have hq_eq : qV + 1 = Q' := by
          by_cases hlt : qV + 1 < Q'
          · have h1 : 2 * (qV * 10 ^ s + rV) < (2 * (qV + 1)) * 10 ^ s := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add, Nat.add_mul]; omega
            have h2 : (2 * (qV + 1)) * 10 ^ s ≤ (2 * Q' - 1) * 10 ^ s :=
              Nat.mul_le_mul_right _ (by omega)
            rw [← hdmV] at h1; omega
          · omega
        have hr_gt : rV > 10 ^ s / 2 := by
          rw [hdmV, ← hq_eq] at hlo'
          rw [Nat.mul_add 2 (qV * 10 ^ s) rV, ← Nat.mul_assoc 2 qV (10 ^ s)] at hlo'
          have : (2 * (qV + 1) - 1) * 10 ^ s = (2 * qV) * 10 ^ s + 10 ^ s := by
            rw [show 2 * (qV + 1) - 1 = 2 * qV + 1 by omega, Nat.add_mul, Nat.one_mul]
          rw [this] at hlo'; omega
        simp [hr_gt, hq_eq]
    change (if (if (if rV > 10 ^ s / 2 then true else if rV < 10 ^ s / 2 then false else if tieForceUp = true then true else qV % 2 == 1) = true then qV + 1 else qV) == 10 ^ prec
            then (1 :: List.replicate (prec - 1) 0, e0 + 1)
            else (natToDecDigitsFixed prec (if (if rV > 10 ^ s / 2 then true else if rV < 10 ^ s / 2 then false else if tieForceUp = true then true else qV % 2 == 1) = true then qV + 1 else qV), e0)) = _
    rw [hq'_eq]

/-! ## 2. Exact Midpoint / Power-of-10 Zero-Truncation Theorem for `shrLoop` -/

private theorem pow5_dvd_of_mul_pow2 {a b M : Nat} (h : 5 ^ a ∣ M * 2 ^ b) : 5 ^ a ∣ M := by
  have hcop : Nat.Coprime (5 ^ a) (2 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 5 2)
  exact hcop.dvd_of_dvd_mul_right h

private theorem limbVal_mod_base_ne_zero (ls : List (BitVec 32)) (hlt : LimbsLtBase ls)
    (hne : ls ≠ []) (hlast : ls.getLastD 0#32 ≠ 0#32) : limbVal ls % BASE ≠ 0 := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLastD] at hlast
      have hx_lt : x.toNat < BASE := hlt x (by simp)
      have hx_nz : x.toNat ≠ 0 := fun h => hlast (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [limbVal_singleton, Nat.mod_eq_of_lt hx_lt]; exact hx_nz
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by simp
      have hlast' : (y :: ys).getLastD 0#32 ≠ 0#32 := by simpa [List.getLastD] using hlast
      have hlt' : LimbsLtBase (y :: ys) := fun z hz => hlt z (by simp [hz])
      have hrec := ih hlt' hne' hlast'
      rw [limbVal_cons, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
      exact hrec

private theorem shrLoop_false_unfold_br (rIdx dCap n' aIdx : Nat) (ls : List (BitVec 32)) :
    let nVal := n' + 1
    let sh := min 9 nVal
    let inner := shrInner sh 0#32 ls
    let ls1 := inner.1
    let carry := inner.2
    let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
    let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
    let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
    let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
    shrLoop false rIdx dCap nVal aIdx ls = shrLoop false rIdx dCap (nVal - sh) aIdx1 ls4 := by
  intro nVal sh inner ls1 carry aIdx1 ls2 ls3 ls4
  conv => lhs; unfold shrLoop
  dsimp only [nVal, sh, inner, ls1, carry, aIdx1, ls2, ls3, ls4]
  have haux : ∀ (xs : List (BitVec 32)) (c : BitVec 32),
      shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1))
        (match xs with | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl) | [] => (aIdx, [])).1
        (let p := match xs with | h :: tl => if h == 0#32 then (aIdx + 1, tl) else (aIdx, h :: tl) | [] => (aIdx, [])
         let ls3 := if c != 0#32 then p.2 ++ [c] else p.2
         let sIdx := if false = true then rIdx else p.1
         let zIdx := p.1 + ls3.length
         if zIdx > sIdx + dCap then ls3.take (sIdx + dCap - p.1) else ls3) =
      shrLoop false rIdx dCap (n' + 1 - min 9 (n' + 1))
        (match xs with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx)
        (let ls2 := match xs with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
         let ls3 := if c != 0#32 then ls2 ++ [c] else ls2
         if ls3.length > dCap then ls3.take dCap else ls3) := by
    intro xs c
    cases xs with
    | nil =>
      simp only [Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
    | cons u us =>
      by_cases hu : (u == 0#32) = true <;>
        simp only [hu, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, Nat.add_lt_add_iff_left, Nat.add_sub_cancel_left]
  exact haux (shrInner (min 9 (n' + 1)) 0#32 ls).1 (shrInner (min 9 (n' + 1)) 0#32 ls).2

private theorem shrInner_last_ne_zero_br (sh : Nat) (_hsh1 : 1 ≤ sh) (hsh9 : sh ≤ 9) :
    ∀ (c0 : BitVec 32) (ls : List (BitVec 32)),
      c0.toNat + BASE / 2 ^ sh ≤ BASE →
      LimbsLtBase ls → ls ≠ [] → ls.getLastD 0#32 ≠ 0#32 →
      (shrInner sh c0 ls).2 = 0#32 →
      (shrInner sh c0 ls).1.getLastD 0#32 ≠ 0#32 := by
  intro c0 ls
  induction ls generalizing c0 with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons l tl ih =>
    intro hc0 hlt _ hlast hcout
    have hl_lt : l.toNat < BASE := hlt l (by simp)
    have h2pos : 0 < 2 ^ sh := Nat.pow_pos (by omega)
    have hmul_base : (BASE / 2 ^ sh) * 2 ^ sh = BASE := by
      have hd : 2 ^ sh ∣ BASE := Nat.dvd_trans (Nat.pow_dvd_pow 2 hsh9) (by decide : 2 ^ 9 ∣ BASE)
      exact Nat.div_mul_cancel hd
    have hdiv_le : l.toNat / 2 ^ sh < BASE / 2 ^ sh :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hmul_base]; exact hl_lt)
    have hnew_lt : l.toNat / 2 ^ sh + c0.toNat < BASE := by omega
    have hnew_lt32 : l.toNat / 2 ^ sh + c0.toNat < 2 ^ 32 := Nat.lt_trans hnew_lt (by decide)
    have hrem_eq : l.toNat &&& (2 ^ sh - 1) = l.toNat % 2 ^ sh :=
      Nat.and_two_pow_sub_one_eq_mod l.toNat sh
    have hrem_lt : l.toNat % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ h2pos
    have hk_pos : 0 < BASE / 2 ^ sh := by
      have hle : 2 ^ sh ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hsh9
      have : 2 ^ 9 ≤ BASE := by decide
      exact Nat.div_pos (by omega) h2pos
    have hmul_lt : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < BASE := by
      have := Nat.mul_lt_mul_of_pos_right hrem_lt hk_pos
      rw [Nat.mul_comm] at hmul_base; omega
    have hmul_lt32 : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) < 2 ^ 32 := Nat.lt_trans hmul_lt (by decide)
    cases tl with
    | nil =>
      simp only [List.getLastD] at hlast
      simp only [shrInner] at hcout ⊢
      have hc1_toNat : (BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))).toNat =
          (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) := by
        rw [hrem_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt32]
      have hc1_0 : (l.toNat % 2 ^ sh) * (BASE / 2 ^ sh) = 0 := by
        have := congrArg BitVec.toNat hcout
        rw [hc1_toNat] at this; simpa using this
      have hrem0 : l.toNat % 2 ^ sh = 0 := by
        rcases Nat.mul_eq_zero.mp hc1_0 with h | h
        · exact h
        · omega
      have hl_nz : l.toNat ≠ 0 := fun h => hlast (BitVec.eq_of_toNat_eq (by simpa using h))
      have hdiv_pos : 0 < l.toNat / 2 ^ sh := by
        have hdm := Nat.div_add_mod l.toNat (2 ^ sh)
        rw [hrem0, Nat.add_zero] at hdm
        cases hq : l.toNat / 2 ^ sh with
        | zero => rw [hq, Nat.mul_zero] at hdm; omega
        | succ _ => omega
      intro hz
      have h1 := congrArg BitVec.toNat hz
      simp only [List.getLastD, List.getLast_singleton, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt32] at h1
      omega
    | cons l2 tl' =>
      let c1 := BitVec.ofNat 32 ((l.toNat &&& (2 ^ sh - 1)) * (BASE / 2 ^ sh))
      have hc1_le : c1.toNat + BASE / 2 ^ sh ≤ BASE := by
        have h1 : (l.toNat % 2 ^ sh + 1) * (BASE / 2 ^ sh) ≤ 2 ^ sh * (BASE / 2 ^ sh) :=
          Nat.mul_le_mul_right _ hrem_lt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ sh), hmul_base] at h1
        dsimp only [c1]; rw [hrem_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt32]; omega
      have htl_lt : LimbsLtBase (l2 :: tl') := fun y hy => hlt y (by simp [hy])
      have htl_last : (l2 :: tl').getLastD 0#32 ≠ 0#32 := by simpa [List.getLastD] using hlast
      have hrec := ih c1 hc1_le htl_lt (by simp) htl_last (by simpa [shrInner, c1] using hcout)
      have hne_rec : (shrInner sh c1 (l2 :: tl')).1 ≠ [] := by
        intro hnil; have hlen := shrInner_length sh c1 (l2 :: tl'); rw [hnil] at hlen; simp at hlen
      simp only [shrInner]
      change (BitVec.ofNat 32 (l.toNat / 2 ^ sh + c0.toNat) :: (shrInner sh c1 (l2 :: tl')).1).getLastD 0#32 ≠ 0#32
      have hcons : ∀ (x : BitVec 32) (xs : List (BitVec 32)), xs ≠ [] → (x :: xs).getLastD 0#32 = xs.getLastD 0#32 := by
        intro x xs hne; cases xs with | nil => exact absurd rfl hne | cons _ _ => rfl
      rw [hcons _ _ hne_rec]; exact hrec

/-- If every intermediate step `r ≤ negE2` has exact representation `m_norm * BASE^q9 = N * 2^(84 + negE2 - r)`
    with `N < 10^(prec + 9)`, then `shrLoop false 0 dCap negE2 0 limbs0` incurs zero truncation. -/
theorem shrLoop_exact_of_bounded_dec (dCap prec m_norm negE2_tot : Nat)
    (hdCap : (prec + 8) / 9 + 1 < dCap)
    (hP : ∀ r ≤ negE2_tot, ∃ N q9, N < 10 ^ (prec + 9) ∧ m_norm * BASE ^ q9 = N * 2 ^ (84 + negE2_tot - r)) :
    ∀ (r aIdx : Nat) (ls : List (BitVec 32)),
      r ≤ negE2_tot →
      LimbsLtBase ls →
      (hne : ls ≠ []) →
      0 < (ls.head hne).toNat →
      ls.getLastD 0#32 ≠ 0#32 →
      limbVal ls * 2 ^ (84 + negE2_tot - r) = m_norm * BASE ^ (aIdx + ls.length - 1) →
      let res := shrLoop false 0 dCap r aIdx ls
      let steps := (r + 8) / 9
      let zTot := aIdx + ls.length + steps
      limbVal res.2 * BASE ^ (zTot - (res.1 + res.2.length)) * 2 ^ r = limbVal ls * BASE ^ steps := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro aIdx ls hr_le hlt hne hhead hlast hexact
    cases r with
    | zero =>
      simp only [shrLoop, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      have h0 : 8 / 9 = 0 := by decide
      simp only [h0, Nat.add_zero, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    | succ r' =>
      let nVal := r' + 1
      let sh := min 9 nVal
      have hsh1 : 1 ≤ sh := by omega
      have hsh9 : sh ≤ 9 := Nat.min_le_left 9 nVal
      let inner := shrInner sh 0#32 ls
      let ls1 := inner.1
      let carry := inner.2
      let aIdx1 := match ls1 with | h :: _ => if h == 0#32 then aIdx + 1 else aIdx | [] => aIdx
      let ls2 := match ls1 with | h :: tl => if h == 0#32 then tl else h :: tl | [] => []
      let ls3 := if carry != 0#32 then ls2 ++ [carry] else ls2
      let ls4 := if ls3.length > dCap then ls3.take dCap else ls3
      have hstep := shrStep_nonF_spec dCap sh aIdx ls (by omega) hsh1 hsh9 hlt hne hhead
      rcases hstep with ⟨_, _, _, ⟨hne4, hhd4⟩, _, _, _⟩
      have hin := shrInner_spec sh hsh9 0#32 ls
        (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; exact Nat.div_le_self _ _)
        (by simp) hlt
      have hls1_lt : LimbsLtBase ls1 := hin.1
      have hcarry_lt : carry.toNat < BASE := hin.2.1
      have hin_val : (limbVal ls1 * BASE + carry.toNat) * 2 ^ sh = limbVal ls * BASE := by
        have := hin.2.2.2
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add] at this
        exact this
      have hls1_len : ls1.length = ls.length := shrInner_length sh 0#32 ls
      have hls2_val : limbVal ls2 = limbVal ls1 := by
        dsimp only [ls2]
        cases h1 : ls1 with
        | nil => rfl
        | cons x xs =>
          by_cases hx0 : x == 0#32
          · have hx0' : x = 0#32 := by simpa using hx0
            simp [hx0', limbVal]
          · simp [hx0]
      have hls2_lt : LimbsLtBase ls2 := by
        dsimp only [ls2]
        cases h1 : ls1 with
        | nil => intro y hy; simp at hy
        | cons x xs =>
          by_cases hx0 : x == 0#32
          · simp only [hx0, ↓reduceIte]; exact fun y hy => hls1_lt y (by rw [h1]; simp [hy])
          · simp only [hx0, Bool.false_eq_true, ↓reduceIte]; exact fun y hy => hls1_lt y (by rw [h1]; exact hy)
      have hls3_lt : LimbsLtBase ls3 := by
        dsimp only [ls3]; split
        · intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hls2_lt y hy
          · exact hcarry_lt
        · exact hls2_lt
      have hls3_ne : ls3 ≠ [] := by
        intro hnil
        have h4nil : ls4 = [] := by dsimp only [ls4]; rw [hnil]; simp
        exact hne4 h4nil
      have hls3_hd : 0 < (ls3.head hls3_ne).toNat := by
        obtain ⟨u, us, h3⟩ : ∃ u us, ls3 = u :: us := by
          cases h : ls3 with | nil => exact absurd h hls3_ne | cons a b => exact ⟨a, b, rfl⟩
        have h4_hd : ls4.head hne4 = u := by
          have h4_cons : ∃ us4, ls4 = u :: us4 := by
            dsimp only [ls4]; rw [h3]; split
            · cases dCap with | zero => omega | succ d' => exact ⟨us.take d', rfl⟩
            · exact ⟨us, rfl⟩
          rcases h4_cons with ⟨us4, hus4⟩
          simp [hus4]
        have h3_hd : ls3.head hls3_ne = u := by simp [h3]
        rw [h3_hd, ← h4_hd]; exact hhd4
      have hls3_last : ls3.getLastD 0#32 ≠ 0#32 := by
        dsimp only [ls3]
        by_cases hc : (carry != 0#32) = true
        · simp only [hc, ↓reduceIte]
          have hc_ne : carry ≠ 0#32 := by simpa using hc
          have hsnoc : ∀ (xs : List (BitVec 32)) (x : BitVec 32), (xs ++ [x]).getLastD 0#32 = x := by
            intro xs x; induction xs with | nil => rfl | cons a as iha =>
              cases as with | nil => rfl | cons b bs => exact iha
          rw [hsnoc]; exact hc_ne
        · have hc_f : (carry != 0#32) = false := by cases h : (carry != 0#32) <;> simp [h] at hc ⊢
          simp only [hc_f, Bool.false_eq_true, ↓reduceIte]
          have hc0 : carry = 0#32 := by simpa using hc_f
          have hlast1 : ls1.getLastD 0#32 ≠ 0#32 :=
            shrInner_last_ne_zero_br sh hsh1 hsh9 0#32 ls
              (by simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; exact Nat.div_le_self _ _)
              hlt hne hlast hc0
          dsimp only [ls2]
          cases h1 : ls1 with
          | nil => rw [h1] at hlast1; simp [List.getLastD] at hlast1
          | cons x xs =>
            by_cases hx0 : x == 0#32
            · simp only [hx0, ↓reduceIte]
              have hx0' : x = 0#32 := by simpa using hx0
              cases xs with
              | nil => rw [h1, hx0'] at hlast1; simp [List.getLastD] at hlast1
              | cons y ys => rw [h1] at hlast1; simpa [List.getLastD] using hlast1
            · simp only [hx0, Bool.false_eq_true, ↓reduceIte]; rw [h1] at hlast1; exact hlast1
      have hls2_len : aIdx1 + ls2.length = aIdx + ls.length := by
        have hlen_pos : 0 < ls.length := by
          cases ls with | nil => exact absurd rfl hne | cons _ _ => simp
        dsimp only [aIdx1, ls2]
        cases h1 : ls1 with
        | nil => rw [h1] at hls1_len; simp at hls1_len; omega
        | cons x xs =>
          rw [h1] at hls1_len; simp at hls1_len
          by_cases hx0 : (x == 0#32) = true
          · simp only [hx0, ↓reduceIte]; omega
          · have hx0_f : (x == 0#32) = false := by cases h : (x == 0#32) <;> simp [h] at hx0 ⊢
            simp only [hx0_f, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      have hls3_exact : limbVal ls3 * 2 ^ (84 + negE2_tot - (nVal - sh)) =
          m_norm * BASE ^ (aIdx1 + ls3.length - 1) := by
        have hexp_eq : 84 + negE2_tot - (nVal - sh) = (84 + negE2_tot - nVal) + sh := by omega
        have hls3_step : limbVal ls3 * 2 ^ sh = limbVal ls * BASE ^ (aIdx1 + ls3.length - (aIdx + ls.length)) := by
          by_cases hc : (carry != 0#32) = true
          · have hls3_eq : ls3 = ls2 ++ [carry] := by simp [ls3, hc]
            rw [hls3_eq, List.length_append, List.length_singleton, limbVal_snoc, hls2_val]
            rw [show aIdx1 + (ls2.length + 1) - (aIdx + ls.length) = 1 by omega, Nat.pow_one]
            exact hin_val
          · have hls3_eq : ls3 = ls2 := by simp [ls3, hc]
            have hc0 : carry = 0#32 := by simpa using hc
            rw [hls3_eq, hls2_val, show aIdx1 + ls2.length - (aIdx + ls.length) = 0 by omega, Nat.pow_zero, Nat.mul_one]
            have h1 : (limbVal ls1 * BASE) * 2 ^ sh = limbVal ls * BASE := by
              simpa [hc0] using hin_val
            have h2 : (limbVal ls1 * 2 ^ sh) * BASE = limbVal ls * BASE := by
              calc (limbVal ls1 * 2 ^ sh) * BASE = (limbVal ls1 * BASE) * 2 ^ sh := by ac_rfl
                _ = limbVal ls * BASE := h1
            exact Nat.eq_of_mul_eq_mul_right base_pos h2
        have hlen_ge : aIdx + ls.length ≤ aIdx1 + ls3.length := by
          by_cases hc : (carry != 0#32) = true
          · have hls3_eq : ls3 = ls2 ++ [carry] := by simp [ls3, hc]
            rw [hls3_eq, List.length_append, List.length_singleton]; omega
          · have hls3_eq : ls3 = ls2 := by simp [ls3, hc]
            rw [hls3_eq]; omega
        have hlen_pos : 1 ≤ aIdx + ls.length := by cases ls with | nil => exact absurd rfl hne | cons _ _ => simp; omega
        calc limbVal ls3 * 2 ^ (84 + negE2_tot - (nVal - sh))
            = (limbVal ls3 * 2 ^ sh) * 2 ^ (84 + negE2_tot - nVal) := by rw [hexp_eq, Nat.pow_add]; ac_rfl
          _ = (limbVal ls * BASE ^ (aIdx1 + ls3.length - (aIdx + ls.length))) * 2 ^ (84 + negE2_tot - nVal) := by rw [hls3_step]
          _ = (limbVal ls * 2 ^ (84 + negE2_tot - nVal)) * BASE ^ (aIdx1 + ls3.length - (aIdx + ls.length)) := by ac_rfl
          _ = (m_norm * BASE ^ (aIdx + ls.length - 1)) * BASE ^ (aIdx1 + ls3.length - (aIdx + ls.length)) := by rw [hexact]
          _ = m_norm * BASE ^ (aIdx1 + ls3.length - 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_add]; apply congrArg (m_norm * BASE ^ ·); omega
      have hnotTrunc : ¬ (ls3.length > dCap) := by
        obtain ⟨N, q9, hN_lt, hN_eq⟩ := hP (nVal - sh) (by omega)
        let F3 := aIdx1 + ls3.length - 1
        have hcross : limbVal ls3 * BASE ^ q9 = N * BASE ^ F3 := by
          have h1 : limbVal ls3 * BASE ^ q9 * 2 ^ (84 + negE2_tot - (nVal - sh)) =
              N * BASE ^ F3 * 2 ^ (84 + negE2_tot - (nVal - sh)) := by
            calc limbVal ls3 * BASE ^ q9 * 2 ^ (84 + negE2_tot - (nVal - sh))
                = (limbVal ls3 * 2 ^ (84 + negE2_tot - (nVal - sh))) * BASE ^ q9 := by ac_rfl
              _ = (m_norm * BASE ^ F3) * BASE ^ q9 := by rw [hls3_exact]
              _ = (m_norm * BASE ^ q9) * BASE ^ F3 := by ac_rfl
              _ = (N * 2 ^ (84 + negE2_tot - (nVal - sh))) * BASE ^ F3 := by rw [hN_eq]
              _ = N * BASE ^ F3 * 2 ^ (84 + negE2_tot - (nVal - sh)) := by ac_rfl
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
        have hF3_le : F3 ≤ q9 := by
          by_cases hle : F3 ≤ q9
          · exact hle
          · have hsplit : BASE ^ F3 = BASE ^ q9 * BASE ^ (F3 - q9) := by
              rw [← Nat.pow_add]; apply congrArg (BASE ^ ·); omega
            rw [hsplit] at hcross
            have hdiv : limbVal ls3 = N * BASE ^ (F3 - q9) := by
              have : limbVal ls3 * BASE ^ q9 = (N * BASE ^ (F3 - q9)) * BASE ^ q9 := by
                rw [hcross]; ac_rfl
              exact Nat.eq_of_mul_eq_mul_right (base_pow_pos q9) this
            have hmod0 : limbVal ls3 % BASE = 0 := by
              rw [hdiv, show F3 - q9 = (F3 - q9 - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
            exact absurd hmod0 (limbVal_mod_base_ne_zero ls3 hls3_lt hls3_ne hls3_last)
        have hV3_lt : limbVal ls3 < 10 ^ (prec + 9) := by
          have hsplit : BASE ^ q9 = BASE ^ F3 * BASE ^ (q9 - F3) := by
            rw [← Nat.pow_add]; apply congrArg (BASE ^ ·); omega
          rw [hsplit] at hcross
          have hdiv : limbVal ls3 * BASE ^ (q9 - F3) = N := by
            have : (limbVal ls3 * BASE ^ (q9 - F3)) * BASE ^ F3 = N * BASE ^ F3 := by
              rw [← hcross]; ac_rfl
            exact Nat.eq_of_mul_eq_mul_right (base_pow_pos F3) this
          have hle1 : limbVal ls3 ≤ limbVal ls3 * BASE ^ (q9 - F3) :=
            Nat.le_mul_of_pos_right _ (base_pow_pos _)
          omega
        have hV3_ge : 10 ^ (9 * (ls3.length - 1)) ≤ limbVal ls3 := by
          obtain ⟨u, us, h3⟩ : ∃ u us, ls3 = u :: us := by
            cases h : ls3 with | nil => exact absurd h hls3_ne | cons a b => exact ⟨a, b, rfl⟩
          have hu_pos : 1 ≤ u.toNat := by
            have : ls3.head hls3_ne = u := by simp [h3]
            rw [← this]; exact hls3_hd
          have hge := limbVal_ge_head u us
          have h1 : BASE ^ us.length ≤ u.toNat * BASE ^ us.length := Nat.le_mul_of_pos_left _ hu_pos
          have hpow : 10 ^ (9 * us.length) = BASE ^ us.length := by rw [Nat.pow_mul]; rfl
          rw [h3, List.length_cons, Nat.add_sub_cancel]
          omega
        have hlen_lt : 9 * (ls3.length - 1) < prec + 9 := by
          by_cases hlt' : 9 * (ls3.length - 1) < prec + 9
          · exact hlt'
          · have : 10 ^ (prec + 9) ≤ 10 ^ (9 * (ls3.length - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        omega
      have hls4_eq : ls4 = ls3 := by simp [ls4, hnotTrunc]
      have hloop_eq : shrLoop false 0 dCap nVal aIdx ls = shrLoop false 0 dCap (nVal - sh) aIdx1 ls4 :=
        shrLoop_false_unfold_br 0 dCap r' aIdx ls
      rw [hloop_eq, hls4_eq]
      have hrec := ih (nVal - sh) (by omega) aIdx1 ls3 (by omega) hls3_lt hls3_ne hls3_hd hls3_last hls3_exact
      let res := shrLoop false 0 dCap (nVal - sh) aIdx1 ls3
      let steps := (nVal + 8) / 9
      let steps_rem := (nVal - sh + 8) / 9
      have hsteps_eq : steps = steps_rem + 1 := by dsimp only [steps, steps_rem, nVal, sh]; omega
      let extra1 := if (carry != 0#32) = true then 0 else 1
      have ha_step_len : aIdx1 + ls3.length + extra1 = aIdx + ls.length + 1 := by
        by_cases hc : (carry != 0#32) = true
        · have hls3_eq : ls3 = ls2 ++ [carry] := by simp [ls3, hc]
          have he1 : extra1 = 0 := by simp [extra1, hc]
          rw [hls3_eq, he1, List.length_append, List.length_singleton]; omega
        · have hls3_eq : ls3 = ls2 := by simp [ls3, hc]
          have he1 : extra1 = 1 := by simp [extra1, hc]
          rw [hls3_eq, he1]; omega
      have hrem_spec := shrLoop_nonF_spec 0 dCap (by omega) (nVal - sh) aIdx1 ls3 hls3_lt hls3_ne hls3_hd
      have hE_rem_le : res.1 + res.2.length ≤ aIdx1 + ls3.length + steps_rem := hrem_spec.2.1
      have hE_eq : aIdx + ls.length + steps - (res.1 + res.2.length) =
          (aIdx1 + ls3.length + steps_rem - (res.1 + res.2.length)) + extra1 := by omega
      have hls3_val_eq : limbVal ls3 * BASE ^ extra1 * 2 ^ sh = limbVal ls * BASE := by
        by_cases hc : (carry != 0#32) = true
        · have hls3_eq : ls3 = ls2 ++ [carry] := by simp [ls3, hc]
          have he1 : extra1 = 0 := by simp [extra1, hc]
          rw [hls3_eq, he1, Nat.pow_zero, Nat.mul_one, limbVal_snoc, hls2_val]; exact hin_val
        · have hls3_eq : ls3 = ls2 := by simp [ls3, hc]
          have he1 : extra1 = 1 := by simp [extra1, hc]
          have hc0 : carry = 0#32 := by simpa using hc
          rw [hls3_eq, he1, Nat.pow_one, hls2_val]; simpa [hc0] using hin_val
      have hpow2 : 2 ^ nVal = 2 ^ (nVal - sh) * 2 ^ sh := by
        rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      have hpowB : BASE ^ steps = BASE ^ steps_rem * BASE := by rw [hsteps_eq, Nat.pow_succ]
      change limbVal res.2 * BASE ^ (aIdx + ls.length + steps - (res.1 + res.2.length)) * 2 ^ nVal =
          limbVal ls * BASE ^ steps
      calc limbVal res.2 * BASE ^ (aIdx + ls.length + steps - (res.1 + res.2.length)) * 2 ^ nVal
          = (limbVal res.2 * BASE ^ (aIdx1 + ls3.length + steps_rem - (res.1 + res.2.length)) * 2 ^ (nVal - sh)) *
              (BASE ^ extra1 * 2 ^ sh) := by rw [hE_eq, Nat.pow_add, hpow2]; ac_rfl
        _ = (limbVal ls3 * BASE ^ steps_rem) * (BASE ^ extra1 * 2 ^ sh) := by rw [hrec]
        _ = (limbVal ls3 * BASE ^ extra1 * 2 ^ sh) * BASE ^ steps_rem := by ac_rfl
        _ = (limbVal ls * BASE) * BASE ^ steps_rem := by rw [hls3_val_eq]
        _ = limbVal ls * BASE ^ steps := by rw [hpowB]; ac_rfl

/-- Construct the bounded-decimal representation `hP` for any exact half-decimal
    `m_norm * 2^(-negE2 - 84) = (M / 2) * 10^t` with `5 * M < 10^(prec + 1)`. -/
theorem exact_half_dec_bounded (m_norm negE2 prec M : Nat) (t : Int)
    (hm_lt : m_norm < 2 ^ 113)
    (h5M : 5 * M < 10 ^ (prec + 1))
    (heq : (if t ≥ 0 then m_norm else m_norm * 5 ^ (-t).toNat) * (if t ≥ 0 then 1 else 2 ^ ((-t).toNat + 1)) =
           (if t ≥ 0 then M * 5 ^ t.toNat * 2 ^ (t.toNat + 83 + negE2) else M * 2 ^ (84 + negE2))) :
    ∀ r ≤ negE2, ∃ N q9, N < 10 ^ (prec + 9) ∧ m_norm * BASE ^ q9 = N * 2 ^ (84 + negE2 - r) := by
  intro r hr
  by_cases ht : t ≥ 0
  · simp only [ht, ↓reduceIte, Nat.mul_one] at heq
    by_cases htr : 1 ≤ t.toNat + r
    · have heq2 : m_norm = (M * 5 ^ t.toNat * 2 ^ (t.toNat + r - 1)) * 2 ^ (84 + negE2 - r) := by
        rw [heq]
        conv => rhs; rw [Nat.mul_assoc (M * 5 ^ t.toNat), ← Nat.pow_add]
        apply congrArg (M * 5 ^ t.toNat * 2 ^ ·); omega
      refine ⟨M * 5 ^ t.toNat * 2 ^ (t.toNat + r - 1), 0, ?_, ?_⟩
      · have hlt29 : M * 5 ^ t.toNat * 2 ^ (t.toNat + r - 1) < 2 ^ 29 := by
          have h1 : 2 ^ 84 ≤ 2 ^ (84 + negE2 - r) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ 113 = 2 ^ 29 * 2 ^ 84 := by rw [← Nat.pow_add]
          have h3 : (M * 5 ^ t.toNat * 2 ^ (t.toNat + r - 1)) * 2 ^ 84 ≤ m_norm := by
            rw [heq2]; exact Nat.mul_le_mul_left _ h1
          have h4 : (M * 5 ^ t.toNat * 2 ^ (t.toNat + r - 1)) * 2 ^ 84 < 2 ^ 29 * 2 ^ 84 :=
            Nat.lt_of_le_of_lt h3 (h2 ▸ hm_lt)
          exact Nat.lt_of_mul_lt_mul_right h4
        have h29 : 2 ^ 29 < 10 ^ 9 := by decide
        have h9 : 10 ^ 9 ≤ 10 ^ (prec + 9) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 9 prec)
        exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt29 h29) h9
      · rw [Nat.pow_zero, Nat.mul_one]; exact heq2
    · have ht0 : t.toNat = 0 := by omega
      have hr0 : r = 0 := by omega
      refine ⟨5 * M * 10 ^ 8, 1, ?_, ?_⟩
      · have h1 := Nat.mul_lt_mul_of_pos_right h5M (Nat.pow_pos (a := 10) (n := 8) (by omega))
        rw [← Nat.pow_add] at h1; exact h1
      · rw [ht0, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at heq
        rw [hr0, Nat.sub_zero, Nat.pow_one, heq]
        have hB : BASE = (5 * 10 ^ 8) * 2 := rfl
        rw [hB, show 84 + negE2 = (83 + negE2) + 1 by omega, Nat.pow_succ]
        calc M * 2 ^ (83 + negE2) * (5 * 10 ^ 8 * 2)
            = (M * (5 * 10 ^ 8)) * (2 ^ (83 + negE2) * 2) := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (83 + negE2)), Nat.mul_assoc (5 * 10 ^ 8),
                    Nat.mul_comm 2 (2 ^ (83 + negE2)), ← Nat.mul_assoc]
          _ = 5 * M * 10 ^ 8 * (2 ^ (83 + negE2) * 2) := by
                rw [Nat.mul_comm M (5 * 10 ^ 8), Nat.mul_assoc 5 (10 ^ 8) M,
                    Nat.mul_comm (10 ^ 8) M, ← Nat.mul_assoc 5 M (10 ^ 8)]
  · simp only [ht, ↓reduceIte] at heq
    let u := (-t).toNat
    have hu_pos : 1 ≤ u := by omega
    have h5dvd : 5 ^ u ∣ M := by
      have : 5 ^ u ∣ M * 2 ^ (84 + negE2) :=
        ⟨m_norm * 2 ^ (u + 1), by
          rw [← heq, Nat.mul_comm m_norm (5 ^ u), Nat.mul_assoc (5 ^ u)]⟩
      exact pow5_dvd_of_mul_pow2 this
    rcases h5dvd with ⟨M', hM'⟩
    have hm_rel : m_norm * 2 ^ (u + 1) = M' * 2 ^ (84 + negE2) := by
      have h1 : (m_norm * 2 ^ (u + 1)) * 5 ^ u = (M' * 2 ^ (84 + negE2)) * 5 ^ u := by
        calc (m_norm * 2 ^ (u + 1)) * 5 ^ u = m_norm * 5 ^ u * 2 ^ (u + 1) := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (u + 1)), ← Nat.mul_assoc]
          _ = M * 2 ^ (84 + negE2) := heq
          _ = (5 ^ u * M') * 2 ^ (84 + negE2) := by rw [hM']
          _ = (M' * 2 ^ (84 + negE2)) * 5 ^ u := by
                rw [Nat.mul_comm (5 ^ u) M', Nat.mul_assoc, Nat.mul_comm (5 ^ u), ← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
    by_cases hru : u + 1 ≤ r
    · have heq2 : m_norm = (M' * 2 ^ (r - (u + 1))) * 2 ^ (84 + negE2 - r) := by
        have h1 : m_norm * 2 ^ (u + 1) = (M' * 2 ^ (r - (u + 1)) * 2 ^ (84 + negE2 - r)) * 2 ^ (u + 1) := by
          rw [hm_rel]
          conv => rhs; rw [Nat.mul_assoc M', Nat.mul_assoc M', ← Nat.pow_add, ← Nat.pow_add]
          apply congrArg (M' * 2 ^ ·); omega
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h1
      refine ⟨M' * 2 ^ (r - (u + 1)), 0, ?_, ?_⟩
      · have hlt29 : M' * 2 ^ (r - (u + 1)) < 2 ^ 29 := by
          have h1 : 2 ^ 84 ≤ 2 ^ (84 + negE2 - r) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ 113 = 2 ^ 29 * 2 ^ 84 := by rw [← Nat.pow_add]
          have h3 : (M' * 2 ^ (r - (u + 1))) * 2 ^ 84 ≤ m_norm := by
            rw [heq2]; exact Nat.mul_le_mul_left _ h1
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h3 (h2 ▸ hm_lt))
        have h29 : 2 ^ 29 < 10 ^ 9 := by decide
        have h9 : 10 ^ 9 ≤ 10 ^ (prec + 9) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 9 prec)
        exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt29 h29) h9
      · rw [Nat.pow_zero, Nat.mul_one]; exact heq2
    · let k' := u + 1 - r
      let q9 := (k' + 8) / 9
      let pad := 9 * q9 - k'
      refine ⟨M' * 5 ^ k' * 10 ^ pad, q9, ?_, ?_⟩
      · have h5le : 5 ^ k' ≤ 5 ^ (u + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hM5 : M' * 5 ^ k' < 10 ^ (prec + 1) := by
          have h1 : M' * 5 ^ k' ≤ M' * 5 ^ (u + 1) := Nat.mul_le_mul_left M' h5le
          have h2 : M' * 5 ^ (u + 1) = 5 * M := by
            rw [hM', Nat.pow_succ, Nat.mul_comm M' (5 ^ u * 5), Nat.mul_comm (5 ^ u) 5,
                Nat.mul_assoc 5 (5 ^ u) M']
          exact Nat.lt_of_le_of_lt (h2 ▸ h1) h5M
        have hpad_le : 10 ^ pad ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 := Nat.mul_lt_mul_of_pos_right hM5 (Nat.pow_pos (a := 10) (n := 8) (by omega))
        have h2 := Nat.mul_le_mul_left (M' * 5 ^ k') hpad_le
        rw [← Nat.pow_add, Nat.add_assoc prec 1 8] at h1
        exact Nat.lt_of_le_of_lt h2 h1
      · have hBq : BASE ^ q9 = 10 ^ (k' + pad) := by
          have : BASE ^ q9 = 10 ^ (9 * q9) := by rw [Nat.pow_mul]; rfl
          rw [this]; apply congrArg (10 ^ ·); omega
        have hmul_r : (m_norm * BASE ^ q9) * 2 ^ r = (M' * 5 ^ k' * 10 ^ pad * 2 ^ (84 + negE2 - r)) * 2 ^ r := by
          rw [hBq, Nat.pow_add, show 10 ^ k' = 2 ^ k' * 5 ^ k' by rw [← Nat.mul_pow]]
          have hk'r : 2 ^ k' * 2 ^ r = 2 ^ (u + 1) := by rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
          have h84r : 2 ^ (84 + negE2 - r) * 2 ^ r = 2 ^ (84 + negE2) := by
            rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
          calc m_norm * (2 ^ k' * 5 ^ k' * 10 ^ pad) * 2 ^ r
              = (m_norm * 2 ^ k') * (5 ^ k' * 10 ^ pad) * 2 ^ r := by
                  rw [Nat.mul_assoc (2 ^ k') (5 ^ k') (10 ^ pad), ← Nat.mul_assoc m_norm (2 ^ k')]
            _ = (m_norm * (2 ^ k' * 2 ^ r)) * 5 ^ k' * 10 ^ pad := by
                  rw [Nat.mul_assoc (m_norm * 2 ^ k'), Nat.mul_comm (5 ^ k' * 10 ^ pad) (2 ^ r),
                      ← Nat.mul_assoc (m_norm * 2 ^ k') (2 ^ r), Nat.mul_assoc m_norm (2 ^ k') (2 ^ r),
                      ← Nat.mul_assoc (m_norm * (2 ^ k' * 2 ^ r)) (5 ^ k') (10 ^ pad)]
            _ = (m_norm * 2 ^ (u + 1)) * 5 ^ k' * 10 ^ pad := by rw [hk'r]
            _ = (M' * 2 ^ (84 + negE2)) * 5 ^ k' * 10 ^ pad := by rw [hm_rel]
            _ = M' * 5 ^ k' * 10 ^ pad * 2 ^ (84 + negE2) := by
                  rw [Nat.mul_assoc M' (2 ^ (84 + negE2)) (5 ^ k'), Nat.mul_comm (2 ^ (84 + negE2)) (5 ^ k'),
                      ← Nat.mul_assoc M' (5 ^ k') (2 ^ (84 + negE2)),
                      Nat.mul_assoc (M' * 5 ^ k') (2 ^ (84 + negE2)) (10 ^ pad),
                      Nat.mul_comm (2 ^ (84 + negE2)) (10 ^ pad),
                      ← Nat.mul_assoc (M' * 5 ^ k') (10 ^ pad) (2 ^ (84 + negE2))]
            _ = M' * 5 ^ k' * 10 ^ pad * 2 ^ (84 + negE2 - r) * 2 ^ r := by
                  rw [← h84r, ← Nat.mul_assoc (M' * 5 ^ k' * 10 ^ pad)]
        exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hmul_r

/-- Exact midpoint-separation condition for `y : BitVec 128` at precision `prec` (`1 ≤ prec ≤ 36`):
    holds automatically for special values, `±0`, `e2_2 ≥ 0`, exact midpoints/powers of 10,
    and all widened `binary32`/`binary64` values. -/
@[expose] def F128MidpointSep (y : BitVec 128) (prec : Nat) : Prop :=
  let rawExp := (f128Exp y).toNat
  let rawSig := (f128Mant y).toNat
  let (m_raw, e_raw) :=
    if rawExp == 0 then (rawSig, (1 - 16383 - Int.ofNat 112 : Int))
    else (2 ^ 112 + rawSig, Int.ofNat rawExp - 16383 - Int.ofNat 112)
  let (num, den, _) := normalizeDecimal m_raw e_raw
  let yAbs := f128Abs y
  let (y1, e2_0) := f128FrexpNonneg yAbs
  let y2 := f128AddSpecFn y1 y1
  let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
  let e2_2 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_1 - 28 else e2_1
  let steps := ((-e2_2).toNat + 8) / 9
  let scale := BASE ^ ((prec + 45) / 9)
  f128Exp y ≠ 0x7fff#15 → f128IsZero y = false → e2_2 < 0 →
    (num > den → steps * num < (num - den) * scale) ∧
    (let r := (num * 10 ^ (prec - 1)) % den
     2 * r > den → 2 * steps * num * 10 ^ (prec - 1) < (2 * r - den) * scale)

end

end VerifiedLibraries.Musl.Pure.FmtFp
