/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.F128

/-!
# Pure Arithmetic for IEEE-754 `binary128` Division (`VerifiedLibraries.Musl.Proofs.F128.DivPure`)

Private pure-arithmetic helper module for `VerifiedLibraries.Musl.Proofs.F128.Div`:
- 5-step 64-bit Newton-Raphson reciprocal convergence (`divNr64_bounds`),
- 128-bit refinement and quotient accuracy (`div_r2Sub_bounds`, `divRawQ_bounds`, `divCore_bounds`),
- Limb-level 4×2, 4×4, and 128-bit remainder algebra matching `compiler_rt` `__divtf3`,
- Subnormal 128-bit normalization and unified equivalence with `f128Div` on all non-underflow inputs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128.DivPure

open AsmCore VerifiedLibraries.Musl.Pure

/-! ## 1. Newton-Raphson Reciprocal & Quotient Accuracy -/

public section

/-- One 64-bit Newton-Raphson reciprocal step: `r' = (r * (2^64 - (r * x0) / 2^64)) / 2^63 mod 2^64`. -/
@[expose] def divNr64Step (x0 r : Nat) : Nat :=
  let p := (r * x0) / 2 ^ 64
  let negP := (2 ^ 64 - p) % 2 ^ 64
  ((r * negP) / 2 ^ 63) % 2 ^ 64

/-- Five 64-bit Newton-Raphson iterations from the minimax seed `0x7504f333f9de6484 - x0`, minus 1. -/
@[expose] def divNr64 (x0 : Nat) : Nat :=
  let r0 := (0x7504f333f9de6484 + 2 ^ 64 - x0) % 2 ^ 64
  let r1 := divNr64Step x0 r0
  let r2 := divNr64Step x0 r1
  let r3 := divNr64Step x0 r2
  let r4 := divNr64Step x0 r3
  let r5 := divNr64Step x0 r4
  (r5 + 2 ^ 64 - 1) % 2 ^ 64

/-- 128-bit reciprocal refinement and truncated 4×4 quotient `rawQ` from normalized significands. -/
@[expose] def divRawQ (sigA sigB : Nat) : Nat :=
  let x0 := (sigB <<< 15) / 2 ^ 64
  let r1 := divNr64 x0
  let br1Hi := ((sigB <<< 15) * r1) / 2 ^ 64
  let corr := (2 ^ 128 - br1Hi % 2 ^ 128) % 2 ^ 128
  let r2 := (corr * r1) / 2 ^ 64
  let r2Sub := (r2 + 2 ^ 128 - 2) % 2 ^ 128
  let aSc := sigA <<< 2
  let a0 := aSc % 2 ^ 32
  let r0 := r2Sub % 2 ^ 32
  (aSc * r2Sub - a0 * r0) / 2 ^ 128

/-- Normalized `(quotient, residual, expS)` after the `rawQ ≥ 2^113` normalization branch. -/
@[expose] def divCore (sigA sigB : Nat) (eDiff : Int) : Nat × Nat × Int :=
  let rawQ := divRawQ sigA sigB
  (if 2 ^ 113 ≤ rawQ then rawQ / 2 else rawQ,
   if 2 ^ 113 ≤ rawQ then sigA * 2 ^ 112 - (rawQ / 2) * sigB else sigA * 2 ^ 113 - rawQ * sigB,
   if 2 ^ 113 ≤ rawQ then eDiff else eDiff - 1)

end

private theorem div_nr64_step_exact_id (x0 r : Nat)
    (hp_lt : (r * x0) / 2 ^ 64 < 2 ^ 64)
    (hp_pos : 0 < (r * x0) / 2 ^ 64) :
    let p := (r * x0) / 2 ^ 64
    let negP := 2 ^ 64 - p
    let fFull := (r * negP) / 2 ^ 63
    let e : Int := (2 ^ 127 : Int) - ((r * x0 : Nat) : Int)
    let e' : Int := (2 ^ 127 : Int) - ((fFull * x0 : Nat) : Int)
    let u : Nat := (r * x0) % 2 ^ 64
    let v : Nat := (r * negP) % 2 ^ 63
    (2 ^ 127 : Int) * e' = e * e - ((r * x0 : Nat) : Int) * (u : Int) +
      (2 ^ 64 : Int) * (x0 : Int) * (v : Int) := by
  intro p negP fFull e e' u v
  have hp_div : 2 ^ 64 * p + u = r * x0 := Nat.div_add_mod (r * x0) (2 ^ 64)
  have hf_div : 2 ^ 63 * fFull + v = r * negP := Nat.div_add_mod (r * negP) (2 ^ 63)
  have hnegP_sub : p + negP = 2 ^ 64 := by dsimp only [negP]; omega
  dsimp only [p, u, fFull, v, negP, e, e'] at hp_div hf_div hnegP_sub ⊢
  generalize (r * x0) / 2 ^ 64 = p0 at hp_lt hp_pos hp_div hnegP_sub hf_div ⊢
  generalize (r * x0) % 2 ^ 64 = u0 at hp_div ⊢
  generalize (r * (2 ^ 64 - p0)) / 2 ^ 63 = f0 at hf_div ⊢
  generalize (r * (2 ^ 64 - p0)) % 2 ^ 63 = v0 at hf_div ⊢
  generalize 2 ^ 64 - p0 = np at hf_div hnegP_sub
  have hp_int : (2 ^ 64 : Int) * (p0 : Int) + (u0 : Int) = (r : Int) * (x0 : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hp_div
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] at h
    exact h
  have hf_int : (2 ^ 63 : Int) * (f0 : Int) + (v0 : Int) = (r : Int) * (np : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hf_div
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] at h
    exact h
  have hnp_int : (p0 : Int) + (np : Int) = 2 ^ 64 := by
    have h := congrArg (fun n : Nat => (n : Int)) hnegP_sub
    simp only [Int.natCast_add, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl] at h
    exact h
  simp only [Int.natCast_mul]
  grind

private theorem div_nr64_step_contract {x0 r : Nat} {E : Int}
    (hx0_lo : 2 ^ 63 + 3 ≤ x0) (hx0_hi : x0 < 2 ^ 64)
    (_hr_lt : r < 2 ^ 64)
    (hE_lo : 0 ≤ E) (hE_hi : E ≤ 2 ^ 124)
    (he_lo : -E ≤ (2 ^ 127 : Int) - ((r * x0 : Nat) : Int))
    (he_hi : (2 ^ 127 : Int) - ((r * x0 : Nat) : Int) ≤ E) :
    let r' := divNr64Step x0 r
    r' < 2 ^ 64 ∧
    -(3 * 2 ^ 63 : Int) ≤ (2 ^ 127 : Int) - ((r' * x0 : Nat) : Int) ∧
    (2 ^ 127 : Int) - ((r' * x0 : Nat) : Int) ≤ (E * E) / 2 ^ 127 + 2 ^ 64 := by
  intro r'
  have hrx_lo : (2 ^ 127 : Int) - 2 ^ 124 ≤ ((r * x0 : Nat) : Int) := by omega
  have hrx_hi : ((r * x0 : Nat) : Int) ≤ (2 ^ 127 : Int) + 2 ^ 124 := by omega
  have hp_pos : 0 < (r * x0) / 2 ^ 64 := Nat.div_pos (by omega) (by decide)
  have hp_lt : (r * x0) / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have hid := div_nr64_step_exact_id x0 r hp_lt hp_pos
  dsimp only at hid
  have hu_lt : (r * x0) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hv_lt : (r * (2 ^ 64 - (r * x0) / 2 ^ 64)) % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hnegP_mod : (2 ^ 64 - (r * x0) / 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - (r * x0) / 2 ^ 64 :=
    Nat.mod_eq_of_lt (by generalize (r * x0) / 2 ^ 64 = p0 at hp_pos hp_lt ⊢; omega)
  generalize hf_def : (r * (2 ^ 64 - (r * x0) / 2 ^ 64)) / 2 ^ 63 = fFull at hid
  generalize (r * x0) % 2 ^ 64 = u at hid hu_lt
  generalize (r * (2 ^ 64 - (r * x0) / 2 ^ 64)) % 2 ^ 63 = v at hid hv_lt
  let e : Int := (2 ^ 127 : Int) - ((r * x0 : Nat) : Int)
  let e' : Int := (2 ^ 127 : Int) - ((fFull * x0 : Nat) : Int)
  have he2_le : e * e ≤ E * E := by
    by_cases h0 : 0 ≤ e
    · exact Int.mul_le_mul he_hi he_hi h0 hE_lo
    · rw [← Int.neg_mul_neg]; exact Int.mul_le_mul (by omega) (by omega) (by omega) hE_lo
  have he2_nn : 0 ≤ e * e := by
    by_cases h0 : 0 ≤ e
    · exact Int.mul_nonneg h0 h0
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have hru_lt : ((r * x0 : Nat) : Int) * (u : Int) ≤ ((2 ^ 127 : Int) + 2 ^ 124) * 2 ^ 64 :=
    Int.mul_le_mul hrx_hi (by omega) (by omega) (by decide)
  have hxv_lt : (2 ^ 64 : Int) * (x0 : Int) * (v : Int) < (2 ^ 127 : Int) * 2 ^ 64 := by
    have hnat : x0 * v < 2 ^ 64 * 2 ^ 63 := Nat.mul_lt_mul'' hx0_hi hv_lt
    have h1 : (x0 : Int) * (v : Int) < (2 ^ 64 : Int) * 2 ^ 63 := by
      simpa [Int.natCast_mul] using Int.ofNat_lt.mpr hnat
    simpa [Int.mul_assoc] using Int.mul_lt_mul_of_pos_left h1 (by decide : (0 : Int) < 2 ^ 64)
  have he'_lo : -(3 * 2 ^ 63 : Int) ≤ e' := by
    have hv_nn : 0 ≤ (2 ^ 64 : Int) * (x0 : Int) * (v : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)
    dsimp only [e, e'] at he2_nn ⊢
    generalize ((2 ^ 127 : Int) - ((r * x0 : Nat) : Int)) * ((2 ^ 127 : Int) - ((r * x0 : Nat) : Int)) = ee at hid he2_nn
    generalize ((r * x0 : Nat) : Int) * (u : Int) = ru at hid hru_lt
    generalize (2 ^ 64 : Int) * (x0 : Int) * (v : Int) = xv at hid hv_nn
    exact Int.le_of_mul_le_mul_left (a := (2 ^ 127 : Int)) (by omega) (by decide)
  have he'_hi : e' ≤ (E * E) / 2 ^ 127 + 2 ^ 64 := by
    have hru_nn : 0 ≤ ((r * x0 : Nat) : Int) * (u : Int) := Int.mul_nonneg (by omega) (by omega)
    have h1 : (2 ^ 127 : Int) * e' < E * E + (2 ^ 127 : Int) * 2 ^ 64 := by
      dsimp only [e, e'] at he2_le ⊢
      generalize ((2 ^ 127 : Int) - ((r * x0 : Nat) : Int)) * ((2 ^ 127 : Int) - ((r * x0 : Nat) : Int)) = ee at hid he2_le
      generalize ((r * x0 : Nat) : Int) * (u : Int) = ru at hid hru_nn
      generalize (2 ^ 64 : Int) * (x0 : Int) * (v : Int) = xv at hid hxv_lt
      omega
    have hdiv : E * E < (2 ^ 127 : Int) * ((E * E) / 2 ^ 127 + 1) := by generalize E * E = EE; omega
    have h2 : (2 ^ 127 : Int) * e' < (2 ^ 127 : Int) * ((E * E) / 2 ^ 127 + 2 ^ 64 + 1) := by
      rw [Int.mul_add] at hdiv; rw [Int.mul_add, Int.mul_add]; omega
    have := Int.lt_of_mul_lt_mul_left h2 (by decide : (0 : Int) ≤ 2 ^ 127)
    generalize (E * E) / 2 ^ 127 = qE at this ⊢; omega
  have hf_lt : fFull < 2 ^ 64 := by
    apply Classical.byContradiction; intro hge
    have hmul : 2 ^ 64 * (2 ^ 63 + 3) ≤ fFull * x0 := Nat.mul_le_mul (Nat.le_of_not_lt hge) hx0_lo
    dsimp only [e'] at he'_lo; omega
  have hr'_eq : r' = fFull := by
    change divNr64Step x0 r = fFull; unfold divNr64Step; dsimp only
    rw [hnegP_mod, hf_def, Nat.mod_eq_of_lt hf_lt]
  rw [hr'_eq]; exact ⟨hf_lt, he'_lo, he'_hi⟩

private theorem div_nr64_step0_bounds {x0 : Nat} (hx0_lo : 2 ^ 63 ≤ x0) (hx0_hi : x0 < 2 ^ 64) :
    let r0 := (0x7504f333f9de6484 + 2 ^ 64 - x0) % 2 ^ 64
    r0 < 2 ^ 64 ∧
    -(2 ^ 124 : Int) ≤ (2 ^ 127 : Int) - ((r0 * x0 : Nat) : Int) ∧
    (2 ^ 127 : Int) - ((r0 * x0 : Nat) : Int) ≤ 2 ^ 124 := by
  intro r0
  let C : Nat := 0x17504f333f9de6484
  have hr0_lt : C - x0 < 2 ^ 64 := by dsimp only [C]; omega
  have hr0_eq : r0 = C - x0 := by
    change (0x7504f333f9de6484 + 2 ^ 64 - x0) % 2 ^ 64 = C - x0
    rw [show 0x7504f333f9de6484 + 2 ^ 64 = C by decide, Nat.mod_eq_of_lt hr0_lt]
  rw [hr0_eq]
  have hsub : (((C - x0) * x0 : Nat) : Int) = ((C : Int) - (x0 : Int)) * (x0 : Int) := by
    rw [Int.natCast_mul]; congr 1; dsimp only [C]; omega
  refine ⟨hr0_lt, ?_, ?_⟩
  · rw [hsub]
    let d : Int := 2 * (x0 : Int) - (C : Int)
    have hsq : 0 ≤ d * d := by
      by_cases h0 : 0 ≤ d
      · exact Int.mul_nonneg h0 h0
      · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
    have hid : (C : Int) * (C : Int) - 4 * (((C : Int) - (x0 : Int)) * (x0 : Int)) = d * d := by
      dsimp only [d]; grind
    have hC2 : (C : Int) * (C : Int) ≤ 4 * ((2 ^ 127 : Int) + 2 ^ 124) := by decide
    omega
  · rw [hsub]
    have hfac : 0 ≤ ((x0 : Int) - (2 ^ 63 : Int)) * ((2 ^ 64 : Int) - (x0 : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid : ((C : Int) - (x0 : Int)) * (x0 : Int) =
        ((x0 : Int) - (2 ^ 63 : Int)) * ((2 ^ 64 : Int) - (x0 : Int)) +
        ((C : Int) - 3 * (2 ^ 63 : Int)) * (x0 : Int) + (2 ^ 63 : Int) * (2 ^ 64 : Int) := by grind
    have hmin : (2 ^ 127 : Int) - 2 ^ 124 ≤
        ((C : Int) - 3 * (2 ^ 63 : Int)) * (x0 : Int) + (2 ^ 63 : Int) * (2 ^ 64 : Int) := by
      dsimp only [C]; omega
    omega

public theorem divNr64_bounds {x0 : Nat} (hx0_lo : 2 ^ 63 ≤ x0) (hx0_hi : x0 < 2 ^ 64) :
    divNr64 x0 < 2 ^ 64 ∧
    -(2 ^ 64 : Int) ≤ (2 ^ 127 : Int) - ((divNr64 x0 * x0 : Nat) : Int) ∧
    (2 ^ 127 : Int) - ((divNr64 x0 * x0 : Nat) : Int) ≤ 3 * 2 ^ 64 := by
  by_cases h0 : x0 = 2 ^ 63
  · subst h0; decide
  by_cases h1 : x0 = 2 ^ 63 + 1
  · subst h1; decide
  by_cases h2 : x0 = 2 ^ 63 + 2
  · subst h2; decide
  have hx0_3 : 2 ^ 63 + 3 ≤ x0 := by omega
  unfold divNr64; dsimp only
  have ⟨hr0_lt, he0_lo, he0_hi⟩ := div_nr64_step0_bounds hx0_lo hx0_hi
  generalize (0x7504f333f9de6484 + 2 ^ 64 - x0) % 2 ^ 64 = r0 at *
  have ⟨hr1_lt, he1_lo, he1_hi⟩ :=
    div_nr64_step_contract (E := 2 ^ 124) hx0_3 hx0_hi hr0_lt (by decide) (by decide) he0_lo he0_hi
  generalize divNr64Step x0 r0 = r1 at *
  have ⟨hr2_lt, he2_lo, he2_hi⟩ :=
    div_nr64_step_contract (E := 2 ^ 122) hx0_3 hx0_hi hr1_lt (by decide) (by decide)
      (Int.le_trans (by decide) he1_lo) (Int.le_trans he1_hi (by decide))
  generalize divNr64Step x0 r1 = r2 at *
  have ⟨hr3_lt, he3_lo, he3_hi⟩ :=
    div_nr64_step_contract (E := 2 ^ 118) hx0_3 hx0_hi hr2_lt (by decide) (by decide)
      (Int.le_trans (by decide) he2_lo) (Int.le_trans he2_hi (by decide))
  generalize divNr64Step x0 r2 = r3 at *
  have ⟨hr4_lt, he4_lo, he4_hi⟩ :=
    div_nr64_step_contract (E := 2 ^ 110) hx0_3 hx0_hi hr3_lt (by decide) (by decide)
      (Int.le_trans (by decide) he3_lo) (Int.le_trans he3_hi (by decide))
  generalize divNr64Step x0 r3 = r4 at *
  have ⟨hr5_lt, he5_lo, he5_hi⟩ :=
    div_nr64_step_contract (E := 2 ^ 94) hx0_3 hx0_hi hr4_lt (by decide) (by decide)
      (Int.le_trans (by decide) he4_lo) (Int.le_trans he4_hi (by decide))
  have he5_hi' : (2 ^ 127 : Int) - ((divNr64Step x0 r4 * x0 : Nat) : Int) ≤ 2 ^ 65 :=
    Int.le_trans he5_hi (by decide)
  generalize divNr64Step x0 r4 = r5 at *
  have hr5_pos : 1 ≤ r5 := by
    by_cases hz : r5 = 0
    · simp [hz] at he5_hi'
    · omega
  have hsub_eq : (r5 + 2 ^ 64 - 1) % 2 ^ 64 = r5 - 1 := by
    rw [show r5 + 2 ^ 64 - 1 = (r5 - 1) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_eq, show (((r5 - 1) * x0 : Nat) : Int) = ((r5 * x0 : Nat) : Int) - (x0 : Int) by
    rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left x0 hr5_pos; omega]
  exact ⟨by omega, by omega, by omega⟩

public theorem div_r2Sub_bounds {sigB : Nat} (hB_lo : 2 ^ 112 ≤ sigB) (hB_hi : sigB < 2 ^ 113) :
    let x0 := (sigB <<< 15) / 2 ^ 64
    let r1 := divNr64 x0
    let br1Hi := ((sigB <<< 15) * r1) / 2 ^ 64
    let corr := (2 ^ 128 - br1Hi % 2 ^ 128) % 2 ^ 128
    let r2 := (corr * r1) / 2 ^ 64
    let r2Sub := (r2 + 2 ^ 128 - 2) % 2 ^ 128
    br1Hi < 2 ^ 128 ∧ 0 < br1Hi ∧ r2 < 2 ^ 128 ∧ 2 ≤ r2 ∧
    0 < (2 ^ 239 : Int) - ((r2Sub * sigB : Nat) : Int) ∧
    (2 ^ 239 : Int) - ((r2Sub * sigB : Nat) : Int) < 20 * 2 ^ 113 := by
  have hBsc_eq : sigB <<< 15 = sigB * 2 ^ 15 := Nat.shiftLeft_eq sigB 15
  have hBsc_lo : 2 ^ 127 ≤ sigB <<< 15 := by rw [hBsc_eq]; omega
  have hBsc_hi : sigB <<< 15 < 2 ^ 128 := by rw [hBsc_eq]; omega
  have hx0_lo : 2 ^ 63 ≤ (sigB <<< 15) / 2 ^ 64 := (Nat.le_div_iff_mul_le (by decide)).mpr hBsc_lo
  have hx0_hi : (sigB <<< 15) / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hBsc_hi
  have ⟨hr1_lt, hr1_lo, hr1_hi⟩ := divNr64_bounds hx0_lo hx0_hi
  dsimp only
  generalize hx0_def : (sigB <<< 15) / 2 ^ 64 = x0 at hx0_lo hx0_hi hr1_lt hr1_lo hr1_hi ⊢
  generalize divNr64 x0 = r1 at hr1_lt hr1_lo hr1_hi ⊢
  have hbLo_lt : (sigB <<< 15) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hBsc_split : sigB <<< 15 = x0 * 2 ^ 64 + (sigB <<< 15) % 2 ^ 64 := by
    have h := Nat.div_add_mod (sigB <<< 15) (2 ^ 64); rw [hx0_def, Nat.mul_comm] at h; exact h.symm
  generalize (sigB <<< 15) % 2 ^ 64 = bLo at hbLo_lt hBsc_split
  let d1 : Int := (2 ^ 191 : Int) - (((sigB <<< 15) * r1 : Nat) : Int)
  have hr1bLo_lt : r1 * bLo < 2 ^ 128 := by simpa using Nat.mul_lt_mul'' hr1_lt hbLo_lt
  have hd1_eq : d1 = (2 ^ 64 : Int) * ((2 ^ 127 : Int) - ((r1 * x0 : Nat) : Int)) - ((r1 * bLo : Nat) : Int) := by
    dsimp only [d1]
    rw [show (sigB <<< 15) * r1 = (r1 * x0) * 2 ^ 64 + r1 * bLo by rw [hBsc_split, Nat.add_mul]; ac_rfl]
    simp only [Int.natCast_add, Int.natCast_mul]; grind
  have hd1_lo : -(2 ^ 130 : Int) < d1 := by
    rw [hd1_eq]; have := Int.mul_le_mul_of_nonneg_left hr1_lo (by decide : (0 : Int) ≤ 2 ^ 64); omega
  have hd1_hi : d1 < 2 ^ 130 := by
    rw [hd1_eq]; have := Int.mul_le_mul_of_nonneg_left hr1_hi (by decide : (0 : Int) ≤ 2 ^ 64); omega
  have hbr1_pos : 0 < ((sigB <<< 15) * r1) / 2 ^ 64 := Nat.div_pos (by dsimp only [d1] at hd1_hi; omega) (by decide)
  have hbr1_lt : ((sigB <<< 15) * r1) / 2 ^ 64 < 2 ^ 128 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by dsimp only [d1] at hd1_lo; omega)
  have hu1_lt : ((sigB <<< 15) * r1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hbr1_div : 2 ^ 64 * (((sigB <<< 15) * r1) / 2 ^ 64) + ((sigB <<< 15) * r1) % 2 ^ 64 = (sigB <<< 15) * r1 :=
    Nat.div_add_mod _ _
  generalize ((sigB <<< 15) * r1) / 2 ^ 64 = br1Hi at hbr1_pos hbr1_lt hbr1_div ⊢
  generalize ((sigB <<< 15) * r1) % 2 ^ 64 = u1 at hu1_lt hbr1_div
  have hcorr_eq : (2 ^ 128 - br1Hi % 2 ^ 128) % 2 ^ 128 = 2 ^ 128 - br1Hi := by
    rw [Nat.mod_eq_of_lt hbr1_lt, Nat.mod_eq_of_lt (by omega)]
  rw [hcorr_eq]
  generalize hcorr_def : 2 ^ 128 - br1Hi = corr
  have hv1_lt : (corr * r1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hr2_div : 2 ^ 64 * ((corr * r1) / 2 ^ 64) + (corr * r1) % 2 ^ 64 = corr * r1 := Nat.div_add_mod _ _
  generalize (corr * r1) / 2 ^ 64 = r2 at hr2_div ⊢
  generalize (corr * r1) % 2 ^ 64 = v1 at hv1_lt hr2_div
  have hid2 : (2 ^ 143 : Int) * ((2 ^ 239 : Int) - ((r2 * sigB : Nat) : Int)) =
      d1 * d1 - (((sigB <<< 15) * r1 : Nat) : Int) * (u1 : Int) +
      (2 ^ 64 : Int) * ((sigB <<< 15 : Nat) : Int) * (v1 : Int) := by
    have i1 : (2 ^ 64 : Int) * (br1Hi : Int) + (u1 : Int) = (sigB : Int) * 2 ^ 15 * (r1 : Int) := by
      have : 2 ^ 64 * br1Hi + u1 = sigB * 2 ^ 15 * r1 := by rwa [← hBsc_eq]
      simpa [Int.natCast_add, Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) this
    have i2 : (2 ^ 64 : Int) * (r2 : Int) + (v1 : Int) = (corr : Int) * (r1 : Int) := by
      simpa [Int.natCast_add, Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) hr2_div
    have i3 : (br1Hi : Int) + (corr : Int) = 2 ^ 128 := by omega
    dsimp only [d1]; rw [hBsc_eq]; simp only [Int.natCast_mul]; grind
  have hd1_sq_nn : 0 ≤ d1 * d1 := by
    by_cases h0 : 0 ≤ d1
    · exact Int.mul_nonneg h0 h0
    · rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have hd1_sq_lt : d1 * d1 ≤ (2 ^ 130 : Int) * 2 ^ 130 := by
    by_cases h0 : 0 ≤ d1
    · exact Int.mul_le_mul (by omega) (by omega) h0 (by decide)
    · rw [← Int.neg_mul_neg]; exact Int.mul_le_mul (by omega) (by omega) (by omega) (by decide)
  have hu1_bound : (((sigB <<< 15) * r1 : Nat) : Int) * (u1 : Int) ≤ ((2 ^ 191 : Int) + 2 ^ 130) * 2 ^ 64 :=
    Int.mul_le_mul (by dsimp only [d1] at hd1_lo; omega) (by omega) (by omega) (by decide)
  have hu1_nn : 0 ≤ (((sigB <<< 15) * r1 : Nat) : Int) * (u1 : Int) := Int.mul_nonneg (by omega) (by omega)
  have hv1_bound : (2 ^ 64 : Int) * ((sigB <<< 15 : Nat) : Int) * (v1 : Int) < (2 ^ 64 : Int) * 2 ^ 128 * 2 ^ 64 := by
    have hnat : (sigB <<< 15) * v1 < 2 ^ 128 * 2 ^ 64 := Nat.mul_lt_mul'' hBsc_hi hv1_lt
    have h1 : ((sigB <<< 15 : Nat) : Int) * (v1 : Int) < (2 ^ 128 : Int) * 2 ^ 64 := by
      simpa [Int.natCast_mul] using Int.ofNat_lt.mpr hnat
    rw [Int.mul_assoc, Int.mul_assoc]; exact Int.mul_lt_mul_of_pos_left h1 (by decide)
  have hv1_nn : 0 ≤ (2 ^ 64 : Int) * ((sigB <<< 15 : Nat) : Int) * (v1 : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)
  have he2_lo : -(2 * (2 ^ 112 : Int)) < (2 ^ 239 : Int) - ((r2 * sigB : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left (a := (2 ^ 143 : Int)) (by omega) (by decide)
  have he2_hi : (2 ^ 239 : Int) - ((r2 * sigB : Nat) : Int) < 18 * 2 ^ 113 :=
    Int.lt_of_mul_lt_mul_left (a := (2 ^ 143 : Int)) (by omega) (by decide)
  have hr2_lt : r2 < 2 ^ 128 := by
    apply Classical.byContradiction; intro hge
    have := Nat.mul_le_mul (Nat.le_of_not_lt hge) hB_lo; omega
  have hr2_ge2 : 2 ≤ r2 := by
    apply Classical.byContradiction; intro hlt
    have := Nat.mul_lt_mul'' (Nat.lt_of_not_le hlt) hB_hi; omega
  have hr2Sub_eq : (r2 + 2 ^ 128 - 2) % 2 ^ 128 = r2 - 2 := by
    rw [show r2 + 2 ^ 128 - 2 = (r2 - 2) + 2 ^ 128 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hr2Sub_eq, show (((r2 - 2) * sigB : Nat) : Int) = ((r2 * sigB : Nat) : Int) - 2 * (sigB : Int) by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right sigB hr2_ge2; omega]
  exact ⟨hbr1_lt, hbr1_pos, hr2_lt, hr2_ge2, by omega, by omega⟩

public theorem divRawQ_bounds {sigA sigB : Nat}
    (hA_lo : 2 ^ 112 ≤ sigA) (hA_hi : sigA < 2 ^ 113)
    (hB_lo : 2 ^ 112 ≤ sigB) (hB_hi : sigB < 2 ^ 113) :
    let rawQ := divRawQ sigA sigB
    2 ^ 112 ≤ rawQ ∧ rawQ < 2 ^ 114 ∧
    rawQ * sigB < sigA * 2 ^ 113 ∧
    4 * (sigA * 2 ^ 113 - rawQ * sigB) < 5 * sigB := by
  have ⟨_, _, _, _, hr2_pos, hr2_hi⟩ := div_r2Sub_bounds hB_lo hB_hi
  unfold divRawQ; dsimp only at hr2_pos hr2_hi ⊢
  generalize (( (((2 ^ 128 - (((sigB <<< 15) * divNr64 ((sigB <<< 15) / 2 ^ 64)) / 2 ^ 64) % 2 ^ 128) % 2 ^ 128) *
    divNr64 ((sigB <<< 15) / 2 ^ 64)) / 2 ^ 64) + 2 ^ 128 - 2) % 2 ^ 128 = r2Sub at hr2_pos hr2_hi ⊢
  have haSc_eq : sigA <<< 2 = 4 * sigA := by rw [Nat.shiftLeft_eq]; omega
  have ha0r0_lt : ((sigA <<< 2) % 2 ^ 32) * (r2Sub % 2 ^ 32) < 2 ^ 64 :=
    by simpa using Nat.mul_lt_mul'' (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have ha0r0_le_prod : ((sigA <<< 2) % 2 ^ 32) * (r2Sub % 2 ^ 32) ≤ (sigA <<< 2) * r2Sub :=
    Nat.mul_le_mul (Nat.mod_le _ _) (Nat.mod_le _ _)
  generalize (sigA <<< 2) % 2 ^ 32 * (r2Sub % 2 ^ 32) = a0r0 at ha0r0_lt ha0r0_le_prod ⊢
  generalize sigA <<< 2 = aSc at haSc_eq ha0r0_le_prod ⊢
  have h1 : ((aSc * r2Sub - a0r0) / 2 ^ 128) * 2 ^ 128 ≤ aSc * r2Sub - a0r0 := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hdiv_gt : aSc * r2Sub - a0r0 < (((aSc * r2Sub - a0r0) / 2 ^ 128) + 1) * 2 ^ 128 := by
    have hm := Nat.div_add_mod (aSc * r2Sub - a0r0) (2 ^ 128)
    have hmod := Nat.mod_lt (aSc * r2Sub - a0r0) (by decide : 0 < 2 ^ 128)
    generalize (aSc * r2Sub - a0r0) / 2 ^ 128 = rq at hm ⊢
    generalize (aSc * r2Sub - a0r0) % 2 ^ 128 = rm at hm hmod
    omega
  generalize (aSc * r2Sub - a0r0) / 2 ^ 128 = rawQ at h1 hdiv_gt ⊢
  have haSc_lo : 4 * 2 ^ 112 ≤ aSc := by rw [haSc_eq]; exact Nat.mul_le_mul_left 4 hA_lo
  have haSc_hi : aSc < 4 * 2 ^ 113 := by rw [haSc_eq]; exact Nat.mul_lt_mul_of_pos_left hA_hi (by decide)
  have haSc_pos : 0 < aSc := Nat.lt_of_lt_of_le (by decide) haSc_lo
  have hmul : aSc * (r2Sub * sigB) < (rawQ + 1) * sigB * 2 ^ 128 + a0r0 * sigB := by
    have hm1 := Nat.mul_lt_mul_of_pos_right hdiv_gt (Nat.lt_of_lt_of_le (by decide) hB_lo)
    rw [Nat.sub_mul] at hm1
    have hle := Nat.mul_le_mul_right sigB ha0r0_le_prod
    have : aSc * (r2Sub * sigB) = aSc * r2Sub * sigB := by ac_rfl
    have : (rawQ + 1) * sigB * 2 ^ 128 = (rawQ + 1) * 2 ^ 128 * sigB := by ac_rfl
    omega
  have h6 : 4 * (a0r0 * sigB + 4 * 2 ^ 113 * (20 * 2 ^ 113)) < sigB * 2 ^ 128 := by
    have ha : 4 * (a0r0 * sigB) ≤ 4 * (2 ^ 64 * sigB) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right sigB (Nat.le_of_lt ha0r0_lt))
    omega
  have hr2B_lt : r2Sub * sigB < 2 ^ 239 := by
    have h : ((r2Sub * sigB : Nat) : Int) < ((2 ^ 239 : Nat) : Int) := by
      rw [show ((2 ^ 239 : Nat) : Int) = 2 ^ 239 by decide]
      exact Int.sub_pos.mp hr2_pos
    exact Int.ofNat_lt.mp h
  have hr2B_ge : 2 ^ 239 - 20 * 2 ^ 113 ≤ r2Sub * sigB := by
    have h : ((2 ^ 239 - 20 * 2 ^ 113 : Nat) : Int) ≤ ((r2Sub * sigB : Nat) : Int) := by
      rw [show ((2 ^ 239 - 20 * 2 ^ 113 : Nat) : Int) = (2 ^ 239 : Int) - 20 * 2 ^ 113 by decide]
      generalize (2 ^ 239 : Int) = P239 at hr2_hi ⊢
      generalize (20 * 2 ^ 113 : Int) = P113 at hr2_hi ⊢
      omega
    exact Int.ofNat_le.mp h
  have hr2B_sub_lt : 2 ^ 239 - r2Sub * sigB < 20 * 2 ^ 113 := by
    have h : ((2 ^ 239 - r2Sub * sigB : Nat) : Int) < ((20 * 2 ^ 113 : Nat) : Int) := by
      rw [Int.ofNat_sub (Nat.le_of_lt hr2B_lt),
        show ((2 ^ 239 : Nat) : Int) = 2 ^ 239 by decide,
        show ((20 * 2 ^ 113 : Nat) : Int) = 20 * 2 ^ 113 by decide]
      exact hr2_hi
    exact Int.ofNat_lt.mp h
  have h5 : aSc * 2 ^ 239 = (sigA * 2 ^ 113) * 2 ^ 128 := by
    rw [haSc_eq, show (2 ^ 239 : Nat) = 2 ^ 111 * 2 ^ 128 by decide,
      show (2 ^ 113 : Nat) = 4 * 2 ^ 111 by decide]
    ac_rfl
  have hrawQ_mul_lt : rawQ * sigB < sigA * 2 ^ 113 := by
    have h2 : rawQ * sigB * 2 ^ 128 ≤ aSc * (r2Sub * sigB) := by
      calc rawQ * sigB * 2 ^ 128 = (rawQ * 2 ^ 128) * sigB := by ac_rfl
        _ ≤ (aSc * r2Sub) * sigB := Nat.mul_le_mul_right _ (Nat.le_trans h1 (Nat.sub_le _ _))
        _ = aSc * (r2Sub * sigB) := by ac_rfl
    have h4 : aSc * (r2Sub * sigB) < aSc * 2 ^ 239 :=
      Nat.mul_lt_mul_of_pos_left hr2B_lt haSc_pos
    exact Nat.lt_of_mul_lt_mul_right (by
      calc (rawQ * sigB) * 2 ^ 128 ≤ aSc * (r2Sub * sigB) := h2
        _ < aSc * 2 ^ 239 := h4
        _ = (sigA * 2 ^ 113) * 2 ^ 128 := h5)
  have herr_lt : 4 * (sigA * 2 ^ 113 - rawQ * sigB) < 5 * sigB := by
    have h2 : aSc * (2 ^ 239 - r2Sub * sigB) < 4 * 2 ^ 113 * (20 * 2 ^ 113) :=
      Nat.mul_lt_mul'' haSc_hi hr2B_sub_lt
    have h3 : aSc * 2 ^ 239 = aSc * (r2Sub * sigB) + aSc * (2 ^ 239 - r2Sub * sigB) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hr2B_lt)]
    have h7 : (4 * (sigA * 2 ^ 113 - rawQ * sigB)) * 2 ^ 128 < (5 * sigB) * 2 ^ 128 := by
      have hexp : (rawQ + 1) * sigB * 2 ^ 128 = (rawQ * sigB) * 2 ^ 128 + sigB * 2 ^ 128 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hbound : (sigA * 2 ^ 113) * 2 ^ 128 <
          ((rawQ * sigB) * 2 ^ 128 + sigB * 2 ^ 128 + a0r0 * sigB) + 4 * 2 ^ 113 * (20 * 2 ^ 113) := by
        rw [← h5, h3]
        rw [hexp] at hmul
        exact Nat.add_lt_add hmul h2
      have h4bound := Nat.mul_lt_mul_of_pos_left hbound (by decide : 0 < 4)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at h4bound
      have h6' : 4 * (a0r0 * sigB) + 4 * (4 * 2 ^ 113 * (20 * 2 ^ 113)) < sigB * 2 ^ 128 := by
        rw [← Nat.mul_add]; exact h6
      have hsum : 4 * ((sigA * 2 ^ 113) * 2 ^ 128) < 4 * ((rawQ * sigB) * 2 ^ 128) + 5 * (sigB * 2 ^ 128) := by
        have hadd := Nat.add_lt_add_left h6' (4 * ((rawQ * sigB) * 2 ^ 128) + 4 * (sigB * 2 ^ 128))
        calc 4 * ((sigA * 2 ^ 113) * 2 ^ 128)
            < 4 * ((rawQ * sigB) * 2 ^ 128) + 4 * (sigB * 2 ^ 128) +
                4 * (a0r0 * sigB) + 4 * (4 * 2 ^ 113 * (20 * 2 ^ 113)) := h4bound
          _ = (4 * ((rawQ * sigB) * 2 ^ 128) + 4 * (sigB * 2 ^ 128)) +
                (4 * (a0r0 * sigB) + 4 * (4 * 2 ^ 113 * (20 * 2 ^ 113))) := by rw [Nat.add_assoc]
          _ < (4 * ((rawQ * sigB) * 2 ^ 128) + 4 * (sigB * 2 ^ 128)) + sigB * 2 ^ 128 := hadd
          _ = 4 * ((rawQ * sigB) * 2 ^ 128) + (4 * (sigB * 2 ^ 128) + 1 * (sigB * 2 ^ 128)) := by
                rw [Nat.one_mul, Nat.add_assoc]
          _ = 4 * ((rawQ * sigB) * 2 ^ 128) + 5 * (sigB * 2 ^ 128) := by rw [← Nat.add_mul]
      have hle_q : 4 * ((rawQ * sigB) * 2 ^ 128) ≤ 4 * ((sigA * 2 ^ 113) * 2 ^ 128) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_of_lt hrawQ_mul_lt))
      rw [Nat.mul_assoc 4, Nat.sub_mul, Nat.mul_sub,
        show (5 * sigB) * 2 ^ 128 = 5 * (sigB * 2 ^ 128) by rw [Nat.mul_assoc]]
      rw [← Nat.add_sub_of_le hle_q] at hsum
      exact Nat.lt_of_add_lt_add_left hsum
    exact Nat.lt_of_mul_lt_mul_right h7
  have hrawQ_lt : rawQ < 2 ^ 114 := by
    apply Classical.byContradiction; intro hge
    have hmul_ge := Nat.mul_le_mul (Nat.le_of_not_lt hge) hB_lo
    have hmul_hi := Nat.lt_of_lt_of_le hrawQ_mul_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hA_hi))
    exact absurd (Nat.lt_of_le_of_lt hmul_ge hmul_hi) (by decide)
  have hrawQ_ge : 2 ^ 112 ≤ rawQ := by
    apply Classical.byContradiction; intro hlt
    have hd1 : aSc * r2Sub - a0r0 < 2 ^ 112 * 2 ^ 128 :=
      Nat.lt_of_lt_of_le hdiv_gt (Nat.mul_le_mul_right _ (Nat.lt_of_not_le hlt))
    have hd2 : aSc * (r2Sub * sigB) < (2 ^ 112 * 2 ^ 128) * sigB + a0r0 * sigB := by
      have hm1 := Nat.mul_lt_mul_of_pos_right hd1 (Nat.lt_of_lt_of_le (by decide) hB_lo)
      have hadd := Nat.add_lt_add_right hm1 (a0r0 * sigB)
      rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right sigB ha0r0_le_prod), Nat.mul_assoc] at hadd
      exact hadd
    have hd3 : 4 * 2 ^ 112 * (2 ^ 239 - 20 * 2 ^ 113) ≤ aSc * (r2Sub * sigB) :=
      Nat.mul_le_mul haSc_lo hr2B_ge
    have hd4 : a0r0 * sigB < 2 ^ 64 * 2 ^ 113 := Nat.mul_lt_mul'' ha0r0_lt hB_hi
    have hB_le : sigB ≤ 2 ^ 113 - 1 := Nat.le_pred_of_lt hB_hi
    have hlt_lhs : 4 * 2 ^ 112 * (2 ^ 239 - 20 * 2 ^ 113) <
        (2 ^ 112 * 2 ^ 128) * (2 ^ 113 - 1) + 2 ^ 64 * 2 ^ 113 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hd3 hd2)
        (Nat.add_le_add (Nat.mul_le_mul_left _ hB_le) (Nat.le_of_lt hd4))
    exact absurd hlt_lhs (by decide)
  exact ⟨hrawQ_ge, hrawQ_lt, hrawQ_mul_lt, herr_lt⟩

public theorem div_two_rem_ne_B {sigA sigB q s : Nat}
    (hB_pos : 0 < sigB) (hB_lt : sigB < 2 ^ 113) (hs : 112 ≤ s)
    (hq_le : q * sigB ≤ sigA * 2 ^ s) :
    2 * (sigA * 2 ^ s - q * sigB) ≠ sigB := by
  intro heq
  have h1 : 2 * (sigA * 2 ^ s) = (2 * q + 1) * sigB := by
    rw [Nat.mul_sub] at heq; have := Nat.mul_le_mul_left 2 hq_le
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  have hdvd : 2 ^ 113 ∣ (2 * q + 1) * sigB := by
    rw [← h1]
    exact ⟨sigA * 2 ^ (s - 112), by
      have hp : 2 ^ 113 * 2 ^ (s - 112) = 2 * 2 ^ s := by
        rw [← Nat.pow_add, show 113 + (s - 112) = s + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      calc 2 * (sigA * 2 ^ s) = sigA * (2 * 2 ^ s) := by ac_rfl
        _ = 2 ^ 113 * (sigA * 2 ^ (s - 112)) := by rw [← hp]; ac_rfl⟩
  have hcop : Nat.Coprime (2 ^ 113) (2 * q + 1) :=
    Nat.Coprime.pow_left 113 (by
      change Nat.gcd 2 (2 * q + 1) = 1
      rw [Nat.gcd_rec, show (2 * q + 1) % 2 = 1 by omega]; decide)
  exact Nat.not_le.mpr hB_lt (Nat.le_of_dvd hB_pos (hcop.dvd_of_dvd_mul_left hdvd))

public theorem divCore_bounds {sigA sigB : Nat} (eDiff : Int)
    (hA_lo : 2 ^ 112 ≤ sigA) (hA_hi : sigA < 2 ^ 113)
    (hB_lo : 2 ^ 112 ≤ sigB) (hB_hi : sigB < 2 ^ 113) :
    let (q, rem, expS) := divCore sigA sigB eDiff
    let s : Nat := if 2 ^ 113 ≤ divRawQ sigA sigB then 112 else 113
    2 ^ 112 ≤ q ∧ q < 2 ^ 113 ∧
    q * sigB + rem = sigA * 2 ^ s ∧
    0 < rem ∧ 2 * rem < 3 * sigB ∧ 2 * rem ≠ sigB ∧
    expS = eDiff - (if 2 ^ 113 ≤ divRawQ sigA sigB then 0 else 1) := by
  have ⟨hge, hlt, hmul, herr⟩ := divRawQ_bounds hA_lo hA_hi hB_lo hB_hi
  unfold divCore; dsimp only at hge hlt hmul herr ⊢
  generalize divRawQ sigA sigB = rawQ at hge hlt hmul herr ⊢
  by_cases h113 : 2 ^ 113 ≤ rawQ
  · simp only [h113, ↓reduceIte, Int.sub_zero]
    have h2q : 2 * (rawQ / 2) ≤ rawQ ∧ rawQ ≤ 2 * (rawQ / 2) + 1 := ⟨Nat.mul_div_le rawQ 2, by omega⟩
    generalize rawQ / 2 = q at h2q ⊢
    have hqB_lt : q * sigB < sigA * 2 ^ 112 := by
      have : (2 * q) * sigB ≤ rawQ * sigB := Nat.mul_le_mul_right _ h2q.1
      rw [Nat.mul_assoc] at this; omega
    have hrem_hi : 2 * (sigA * 2 ^ 112 - q * sigB) < 3 * sigB := by
      have h2 := Nat.mul_le_mul_right sigB h2q.2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h2; rw [Nat.mul_sub]; omega
    exact ⟨by omega, by omega, Nat.add_sub_of_le (Nat.le_of_lt hqB_lt), by omega, hrem_hi,
      div_two_rem_ne_B (by omega) hB_hi (by decide) (Nat.le_of_lt hqB_lt), trivial⟩
  · simp only [h113, ↓reduceIte]
    exact ⟨hge, by omega, Nat.add_sub_of_le (Nat.le_of_lt hmul), by omega, by omega,
      div_two_rem_ne_B (by omega) hB_hi (by decide) (Nat.le_of_lt hmul), trivial⟩

/-! ## 2. Limb-Level 4×2, 4×4, and 128-Bit Remainder Algebra -/

public theorem poly_4x2_split (b3 b2 b1 b0 r1 r0 B : Nat) :
    ((b3 * B + b2) * (B * B) + b1 * B + b0) * (r1 * B + r0) =
      r1 * b3 * (B * B * (B * B)) + (r1 * b2 + r0 * b3) * (B * (B * B)) +
        (r1 * b1 + r0 * b2) * (B * B) + (r1 * b0 + r0 * b1) * B + r0 * b0 := by grind

public theorem poly_4x4_split (u3 u2 u1 u0 v3 v2 v1 v0 B : Nat) :
    ((u3 * B + u2) * (B * B) + (u1 * B + u0)) *
      ((v3 * B + v2) * (B * B) + (v1 * B + v0)) =
    (u3 * v3 * (B * B) + (u3 * v2 + u2 * v3) * B +
        (u3 * v1 + u2 * v2 + u1 * v3)) * (B * B * (B * B)) +
      (u0 * v0 + (u1 * v0 + u0 * v1) * B +
        (u2 * v0 + u1 * v1 + u0 * v2) * (B * B) +
        (u3 * v0 + u2 * v1 + u1 * v2 + u0 * v3) * (B * (B * B))) := by grind

private theorem div_4x2_ring
    {B W P p31 p21 p30 p11 p20 p01 p10 p00 : Nat}
    {x5m s5sh x1m s1sh s0a c0a c6bn u31 s0b cs0b c3b s0c cs0c c3c : Nat}
    {lo clo hi0 chi0 hi1 chi1 : Nat}
    (hP_eq : P = p31 * (W * W) + (p21 + p30) * (B * W) +
      (p11 + p20) * W + (p01 + p10) * B + p00)
    (e1 : x1m * W + s1sh = (p01 + p10) * B)
    (e5 : x5m * W + s5sh = (p21 + p30) * B)
    (hs0a : s0a + c0a * W = p11 + p20) (hc6b : c6bn = c0a)
    (hu31 : u31 = p31 + x5m)
    (hs0b : s0b + cs0b * W = s0a + x1m) (hc3b : c3b = c6bn + cs0b)
    (hs0c : s0c + cs0c * W = s0b + s5sh) (hc3c : c3c = c3b + cs0c)
    (hlo : lo + clo * W = p00 + s1sh)
    (hhi0 : hi0 + chi0 * W = s0c + 0 + clo)
    (hhi1 : hi1 + chi1 * W = u31 + c3c + chi0) :
    lo + (hi1 * W + hi0 + chi1 * (W * W)) * W = P := by
  have step1 : lo + (hi1 * W + hi0 + chi1 * (W * W)) * W =
      lo + (hi0 * W + (hi1 + chi1 * W) * (W * W)) := by
    simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
  have step2 : lo + (hi0 * W + (hi1 + chi1 * W) * (W * W)) =
      (lo + clo * W) + (s0c * W + (u31 + c3c) * (W * W)) := by
    rw [hhi1]
    have hsub : hi0 * W + (u31 + c3c + chi0) * (W * W) =
        (hi0 + chi0 * W) * W + (u31 + c3c) * (W * W) := by
      simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
    rw [hsub, hhi0]; simp only [Nat.add_mul, Nat.add_zero]; ac_rfl
  have step3 : (lo + clo * W) + (s0c * W + (u31 + c3c) * (W * W)) =
      p00 + s1sh + ((s0c + cs0c * W) * W + (p31 + x5m + c0a + cs0b) * (W * W)) := by
    rw [hlo, hu31, hc3c, hc3b, hc6b]; simp only [Nat.add_mul]; ac_rfl
  have step4 : p00 + s1sh + ((s0c + cs0c * W) * W + (p31 + x5m + c0a + cs0b) * (W * W)) =
      p00 + s1sh + (((s0b + cs0b * W) + s5sh) * W + (p31 + x5m + c0a) * (W * W)) := by
    rw [hs0c]; simp only [Nat.add_mul]; ac_rfl
  have step5 : p00 + s1sh + (((s0b + cs0b * W) + s5sh) * W + (p31 + x5m + c0a) * (W * W)) =
      p00 + (x1m * W + s1sh) + (s0a + c0a * W) * W + (x5m * W + s5sh) * W + p31 * (W * W) := by
    rw [hs0b]; simp only [Nat.add_mul]; ac_rfl
  have step6 :
      p00 + (x1m * W + s1sh) + (s0a + c0a * W) * W + (x5m * W + s5sh) * W + p31 * (W * W) = P := by
    rw [e1, hs0a, e5, hP_eq]; simp only [Nat.mul_assoc]; ac_rfl
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))

public theorem div_4x2_hi_algebra
    {P p31 p21 p30 p11 p20 p01 p10 p00 : Nat}
    {s5 c5 c6n x5m s5sh s1 c1 c19n x1m s1sh s0a c0a c6bn u31 s0b cs0b c3b s0c cs0c c3c : Nat}
    {lo clo hi0 chi0 hi1 chi1 : Nat}
    (hP_eq : P = p31 * 2 ^ 128 + (p21 + p30) * 2 ^ 96 +
      (p11 + p20) * 2 ^ 64 + (p01 + p10) * 2 ^ 32 + p00)
    (hP_lt : P / 2 ^ 64 < 2 ^ 128)
    (hlo_lt : lo < 2 ^ 64)
    (hs5 : s5 + c5 * 2 ^ 64 = p21 + p30) (hc6 : c6n = c5)
    (hex5 : x5m * 2 ^ 64 + s5sh = (c6n * 2 ^ 64 + s5) * 2 ^ 32)
    (hs1 : s1 + c1 * 2 ^ 64 = p01 + p10) (hc19 : c19n = c1)
    (hex1 : x1m * 2 ^ 64 + s1sh = (c19n * 2 ^ 64 + s1) * 2 ^ 32)
    (hs0a : s0a + c0a * 2 ^ 64 = p11 + p20) (hc6b : c6bn = c0a)
    (hu31 : u31 = p31 + x5m)
    (hs0b : s0b + cs0b * 2 ^ 64 = s0a + x1m) (hc3b : c3b = c6bn + cs0b)
    (hs0c : s0c + cs0c * 2 ^ 64 = s0b + s5sh) (hc3c : c3c = c3b + cs0c)
    (hlo : lo + clo * 2 ^ 64 = p00 + s1sh)
    (hhi0 : hi0 + chi0 * 2 ^ 64 = s0c + 0 + clo)
    (hhi1 : hi1 + chi1 * 2 ^ 64 = u31 + c3c + chi0) :
    hi1 * 2 ^ 64 + hi0 = P / 2 ^ 64 := by
  have e1 : x1m * 2 ^ 64 + s1sh = (p01 + p10) * 2 ^ 32 := by
    rw [hex1, hc19, Nat.add_comm (c1 * 2 ^ 64) s1, hs1]
  have e5 : x5m * 2 ^ 64 + s5sh = (p21 + p30) * 2 ^ 32 := by
    rw [hex5, hc6, Nat.add_comm (c5 * 2 ^ 64) s5, hs5]
  have hP_eq' : P = p31 * (2 ^ 64 * 2 ^ 64) + (p21 + p30) * (2 ^ 32 * 2 ^ 64) +
      (p11 + p20) * 2 ^ 64 + (p01 + p10) * 2 ^ 32 + p00 := by
    simpa only [show (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 by decide,
      show (2 ^ 32 * 2 ^ 64 : Nat) = 2 ^ 96 by decide] using hP_eq
  have hp : lo + (hi1 * 2 ^ 64 + hi0 + chi1 * 2 ^ 128) * 2 ^ 64 = P := by
    rw [show (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 by decide]
    exact div_4x2_ring hP_eq' e1 e5 hs0a hc6b hu31 hs0b hc3b hs0c hc3c hlo hhi0 hhi1
  have hdiv : P / 2 ^ 64 = hi1 * 2 ^ 64 + hi0 + chi1 * 2 ^ 128 := by
    rw [← hp, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  rw [hdiv] at hP_lt ⊢
  by_cases hc : chi1 = 0
  · simp [hc]
  · exfalso
    have hge : 1 * 2 ^ 128 ≤ chi1 * 2 ^ 128 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hc)
    rw [Nat.one_mul] at hge
    exact Nat.not_lt_of_ge (Nat.le_trans hge (Nat.le_add_left _ _)) hP_lt

private theorem div_rawQ_ring
    {B W P p33 p23 p32 p13 p31 p22 p03 p12 p03' p21 p02 p11 p20 p01 p10 : Nat}
    {x1m s2sh s4 c24 c24n x2m s0csh x3m s5sh s1 c7 c7n s16a cs16a c2 s18a cs18a awc16b c16b awc17a : Nat}
    {s18b c1 c1n s16c cs16c awc17b s16d cs16d s17c cmnlo ccmn qlo cqlo qhi : Nat}
    (hP : P = p33 * (W * (W * W)) + (p23 + p32) * (B * (W * W)) + (p13 + p31 + p22) * (W * W) +
      (p03 + p12 + p03' + p21) * (B * W) + (p02 + p11 + p20) * W + (p01 + p10) * B)
    (e2 : x1m * W + s2sh = (p01 + p10) * B)
    (e5 : x3m * W + s5sh = (p23 + p32) * B)
    (e0 : x2m * W + s0csh = (p03 + p12 + p03' + p21) * B)
    (hs4 : s4 + c24 * W = p02 + p11) (hc24 : c24n = c24)
    (hs1 : s1 + c7 * W = p13 + p31) (hc7 : c7n = c7)
    (hs16a : s16a + cs16a * W = s1 + p22) (hc2 : c2 = c7n + cs16a)
    (hs18a : s18a + cs18a * W = s4 + p20)
    (hawc16b : awc16b + c16b * W = s16a + c24n + cs18a)
    (hawc17a : awc17a = c2 + p33 + c16b)
    (hs18b : s18b + c1 * W = s18a + x1m) (hc1 : c1n = c1)
    (hs16c : s16c + cs16c * W = awc16b + s5sh)
    (hawc17b : awc17b = awc17a + x3m + cs16c)
    (hs16d : s16d + cs16d * W = s16c + x2m)
    (hs17c : s17c = awc17b + cs16d)
    (hcmn : cmnlo + ccmn * W = s18b + s0csh)
    (hqlo : qlo + cqlo * W = s16d + c1n + ccmn)
    (hqhi : qhi = s17c + cqlo) :
    (cmnlo * W + s2sh) + (qhi * W + qlo) * (W * W) = P := by
  have u1 : qhi * W + qlo = s17c * W + (qlo + cqlo * W) := by
    rw [hqhi]; simp only [Nat.add_mul]; ac_rfl
  have u2 : s17c * W + (qlo + cqlo * W) = awc17b * W + (s16d + cs16d * W) + c1 + ccmn := by
    rw [hqlo, hc1, hs17c]; simp only [Nat.add_mul]; ac_rfl
  have u3 : awc17b * W + (s16d + cs16d * W) + c1 + ccmn =
      awc17a * W + x3m * W + (s16c + cs16c * W) + x2m + c1 + ccmn := by
    rw [hs16d, hawc17b]; simp only [Nat.add_mul]; ac_rfl
  have u4 : awc17a * W + x3m * W + (s16c + cs16c * W) + x2m + c1 + ccmn =
      p33 * W + c7 * W + cs16a * W + x3m * W + (awc16b + c16b * W) + s5sh + x2m + c1 + ccmn := by
    rw [hs16c, hawc17a, hc2, hc7]; simp only [Nat.add_mul]; ac_rfl
  have u5 : p33 * W + c7 * W + cs16a * W + x3m * W + (awc16b + c16b * W) + s5sh + x2m + c1 + ccmn =
      p33 * W + (x3m * W + s5sh) + (c7 * W + (s16a + cs16a * W)) + x2m + c24 + cs18a + c1 + ccmn := by
    rw [hawc16b, hc24]; ac_rfl
  have u6 : p33 * W + (x3m * W + s5sh) + (c7 * W + (s16a + cs16a * W)) + x2m + c24 + cs18a + c1 + ccmn =
      p33 * W + (p23 + p32) * B + (p13 + p31 + p22) + x2m + c24 + cs18a + c1 + ccmn := by
    rw [e5, hs16a, show c7 * W + (s1 + p22) = (s1 + c7 * W) + p22 by ac_rfl, hs1]
  have hQ : qhi * W + qlo = p33 * W + (p23 + p32) * B + (p13 + p31 + p22) + x2m + c24 + cs18a + c1 + ccmn :=
    u1.trans (u2.trans (u3.trans (u4.trans (u5.trans u6))))
  have v1 : (cmnlo * W + s2sh) + (qhi * W + qlo) * (W * W) =
      s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
      (x2m * W + s0csh) * W + (s18b + c1 * W) * W + (c24 + cs18a) * (W * W) := by
    rw [hQ]
    have hcmnW : cmnlo * W + ccmn * (W * W) = (cmnlo + ccmn * W) * W := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    calc (cmnlo * W + s2sh) + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22) + x2m + c24 + cs18a + c1 + ccmn) * (W * W)
        = s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            x2m * (W * W) + c1 * (W * W) + (c24 + cs18a) * (W * W) + (cmnlo * W + ccmn * (W * W)) := by
              simp only [Nat.add_mul]; ac_rfl
      _ = s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            x2m * (W * W) + c1 * (W * W) + (c24 + cs18a) * (W * W) + (s18b + s0csh) * W := by
              rw [hcmnW, hcmn]
      _ = s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            (x2m * W + s0csh) * W + (s18b + c1 * W) * W + (c24 + cs18a) * (W * W) := by
              simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
  have v2 : s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
      (x2m * W + s0csh) * W + (s18b + c1 * W) * W + (c24 + cs18a) * (W * W) = P := by
    rw [e0, hs18b]
    have h18 : (s18a + x1m) * W + (c24 + cs18a) * (W * W) + s2sh =
        (s18a + cs18a * W) * W + c24 * (W * W) + (x1m * W + s2sh) := by
      simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
    have h4 : (s4 + p20) * W + c24 * (W * W) = (s4 + c24 * W) * W + p20 * W := by
      simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
    calc s2sh + (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
          (p03 + p12 + p03' + p21) * B * W + (s18a + x1m) * W + (c24 + cs18a) * (W * W)
        = (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            (p03 + p12 + p03' + p21) * (B * W) +
            ((s18a + x1m) * W + (c24 + cs18a) * (W * W) + s2sh) := by
              simp only [Nat.mul_assoc]; ac_rfl
      _ = (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            (p03 + p12 + p03' + p21) * (B * W) +
            ((s4 + p20) * W + c24 * (W * W) + (p01 + p10) * B) := by
              rw [h18, hs18a, e2]
      _ = (p33 * W + (p23 + p32) * B + (p13 + p31 + p22)) * (W * W) +
            (p03 + p12 + p03' + p21) * (B * W) +
            ((p02 + p11 + p20) * W + (p01 + p10) * B) := by
              rw [h4, hs4]; simp only [Nat.add_mul]
      _ = P := by rw [hP]; simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl
  exact v1.trans v2

public theorem div_rawQ_4x4_algebra
    {P p33 p23 p32 p13 p31 p22 p03 p12 p03' p21 p02 p11 p20 p01 p10 : Nat}
    {s2 c21 c21n x1m s2sh s4 c24 c24n s0a c3a c3an s0b cs0b c3b s0c cs0c c3c x2m s0csh : Nat}
    {s5 c6 c6n x3m s5sh s1 c7 c7n s16a cs16a c2 s18a cs18a awc16b c16b awc17a : Nat}
    {s18b c1 c1n s16c cs16c awc17b s16d cs16d s17c cmnlo ccmn qlo cqlo qhi : Nat}
    (hP : P = p33 * 2 ^ 192 + (p23 + p32) * 2 ^ 160 + (p13 + p31 + p22) * 2 ^ 128 +
      (p03 + p12 + p03' + p21) * 2 ^ 96 + (p02 + p11 + p20) * 2 ^ 64 + (p01 + p10) * 2 ^ 32)
    (hcmn_lt : cmnlo < 2 ^ 64) (hs2sh_lt : s2sh < 2 ^ 64)
    (hs2 : s2 + c21 * 2 ^ 64 = p01 + p10) (hc21 : c21n = c21)
    (hex2 : x1m * 2 ^ 64 + s2sh = (c21n * 2 ^ 64 + s2) * 2 ^ 32)
    (hs4 : s4 + c24 * 2 ^ 64 = p02 + p11) (hc24 : c24n = c24)
    (hs0a : s0a + c3a * 2 ^ 64 = p03 + p12) (hc3a : c3an = c3a)
    (hs0b : s0b + cs0b * 2 ^ 64 = s0a + p03') (hc3b : c3b = c3an + cs0b)
    (hs0c : s0c + cs0c * 2 ^ 64 = s0b + p21) (hc3c : c3c = c3b + cs0c)
    (hex0 : x2m * 2 ^ 64 + s0csh = (c3c * 2 ^ 64 + s0c) * 2 ^ 32)
    (hs5 : s5 + c6 * 2 ^ 64 = p23 + p32) (hc6 : c6n = c6)
    (hex5 : x3m * 2 ^ 64 + s5sh = (c6n * 2 ^ 64 + s5) * 2 ^ 32)
    (hs1 : s1 + c7 * 2 ^ 64 = p13 + p31) (hc7 : c7n = c7)
    (hs16a : s16a + cs16a * 2 ^ 64 = s1 + p22) (hc2 : c2 = c7n + cs16a)
    (hs18a : s18a + cs18a * 2 ^ 64 = s4 + p20)
    (hawc16b : awc16b + c16b * 2 ^ 64 = s16a + c24n + cs18a)
    (hawc17a : awc17a = c2 + p33 + c16b)
    (hs18b : s18b + c1 * 2 ^ 64 = s18a + x1m) (hc1 : c1n = c1)
    (hs16c : s16c + cs16c * 2 ^ 64 = awc16b + s5sh)
    (hawc17b : awc17b = awc17a + x3m + cs16c)
    (hs16d : s16d + cs16d * 2 ^ 64 = s16c + x2m)
    (hs17c : s17c = awc17b + cs16d)
    (hcmn : cmnlo + ccmn * 2 ^ 64 = s18b + s0csh)
    (hqlo : qlo + cqlo * 2 ^ 64 = s16d + c1n + ccmn)
    (hqhi : qhi = s17c + cqlo) :
    qhi * 2 ^ 64 + qlo = P / 2 ^ 128 := by
  have e2 : x1m * 2 ^ 64 + s2sh = (p01 + p10) * 2 ^ 32 := by
    rw [hex2, hc21, Nat.add_comm (c21 * 2 ^ 64) s2, hs2]
  have e5 : x3m * 2 ^ 64 + s5sh = (p23 + p32) * 2 ^ 32 := by
    rw [hex5, hc6, Nat.add_comm (c6 * 2 ^ 64) s5, hs5]
  have e0_sum : c3c * 2 ^ 64 + s0c = p03 + p12 + p03' + p21 := by
    calc c3c * 2 ^ 64 + s0c
        = c3b * 2 ^ 64 + (s0c + cs0c * 2 ^ 64) := by rw [hc3c, Nat.add_mul]; ac_rfl
      _ = c3a * 2 ^ 64 + (s0b + cs0b * 2 ^ 64) + p21 := by rw [hs0c, hc3b, hc3a, Nat.add_mul]; ac_rfl
      _ = (s0a + c3a * 2 ^ 64) + p03' + p21 := by rw [hs0b]; ac_rfl
      _ = p03 + p12 + p03' + p21 := by rw [hs0a]
  have e0 : x2m * 2 ^ 64 + s0csh = (p03 + p12 + p03' + p21) * 2 ^ 32 := by
    rw [hex0, e0_sum]
  have hP' : P = p33 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) + (p23 + p32) * (2 ^ 32 * (2 ^ 64 * 2 ^ 64)) +
      (p13 + p31 + p22) * (2 ^ 64 * 2 ^ 64) + (p03 + p12 + p03' + p21) * (2 ^ 32 * 2 ^ 64) +
      (p02 + p11 + p20) * 2 ^ 64 + (p01 + p10) * 2 ^ 32 := by
    simpa only [show (2 ^ 64 * (2 ^ 64 * 2 ^ 64) : Nat) = 2 ^ 192 by decide,
      show (2 ^ 32 * (2 ^ 64 * 2 ^ 64) : Nat) = 2 ^ 160 by decide,
      show (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 by decide,
      show (2 ^ 32 * 2 ^ 64 : Nat) = 2 ^ 96 by decide] using hP
  have hlow_lt : cmnlo * 2 ^ 64 + s2sh < 2 ^ 128 := by
    have : cmnlo * 2 ^ 64 + s2sh < (2 ^ 64 - 1) * 2 ^ 64 + 2 ^ 64 := by omega
    omega
  have hp := div_rawQ_ring hP' e2 e5 e0 hs4 hc24 hs1 hc7 hs16a hc2 hs18a hawc16b hawc17a
    hs18b hc1 hs16c hawc17b hs16d hs17c hcmn hqlo hqhi
  rw [show (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 128 by decide] at hp
  rw [← hp, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 128),
    Nat.div_eq_of_lt hlow_lt, Nat.zero_add]

public theorem div_rem_mod128_algebra
    {hi_out lo_sum p00 p10 p01 S2 S3 s18 c18 c15n xm s18sh clo xs2 m11 : Nat}
    (hs18 : s18 + c18 * 2 ^ 64 = p10 + p01) (hc15 : c15n = c18)
    (hex18 : xm * 2 ^ 64 + s18sh = (c15n * 2 ^ 64 + s18) * 2 ^ 32)
    (hlo : lo_sum + clo * 2 ^ 64 = p00 + s18sh)
    (hxs2 : xs2 % 2 ^ 64 = S2 % 2 ^ 64)
    (hm11 : m11 = (S3 % 2 ^ 32) * 2 ^ 32)
    (hhi_mod : hi_out % 2 ^ 64 = (xm + xs2 + m11 + clo) % 2 ^ 64) :
    (hi_out * 2 ^ 64 + lo_sum) % 2 ^ 128 =
      (p00 + (p10 + p01) * 2 ^ 32 + S2 * 2 ^ 64 + S3 * 2 ^ 96) % 2 ^ 128 := by
  have e18 : xm * 2 ^ 64 + s18sh = (p10 + p01) * 2 ^ 32 := by
    rw [hex18, hc15, Nat.add_comm (c18 * 2 ^ 64) s18, hs18]
  have h1 : (xm + xs2 + m11 + clo) * 2 ^ 64 + lo_sum =
      p00 + (p10 + p01) * 2 ^ 32 + xs2 * 2 ^ 64 + m11 * 2 ^ 64 := by
    calc (xm + xs2 + m11 + clo) * 2 ^ 64 + lo_sum
        = (xm * 2 ^ 64) + (lo_sum + clo * 2 ^ 64) + xs2 * 2 ^ 64 + m11 * 2 ^ 64 := by
            simp only [Nat.add_mul]; ac_rfl
      _ = (xm * 2 ^ 64 + s18sh) + p00 + xs2 * 2 ^ 64 + m11 * 2 ^ 64 := by rw [hlo]; ac_rfl
      _ = p00 + (p10 + p01) * 2 ^ 32 + xs2 * 2 ^ 64 + m11 * 2 ^ 64 := by rw [e18]; ac_rfl
  have hm_step (a b c : Nat) (h : a % 2 ^ 64 = b % 2 ^ 64) :
      (a * 2 ^ 64 + c) % 2 ^ 128 = (b * 2 ^ 64 + c) % 2 ^ 128 := by
    have ha := Nat.div_add_mod a (2 ^ 64)
    have hb := Nat.div_add_mod b (2 ^ 64)
    have hmul : ∀ x, x * 2 ^ 64 = (x / 2 ^ 64) * 2 ^ 128 + (x % 2 ^ 64) * 2 ^ 64 := by
      intro x; have hx := Nat.div_add_mod x (2 ^ 64)
      calc x * 2 ^ 64 = (2 ^ 64 * (x / 2 ^ 64) + x % 2 ^ 64) * 2 ^ 64 := by rw [hx]
        _ = (x / 2 ^ 64) * 2 ^ 128 + (x % 2 ^ 64) * 2 ^ 64 := by
            rw [Nat.add_mul, show 2 ^ 64 * (x / 2 ^ 64) * 2 ^ 64 = (x / 2 ^ 64) * 2 ^ 128 by
              rw [show (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 by decide]; ac_rfl]
    rw [hmul a, hmul b, Nat.add_assoc, Nat.add_assoc,
      Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, h]
  have hm11_eq : (m11 * 2 ^ 64) % 2 ^ 128 = (S3 * 2 ^ 96) % 2 ^ 128 := by
    rw [hm11]
    have hS3 := Nat.div_add_mod S3 (2 ^ 32)
    have hrhs : S3 * 2 ^ 96 = (S3 / 2 ^ 32) * 2 ^ 128 + (S3 % 2 ^ 32) * 2 ^ 32 * 2 ^ 64 := by
      calc S3 * 2 ^ 96 = (2 ^ 32 * (S3 / 2 ^ 32) + S3 % 2 ^ 32) * 2 ^ 96 := by rw [hS3]
        _ = (S3 / 2 ^ 32) * 2 ^ 128 + (S3 % 2 ^ 32) * 2 ^ 32 * 2 ^ 64 := by
            rw [Nat.add_mul, show 2 ^ 32 * (S3 / 2 ^ 32) * 2 ^ 96 = (S3 / 2 ^ 32) * 2 ^ 128 by
              rw [show (2 ^ 128 : Nat) = 2 ^ 32 * 2 ^ 96 by decide]; ac_rfl,
              show (S3 % 2 ^ 32) * 2 ^ 96 = (S3 % 2 ^ 32) * 2 ^ 32 * 2 ^ 64 by
              rw [show (2 ^ 96 : Nat) = 2 ^ 32 * 2 ^ 64 by decide]; ac_rfl]
    rw [hrhs, Nat.mul_add_mod_self_right]
  rw [hm_step hi_out (xm + xs2 + m11 + clo) lo_sum hhi_mod, h1]
  have hre1 : p00 + (p10 + p01) * 2 ^ 32 + xs2 * 2 ^ 64 + m11 * 2 ^ 64 =
      xs2 * 2 ^ 64 + (p00 + (p10 + p01) * 2 ^ 32 + m11 * 2 ^ 64) := by ac_rfl
  have hre2 : S2 * 2 ^ 64 + (p00 + (p10 + p01) * 2 ^ 32 + m11 * 2 ^ 64) =
      (p00 + (p10 + p01) * 2 ^ 32 + S2 * 2 ^ 64) + m11 * 2 ^ 64 := by ac_rfl
  rw [hre1, hm_step xs2 S2 _ hxs2, hre2, Nat.add_mod, hm11_eq, ← Nat.add_mod]

public theorem mul128_limbs_mod (q_hi q_lo b_hi b_lo : Nat) :
    let q0 := q_lo % 2 ^ 32; let q1 := q_lo / 2 ^ 32
    let q2 := q_hi % 2 ^ 32; let q3 := q_hi / 2 ^ 32
    let b0 := b_lo % 2 ^ 32; let b1 := b_lo / 2 ^ 32
    let b2 := b_hi % 2 ^ 32; let b3 := b_hi / 2 ^ 32
    ((q_hi * 2 ^ 64 + q_lo) * (b_hi * 2 ^ 64 + b_lo)) % 2 ^ 128 =
      (q0 * b0 + (q1 * b0 + q0 * b1) * 2 ^ 32 +
        (q1 * b1 + q0 * b2 + q2 * b0) * 2 ^ 64 +
        (q0 * b3 + q3 * b0 + q1 * b2 + q2 * b1) * 2 ^ 96) % 2 ^ 128 := by
  intro q0 q1 q2 q3 b0 b1 b2 b3
  have hqlo : q_lo = q1 * 2 ^ 32 + q0 := by dsimp only [q1, q0]; rw [Nat.mul_comm]; exact (Nat.div_add_mod q_lo _).symm
  have hqhi : q_hi = q3 * 2 ^ 32 + q2 := by dsimp only [q3, q2]; rw [Nat.mul_comm]; exact (Nat.div_add_mod q_hi _).symm
  have hblo : b_lo = b1 * 2 ^ 32 + b0 := by dsimp only [b1, b0]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b_lo _).symm
  have hbhi : b_hi = b3 * 2 ^ 32 + b2 := by dsimp only [b3, b2]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b_hi _).symm
  rw [hqhi, hqlo, hbhi, hblo]
  have hsplit := poly_4x4_split q3 q2 q1 q0 b3 b2 b1 b0 (2 ^ 32)
  have hp64 : (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 := by decide
  have hp96 : (2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 96 := by decide
  have hp128 : (2 ^ 32 * 2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 128 := by decide
  rw [hp64, hp96, hp128] at hsplit
  rw [hsplit, Nat.mul_add_mod_self_right]
  refine congrArg (· % 2 ^ 128) ?_
  generalize (2 ^ 32 : Nat) = B; generalize (2 ^ 64 : Nat) = W; generalize (2 ^ 96 : Nat) = K
  grind

/-! ## 3. BitVec Helpers for NR Step, Subnormal Normalization, & Unpacking -/

public theorem umulh64_toNat (a b : BitVec 64) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  have ha : a.toNat < 2 ^ 128 := Nat.lt_trans a.isLt (by decide)
  have hb : b.toNat < 2 ^ 128 := Nat.lt_trans b.isLt (by decide)
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' a.isLt b.isLt; exact Nat.lt_of_lt_of_le this (by decide)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hmul]
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa using hmul)
  exact Nat.mod_eq_of_lt hdiv

public theorem extractLsb_append64_toNat (hi lo : BitVec 64) {s : Nat} (_hs : s ≤ 64) :
    ((hi ++ lo).extractLsb' s 64).toNat = ((hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ s) % 2 ^ 64 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append]
  have hor : (hi.toNat <<< 64 ||| lo.toNat) = hi.toNat * 2 ^ 64 + lo.toNat := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  rw [hor, Nat.shiftRight_eq_div_pow]

public theorem div_nr_step_bv (x0 r : BitVec 64) :
    let p := ((r.zeroExtend 128 * x0.zeroExtend 128) >>> 64).truncate 64
    let m := 0#64 - p * r
    let negP := 0#64 - p
    let hi := ((r.zeroExtend 128 * negP.zeroExtend 128) >>> 64).truncate 64
    ((hi ++ m).extractLsb' 63 64).toNat = divNr64Step x0.toNat r.toNat := by
  intro p m negP hi
  have hp : p.toNat = (r.toNat * x0.toNat) / 2 ^ 64 := umulh64_toNat r x0
  have hnegP : negP.toNat = (2 ^ 64 - p.toNat) % 2 ^ 64 := by
    dsimp only [negP]; rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero]
  have hm_eq : m = r * negP := by
    dsimp only [m, negP]
    rw [BitVec.zero_sub, BitVec.zero_sub, ← BitVec.neg_mul, BitVec.mul_comm]
  have hhi : hi.toNat = (r.toNat * negP.toNat) / 2 ^ 64 := umulh64_toNat r negP
  have hm : m.toNat = (r.toNat * negP.toNat) % 2 ^ 64 := by rw [hm_eq, BitVec.toNat_mul]
  have hex : ((hi ++ m).extractLsb' 63 64).toNat =
      ((hi.toNat * 2 ^ 64 + m.toNat) / 2 ^ 63) % 2 ^ 64 :=
    extractLsb_append64_toNat hi m (by decide)
  rw [hex, hhi, hm]
  have hcomb : ((r.toNat * negP.toNat) / 2 ^ 64) * 2 ^ 64 + (r.toNat * negP.toNat) % 2 ^ 64 =
      r.toNat * negP.toNat := by omega
  dsimp only [divNr64Step]
  rw [hcomb, hnegP, hp]

public theorem div_nr_step_bv_comm (x0 r : BitVec 64) :
    let p := ((x0.zeroExtend 128 * r.zeroExtend 128) >>> 64).truncate 64
    let m := 0#64 - p * r
    let negP := 0#64 - p
    let hi := ((negP.zeroExtend 128 * r.zeroExtend 128) >>> 64).truncate 64
    ((hi ++ m).extractLsb' 63 64).toNat = divNr64Step x0.toNat r.toNat := by
  dsimp only []
  rw [BitVec.mul_comm (x0.zeroExtend 128) (r.zeroExtend 128)]
  generalize hp : (((r.zeroExtend 128 * x0.zeroExtend 128) >>> 64).truncate 64) = p
  rw [BitVec.mul_comm ((0#64 - p).zeroExtend 128) (r.zeroExtend 128), ← hp]
  exact div_nr_step_bv x0 r

/-- Subnormal 128-bit normalization from leading-zero counts matching `B30` / `B37`. -/
public theorem subnorm_norm_128 {hi lo : BitVec 64} {cHi cLo : Nat}
    (hhi_lt : hi.toNat < 2 ^ 48) (hnz : hi ≠ 0#64 ∨ lo ≠ 0#64)
    (hcHi : hi ≠ 0#64 → cHi = 63 - Nat.log2 hi.toNat)
    (hcLo : lo ≠ 0#64 → cLo = 63 - Nat.log2 lo.toNat) :
    let m : Nat := hi.toNat * 2 ^ 64 + lo.toNat
    let c : Nat := if hi ≠ 0#64 then cHi else cLo + 64
    let s : Nat := c - 15
    1 ≤ s ∧ s ≤ 112 ∧
    c = 127 - Nat.log2 m ∧
    s = 112 - Nat.log2 m ∧
    2 ^ 112 ≤ m * 2 ^ s ∧ m * 2 ^ s < 2 ^ 113 := by
  intro m c s
  have hm_pos : 0 < m := by
    rcases hnz with h | h
    · have : 0 < hi.toNat := Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
      dsimp only [m]; omega
    · have : 0 < lo.toNat := Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
      dsimp only [m]; omega
  have hm_lt : m < 2 ^ 112 := by
    have : lo.toNat < 2 ^ 64 := lo.isLt
    dsimp only [m]; omega
  have hc_eq : c = 127 - Nat.log2 m := by
    by_cases hhi : hi ≠ 0#64
    · dsimp only [c]; rw [ite_eq_left_iff.mpr (fun h => absurd hhi h), hcHi hhi]
      have hhipos : 0 < hi.toNat := Nat.pos_of_ne_zero fun h0 => hhi (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hlog_hi : Nat.log2 hi.toNat < 48 := (Nat.log2_lt (Nat.ne_of_gt hhipos)).mpr hhi_lt
      have hlog_m : Nat.log2 m = Nat.log2 hi.toNat + 64 := by
        have hlo1 : 2 ^ (Nat.log2 hi.toNat + 64) ≤ m := by
          rw [Nat.pow_add]
          have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.log2_self_le (Nat.ne_of_gt hhipos))
          exact Nat.le_trans h1 (Nat.le_add_right _ _)
        have hhi1 : m < 2 ^ (Nat.log2 hi.toNat + 64 + 1) := by
          have hlt0 := (Nat.log2_lt (Nat.ne_of_gt hhipos)).mp (Nat.lt_succ_self _)
          have h1 : hi.toNat + 1 ≤ 2 ^ (Nat.log2 hi.toNat + 1) := hlt0
          have h2 := Nat.mul_le_mul_right (2 ^ 64) h1
          have hlo : lo.toNat < 2 ^ 64 := lo.isLt
          have hp : 2 ^ (Nat.log2 hi.toNat + 1) * 2 ^ 64 = 2 ^ (Nat.log2 hi.toNat + 64 + 1) := by
            rw [← Nat.pow_add, Nat.add_right_comm]
          dsimp only [m]; rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hge := (Nat.le_log2 (Nat.ne_of_gt hm_pos)).mpr hlo1
        have hlt := (Nat.log2_lt (Nat.ne_of_gt hm_pos)).mpr hhi1
        omega
      omega
    · have hhi0 : hi = 0#64 := Classical.not_not.mp hhi
      have hlo : lo ≠ 0#64 := hnz.resolve_left hhi
      have hm_eq : m = lo.toNat := by dsimp only [m]; rw [hhi0]; simp
      dsimp only [c]; rw [ite_eq_right_iff.mpr (fun h => absurd h hhi), hcLo hlo, hm_eq]
      have hlopos : 0 < lo.toNat := Nat.pos_of_ne_zero fun h0 => hlo (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hlog_lo : Nat.log2 lo.toNat < 64 := (Nat.log2_lt (Nat.ne_of_gt hlopos)).mpr lo.isLt
      omega
  have hlog_lt : Nat.log2 m < 112 := (Nat.log2_lt (Nat.ne_of_gt hm_pos)).mpr hm_lt
  have hs_eq : s = 112 - Nat.log2 m := by dsimp only [s]; omega
  have h1 : 2 ^ 112 ≤ m * 2 ^ s := by
    have := Nat.log2_self_le (Nat.ne_of_gt hm_pos)
    have hmul := Nat.mul_le_mul_right (2 ^ s) this
    rw [← Nat.pow_add, show Nat.log2 m + s = 112 by omega] at hmul
    exact hmul
  have h2 : m * 2 ^ s < 2 ^ 113 := by
    have := (Nat.log2_lt (Nat.ne_of_gt hm_pos)).mp (Nat.lt_succ_self _)
    have hmul := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos s)
    rw [← Nat.pow_add, show Nat.log2 m + 1 + s = 113 by omega] at hmul
    exact hmul
  exact ⟨by omega, by omega, hc_eq, hs_eq, h1, h2⟩

/-! ## 4. Unified `fpDivRN` Equivalence on Non-Underflow Finite Inputs -/

private theorem log2_add_shift {q r k : Nat} (hq : 0 < q) (hr : r < 2 ^ k) :
    Nat.log2 (q * 2 ^ k + r) = Nat.log2 q + k := by
  have hpos : 0 < q * 2 ^ k + r := Nat.lt_of_lt_of_le (Nat.mul_pos hq (Nat.two_pow_pos k)) (Nat.le_add_right _ _)
  have hlo : 2 ^ (Nat.log2 q + k) ≤ q * 2 ^ k + r := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hq))) (Nat.le_add_right _ _)
  have hhi : q * 2 ^ k + r < 2 ^ (Nat.log2 q + k + 1) := by
    have hq_lt : q < 2 ^ (Nat.log2 q + 1) := (Nat.log2_lt (Nat.ne_of_gt hq)).mp (Nat.lt_succ_self _)
    have hq_le : q + 1 ≤ 2 ^ (Nat.log2 q + 1) := hq_lt
    have hmul := Nat.mul_le_mul_right (2 ^ k) hq_le
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show Nat.log2 q + 1 + k = Nat.log2 q + k + 1 by omega] at hmul
    omega
  have hge := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hlo
  have hlt := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hhi
  omega

private theorem log2_pow_eq (n : Nat) : Nat.log2 (2 ^ n) = n := by
  have hpos : 2 ^ n ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos n)
  have hge := (Nat.le_log2 hpos).mpr (Nat.le_refl _)
  have hlt := (Nat.log2_lt hpos).mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  omega

private theorem log2_of_bounds {x n : Nat} (hlo : 2 ^ n ≤ x) (hhi : x < 2 ^ (n + 1)) :
    Nat.log2 x = n := by
  have hpos : x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) hlo)
  have hge := (Nat.le_log2 hpos).mpr hlo
  have hlt := (Nat.log2_lt hpos).mpr hhi
  omega

private theorem fpRshiftWithRoundSticky_eq {maxShift sig rshift : Nat} {stickyIn : Bool}
    (hle : rshift ≤ maxShift) (hpos : 1 ≤ rshift) :
    fpRshiftWithRoundSticky maxShift sig rshift stickyIn =
      (sig / 2 ^ rshift,
       decide (2 ^ (rshift - 1) ≤ sig % 2 ^ rshift),
       (sig % 2 ^ (rshift - 1) != 0) || stickyIn) := by
  unfold fpRshiftWithRoundSticky
  have hnotgt : ¬ (rshift > maxShift) := Nat.not_lt.mpr hle
  simp only [hnotgt, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod]
  have hrbit : (sig / 2 ^ (rshift - 1) &&& 1 != 0) = decide (2 ^ (rshift - 1) ≤ sig % 2 ^ rshift) := by
    have hpow : 2 ^ rshift = 2 ^ (rshift - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hmod1 : (sig / 2 ^ (rshift - 1)) &&& 1 = (sig / 2 ^ (rshift - 1)) % 2 := by
      exact Nat.and_two_pow_sub_one_eq_mod (sig / 2 ^ (rshift - 1)) 1
    have hdivmod : sig % (2 ^ (rshift - 1) * 2) =
        ((sig / 2 ^ (rshift - 1)) % 2) * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1) := by
      have h1 := Nat.div_add_mod sig (2 ^ (rshift - 1))
      have h2 := Nat.div_add_mod (sig / 2 ^ (rshift - 1)) 2
      have h3 : sig = (sig / 2 ^ (rshift - 1) / 2) * (2 ^ (rshift - 1) * 2) +
          ((sig / 2 ^ (rshift - 1)) % 2 * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1)) := by
        calc sig = 2 ^ (rshift - 1) * (sig / 2 ^ (rshift - 1)) + sig % 2 ^ (rshift - 1) := h1.symm
          _ = 2 ^ (rshift - 1) * (2 * (sig / 2 ^ (rshift - 1) / 2) + (sig / 2 ^ (rshift - 1)) % 2) +
                sig % 2 ^ (rshift - 1) := by rw [h2]
          _ = (sig / 2 ^ (rshift - 1) / 2) * (2 ^ (rshift - 1) * 2) +
                ((sig / 2 ^ (rshift - 1)) % 2 * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1)) := by
                rw [Nat.mul_add]; ac_rfl
      have hlt : (sig / 2 ^ (rshift - 1)) % 2 * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1) < 2 ^ (rshift - 1) * 2 := by
        have hrem1 := Nat.mod_lt (sig / 2 ^ (rshift - 1)) (by decide : 0 < 2)
        have hrem2 := Nat.mod_lt sig (Nat.two_pow_pos (rshift - 1))
        have : (sig / 2 ^ (rshift - 1)) % 2 ≤ 1 := by omega
        have := Nat.mul_le_mul_right (2 ^ (rshift - 1)) this
        omega
      calc sig % (2 ^ (rshift - 1) * 2)
          = ((sig / 2 ^ (rshift - 1) / 2) * (2 ^ (rshift - 1) * 2) +
              ((sig / 2 ^ (rshift - 1)) % 2 * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1))) %
              (2 ^ (rshift - 1) * 2) := congrArg (· % _) h3
        _ = ((sig / 2 ^ (rshift - 1)) % 2) * 2 ^ (rshift - 1) + sig % 2 ^ (rshift - 1) := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod1, hpow, hdivmod]
    have hrem1 := Nat.mod_lt (sig / 2 ^ (rshift - 1)) (by decide : 0 < 2)
    have hrem2 := Nat.mod_lt sig (Nat.two_pow_pos (rshift - 1))
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · intro hne
      have h1 : (sig / 2 ^ (rshift - 1)) % 2 = 1 := by omega
      rw [h1, Nat.one_mul]; exact Nat.le_add_right _ _
    · intro hge h0
      rw [h0, Nat.zero_mul, Nat.zero_add] at hge
      omega
  rw [hrbit]

private theorem pow2_cross_le {a b k1 k2 l1 l2 : Nat}
    (h1 : a * 2 ^ k1 ≤ b * 2 ^ l1) (heq : k1 + l2 = l1 + k2) :
    a * 2 ^ k2 ≤ b * 2 ^ l2 := by
  have hm := Nat.mul_le_mul_right (2 ^ l2) h1
  have hL : (a * 2 ^ k2) * 2 ^ l1 = (a * 2 ^ k1) * 2 ^ l2 := by
    calc (a * 2 ^ k2) * 2 ^ l1 = a * (2 ^ k2 * 2 ^ l1) := by ac_rfl
      _ = a * 2 ^ (l1 + k2) := by rw [← Nat.pow_add, Nat.add_comm]
      _ = a * 2 ^ (k1 + l2) := by rw [← heq]
      _ = (a * 2 ^ k1) * 2 ^ l2 := by rw [Nat.pow_add]; ac_rfl
  have hR : (b * 2 ^ l2) * 2 ^ l1 = (b * 2 ^ l1) * 2 ^ l2 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right (by rw [hL, hR]; exact hm) (Nat.two_pow_pos l1)

/-- Unified finite non-underflow equivalence between `divCore` and `fpRoundDyadicRN` inside `fpDivRN`.
    Handles all three valid non-underflow regimes:
    - `16384 ≤ expS` (overflow to `±Inf`),
    - `-16382 ≤ expS ≤ 16383` (normal result, including carry-out at `expS = 16383` to `±Inf`),
    - `expS = -16383` with carry into `minNormal` (`q = 2^113 - 1 ∧ sigB' ≤ rem`). -/
public theorem fpRoundDyadicRN_div_of_divCore
    {signOut : Bool} {sigA sigB sa sb q rem s : Nat} {expA expB expS : Int}
    (hsa : sa ≤ 112) (hsb : sb ≤ 112)
    (hs : s = 112 ∨ s = 113)
    (hB_lo : 2 ^ 112 ≤ sigB * 2 ^ sb) (hB_hi : sigB * 2 ^ sb < 2 ^ 113)
    (hq_lo : 2 ^ 112 ≤ q) (hq_hi : q < 2 ^ 113)
    (hrem_eq : q * (sigB * 2 ^ sb) + rem = (sigA * 2 ^ sa) * 2 ^ s)
    (hrem_hi : 2 * rem < 3 * (sigB * 2 ^ sb))
    (hrem_ne : 2 * rem ≠ sigB * 2 ^ sb)
    (hexpS : expS = (expA - Int.ofNat sa) - (expB - Int.ofNat sb) + 112 - Int.ofNat s)
    (hNoUdf : if 0 ≤ expA - expB + 16382
              then sigB ≤ sigA * 2 ^ (expA - expB + 16382).toNat
              else sigB * 2 ^ (-(expA - expB + 16382)).toNat ≤ sigA) :
    let num : Nat := sigA <<< 228
    let roundBit : Nat := if sigB * 2 ^ sb ≤ 2 * rem then 1 else 0
    (-16383 : Int) ≤ expS ∧
    (expS = -16383 → q = 2 ^ 113 - 1 ∧ sigB * 2 ^ sb ≤ rem) ∧
    fpRoundDyadicRN fpFormat128 signOut (num / sigB) (expA - expB - 228) (num % sigB != 0) =
      (if 16384 ≤ expS then
        fpFormat128.packInf signOut
      else if expS = -16383 then
        fpFormat128.packNat signOut 1 0
      else if q + roundBit = 2 ^ 113 then
        if expS = 16383 then fpFormat128.packInf signOut
        else fpFormat128.packNat signOut (expS + 16384).toNat 0
      else
        fpFormat128.packNat signOut (expS + 16383).toNat (q + roundBit - 2 ^ 112))
    := by
  intro num roundBit
  let sigA' := sigA * 2 ^ sa
  let sigB' := sigB * 2 ^ sb
  have hB_pos : 0 < sigB := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hB_lo
  have hB'_pos : 0 < sigB' := Nat.lt_of_lt_of_le (by decide) hB_lo
  -- Step 1: When `expS < -16382`, translate `hNoUdf` into `sigB' * 2^(112 + d) ≤ q * sigB' + rem`
  have hneg_ge : ∀ (d : Nat), expS + 16382 = -(d : Int) → sigB' * 2 ^ (112 + d) ≤ q * sigB' + rem := by
    intro d hd
    rw [hrem_eq]
    have hL : sigB' * 2 ^ (112 + d) = sigB * 2 ^ (sb + 112 + d) := by
      dsimp only [sigB']; rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
    have hR : sigA' * 2 ^ s = sigA * 2 ^ (sa + s) := by
      dsimp only [sigA']; rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [hL, hR]
    simp only [Int.ofNat_eq_natCast] at hexpS
    by_cases he1 : 0 ≤ expA - expB + 16382
    · simp only [he1, ↓reduceIte] at hNoUdf
      exact pow2_cross_le (k1 := 0) (by simpa using hNoUdf) (by omega)
    · simp only [he1, ↓reduceIte] at hNoUdf
      exact pow2_cross_le (l1 := 0) (by simpa using hNoUdf) (by omega)
  -- Step 2: Deduce `-16383 ≤ expS` and the exact boundary condition at `expS = -16383`
  have hexpS_ge : -16383 ≤ expS := by
    apply Classical.byContradiction; intro hlt
    have hd_ge2 : 2 ≤ (-(expS + 16382)).toNat := by omega
    have hge := hneg_ge (-(expS + 16382)).toNat (by omega)
    have hpow : 2 ^ 114 ≤ 2 ^ (112 + (-(expS + 16382)).toNat) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : sigB' * 2 ^ 114 ≤ q * sigB' + rem :=
      Nat.le_trans (Nat.mul_le_mul_left sigB' hpow) hge
    have h2 : 2 * (q * sigB' + rem) < 2 * (2 ^ 113 * sigB') + sigB' := by
      have hq' : q ≤ 2 ^ 113 - 1 := by omega
      have hmul := Nat.mul_le_mul_right sigB' hq'
      rw [Nat.sub_mul, Nat.one_mul] at hmul
      omega
    have h3 : 2 * (sigB' * 2 ^ 114) = 4 * (2 ^ 113 * sigB') := by
      rw [show (2 ^ 114 : Nat) = 2 * 2 ^ 113 by decide]; ac_rfl
    omega
  have hexpS_m16383 : expS = -16383 → q = 2 ^ 113 - 1 ∧ sigB' ≤ rem := by
    intro hEq
    have hge := hneg_ge 1 (by omega)
    rw [show (112 + 1 : Nat) = 113 by decide] at hge
    have hq_le : q ≤ 2 ^ 113 - 1 := by omega
    have hq_eq : q = 2 ^ 113 - 1 := by
      apply Classical.byContradiction; intro hne
      have hq_le2 : q ≤ 2 ^ 113 - 2 := by omega
      have hmul := Nat.mul_le_mul_right sigB' hq_le2
      rw [Nat.sub_mul] at hmul
      have hsub : 2 * (2 ^ 113 * sigB' - 2 * sigB') + 2 * rem < 2 * (sigB' * 2 ^ 113) := by
        have : 2 * sigB' ≤ 2 ^ 113 * sigB' := Nat.mul_le_mul_right sigB' (by decide)
        omega
      omega
    subst hq_eq
    have hrem_ge : sigB' ≤ rem := by
      rw [Nat.sub_mul, Nat.one_mul] at hge
      have : sigB' ≤ 2 ^ 113 * sigB' := by
        simpa using Nat.mul_le_mul_right sigB' (by decide : 1 ≤ 2 ^ 113)
      omega
    exact ⟨rfl, hrem_ge⟩
  refine ⟨hexpS_ge, hexpS_m16383, ?_⟩
  -- Step 3: Exact quotient/remainder `(qTrue, rTrue)` of `(sigA' * 2^s) / sigB'`
  let qTrue : Nat := if sigB' ≤ rem then q + 1 else q
  let rTrue : Nat := if sigB' ≤ rem then rem - sigB' else rem
  have hqr_eq : qTrue * sigB' + rTrue = sigA' * 2 ^ s := by
    dsimp only [qTrue, rTrue]; split
    · rename_i hle
      rw [Nat.add_mul, Nat.one_mul]
      have : q * sigB' + sigB' + (rem - sigB') = q * sigB' + rem := by omega
      rw [this, hrem_eq]
    · exact hrem_eq
  have hrTrue_lt : rTrue < sigB' := by
    dsimp only [rTrue]; split <;> omega
  have hrTrue_ne : 2 * rTrue ≠ sigB' := by
    dsimp only [rTrue]; split <;> omega
  -- Step 4: Relate `num / sigB` and `num % sigB` to `(qTrue, rTrue)` with `k := 228 + sb - sa - s ≥ 3`
  let k : Nat := 228 + sb - sa - s
  have hk_ge : 3 ≤ k := by dsimp only [k]; omega
  have hnum_eq : num * 2 ^ sb = (qTrue * 2 ^ k) * sigB' + rTrue * 2 ^ k := by
    have hshift : num = sigA * 2 ^ 228 := Nat.shiftLeft_eq sigA 228
    have hexp : 228 + sb = sa + s + k := by dsimp only [k]; omega
    calc num * 2 ^ sb = sigA * (2 ^ 228 * 2 ^ sb) := by rw [hshift, Nat.mul_assoc]
      _ = sigA * 2 ^ (sa + s + k) := by rw [← Nat.pow_add, hexp]
      _ = (sigA' * 2 ^ s) * 2 ^ k := by
          dsimp only [sigA']; rw [Nat.pow_add, Nat.pow_add]; ac_rfl
      _ = (qTrue * sigB' + rTrue) * 2 ^ k := by rw [hqr_eq]
      _ = (qTrue * 2 ^ k) * sigB' + rTrue * 2 ^ k := by rw [Nat.add_mul]; ac_rfl
  have hQ_eq : num / sigB = qTrue * 2 ^ k + (rTrue * 2 ^ k) / sigB' := by
    have h1 : num / sigB = (num * 2 ^ sb) / sigB' := by
      dsimp only [sigB']
      exact (Nat.mul_div_mul_right num sigB (Nat.two_pow_pos sb)).symm
    rw [h1, hnum_eq, Nat.mul_comm (qTrue * 2 ^ k) sigB', Nat.mul_add_div hB'_pos]
  have hR_iff : (num % sigB != 0) = ((rTrue * 2 ^ k) % sigB' != 0) := by
    have hmod : (num * 2 ^ sb) % sigB' = (num % sigB) * 2 ^ sb := by
      dsimp only [sigB']; exact Nat.mul_mod_mul_right (2 ^ sb) num sigB
    have hmod2 : (num * 2 ^ sb) % sigB' = (rTrue * 2 ^ k) % sigB' := by
      rw [hnum_eq, Nat.mul_add_mod_self_right]
    rw [hmod2] at hmod
    have hp : 0 < 2 ^ sb := Nat.two_pow_pos sb
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne h0; apply hne
      have : (num % sigB) * 2 ^ sb = 0 := by rw [← hmod, h0]
      exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hp)
    · intro hne h0; apply hne
      rw [hmod, h0, Nat.zero_mul]
  have hfrac_lt : (rTrue * 2 ^ k) / sigB' < 2 ^ k :=
    (Nat.div_lt_iff_lt_mul hB'_pos).mpr (by
      rw [Nat.mul_comm (2 ^ k) sigB']
      exact Nat.mul_lt_mul_of_pos_right hrTrue_lt (Nat.two_pow_pos k))
  let Q := num / sigB
  let frac := (rTrue * 2 ^ k) / sigB'
  let sticky0 := (rTrue * 2 ^ k) % sigB' != 0
  have hQ_pos : 0 < Q := by
    have hqT_pos : 0 < qTrue := by dsimp only [qTrue]; split <;> omega
    dsimp only [Q]; rw [hQ_eq]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hqT_pos (Nat.two_pow_pos k)) (Nat.le_add_right _ _)
  have hQ_ne0 : (Q == 0) = false := beq_false_of_ne (Nat.ne_of_gt hQ_pos)
  have hexp_link : (expA - expB - 228) + (k : Int) = expS - 112 := by
    dsimp only [k]; simp only [Int.ofNat_eq_natCast] at hexpS ⊢; omega
  -- Unfold `fpRoundDyadicRN`
  unfold fpRoundDyadicRN
  rw [hR_iff]
  change (if (Q == 0 && !sticky0) = true then fpFormat128.packZero signOut else _) = _
  rw [hQ_ne0, Bool.false_and]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show fpFormat128.fracBits = 112 by decide,
    show fpFormat128.minExp2 = -16494 by decide,
    show fpFormat128.maxExp2 = 16271 by decide]
  -- Split on whether `qTrue = 2^113` (exact carry-out from `q = 2^113 - 1 ∧ sigB' ≤ rem`) vs `2^112 ≤ qTrue < 2^113`
  by_cases hqT_carry : qTrue = 2 ^ 113
  · -- Case A: `qTrue = 2^113` (`q = 2^113 - 1`, `sigB' ≤ rem`, `2 * rTrue < sigB'`, `roundBit = 1`)
    have hq_max : q = 2 ^ 113 - 1 := by dsimp only [qTrue] at hqT_carry; split at hqT_carry <;> omega
    have hrem_ge : sigB' ≤ rem := by dsimp only [qTrue] at hqT_carry; split at hqT_carry <;> omega
    have hrb_one : roundBit = 1 := by
      dsimp only [roundBit]
      exact ite_eq_left_iff.mpr fun h => absurd (by dsimp only [sigB'] at hrem_ge; omega) h
    have hlogQ : (num / sigB).log2 = 113 + k := by
      rw [hQ_eq, hqT_carry, log2_add_shift (by decide) hfrac_lt, log2_pow_eq]
    have hexpNorm : (expA - expB - 228) + Int.ofNat (113 + k + 1) - Int.ofNat (112 + 1) = expS + 1 - 112 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hnotTiny : decide (expS + 1 - 112 < -16494) = false := decide_eq_false (by omega)
    have hshift_neg : ¬ ((expA - expB - 228) - (expS + 1 - 112) ≥ 0) := by omega
    have hneg_shift : (-((expA - expB - 228) - (expS + 1 - 112))).toNat = k + 1 := by omega
    have hrshift_val : fpRshiftWithRoundSticky (113 + k + 1 + 1) (num / sigB) (k + 1)
        (rTrue * 2 ^ k % sigB' != 0) =
        (2 ^ 112, false, ((num / sigB) % 2 ^ k != 0) || (rTrue * 2 ^ k % sigB' != 0)) := by
      rw [fpRshiftWithRoundSticky_eq (by omega) (by omega)]
      have hpow113 : 2 ^ 113 * 2 ^ k = 2 ^ (k + 1) * 2 ^ 112 := by
        rw [← Nat.pow_add, ← Nat.pow_add, show 113 + k = k + 1 + 112 by omega]
      have hdiv : (num / sigB) / 2 ^ (k + 1) = 2 ^ 112 := by
        rw [hQ_eq, hqT_carry, hpow113, Nat.mul_add_div (Nat.two_pow_pos (k + 1)),
          Nat.div_eq_of_lt (Nat.lt_trans hfrac_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))),
          Nat.add_zero]
      have hmod : (num / sigB) % 2 ^ (k + 1) = frac := by
        dsimp only [frac]
        rw [hQ_eq, hqT_carry, hpow113, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (Nat.lt_trans hfrac_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))]
      have hnot_ge : decide (2 ^ (k + 1 - 1) ≤ (num / sigB) % 2 ^ (k + 1)) = false := by
        rw [hmod, show k + 1 - 1 = k by omega]; exact decide_eq_false (Nat.not_le.mpr hfrac_lt)
      rw [hdiv, hnot_ge, show k + 1 - 1 = k by omega]
    simp only [hlogQ, hexpNorm, hnotTiny, Bool.false_eq_true, ↓reduceIte, hshift_neg, hneg_shift,
      hrshift_val, Bool.false_and]
    have hnot_carry2 : ¬ (2 ^ 112 ≥ 1 <<< (112 + 1)) := by decide
    simp only [hnot_carry2, ↓reduceIte, show (1 <<< 112 : Nat) = 2 ^ 112 by decide,
      Nat.sub_self, Nat.lt_irrefl]
    by_cases h16384 : 16384 ≤ expS
    · have hgt : expS + 1 - 112 > 16271 := by omega
      simp only [h16384, hgt, ↓reduceIte]
    · by_cases hm : expS = -16383
      · have hnotgt : ¬ (expS + 1 - 112 > 16271) := by omega
        have hb1 : (expS + 1 - 112 - -16494 + 1).toNat = 1 := by omega
        simp only [h16384, hnotgt, hb1, ↓reduceIte]; simp only [hm, ↓reduceIte]
      · have hqR_eq : q + roundBit = 2 ^ 113 := by omega
        by_cases h16383 : expS = 16383
        · have hgt : expS + 1 - 112 > 16271 := by omega
          simp only [h16384, hm, hqR_eq, hgt, ↓reduceIte]; simp only [h16383, ↓reduceIte]
        · have hnotgt : ¬ (expS + 1 - 112 > 16271) := by omega
          have hb : (expS + 1 - 112 - -16494 + 1).toNat = (expS + 16384).toNat := by omega
          simp only [h16384, hm, hqR_eq, h16383, hnotgt, hb, ↓reduceIte]
  · -- Case B: `2^112 ≤ qTrue < 2^113` (so `expS ≠ -16383`!)
    have hqT_lo : 2 ^ 112 ≤ qTrue := by dsimp only [qTrue]; split <;> omega
    have hqT_hi : qTrue < 2 ^ 113 := by
      by_cases hrm : sigB' ≤ rem <;> simp only [qTrue, hrm, ↓reduceIte] at hqT_carry ⊢ <;> omega
    have hexpS_ne_m : expS ≠ -16383 := by
      intro hEq; have ⟨hqm, hrm⟩ := hexpS_m16383 hEq
      apply hqT_carry; dsimp only [qTrue]; simp only [hrm, ↓reduceIte]; omega
    have hlogQ : (num / sigB).log2 = 112 + k := by
      rw [hQ_eq, log2_add_shift (by omega) hfrac_lt, log2_of_bounds hqT_lo hqT_hi]
    have hexpNorm : (expA - expB - 228) + Int.ofNat (112 + k + 1) - Int.ofNat (112 + 1) = expS - 112 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hnotTiny : decide (expS - 112 < -16494) = false := decide_eq_false (by omega)
    have hshift_neg : ¬ ((expA - expB - 228) - (expS - 112) ≥ 0) := by omega
    have hneg_shift : (-((expA - expB - 228) - (expS - 112))).toNat = k := by omega
    have hQ_div : (num / sigB) / 2 ^ k = qTrue := by
      rw [hQ_eq, Nat.mul_comm qTrue, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hfrac_lt, Nat.add_zero]
    have hQ_mod : (num / sigB) % 2 ^ k = frac := by
      dsimp only [frac]; rw [hQ_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hfrac_lt]
    -- Show rounding decision `inc` matches `2 * rTrue > sigB'`
    have hinc_eq : (decide (2 ^ (k - 1) ≤ rTrue * 2 ^ k / sigB') &&
        (((num / sigB) % 2 ^ (k - 1) != 0) || (rTrue * 2 ^ k % sigB' != 0) || ((qTrue &&& 1) != 0))) =
        decide (sigB' < 2 * rTrue) := by
      have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) :=
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hgt : sigB' < 2 * rTrue
      · have hmul : 2 ^ (k - 1) * sigB' < rTrue * 2 ^ k := by
          calc 2 ^ (k - 1) * sigB' = sigB' * 2 ^ (k - 1) := Nat.mul_comm _ _
            _ < (2 * rTrue) * 2 ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hgt (Nat.two_pow_pos (k - 1))
            _ = rTrue * 2 ^ k := by rw [hpow_k]; ac_rfl
        have hfrac_ge : 2 ^ (k - 1) ≤ rTrue * 2 ^ k / sigB' := (Nat.le_div_iff_mul_le hB'_pos).mpr (Nat.le_of_lt hmul)
        have hstrict : (((num / sigB) % 2 ^ (k - 1) != 0) || (rTrue * 2 ^ k % sigB' != 0)) = true := by
          have hmod_sub : (num / sigB) % 2 ^ (k - 1) = frac % 2 ^ (k - 1) := by
            have hdvd : 2 ^ (k - 1) ∣ 2 ^ k := ⟨2, by rw [hpow_k, Nat.mul_comm]⟩
            rw [← Nat.mod_mod_of_dvd (num / sigB) hdvd, hQ_mod]
          rw [hmod_sub]
          by_cases hst : (rTrue * 2 ^ k % sigB' != 0) = true
          · simp [hst]
          · have hst0 : (rTrue * 2 ^ k) % sigB' = 0 := by simp at hst; exact hst
            have hdiv_exact : frac * sigB' = rTrue * 2 ^ k := by
              have h := Nat.div_add_mod (rTrue * 2 ^ k) sigB'
              rw [hst0, Nat.add_zero, Nat.mul_comm] at h; exact h
            have hfrac_gt : 2 ^ (k - 1) < frac := by
              apply Nat.lt_of_mul_lt_mul_right (a := sigB')
              rw [hdiv_exact]; exact hmul
            have hmod_ne : frac % 2 ^ (k - 1) ≠ 0 := by
              intro h0
              have hlt2 : frac < 2 * 2 ^ (k - 1) := by rw [← hpow_k]; exact hfrac_lt
              have hdm := Nat.div_add_mod frac (2 ^ (k - 1))
              rw [h0, Nat.add_zero] at hdm
              have hq1 : 1 < frac / 2 ^ (k - 1) := by
                apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (k - 1)); rw [Nat.mul_one, hdm]; exact hfrac_gt
              have hq2 : 2 * 2 ^ (k - 1) ≤ 2 ^ (k - 1) * (frac / 2 ^ (k - 1)) := by
                rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hq1
              omega
            simp [hmod_ne]
        rw [decide_eq_true hfrac_ge, decide_eq_true hgt, hstrict]; rfl
      · have hlt : 2 * rTrue < sigB' := by omega
        have hmul : rTrue * 2 ^ k < 2 ^ (k - 1) * sigB' := by
          calc rTrue * 2 ^ k = (2 * rTrue) * 2 ^ (k - 1) := by rw [hpow_k]; ac_rfl
            _ < sigB' * 2 ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (k - 1))
            _ = 2 ^ (k - 1) * sigB' := Nat.mul_comm _ _
        have hfrac_lt_half : rTrue * 2 ^ k / sigB' < 2 ^ (k - 1) := (Nat.div_lt_iff_lt_mul hB'_pos).mpr hmul
        have hnot_ge : decide (2 ^ (k - 1) ≤ rTrue * 2 ^ k / sigB') = false :=
          decide_eq_false (Nat.not_le.mpr hfrac_lt_half)
        simp [hgt, hnot_ge]
    -- Show `qTrue + (if sigB' < 2 * rTrue then 1 else 0) = q + roundBit`
    have hqR_match : (if decide (sigB' < 2 * rTrue) = true then qTrue + 1 else qTrue) = q + roundBit := by
      dsimp only [qTrue, rTrue, roundBit]
      by_cases hrm : sigB' ≤ rem
      · have h1 : ¬ (sigB' < 2 * (rem - sigB')) := by omega
        have h2 : sigB * 2 ^ sb ≤ 2 * rem := by dsimp only [sigB'] at hrm; omega
        simp [hrm, h1, h2]
      · have hiff : sigB' < 2 * rem ↔ sigB * 2 ^ sb ≤ 2 * rem := by dsimp only [sigB']; omega
        by_cases hgt : sigB' < 2 * rem
        · simp [hrm, hgt, hiff.mp hgt]
        · have hle : ¬ (sigB * 2 ^ sb ≤ 2 * rem) := fun h => hgt (hiff.mpr h)
          simp [hrm, hgt, hle]
    have hrshift_B : fpRshiftWithRoundSticky (112 + k + 1 + 1) (num / sigB) k (rTrue * 2 ^ k % sigB' != 0) =
        (qTrue, decide (2 ^ (k - 1) ≤ rTrue * 2 ^ k / sigB'),
         ((num / sigB) % 2 ^ (k - 1) != 0) || (rTrue * 2 ^ k % sigB' != 0)) := by
      rw [fpRshiftWithRoundSticky_eq (by omega) (by omega), hQ_div, hQ_mod]
    simp only [hlogQ, hexpNorm, hnotTiny, Bool.false_eq_true, ↓reduceIte, hshift_neg, hneg_shift,
      hrshift_B, hinc_eq, hqR_match]
    have hqR_lo : 2 ^ 112 ≤ q + roundBit := by dsimp only [roundBit]; split <;> omega
    have hqR_le : q + roundBit ≤ 2 ^ 113 := by dsimp only [roundBit]; split <;> omega
    by_cases h16384 : 16384 ≤ expS
    · simp only [h16384, ↓reduceIte]
      by_cases hqR_top : q + roundBit = 2 ^ 113
      · have hge : q + roundBit ≥ 1 <<< (112 + 1) := by rw [hqR_top]; decide
        have hgt : expS - 112 + 1 > 16271 := by omega
        simp only [hge, hgt, ↓reduceIte]
      · have hnotge : ¬ (q + roundBit ≥ 1 <<< (112 + 1)) := by
          rw [show (1 <<< (112 + 1) : Nat) = 2 ^ 113 by decide]; omega
        have hgt : expS - 112 > 16271 := by omega
        simp only [hnotge, hgt, ↓reduceIte]
    · simp only [h16384, hexpS_ne_m, ↓reduceIte]
      by_cases hqR_top : q + roundBit = 2 ^ 113
      · have hge : q + roundBit ≥ 1 <<< (112 + 1) := by rw [hqR_top]; decide
        have hshr : (q + roundBit) >>> 1 = 2 ^ 112 := by rw [hqR_top]; decide
        simp only [hge, hshr, ↓reduceIte,
          show (1 <<< 112 : Nat) = 2 ^ 112 by decide, Nat.sub_self, Nat.lt_irrefl]
        rw [ite_eq_left_iff.mpr (fun h => absurd hqR_top h)]
        by_cases h16383 : expS = 16383
        · have hgt : expS - 112 + 1 > 16271 := by omega
          simp only [hgt, ↓reduceIte]; simp only [h16383, ↓reduceIte]
        · have hnotgt : ¬ (expS - 112 + 1 > 16271) := by omega
          have hb : (expS - 112 + 1 - -16494 + 1).toNat = (expS + 16384).toNat := by omega
          simp only [h16383, hnotgt, hb, ↓reduceIte]
      · have hnotge : ¬ (q + roundBit ≥ 1 <<< (112 + 1)) := by
          rw [show (1 <<< (112 + 1) : Nat) = 2 ^ 113 by decide]; omega
        have hnot_sub : ¬ (q + roundBit < 2 ^ 112) := by omega
        have hnotgt : ¬ (expS - 112 > 16271) := by omega
        have hb : (expS - 112 - -16494 + 1).toNat = (expS + 16383).toNat := by omega
        simp only [hqR_top, hnotge, hnotgt, hb, ↓reduceIte,
          show (1 <<< 112 : Nat) = 2 ^ 112 by decide, hnot_sub]

end VerifiedLibraries.Musl.F128.DivPure
