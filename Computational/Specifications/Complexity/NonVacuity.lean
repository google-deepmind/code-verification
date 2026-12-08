/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity

/-!
# Concrete Parameter Non-Vacuity & Toy `(t, ε) → (t', ε')` Witnesses (`NonVacuity`)

**Checked by Lean.** Fast-compiling, kernel-checked non-vacuity and sanity
witnesses for `Computational/Specifications/Complexity/`. Outside the import closure of all
promoted headline theorems.

Demonstrates:

1. **Inhabited `WordRAMParams` and `AdmissibleBudget` at three concrete realistic regimes:**
   * `w = 64` (small instance, `n = 2 ^ 16`, `T_A = 2 ^ 30`, `D_A = 2 ^ 20`);
   * `w = 130` (moderate / `q_total = 2 ^ 40` deployment regime, `n = 2 ^ 16`, `T_A = 2 ^ 60`,
     `D_A = 2 ^ 40`, `16 * addrBudget < 2 ^ 120`, `nIO ≈ 2 ^ 29`, `double` bank cap);
   * `w = 178` (`q_ro = 2 ^ 64` deployment regime, `n = ramWireMax = 2 ^ 20`, `T_A = 2 ^ 64`,
     `D_A = 2 ^ 64`, `16 * addrBudget < 2 ^ 168`, `nIO ≈ 2 ^ 29`, `single` bank cap).
2. **End-to-end toy instantiations of `concrete_bound_of_hardness`, `attack_breaks_some_claim`,
   `concrete_twoClause_standardModel`, and `attack_breaks_sharedRo_or_term`** showing both the
   forward `(t, ε) → (t', ε')` deduction and the contrapositive attack-based refutation.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity.NonVacuity

open scoped ENNReal
open MainSecurity MainSecurity.Complexity

/-! ## 1. Fast arithmetic helpers (no unary big-power expansion) -/

private theorem ramWidthOK_of_pow_bounds {w T n k m : ℕ}
    (hT : T + n + 1 < 2 ^ k) (hw : w + 1 ≤ 2 ^ m) (hkm : k + m ≤ w) :
    RAMWidthOK w T n := by
  rw [ramWidthOK_iff_lt_pow]
  calc
    (T + n + 1) * (w + 1) < 2 ^ k * 2 ^ m :=
      Nat.mul_lt_mul_of_lt_of_le' hT hw (Nat.succ_pos w)
    _ = 2 ^ (k + m) := (Nat.pow_add 2 k m).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hkm

/-- Reusable power-of-2 witness for `RAMWidthOK w (16 * (2 ^ eT + 2 ^ eB)) (2 ^ eN + 2 ^ 29)`
whenever `eT < eB`, `eN ≤ 20`, `25 ≤ eB`, `w + 1 ≤ 2 ^ m`, and `eB + 7 + m ≤ w`. -/
theorem ramWidthOK_scaled_pow {w eT eB eN m : ℕ}
    (hTB : eT < eB) (hN : eN ≤ 20) (hB : 25 ≤ eB) (hw : w + 1 ≤ 2 ^ m) (hkm : eB + 7 + m ≤ w) :
    RAMWidthOK w (16 * (2 ^ eT + 2 ^ eB)) (2 ^ eN + 2 ^ 29) := by
  apply ramWidthOK_of_pow_bounds (k := eB + 7) (m := m) _ hw hkm
  have hT : 2 ^ eT < 2 ^ eB := Nat.pow_lt_pow_right (by decide) hTB
  have hScaled : 16 * (2 ^ eT + 2 ^ eB) < 2 ^ (eB + 5) := by
    have h16 : 16 * (2 ^ eT + 2 ^ eB) < 16 * (2 ^ eB + 2 ^ eB) :=
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hT _) (by decide)
    have hEq : 16 * (2 ^ eB + 2 ^ eB) = 2 ^ (eB + 5) := by
      have h2 : 2 ^ eB + 2 ^ eB = 2 ^ (eB + 1) := by rw [← Nat.mul_two, ← Nat.pow_succ]
      rw [h2, show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]
      congr 1; omega
    exact hEq ▸ h16
  have hIO : (2 ^ eN + 2 ^ 29) + 1 < 2 ^ (eB + 5) := by
    have hNpow : 2 ^ eN ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hN
    have h30 : (2 ^ 20 + 2 ^ 29) + 1 < 2 ^ 30 := by decide
    have h30le : 2 ^ 30 ≤ 2 ^ (eB + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hNpow _) 1)
      (lt_of_lt_of_le h30 h30le)
  have hSum : 2 ^ (eB + 5) + 2 ^ (eB + 5) < 2 ^ (eB + 7) := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  calc
    16 * (2 ^ eT + 2 ^ eB) + (2 ^ eN + 2 ^ 29) + 1
        = 16 * (2 ^ eT + 2 ^ eB) + ((2 ^ eN + 2 ^ 29) + 1) := Nat.add_assoc _ _ _
    _ < 2 ^ (eB + 5) + 2 ^ (eB + 5) := Nat.add_lt_add hScaled hIO
    _ < 2 ^ (eB + 7) := hSum

/-- Reusable power-of-2 witness for `Fits w (2 ^ 10 * 2 ^ eD + 2 ^ eR)`. -/
theorem fits_linked_pow {w eD eR k : ℕ}
    (hD : 10 + eD < k) (hR : eR < k) (hk : k + 1 ≤ w) :
    Fits w (2 ^ 10 * 2 ^ eD + 2 ^ eR) := by
  unfold Fits
  have h1 : 2 ^ 10 * 2 ^ eD < 2 ^ k := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) hD
  have h2 : 2 ^ eR < 2 ^ k := Nat.pow_lt_pow_right (by decide) hR
  calc
    2 ^ 10 * 2 ^ eD + 2 ^ eR < 2 ^ k + 2 ^ k := Nat.add_lt_add h1 h2
    _ = 2 ^ (k + 1) := by rw [← Nat.mul_two, ← Nat.pow_succ]
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hk

private theorem ennreal_mul_one_div_eq (a d k : ℕ) (hk : k ≠ 0) :
    (a : ℝ≥0∞) * (1 / (d : ℝ≥0∞)) = ((k * a : ℕ) : ℝ≥0∞) / ((k * d : ℕ) : ℝ≥0∞) := by
  rw [mul_one_div, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_div_mul_left (a : ℝ≥0∞) (d : ℝ≥0∞) (c := (k : ℝ≥0∞))
      (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)]

private theorem ennreal_one_div_eq (d k : ℕ) (hk : k ≠ 0) :
    (1 : ℝ≥0∞) / (d : ℝ≥0∞) = (k : ℝ≥0∞) / ((k * d : ℕ) : ℝ≥0∞) := by
  simpa using ennreal_mul_one_div_eq 1 d k hk

/-! ## 2. Concrete `WordRAMParams` & `AdmissibleBudget` witnesses -/

/-- Small-scale CLI-shaped machine requirement (`minWire = 2 ^ 16`, `single` bank cap,
`reductionAdvice = CliAdvice.default.cli = 2 ^ 29`). -/
def smallReq64 : MachineReq where
  minWire := 2 ^ 16
  bankCap := .single
  addrBudget := fun T _ => T + 2 ^ 40
  ioBound := fun n => n + 2 ^ 29
  reductionAdvice := CliAdvice.default.cli

/-- Concrete `WordRAMParams` witness at `w = 64, n = 2 ^ 16`. -/
def smallParams64 : WordRAMParams (2 ^ 16) :=
  ⟨64, 2 ^ 16, ⟨by omega, by omega⟩, le_rfl⟩

/-- Concrete `AdmissibleBudget` witness at `w = 64` (`T_A = 2 ^ 30, D_A = 2 ^ 20`). -/
def smallBudget64 : AdmissibleBudget smallReq64 where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 30
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := ramWidthOK_scaled_pow (m := 7) (by omega) (by omega) (by omega) (by decide) (by omega)
  hAdviceFits := fits_linked_pow (k := 31) (by omega) (by omega) (by omega)

/-- Non-vacuity witness showing `AdmissibleBudget smallReq64` is inhabited. -/
theorem smallBudget64_nonempty : Nonempty (AdmissibleBudget smallReq64) :=
  ⟨smallBudget64⟩

/-- Moderate / `q_total = 2 ^ 40` Lemma-3-shaped machine requirement (`double` bank cap,
`16 * addrBudget < 2 ^ 120`, `nIO ≈ 2 ^ 29`, `reductionAdvice = CompositionAdvice.default.comp`). -/
def moderateReq130 : MachineReq where
  minWire := 2 ^ 16
  bankCap := .double
  addrBudget := fun T _ => T + 2 ^ 115
  ioBound := fun n => n + 2 ^ 29
  reductionAdvice := CompositionAdvice.default.comp

/-- Concrete `WordRAMParams` witness at `w = 130, n = 2 ^ 16` (matching the `q_total = 2 ^ 40`
word-width floor documented in `RAMCore.lean`). -/
def moderateParams130 : WordRAMParams (2 ^ 16) :=
  ⟨130, 2 ^ 16, ⟨by omega, by omega⟩, le_rfl⟩

/-- Concrete `AdmissibleBudget` witness at `w = 130` (`T_A = 2 ^ 60, D_A = 2 ^ 40`). -/
def moderateBudget130 : AdmissibleBudget moderateReq130 where
  w := 130
  n := 2 ^ 16
  steps := 2 ^ 60
  advice := 2 ^ 40
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := ramWidthOK_scaled_pow (m := 8) (by omega) (by omega) (by omega) (by decide) (by omega)
  hAdviceFits := fits_linked_pow (k := 51) (by omega) (by omega) (by omega)

/-- Non-vacuity witness showing `AdmissibleBudget moderateReq130` is inhabited. -/
theorem moderateBudget130_nonempty : Nonempty (AdmissibleBudget moderateReq130) :=
  ⟨moderateBudget130⟩

/-- Deployment `q_ro = 2 ^ 64` CLI-shaped machine requirement (`single` bank cap,
`16 * addrBudget < 2 ^ 168`, `n = ramWireMax = 2 ^ 20`, `nIO ≈ 2 ^ 29`,
`reductionAdvice = CliAdvice.default.cli = 2 ^ 29`). -/
def deployRoReq178 : MachineReq where
  minWire := 2 ^ 16
  bankCap := .single
  addrBudget := fun T _ => T + 2 ^ 163
  ioBound := fun n => n + 2 ^ 29
  reductionAdvice := CliAdvice.default.cli

/-- Concrete `WordRAMParams` witness at `w = 178, n = ramWireMax = 2 ^ 20` (matching the
`q_ro = 2 ^ 64` word-width floor documented in `RAMCore.lean`). -/
def deployRoParams178 : WordRAMParams (2 ^ 16) :=
  ⟨178, ramWireMax, ⟨by omega, by omega⟩, by dsimp [ramWireMax]; decide⟩

/-- Concrete `AdmissibleBudget` witness at `w = 178` (`T_A = 2 ^ 64, D_A = 2 ^ 64`). -/
def deployRoBudget178 : AdmissibleBudget deployRoReq178 where
  w := 178
  n := ramWireMax
  steps := 2 ^ 64
  advice := 2 ^ 64
  hWindow := ⟨by omega, by omega⟩
  hWireMin := by dsimp [deployRoReq178, ramWireMax]; decide
  hWidthOK := ramWidthOK_scaled_pow (m := 8) (by omega) (by omega) (by omega) (by decide) (by omega)
  hAdviceFits := fits_linked_pow (k := 75) (by omega) (by omega) (by omega)

/-- Non-vacuity witness showing `AdmissibleBudget deployRoReq178` is inhabited. -/
theorem deployRoBudget178_nonempty : Nonempty (AdmissibleBudget deployRoReq178) :=
  ⟨deployRoBudget178⟩

/-! ## 3. End-to-end toy `(t, ε) → (t', ε')` and contrapositive refutation checks -/

/-- Toy signature hardness claim: 2 adversaries (`false` with `1/32`, `true` with `1/16`),
threshold `ε = 1/16` (holds). -/
noncomputable def toySigClaim : HardnessClaim.{0} where
  Adv := Bool
  admissible := fun _ => True
  advantage := fun b => if b then (1 : ℝ≥0∞) / 16 else (1 : ℝ≥0∞) / 32
  eps := (1 : ℝ≥0∞) / 16

/-- Toy DH hardness claim: single admissible adversary (`false`) with `1/32`, threshold
`ε = 1/32` (holds). -/
noncomputable def toyDhClaim : HardnessClaim.{0} where
  Adv := Bool
  admissible := fun b => b = false
  advantage := fun b => if b then (1 : ℝ≥0∞) / 2 else (1 : ℝ≥0∞) / 32
  eps := (1 : ℝ≥0∞) / 32

/-- Toy broken DH claim: same advantage function as `toyDhClaim`, but `true` (advantage `1/2`) is
admissible while claiming `ε = 1/32` (broken). -/
noncomputable def toyBrokenDhClaim : HardnessClaim.{0} where
  Adv := Bool
  admissible := fun _ => True
  advantage := fun b => if b then (1 : ℝ≥0∞) / 2 else (1 : ℝ≥0∞) / 32
  eps := (1 : ℝ≥0∞) / 32

private theorem toySigClaim_holds : toySigClaim.Holds := by
  refine iSup₂_le fun b _ => ?_
  cases b
  · exact ENNReal.div_le_div_left (by exact_mod_cast (by decide : 16 ≤ 32)) 1
  · exact le_rfl

private theorem toyDhClaim_holds : toyDhClaim.Holds := by
  refine iSup₂_le fun b hb => ?_
  subst hb
  exact le_rfl

private theorem toy_eps_budget :
    weightedEpsSum [⟨2, toySigClaim⟩, ⟨3, toyDhClaim⟩] + (1 : ℝ≥0∞) / 64 ≤ (1 : ℝ≥0∞) / 4 := by
  simp only [weightedEpsSum, toySigClaim, toyDhClaim, add_zero]
  have h2 : (2 : ℝ≥0∞) * (1 / 16) = (8 : ℝ≥0∞) / 64 := by
    simpa using ennreal_mul_one_div_eq 2 16 4 (by decide)
  have h3 : (3 : ℝ≥0∞) * (1 / 32) = (6 : ℝ≥0∞) / 64 := by
    simpa using ennreal_mul_one_div_eq 3 32 2 (by decide)
  have h4 : (1 : ℝ≥0∞) / 4 = (16 : ℝ≥0∞) / 64 := by
    simpa using ennreal_one_div_eq 4 16 (by decide)
  rw [h2, h3, h4, ← ENNReal.add_div, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ 64
  have h15 : (8 : ℝ≥0∞) + 6 + 1 = ((8 + 6 + 1 : ℕ) : ℝ≥0∞) := by norm_cast
  rw [h15]
  exact_mod_cast (by decide : 8 + 6 + 1 ≤ 16)

private theorem toy_twoClause_budget :
    2 * (1 / 16 : ℝ≥0∞) + ((1 : ℝ≥0∞) / 32 + 0) ≤ (1 : ℝ≥0∞) / 2 := by
  rw [add_zero]
  have h2 : (2 : ℝ≥0∞) * (1 / 16) = (4 : ℝ≥0∞) / 32 := by
    simpa using ennreal_mul_one_div_eq 2 16 2 (by decide)
  have hHalf : (1 : ℝ≥0∞) / 2 = (16 : ℝ≥0∞) / 32 := by
    simpa using ennreal_one_div_eq 2 16 (by decide)
  rw [h2, hHalf, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ 32
  have h5 : (4 : ℝ≥0∞) + 1 = ((4 + 1 : ℕ) : ℝ≥0∞) := by norm_cast
  rw [h5]
  exact_mod_cast (by decide : 4 + 1 ≤ 16)

/-- End-to-end forward `(t, ε) → (t', ε')` witness via `concrete_bound_of_hardness`:
`2 * InSec(Sig) + 3 * InSec(DH) + 1/64 ≤ 1/4`. -/
theorem toy_concrete_bound_example {adv : ℝ≥0∞}
    (hRed : adv ≤ weightedInSecSum [⟨2, toySigClaim⟩, ⟨3, toyDhClaim⟩] + (1 : ℝ≥0∞) / 64) :
    adv ≤ (1 : ℝ≥0∞) / 4 := by
  refine concrete_bound_of_hardness hRed ?_ toy_eps_budget
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact toySigClaim_holds
  · exact toyDhClaim_holds

/-- End-to-end contrapositive refutation witness via `attack_breaks_some_claim`:
any attack strictly beating `1/4` against a reduction using `[toySigClaim, toyBrokenDhClaim]`
provably witnesses `toyBrokenDhClaim.Broken` (since `toySigClaim` holds). -/
theorem toy_attack_refutes_dh {adv : ℝ≥0∞}
    (hRed : adv ≤ weightedInSecSum [⟨2, toySigClaim⟩, ⟨3, toyBrokenDhClaim⟩] + (1 : ℝ≥0∞) / 64)
    (hAttack : (1 : ℝ≥0∞) / 4 < adv) :
    toyBrokenDhClaim.Broken := by
  rcases attack_breaks_some_claim hRed toy_eps_budget hAttack with ⟨t, ht, hBreak⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ((HardnessClaim.holds_iff_not_broken toySigClaim).mp toySigClaim_holds hBreak).elim
  · exact hBreak

/-- End-to-end standard-model two-clause concrete bound on the toy claims. -/
theorem toy_twoClause_standardModel_example {adv realTerm roPrim common : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hTC : TwoClauseSecurity adv common realTerm roPrim roSound wireBits)
    (hReal : realTerm ≤ inSecOf toySigClaim.admissible toySigClaim.advantage)
    (hCommon : common ≤ weightedInSecSum [⟨1, toyDhClaim⟩] + 0) :
    adv ≤ (1 : ℝ≥0∞) / 2 := by
  have h1 : 2 * realTerm ≤ 2 * toySigClaim.eps :=
    mul_le_mul_right (hReal.trans toySigClaim_holds) 2
  have hDh : weightedInSecSum [⟨1, toyDhClaim⟩] ≤ weightedEpsSum [⟨1, toyDhClaim⟩] :=
    weightedInSecSum_le_weightedEpsSum fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact toyDhClaim_holds
  have h2 : common ≤ weightedEpsSum [⟨1, toyDhClaim⟩] + 0 :=
    hCommon.trans (add_le_add_left hDh 0)
  have hBudget : 2 * toySigClaim.eps + (weightedEpsSum [⟨1, toyDhClaim⟩] + 0) ≤ (1 : ℝ≥0∞) / 2 := by
    simpa [weightedEpsSum, toySigClaim, toyDhClaim] using toy_twoClause_budget
  exact hTC.standardModel.trans ((add_le_add h1 h2).trans hBudget)

/-- End-to-end two-clause contrapositive witness:
at `wireBits = 2 ^ 16 ≤ ramWireMax`, an attack beating `1/2` when both primitive claims hold
provably refutes the shared-RO soundness assumption `roSound 0`. -/
theorem toy_twoClause_attack_refutes_sharedRo {adv realTerm roPrim common : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop}
    (hTC : TwoClauseSecurity adv common realTerm roPrim roSound (2 ^ 16))
    (hRoPrim : roPrim ≤ weightedInSecSum [⟨1, toySigClaim⟩] + 0)
    (hCommon : common ≤ weightedInSecSum [⟨1, toyDhClaim⟩] + 0)
    (hAttack : (1 : ℝ≥0∞) / 2 < adv) :
    ¬ roSound 0 := by
  intro hRoSound
  have hWire : 2 ^ 16 ≤ ramWireMax := by dsimp [ramWireMax]; decide
  have hSig : weightedInSecSum [⟨1, toySigClaim⟩] ≤ weightedEpsSum [⟨1, toySigClaim⟩] :=
    weightedInSecSum_le_weightedEpsSum fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact toySigClaim_holds
  have hDh : weightedInSecSum [⟨1, toyDhClaim⟩] ≤ weightedEpsSum [⟨1, toyDhClaim⟩] :=
    weightedInSecSum_le_weightedEpsSum fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact toyDhClaim_holds
  have h1 : 2 * (roPrim + 0) ≤ 2 * (weightedEpsSum [⟨1, toySigClaim⟩] + 0 + 0) :=
    mul_le_mul_right (add_le_add_left (hRoPrim.trans (add_le_add_left hSig 0)) 0) 2
  have h2 : common ≤ weightedEpsSum [⟨1, toyDhClaim⟩] + 0 :=
    hCommon.trans (add_le_add_left hDh 0)
  have hBudget :
      2 * (weightedEpsSum [⟨1, toySigClaim⟩] + 0 + 0) +
        (weightedEpsSum [⟨1, toyDhClaim⟩] + 0) ≤ (1 : ℝ≥0∞) / 2 := by
    simpa [weightedEpsSum, toySigClaim, toyDhClaim] using toy_twoClause_budget
  exact not_lt_of_ge ((hTC.underSharedRo hWire 0 hRoSound).trans ((add_le_add h1 h2).trans hBudget))
    hAttack

end MainSecurity.Complexity.NonVacuity
