/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
import Computational.Proofs.SpecLemmas.Complexity.InSecLemmas

/-!
# Lemmas for Concrete `(t, ε) → (t', ε')` Security Combinators (`ConcreteSecurityLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`Computational/Specifications/Complexity/ConcreteSecurity.lean`.
-/

public section

set_option autoImplicit false

open scoped ENNReal

namespace Computational.Proofs.SpecLemmas.Complexity.ConcreteSecurityLemmas

open MainSecurity (ramWireMax)
open MainSecurity.Complexity (HardnessClaim TwoClauseSecurity WeightedTerm inSecOf
  weightedEpsSum weightedInSecSum weightedInSecSum_le_weightedEpsSum)
open Computational.Proofs.SpecLemmas.Complexity.InSecLemmas (inSecOf_le_iff)

universe u v

/-- `c.Holds` iff every admissible adversary has advantage at most `c.eps`. -/
theorem holds_iff_forall_le (c : HardnessClaim.{u}) :
    c.Holds ↔ ∀ A : c.Adv, c.admissible A → c.advantage A ≤ c.eps :=
  inSecOf_le_iff

/-- Exact contrapositive duality: a concrete hardness claim fails iff an admissible attack breaks
it. -/
theorem not_holds_iff_broken (c : HardnessClaim.{u}) :
    ¬ c.Holds ↔ c.Broken := by
  rw [HardnessClaim.holds_iff_not_broken, not_not]

/-- Base case of `weightedInSecSum` on the empty list. -/
@[simp] theorem weightedInSecSum_nil : weightedInSecSum ([] : List WeightedTerm.{u}) = 0 := rfl

/-- Recursive step of `weightedInSecSum` on `t :: ts`. -/
@[simp] theorem weightedInSecSum_cons (t : WeightedTerm.{u}) (ts : List WeightedTerm.{u}) :
    weightedInSecSum (t :: ts) =
      t.coeff * inSecOf t.claim.admissible t.claim.advantage + weightedInSecSum ts := rfl

/-- Base case of `weightedEpsSum` on the empty list. -/
@[simp] theorem weightedEpsSum_nil : weightedEpsSum ([] : List WeightedTerm.{u}) = 0 := rfl

/-- Recursive step of `weightedEpsSum` on `t :: ts`. -/
@[simp] theorem weightedEpsSum_cons (t : WeightedTerm.{u}) (ts : List WeightedTerm.{u}) :
    weightedEpsSum (t :: ts) = t.coeff * t.claim.eps + weightedEpsSum ts := rfl

/-- Additivity of `weightedInSecSum` over list concatenation. -/
theorem weightedInSecSum_append (ts₁ ts₂ : List WeightedTerm.{u}) :
    weightedInSecSum (ts₁ ++ ts₂) = weightedInSecSum ts₁ + weightedInSecSum ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

/-- Additivity of `weightedEpsSum` over list concatenation. -/
theorem weightedEpsSum_append (ts₁ ts₂ : List WeightedTerm.{u}) :
    weightedEpsSum (ts₁ ++ ts₂) = weightedEpsSum ts₁ + weightedEpsSum ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

/-- **Clause 1 (standard model) concrete-security instantiation** of `TwoClauseSecurity`. -/
theorem concrete_twoClause_standardModel
    {adv commonTerms realKeyIndTerm roPrimTerm stat epsTarget : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    {keyIndClaim : HardnessClaim.{u}} {commonTermsList : List WeightedTerm.{v}}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hKeyInd : realKeyIndTerm ≤ inSecOf keyIndClaim.admissible keyIndClaim.advantage)
    (hCommon : commonTerms ≤ weightedInSecSum commonTermsList + stat)
    (hKeyIndHolds : keyIndClaim.Holds)
    (hCommonHolds : ∀ t ∈ commonTermsList, t.claim.Holds)
    (hBudget : 2 * keyIndClaim.eps + (weightedEpsSum commonTermsList + stat) ≤ epsTarget) :
    adv ≤ epsTarget := by
  have h1 : 2 * realKeyIndTerm ≤ 2 * keyIndClaim.eps :=
    mul_le_mul_right (hKeyInd.trans hKeyIndHolds) 2
  have h2 : commonTerms ≤ weightedEpsSum commonTermsList + stat :=
    hCommon.trans (add_le_add_left (weightedInSecSum_le_weightedEpsSum hCommonHolds) stat)
  exact hTC.standardModel.trans ((add_le_add h1 h2).trans hBudget)

/-- **Clause 1 (standard model) contrapositive refutation.** -/
theorem attack_breaks_standardModel_or_term
    {adv commonTerms realKeyIndTerm roPrimTerm stat epsTarget : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    {keyIndClaim : HardnessClaim.{u}} {commonTermsList : List WeightedTerm.{v}}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hKeyInd : realKeyIndTerm ≤ inSecOf keyIndClaim.admissible keyIndClaim.advantage)
    (hCommon : commonTerms ≤ weightedInSecSum commonTermsList + stat)
    (hBudget : 2 * keyIndClaim.eps + (weightedEpsSum commonTermsList + stat) ≤ epsTarget)
    (hAttack : epsTarget < adv) :
    keyIndClaim.Broken ∨ ∃ t ∈ commonTermsList, t.claim.Broken := by
  by_contra hNoBreak
  have hKeyIndHolds : keyIndClaim.Holds := by
    rw [HardnessClaim.holds_iff_not_broken]
    intro hB
    exact hNoBreak (Or.inl hB)
  have hCommonHolds : ∀ t ∈ commonTermsList, t.claim.Holds := by
    intro t ht
    rw [HardnessClaim.holds_iff_not_broken]
    intro hB
    exact hNoBreak (Or.inr ⟨t, ht, hB⟩)
  exact not_lt_of_ge
    (concrete_twoClause_standardModel hTC hKeyInd hCommon hKeyIndHolds hCommonHolds hBudget)
    hAttack

/-- **Clause 2 (shared lazy RO, `DEV-CLI16`) concrete-security instantiation** of
`TwoClauseSecurity`. -/
theorem concrete_twoClause_underSharedRo
    {adv commonTerms realKeyIndTerm roPrimTerm roStat commonStat ε_ro epsTarget : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    {roPrimTermsList : List WeightedTerm.{u}} {commonTermsList : List WeightedTerm.{v}}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hWire : wireBits ≤ ramWireMax)
    (hRoSound : roSound ε_ro)
    (hRoPrim : roPrimTerm ≤ weightedInSecSum roPrimTermsList + roStat)
    (hCommon : commonTerms ≤ weightedInSecSum commonTermsList + commonStat)
    (hRoPrimHolds : ∀ t ∈ roPrimTermsList, t.claim.Holds)
    (hCommonHolds : ∀ t ∈ commonTermsList, t.claim.Holds)
    (hBudget :
      2 * (weightedEpsSum roPrimTermsList + roStat + ε_ro) +
        (weightedEpsSum commonTermsList + commonStat) ≤ epsTarget) :
    adv ≤ epsTarget := by
  have hRo : roPrimTerm ≤ weightedEpsSum roPrimTermsList + roStat :=
    hRoPrim.trans (add_le_add_left (weightedInSecSum_le_weightedEpsSum hRoPrimHolds) roStat)
  have h1 : 2 * (roPrimTerm + ε_ro) ≤ 2 * (weightedEpsSum roPrimTermsList + roStat + ε_ro) :=
    mul_le_mul_right (add_le_add_left hRo ε_ro) 2
  have h2 : commonTerms ≤ weightedEpsSum commonTermsList + commonStat :=
    hCommon.trans (add_le_add_left (weightedInSecSum_le_weightedEpsSum hCommonHolds) commonStat)
  exact (hTC.underSharedRo hWire ε_ro hRoSound).trans ((add_le_add h1 h2).trans hBudget)

/-- **Clause 2 (shared lazy RO, `DEV-CLI16`) contrapositive refutation.** -/
theorem attack_breaks_sharedRo_or_term
    {adv commonTerms realKeyIndTerm roPrimTerm roStat commonStat ε_ro epsTarget : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    {roPrimTermsList : List WeightedTerm.{u}} {commonTermsList : List WeightedTerm.{v}}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hWire : wireBits ≤ ramWireMax)
    (hRoPrim : roPrimTerm ≤ weightedInSecSum roPrimTermsList + roStat)
    (hCommon : commonTerms ≤ weightedInSecSum commonTermsList + commonStat)
    (hBudget :
      2 * (weightedEpsSum roPrimTermsList + roStat + ε_ro) +
        (weightedEpsSum commonTermsList + commonStat) ≤ epsTarget)
    (hAttack : epsTarget < adv) :
    ¬ roSound ε_ro ∨
      (∃ t ∈ roPrimTermsList, t.claim.Broken) ∨
      (∃ t ∈ commonTermsList, t.claim.Broken) := by
  by_contra hNoBreak
  have hRoSound : roSound ε_ro := by
    by_contra hNotRo
    exact hNoBreak (Or.inl hNotRo)
  have hRoPrimHolds : ∀ t ∈ roPrimTermsList, t.claim.Holds := by
    intro t ht
    rw [HardnessClaim.holds_iff_not_broken]
    intro hB
    exact hNoBreak (Or.inr (Or.inl ⟨t, ht, hB⟩))
  have hCommonHolds : ∀ t ∈ commonTermsList, t.claim.Holds := by
    intro t ht
    rw [HardnessClaim.holds_iff_not_broken]
    intro hB
    exact hNoBreak (Or.inr (Or.inr ⟨t, ht, hB⟩))
  exact not_lt_of_ge
    (concrete_twoClause_underSharedRo hTC hWire hRoSound hRoPrim hCommon
      hRoPrimHolds hCommonHolds hBudget)
    hAttack

/-- Specialization of `attack_breaks_sharedRo_or_term` when `roSound ε_ro` holds. -/
theorem attack_breaks_prim_or_common_of_roSound
    {adv commonTerms realKeyIndTerm roPrimTerm roStat commonStat ε_ro epsTarget : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    {roPrimTermsList : List WeightedTerm.{u}} {commonTermsList : List WeightedTerm.{v}}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hWire : wireBits ≤ ramWireMax)
    (hRoSound : roSound ε_ro)
    (hRoPrim : roPrimTerm ≤ weightedInSecSum roPrimTermsList + roStat)
    (hCommon : commonTerms ≤ weightedInSecSum commonTermsList + commonStat)
    (hBudget :
      2 * (weightedEpsSum roPrimTermsList + roStat + ε_ro) +
        (weightedEpsSum commonTermsList + commonStat) ≤ epsTarget)
    (hAttack : epsTarget < adv) :
    (∃ t ∈ roPrimTermsList, t.claim.Broken) ∨ (∃ t ∈ commonTermsList, t.claim.Broken) := by
  rcases attack_breaks_sharedRo_or_term hTC hWire hRoPrim hCommon hBudget hAttack with
    hNotRo | hRest
  · exact (hNotRo hRoSound).elim
  · exact hRest

end Computational.Proofs.SpecLemmas.Complexity.ConcreteSecurityLemmas
