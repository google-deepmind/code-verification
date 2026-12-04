/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.InSec
public import Computational.Specifications.Complexity.TwoClause

/-!
# Concrete `(t, ε) → (t', ε')` Security Combinators and Attack-Based Refutation (`ConcreteSecurity`)

**Trusted in part.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
unfolded by the promoted concrete `(t, ε) → (t', ε')` statements in
`LibsignalCli/ConcreteProfiles.lean` (see `Computational/docs/TRUSTED_BASE.md` for the exact
trusted-vs-checked partition). Its
import closure contains only `Complexity/{Machine,AdversaryClass,InSec,TwoClause}`,
`MainSecurity/*`, and Mathlib/VCVio — nothing from `Reductions/ReductionDsl/` or `Proofs/`.

Packages the concrete-security `(t, ε) → (t', ε')` contract and its explicit contrapositive
refutation theorem:

* **`HardnessClaim`:** a concrete assumption `inSecOf admissible advantage ≤ eps` (`Holds`) whose
  negation (`Broken`) is the existence of an explicit admissible adversary strictly exceeding `eps`
  (`not_holds_iff_broken`).
* **`WeightedTerm`, `weightedInSecSum`, `weightedEpsSum`:** linear combinations
  `∑_i c_i · InSec_i` and `∑_i c_i · ε_i` over a list of concrete primitive assumptions.
* **`concrete_bound_of_hardness` & `attack_breaks_some_claim`:** forward concrete `(t, ε) → (t', ε')`
  instantiation and its contrapositive refutation theorem (any attack strictly exceeding `epsTarget`
  provably breaks at least one active assumption in the list).
* **Two-clause companions (`concrete_twoClause_standardModel`, `concrete_twoClause_underSharedRo`,
  `attack_breaks_standardModel_or_term`, `attack_breaks_sharedRo_or_term`):** instantiate both
  clauses of `TwoClauseSecurity` directly, making any `DEV-CLI16` shared-RO soundness caveat an
  explicit refutable disjunct in Clause 2 (and absent in Clause 1).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open scoped ENNReal
open MainSecurity

universe u v w

/-! ## 1. Concrete hardness claims (`Holds` vs. `Broken`) -/

/-- A concrete cryptographic hardness assumption asserting that every `admissible` adversary
achieves advantage at most `eps`.

Universe-polymorphic in `u` so both `Type 0` and `Type 1` stateful adversaries (`KemShCrAdv`,
`AeadIndCpaAdv`) share one uniform interface. -/
structure HardnessClaim where
  /-- Type of adversaries for the underlying primitive or assumption game. -/
  Adv : Type u
  /-- Resource-admissibility predicate (e.g., native Word-RAM time/advice/query caps). -/
  admissible : Adv → Prop
  /-- Advantage function of the assumption game. -/
  advantage : Adv → ℝ≥0∞
  /-- Concrete numerical hardness threshold `ε`. -/
  eps : ℝ≥0∞

namespace HardnessClaim

/-- Build a `HardnessClaim` directly from an `AdversaryModel`, an `OracleGame`, a budget `b`,
and a concrete threshold `eps`. -/
def ofModel (M : AdversaryModel.{u, v}) (G : OracleGame.{u}) (b : M.Budget G) (eps : ℝ≥0∞) :
    HardnessClaim.{u} where
  Adv := G.Adv
  admissible := M.Admissible G b
  advantage := G.advantage
  eps := eps

/-- Lift a `HardnessClaim.{u'}` into universe `max u' v'` (so `Type 0` and `Type 1` claims can sit
together in a single `List WeightedTerm.{1}`). -/
def ulift.{v', u'} (c : HardnessClaim.{u'}) : HardnessClaim.{max u' v'} where
  Adv := ULift.{v'} c.Adv
  admissible A := c.admissible A.down
  advantage A := c.advantage A.down
  eps := c.eps

/-- The hardness claim holds: worst-case admissible advantage is at most `c.eps`. -/
def Holds (c : HardnessClaim.{u}) : Prop :=
  inSecOf c.admissible c.advantage ≤ c.eps

/-- The hardness claim is refuted: an explicit admissible adversary strictly beats `c.eps`. -/
def Broken (c : HardnessClaim.{u}) : Prop :=
  ∃ A : c.Adv, c.admissible A ∧ c.eps < c.advantage A

/-- `c.Holds` iff every admissible adversary has advantage at most `c.eps`. -/
theorem holds_iff_forall_le (c : HardnessClaim.{u}) :
    c.Holds ↔ ∀ A : c.Adv, c.admissible A → c.advantage A ≤ c.eps :=
  inSecOf_le_iff

/-- `c.Holds` iff no admissible adversary strictly beats `c.eps`. -/
theorem holds_iff_not_broken (c : HardnessClaim.{u}) :
    c.Holds ↔ ¬ c.Broken :=
  inSecOf_le_iff_no_attack

/-- Exact contrapositive duality: a concrete hardness claim fails iff an admissible attack breaks
it. -/
theorem not_holds_iff_broken (c : HardnessClaim.{u}) :
    ¬ c.Holds ↔ c.Broken := by
  rw [holds_iff_not_broken, not_not]

theorem ulift_holds_iff.{v', u'} (c : HardnessClaim.{u'}) :
    (c.ulift.{v'}).Holds ↔ c.Holds := by
  unfold Holds ulift
  rw [inSecOf_ulift]

theorem ulift_broken_iff.{v', u'} (c : HardnessClaim.{u'}) :
    (c.ulift.{v'}).Broken ↔ c.Broken := by
  constructor
  · rintro ⟨⟨A⟩, hAdm, hLt⟩
    exact ⟨A, hAdm, hLt⟩
  · rintro ⟨A, hAdm, hLt⟩
    exact ⟨ULift.up A, hAdm, hLt⟩

end HardnessClaim

/-! ## 2. Weighted sums of concrete hardness claims -/

/-- A concrete hardness assumption scaled by its reduction union-bound or hybrid multiplier `coeff`. -/
structure WeightedTerm where
  /-- Multiplicative security-loss factor `c_i` (e.g., hybrid count, session count, or key count). -/
  coeff : ℝ≥0∞
  /-- Concrete primitive assumption `InSec_i ≤ ε_i`. -/
  claim : HardnessClaim.{u}

/-- Weighted sum `∑_i c_i · InSec(claim_i)` over a list of weighted assumption terms. -/
noncomputable def weightedInSecSum : List WeightedTerm.{u} → ℝ≥0∞
  | [] => 0
  | t :: ts => t.coeff * inSecOf t.claim.admissible t.claim.advantage + weightedInSecSum ts

/-- Weighted sum `∑_i c_i · ε_i` of the corresponding concrete hardness thresholds. -/
noncomputable def weightedEpsSum : List WeightedTerm.{u} → ℝ≥0∞
  | [] => 0
  | t :: ts => t.coeff * t.claim.eps + weightedEpsSum ts

@[simp] theorem weightedInSecSum_nil : weightedInSecSum ([] : List WeightedTerm.{u}) = 0 := rfl

@[simp] theorem weightedInSecSum_cons (t : WeightedTerm.{u}) (ts : List WeightedTerm.{u}) :
    weightedInSecSum (t :: ts) =
      t.coeff * inSecOf t.claim.admissible t.claim.advantage + weightedInSecSum ts := rfl

@[simp] theorem weightedEpsSum_nil : weightedEpsSum ([] : List WeightedTerm.{u}) = 0 := rfl

@[simp] theorem weightedEpsSum_cons (t : WeightedTerm.{u}) (ts : List WeightedTerm.{u}) :
    weightedEpsSum (t :: ts) = t.coeff * t.claim.eps + weightedEpsSum ts := rfl

theorem weightedInSecSum_append (ts₁ ts₂ : List WeightedTerm.{u}) :
    weightedInSecSum (ts₁ ++ ts₂) = weightedInSecSum ts₁ + weightedInSecSum ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

theorem weightedEpsSum_append (ts₁ ts₂ : List WeightedTerm.{u}) :
    weightedEpsSum (ts₁ ++ ts₂) = weightedEpsSum ts₁ + weightedEpsSum ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

/-- Monotonicity of `weightedInSecSum` when every active (`coeff ≠ 0`) hardness claim holds. -/
theorem weightedInSecSum_le_weightedEpsSum_of_active {terms : List WeightedTerm.{u}}
    (hHard : ∀ t ∈ terms, t.coeff ≠ 0 → t.claim.Holds) :
    weightedInSecSum terms ≤ weightedEpsSum terms := by
  induction terms with
  | nil => exact le_rfl
  | cons t ts ih =>
    have hHead : t.coeff * inSecOf t.claim.admissible t.claim.advantage ≤ t.coeff * t.claim.eps := by
      by_cases hc : t.coeff = 0
      · simp [hc]
      · exact mul_le_mul_right (hHard t List.mem_cons_self hc) t.coeff
    have hTail : weightedInSecSum ts ≤ weightedEpsSum ts :=
      ih fun t' hm hc => hHard t' (List.mem_cons_of_mem t hm) hc
    exact add_le_add hHead hTail

/-- Monotonicity of `weightedInSecSum` when every hardness claim in `terms` holds. -/
theorem weightedInSecSum_le_weightedEpsSum {terms : List WeightedTerm.{u}}
    (hHard : ∀ t ∈ terms, t.claim.Holds) :
    weightedInSecSum terms ≤ weightedEpsSum terms :=
  weightedInSecSum_le_weightedEpsSum_of_active fun t hm _ => hHard t hm

/-! ## 3. Core `(t, ε) → (t', ε')` bound and contrapositive refutation theorems -/

/-- **Forward `(t, ε) → (t', ε')` concrete-security combinator:**
from a reduction bound `adv ≤ ∑_i c_i · InSec_i + stat`, concrete hardness hypotheses
`∀ t ∈ terms, t.claim.Holds`, and arithmetic budget `∑_i c_i · ε_i + stat ≤ epsTarget`, concludes
`adv ≤ epsTarget`. -/
theorem concrete_bound_of_hardness
    {terms : List WeightedTerm.{u}} {adv stat epsTarget : ℝ≥0∞}
    (hRed : adv ≤ weightedInSecSum terms + stat)
    (hHard : ∀ t ∈ terms, t.claim.Holds)
    (hBudget : weightedEpsSum terms + stat ≤ epsTarget) :
    adv ≤ epsTarget :=
  hRed.trans ((add_le_add_left (weightedInSecSum_le_weightedEpsSum hHard) stat).trans hBudget)

/-- **Tightened contrapositive refutation theorem:** any attack strictly beating `epsTarget`
(`epsTarget < adv`) witnesses a concrete break `t.claim.Broken` of an **active** (`t.coeff ≠ 0`)
assumption `t ∈ terms`. -/
theorem attack_breaks_some_active_claim
    {terms : List WeightedTerm.{u}} {adv stat epsTarget : ℝ≥0∞}
    (hRed : adv ≤ weightedInSecSum terms + stat)
    (hBudget : weightedEpsSum terms + stat ≤ epsTarget)
    (hAttack : epsTarget < adv) :
    ∃ t ∈ terms, t.coeff ≠ 0 ∧ t.claim.Broken := by
  by_contra hNoBreak
  have hActiveHold : ∀ t ∈ terms, t.coeff ≠ 0 → t.claim.Holds := by
    intro t ht hc
    rw [HardnessClaim.holds_iff_not_broken]
    intro hBreak
    exact hNoBreak ⟨t, ht, hc, hBreak⟩
  have hLe : adv ≤ epsTarget :=
    hRed.trans
      ((add_le_add_left (weightedInSecSum_le_weightedEpsSum_of_active hActiveHold) stat).trans
        hBudget)
  exact not_lt_of_ge hLe hAttack

/-- **Contrapositive refutation theorem (attack-based disproof contract):**
any attack strictly beating `epsTarget` (`epsTarget < adv`) provably breaks at least one concrete
hardness claim `t ∈ terms` (`∃ t ∈ terms, t.claim.Broken`). -/
theorem attack_breaks_some_claim
    {terms : List WeightedTerm.{u}} {adv stat epsTarget : ℝ≥0∞}
    (hRed : adv ≤ weightedInSecSum terms + stat)
    (hBudget : weightedEpsSum terms + stat ≤ epsTarget)
    (hAttack : epsTarget < adv) :
    ∃ t ∈ terms, t.claim.Broken := by
  rcases attack_breaks_some_active_claim hRed hBudget hAttack with ⟨t, ht, _, hBreak⟩
  exact ⟨t, ht, hBreak⟩

/-! ## 4. Two-clause concrete-security and contrapositive companions -/

/-- **Clause 1 (standard model) concrete-security instantiation** of `TwoClauseSecurity`:
bounds `adv ≤ epsTarget` from the protocol-level real-HKDF handshake claim `keyIndClaim` and
the common (session) assumption list `commonTermsList`, with zero random-oracle hypothesis. -/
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

/-- **Clause 1 (standard model) contrapositive refutation:**
any attack strictly beating `epsTarget` under Clause 1 breaks either the real-HKDF handshake
claim `keyIndClaim` or at least one assumption in `commonTermsList` (no ROM caveat). -/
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
`TwoClauseSecurity`: given `wireBits ≤ ramWireMax`, a shared-RO soundness witness `roSound ε_ro`,
and concrete hardness for both `roPrimTermsList` (PQXDH primitives) and `commonTermsList`
(Session primitives), concludes `adv ≤ epsTarget`. -/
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

/-- **Clause 2 (shared lazy RO, `DEV-CLI16`) contrapositive refutation:**
any attack strictly beating `epsTarget` at `wireBits ≤ ramWireMax` refutes either:
1. the shared-RO soundness assumption `roSound ε_ro` (`DEV-CLI16`), or
2. a concrete handshake primitive assumption in `roPrimTermsList`, or
3. a concrete session/common primitive assumption in `commonTermsList`. -/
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

/-- Specialization of `attack_breaks_sharedRo_or_term` when `roSound ε_ro` holds (e.g., idealized
ROM at `ε_ro = 0`), directly blaming a concrete primitive claim in `roPrimTermsList` or
`commonTermsList`. -/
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

end MainSecurity.Complexity
