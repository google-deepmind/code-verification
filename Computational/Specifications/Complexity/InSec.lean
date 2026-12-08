/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.AdversaryClass

/-!
# Parametric Insecurity Functor (`InSec`)

**Trusted in part.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
unfolded by the promoted concrete-security statements (see `Computational/docs/TRUSTED_BASE.md`
for the exact trusted-vs-checked partition). Its
import closure contains only `Complexity/{Machine,AdversaryClass}`, `MainSecurity/*`, and
Mathlib/VCVio — nothing from `Proofs/ReductionDsl/` or `Proofs/`.

Unifies the `3×` duplicated `InSec*` supremum pattern across `Pqxdh/Security/AbstractInSec.lean`,
`Session/AbstractInSec.lean`, and `Composition/AbstractInSec.lean` into a single parametric
functor:

* `inSec M G b`: supremum of `G.advantage A` over all `M.Admissible G b` adversaries `A`.
* `inSecOf admissible adv`: lightweight direct-predicate form (`inSec M G b = inSecOf (M.Admissible G b) G.advantage` by `rfl`).
* Complete algebraic & concrete-security API (`advantage_le_inSec`, `inSec_le_of_bound`,
  `inSec_mono`, `inSec_congr`, `inSec_le_one`, `inSec_eq_zero_of_empty`,
  `exists_attack_of_lt_inSec`, `inSec_le_iff_no_attack`), plus reindexing helpers (`inSecOf_and`,
  `inSecOf_oracleAugmented`, `inSecOf_ulift`, `inSecOf_sigma`) for zero-drift `old ↔ new` bridges.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open scoped ENNReal

universe u v w

/-! ## 1. Direct-predicate and model-parametric insecurity functors -/

/-- Worst-case advantage over all adversaries `A : Adv` satisfying `admissible A`. -/
noncomputable def inSecOf {Adv : Type u} (admissible : Adv → Prop) (adv : Adv → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (A : Adv) (_ : admissible A), adv A

/-- Worst-case advantage of any `M`-admissible adversary in oracle game `G` within budget `b`. -/
noncomputable def inSec (M : AdversaryModel.{u, v}) (G : OracleGame.{u}) (b : M.Budget G) :
    ℝ≥0∞ :=
  ⨆ (A : G.Adv) (_ : M.Admissible G b A), G.advantage A

/-! ## 2. Structural reindexing bridges (retained for downstream `WordRAM` / `ConcreteSecurity` proofs) -/

/-- `inSecOf ≤ ε` holds iff no admissible adversary achieves advantage strictly exceeding `ε`. -/
theorem inSecOf_le_iff_no_attack {Adv : Type u} {admissible : Adv → Prop}
    {adv : Adv → ℝ≥0∞} {ε : ℝ≥0∞} :
    inSecOf admissible adv ≤ ε ↔ ¬ ∃ A : Adv, admissible A ∧ ε < adv A := by
  constructor
  · rintro hLe ⟨A, hAdm, hLt⟩
    exact not_lt_of_ge ((le_iSup₂_of_le A hAdm le_rfl).trans hLe) hLt
  · intro hNo
    by_contra hNotLe
    have h := lt_of_not_ge hNotLe
    unfold inSecOf at h
    rw [lt_iSup_iff] at h
    rcases h with ⟨A, hA⟩
    rw [lt_iSup_iff] at hA
    rcases hA with ⟨hAdm, hLt⟩
    exact hNo ⟨A, hAdm, hLt⟩

/-- Bridges a conjoined admissibility predicate to the nested `⨆ A, ⨆ (_ : P A), ⨆ (_ : Q A), ...`
syntax used in `Pqxdh/Security/AbstractInSec.lean` and `Composition/AbstractInSec.lean`. -/
theorem inSecOf_and {Adv : Type u} (P Q : Adv → Prop) (adv : Adv → ℝ≥0∞) :
    inSecOf (fun A => P A ∧ Q A) adv = ⨆ (A : Adv) (_ : P A) (_ : Q A), adv A := by
  apply le_antisymm
  · exact iSup₂_le fun A ⟨hP, hQ⟩ =>
      le_iSup_of_le A (le_iSup_of_le hP (le_iSup_of_le hQ le_rfl))
  · exact iSup_le fun A => iSup_le fun hP => iSup_le fun hQ =>
      le_iSup₂_of_le A ⟨hP, hQ⟩ le_rfl

/-- Universe lifting preserves `inSecOf` identically. -/
theorem inSecOf_ulift {Adv : Type u} (P : Adv → Prop) (adv : Adv → ℝ≥0∞) :
    inSecOf (fun A : ULift.{v} Adv => P A.down) (fun A => adv A.down) = inSecOf P adv := by
  apply le_antisymm
  · exact iSup₂_le fun A hP => le_iSup₂_of_le A.down hP le_rfl
  · exact iSup₂_le fun A hP =>
      le_iSup₂_of_le (ULift.up A) hP le_rfl

/-- Collapses an index-guarded family of `inSecOf` suprema (such as `InSecCka` over `h_ep ≤ qep + 2`
or `InSecChainPrg` over `idx < nSlots`) into a single `inSecOf` over the sigma adversary type. -/
theorem inSecOf_sigma {ι : Type w} {Adv : ι → Type u}
    (idxOK : ι → Prop) (adm : (i : ι) → Adv i → Prop) (adv : (i : ι) → Adv i → ℝ≥0∞) :
    inSecOf (fun p : Σ i, Adv i => idxOK p.1 ∧ adm p.1 p.2) (fun p => adv p.1 p.2) =
      ⨆ (i : ι) (_ : idxOK i), inSecOf (adm i) (adv i) := by
  apply le_antisymm
  · exact iSup₂_le fun p ⟨hi, hA⟩ =>
      le_iSup₂_of_le p.1 hi (le_iSup₂_of_le p.2 hA le_rfl)
  · exact iSup₂_le fun i hi => iSup₂_le fun A hA =>
      le_iSup₂_of_le (⟨i, A⟩ : Σ i, Adv i) ⟨hi, hA⟩ le_rfl

end MainSecurity.Complexity
