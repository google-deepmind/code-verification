/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.InSec

/-!
# Lemmas for Generic Game Insecurity (`InSecLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`Computational/Specifications/Complexity/InSec.lean`.
-/

public section

set_option autoImplicit false

open scoped ENNReal

namespace Computational.Proofs.SpecLemmas.Complexity.InSecLemmas

open MainSecurity.Complexity (AdversaryModel OracleAugmented OracleGame inSec inSecOf
  inSecOf_le_iff_no_attack)

universe u v w

/-- Definitional bridge between `inSec` and the direct-predicate form `inSecOf`. -/
theorem inSec_eq_inSecOf (M : AdversaryModel.{u, v}) (G : OracleGame.{u}) (b : M.Budget G) :
    inSec M G b = inSecOf (M.Admissible G b) G.advantage :=
  rfl

/-- `inSec` instantiated on `AdversaryModel.ofPred` reduces definitionally to `inSecOf`. -/
theorem inSec_ofPred (G : OracleGame.{u}) (P : G.Adv → Prop) :
    inSec AdversaryModel.ofPred G P = inSecOf P G.advantage :=
  rfl

/-- Any admissible adversary's advantage is bounded above by `inSecOf`. -/
theorem advantage_le_inSecOf {Adv : Type u} {admissible : Adv → Prop} {adv : Adv → ℝ≥0∞}
    {A : Adv} (hAdm : admissible A) :
    adv A ≤ inSecOf admissible adv :=
  le_iSup₂_of_le A hAdm le_rfl

/-- `inSecOf` is at most `ε` whenever every admissible adversary has advantage at most `ε`. -/
theorem inSecOf_le_of_bound {Adv : Type u} {admissible : Adv → Prop} {adv : Adv → ℝ≥0∞}
    {ε : ℝ≥0∞} (h : ∀ A : Adv, admissible A → adv A ≤ ε) :
    inSecOf admissible adv ≤ ε :=
  iSup₂_le h

/-- Exact universal characterization of `inSecOf admissible adv ≤ ε`. -/
theorem inSecOf_le_iff {Adv : Type u} {admissible : Adv → Prop} {adv : Adv → ℝ≥0∞}
    {ε : ℝ≥0∞} :
    inSecOf admissible adv ≤ ε ↔ ∀ A : Adv, admissible A → adv A ≤ ε :=
  ⟨fun hLe _ hAdm => (advantage_le_inSecOf hAdm).trans hLe, inSecOf_le_of_bound⟩

/-- Widening the admissible adversary class can only increase `inSecOf`. -/
theorem inSecOf_mono {Adv : Type u} {P Q : Adv → Prop} {adv : Adv → ℝ≥0∞}
    (hSub : ∀ A : Adv, P A → Q A) :
    inSecOf P adv ≤ inSecOf Q adv :=
  inSecOf_le_of_bound fun _ hP => advantage_le_inSecOf (hSub _ hP)

/-- Pointwise larger advantage functions yield larger `inSecOf`. -/
theorem inSecOf_mono_adv {Adv : Type u} {P : Adv → Prop} {adv₁ adv₂ : Adv → ℝ≥0∞}
    (hLe : ∀ A : Adv, P A → adv₁ A ≤ adv₂ A) :
    inSecOf P adv₁ ≤ inSecOf P adv₂ :=
  inSecOf_le_of_bound fun A hP => (hLe A hP).trans (advantage_le_inSecOf hP)

/-- Logically equivalent admissibility predicates induce equal `inSecOf`. -/
theorem inSecOf_congr {Adv : Type u} {P Q : Adv → Prop} {adv : Adv → ℝ≥0∞}
    (hEq : ∀ A : Adv, P A ↔ Q A) :
    inSecOf P adv = inSecOf Q adv :=
  le_antisymm (inSecOf_mono fun A h => (hEq A).mp h) (inSecOf_mono fun A h => (hEq A).mpr h)

/-- Advantage functions that agree on all admissible adversaries induce equal `inSecOf`. -/
theorem inSecOf_congr_adv {Adv : Type u} {P : Adv → Prop} {adv₁ adv₂ : Adv → ℝ≥0∞}
    (hEq : ∀ A : Adv, P A → adv₁ A = adv₂ A) :
    inSecOf P adv₁ = inSecOf P adv₂ :=
  le_antisymm
    (inSecOf_mono_adv fun A hP => (hEq A hP).le)
    (inSecOf_mono_adv fun A hP => (hEq A hP).ge)

/-- `inSecOf ≤ 1` whenever every admissible adversary's advantage is at most `1`. -/
theorem inSecOf_le_one {Adv : Type u} {admissible : Adv → Prop} {adv : Adv → ℝ≥0∞}
    (hLe1 : ∀ A : Adv, admissible A → adv A ≤ 1) :
    inSecOf admissible adv ≤ 1 :=
  inSecOf_le_of_bound hLe1

/-- An empty admissible adversary class has insecurity `0`. -/
theorem inSecOf_eq_zero_of_empty {Adv : Type u} {admissible : Adv → Prop} {adv : Adv → ℝ≥0∞}
    (hEmpty : ∀ A : Adv, ¬ admissible A) :
    inSecOf admissible adv = 0 :=
  le_antisymm (inSecOf_le_of_bound fun A hAdm => (hEmpty A hAdm).elim) bot_le

/-- Strict lower bound `ε < inSecOf` witnesses an explicit admissible adversary beating `ε`. -/
theorem exists_attack_of_lt_inSecOf {Adv : Type u} {admissible : Adv → Prop}
    {adv : Adv → ℝ≥0∞} {ε : ℝ≥0∞} (h : ε < inSecOf admissible adv) :
    ∃ A : Adv, admissible A ∧ ε < adv A := by
  unfold inSecOf at h
  rw [lt_iSup_iff] at h
  rcases h with ⟨A, hA⟩
  rw [lt_iSup_iff] at hA
  rcases hA with ⟨hAdm, hLt⟩
  exact ⟨A, hAdm, hLt⟩

/-- Reindexes an `OracleAugmented` target-game supremum directly onto pre-simulation programs. -/
theorem inSecOf_oracleAugmented {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) (adv : TargetAdv → ℝ≥0∞) :
    inSecOf aug.Admissible adv = inSecOf aug.progAdmissible (fun g => adv (aug.sim g)) := by
  apply le_antisymm
  · refine inSecOf_le_of_bound ?_
    rintro B ⟨g, hg, rfl⟩
    exact advantage_le_inSecOf (adv := fun g => adv (aug.sim g)) hg
  · refine inSecOf_le_of_bound ?_
    intro g hg
    exact advantage_le_inSecOf (admissible := aug.Admissible) (A := aug.sim g) ⟨g, hg, rfl⟩

/-- Any `M`-admissible adversary's advantage is bounded above by `inSec M G b`. -/
theorem advantage_le_inSec {M : AdversaryModel.{u, v}} {G : OracleGame.{u}}
    {b : M.Budget G} {A : G.Adv} (hAdm : M.Admissible G b A) :
    G.advantage A ≤ inSec M G b :=
  advantage_le_inSecOf hAdm

/-- `inSec M G b ≤ ε` whenever every `M`-admissible adversary has advantage at most `ε`. -/
theorem inSec_le_of_bound {M : AdversaryModel.{u, v}} {G : OracleGame.{u}}
    {b : M.Budget G} {ε : ℝ≥0∞} (h : ∀ A : G.Adv, M.Admissible G b A → G.advantage A ≤ ε) :
    inSec M G b ≤ ε :=
  inSecOf_le_of_bound h

/-- Exact universal characterization of `inSec M G b ≤ ε`. -/
theorem inSec_le_iff {M : AdversaryModel.{u, v}} {G : OracleGame.{u}}
    {b : M.Budget G} {ε : ℝ≥0∞} :
    inSec M G b ≤ ε ↔ ∀ A : G.Adv, M.Admissible G b A → G.advantage A ≤ ε :=
  inSecOf_le_iff

/-- Widening the admissible adversary class (across models or budgets) increases `inSec`. -/
theorem inSec_mono {M₁ : AdversaryModel.{u, v}} {M₂ : AdversaryModel.{u, w}}
    {G : OracleGame.{u}} {b₁ : M₁.Budget G} {b₂ : M₂.Budget G}
    (hSub : ∀ A : G.Adv, M₁.Admissible G b₁ A → M₂.Admissible G b₂ A) :
    inSec M₁ G b₁ ≤ inSec M₂ G b₂ :=
  inSecOf_mono hSub

/-- Logically equivalent admissible classes give equal `inSec` (key bridge for `old ↔ new`). -/
theorem inSec_congr {M₁ : AdversaryModel.{u, v}} {M₂ : AdversaryModel.{u, w}}
    {G : OracleGame.{u}} {b₁ : M₁.Budget G} {b₂ : M₂.Budget G}
    (hEq : ∀ A : G.Adv, M₁.Admissible G b₁ A ↔ M₂.Admissible G b₂ A) :
    inSec M₁ G b₁ = inSec M₂ G b₂ :=
  inSecOf_congr hEq

/-- `inSec M G b ≤ 1` whenever every admissible adversary has advantage at most `1`. -/
theorem inSec_le_one {M : AdversaryModel.{u, v}} {G : OracleGame.{u}} {b : M.Budget G}
    (hLe1 : ∀ A : G.Adv, M.Admissible G b A → G.advantage A ≤ 1) :
    inSec M G b ≤ 1 :=
  inSecOf_le_one hLe1

/-- `inSec M G b = 0` when no adversary is admissible within `b`. -/
theorem inSec_eq_zero_of_empty {M : AdversaryModel.{u, v}} {G : OracleGame.{u}} {b : M.Budget G}
    (hEmpty : ∀ A : G.Adv, ¬ M.Admissible G b A) :
    inSec M G b = 0 :=
  inSecOf_eq_zero_of_empty hEmpty

/-- Strict lower bound `ε < inSec M G b` witnesses an explicit `M`-admissible attack beating `ε`. -/
theorem exists_attack_of_lt_inSec {M : AdversaryModel.{u, v}} {G : OracleGame.{u}}
    {b : M.Budget G} {ε : ℝ≥0∞} (h : ε < inSec M G b) :
    ∃ A : G.Adv, M.Admissible G b A ∧ ε < G.advantage A :=
  exists_attack_of_lt_inSecOf h

/-- `inSec M G b ≤ ε` holds iff no `M`-admissible adversary achieves advantage `> ε`. -/
theorem inSec_le_iff_no_attack {M : AdversaryModel.{u, v}} {G : OracleGame.{u}}
    {b : M.Budget G} {ε : ℝ≥0∞} :
    inSec M G b ≤ ε ↔ ¬ ∃ A : G.Adv, M.Admissible G b A ∧ ε < G.advantage A :=
  inSecOf_le_iff_no_attack

end Computational.Proofs.SpecLemmas.Complexity.InSecLemmas
