/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.TwoClause

/-!
# Lemmas for `TwoClauseSecurity` (`TwoClauseLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`Computational/Specifications/Complexity/TwoClause.lean` so the trusted specification module
contains only the `TwoClauseSecurity` structure.
-/

public section

set_option autoImplicit false

open scoped ENNReal

namespace Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas

open MainSecurity (ramWireMax)
open MainSecurity.Complexity (TwoClauseSecurity)

/-- Exact equivalence between `TwoClauseSecurity` and its raw conjunction form. -/
theorem iff_and
    {adv commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ} :
    TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits ↔
      (adv ≤ 2 * realKeyIndTerm + commonTerms) ∧
      (wireBits ≤ ramWireMax →
        ∀ ε_ro : ℝ≥0∞, roSound ε_ro →
          adv ≤ 2 * (roPrimTerm + ε_ro) + commonTerms) :=
  ⟨fun h => ⟨h.standardModel, h.underSharedRo⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Equivalence matching left-associated additive tails `2 * X + baseTerms + extraTerms`
(e.g., `ModelSecureAt` and CLI headlines with `withExcusedAbortTermWithKeygen` /
`withExcusedAbortTerm`). -/
theorem iff_and_split
    {adv baseTerms extraTerms realKeyIndTerm roPrimTerm : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ} :
    TwoClauseSecurity adv (baseTerms + extraTerms) realKeyIndTerm roPrimTerm roSound wireBits ↔
      (adv ≤ 2 * realKeyIndTerm + baseTerms + extraTerms) ∧
      (wireBits ≤ ramWireMax →
        ∀ ε_ro : ℝ≥0∞, roSound ε_ro →
          adv ≤ 2 * (roPrimTerm + ε_ro) + baseTerms + extraTerms) := by
  rw [iff_and]
  simp only [add_assoc]

/-- Monotonicity of `TwoClauseSecurity` in `commonTerms`, `realKeyIndTerm`, and `roPrimTerm`. -/
theorem mono
    {adv commonTerms commonTerms' realKeyIndTerm realKeyIndTerm' roPrimTerm roPrimTerm' : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (h : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hCommon : commonTerms ≤ commonTerms')
    (hReal : realKeyIndTerm ≤ realKeyIndTerm')
    (hRo : roPrimTerm ≤ roPrimTerm') :
    TwoClauseSecurity adv commonTerms' realKeyIndTerm' roPrimTerm' roSound wireBits where
  standardModel :=
    h.standardModel.trans (add_le_add (mul_le_mul_right hReal 2) hCommon)
  underSharedRo hWire ε_ro hSound :=
    (h.underSharedRo hWire ε_ro hSound).trans
      (add_le_add (mul_le_mul_right (add_le_add_left hRo ε_ro) 2) hCommon)

/-- Contravariance in the left-hand advantage `adv`. -/
theorem of_le_adv
    {adv adv' commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hAdv : adv' ≤ adv)
    (h : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits) :
    TwoClauseSecurity adv' commonTerms realKeyIndTerm roPrimTerm roSound wireBits where
  standardModel := hAdv.trans h.standardModel
  underSharedRo hWire ε_ro hSound := hAdv.trans (h.underSharedRo hWire ε_ro hSound)

/-- Weakening the shared-RO soundness hypothesis (`roSound' → roSound`) preserves
`TwoClauseSecurity`. -/
theorem weaken_roSound
    {adv commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞}
    {roSound roSound' : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (h : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hImp : ∀ ε_ro, roSound' ε_ro → roSound ε_ro) :
    TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound' wireBits where
  standardModel := h.standardModel
  underSharedRo hWire ε_ro hSound' := h.underSharedRo hWire ε_ro (hImp ε_ro hSound')

/-- When `wireBits ≤ ramWireMax` and `roSound ε_ro` holds, `TwoClauseSecurity` gives the tighter
minimum of the standard-model and shared-RO bounds. -/
theorem le_min
    {adv commonTerms realKeyIndTerm roPrimTerm ε_ro : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (h : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits)
    (hWire : wireBits ≤ ramWireMax)
    (hSound : roSound ε_ro) :
    adv ≤ min (2 * realKeyIndTerm + commonTerms) (2 * (roPrimTerm + ε_ro) + commonTerms) :=
  le_min_iff.mpr ⟨h.standardModel, h.underSharedRo hWire ε_ro hSound⟩

end Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas
