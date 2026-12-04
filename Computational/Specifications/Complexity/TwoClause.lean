/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMCore
public import Mathlib.Basic.ENNReal.Basic

/-!
# Two-Clause Standard-Model / Shared-RO Security Conclusion (`TwoClause`)

**Trusted: definitions used by the statement.** Layer 1 complexity-model module
(`Computational/Specifications/Complexity/`), unfolded by the promoted `HeadlineClean.lean`
statements (see `Computational/docs/TRUSTED_BASE.md`). Its
import closure contains only `MainSecurity/RAMCore` and Mathlib — nothing from
`Reductions/ReductionDsl/` or `Proofs/`.

Factors the two-clause advantage bound shared by Lemma 3 (`ModelSecure` in
`Composition/HeadlineClean.lean`) and the Main CLI theorem (`CliScenario.cliRunnerSecure` in
`LibsignalCli/HeadlineClean.lean`) so the common additive terms (session sum, KEM failure
probabilities, and excused-abort probability) are written once rather than duplicated across both
conjuncts:

1. **Clause 1 (`standardModel`):** unconditionally bounds protocol advantage against the
   protocol-level real-HKDF handshake insecurity `2 * realKeyIndTerm + commonTerms` (no random
   oracle heuristic, no `wireBits ≤ ramWireMax` cap).
2. **Clause 2 (`underSharedRo`):** whenever `wireBits ≤ ramWireMax` and a shared-lazy-RO soundness
   witness `roSound ε_ro` holds (per `DEV-CLI16`, where both handshake KDF calls and `primSpec`
   HKDF queries consult one shared lazy `roCache`), replaces `realKeyIndTerm` by the concrete
   PQXDH primitive bound plus `ε_ro`, yielding `adv ≤ 2 * (roPrimTerm + ε_ro) + commonTerms`.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open scoped ENNReal
open MainSecurity

/-- Two-clause concrete security conclusion factoring out the shared `commonTerms` across
standard-model Clause 1 and shared-lazy-RO (`DEV-CLI16`) Clause 2. -/
structure TwoClauseSecurity
    (adv commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞)
    (roSound : ℝ≥0∞ → Prop)
    (wireBits : ℕ) : Prop where
  /-- **Clause 1 (standard model, no ROM heuristic):**
  bounds `adv` via the protocol-level real-HKDF handshake term `realKeyIndTerm`. -/
  standardModel :
    adv ≤ 2 * realKeyIndTerm + commonTerms
  /-- **Clause 2 (shared lazy RO, `DEV-CLI16`, for `wireBits ≤ ramWireMax`):**
  for any shared-RO soundness witness `roSound ε_ro`, bounds `adv` via the concrete PQXDH
  primitive term `roPrimTerm` plus `ε_ro`. -/
  underSharedRo :
    wireBits ≤ ramWireMax →
      ∀ ε_ro : ℝ≥0∞, roSound ε_ro →
        adv ≤ 2 * (roPrimTerm + ε_ro) + commonTerms

namespace TwoClauseSecurity

/-- Exact equivalence between `TwoClauseSecurity` and the raw conjunction form used in
`ModelSecureAbstractAt` and `CliAbstractConclusion`. -/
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
(e.g., `ModelSecureAbstractAt` and `CliAbstractConclusion`'s `withExcusedAbortTerm`). -/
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

end TwoClauseSecurity

end MainSecurity.Complexity
