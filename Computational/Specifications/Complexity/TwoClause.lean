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
# Two-Clause Standard-Model / Shared-RO Security Conclusion

**Checked by Lean.** Packages a standard-model advantage bound (Clause 1) together with a
conditional shared-random-oracle tightening (Clause 2, `DEV-CLI16`) over shared additive session
and failure terms. Used by the internal two-clause predicates in `Composition/HeadlineClean.lean`
and `LibsignalCli/Headline*.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open scoped ENNReal
open MainSecurity

/-- Two-clause security conclusion factoring shared `commonTerms` across standard-model Clause 1
and shared random-oracle (`DEV-CLI16`) Clause 2. -/
structure TwoClauseSecurity
    (adv commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞)
    (roSound : ℝ≥0∞ → Prop)
    (wireBits : ℕ) : Prop where
  /-- Clause 1 (standard model): bounds `adv` using protocol-level real-HKDF PQXDH insecurity. -/
  standardModel :
    adv ≤ 2 * realKeyIndTerm + commonTerms
  /-- Clause 2 (shared lazy RO, `DEV-CLI16`): under `wireBits ≤ ramWireMax` and any soundness
  witness `roSound ε_ro`, bounds `adv` using the PQXDH primitive bound plus `ε_ro`. -/
  underSharedRo :
    wireBits ≤ ramWireMax →
      ∀ ε_ro : ℝ≥0∞, roSound ε_ro →
        adv ≤ 2 * (roPrimTerm + ε_ro) + commonTerms

end MainSecurity.Complexity
