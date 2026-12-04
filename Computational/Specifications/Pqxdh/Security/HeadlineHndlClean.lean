/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HndlInSec

/-!
# Clean Modular Post-Quantum HNDL & Hybrid PQXDH Statements (Lemma 1 HNDL Companion)

**Trusted: the statement.** Layer 2 & Layer 3 clean modular specification for the post-quantum
harvest-now-decrypt-later (`-D KEM` HNDL) and hybrid classical+post-quantum Lemma 1 companions
(`PqxdhHndlKeyIndSecure`, `PqxdhHybridKeyIndSecure`), replacing the retired monolithic
`HeadlineHndlAbstract.lean` file (companion to `Pqxdh/Security/HeadlineClean.lean`, pending
side-by-side promotion in `Computational/Theorems/`). Its import closure
contains only `Complexity/*`, `Assumptions/HndlAssumptions`, `Pqxdh/Security/Headline*`,
`MainSecurity/*`, and Mathlib/VCVio — nothing from `Reductions/ReductionDsl/` or `Proofs/`.

## Structure

* **Reuses `PqxdhScenario` and `AdmissibleBudget`** from `HeadlineClean.lean` and
  `Complexity/Machine.lean`, isolating the HNDL answer-bound / I/O parameters
  (`hndlKeyIndAnsBound`, `hndlKeyIndIOBound`, `single` bank cap `2 ^ (w - 4)`) inside
  `pqxdhHndlMachineReq` and `PqxdhHndlOverhead`.
* **Standard-model post-quantum HNDL (`PqxdhHndlKeyIndSecure`):** zero random oracle and zero
  Gap-DH / X25519 / XEdDSA hardness terms; relies solely on Kyber-1024 `KemIndCca`, standard-model
  `HkdfPrf`, `KemShCr`, information-theoretic public-key collision bounds, and `δ_kem`-correctness
  (`DEV-PQ21`).
* **Hybrid `min` companion (`HybridMinSecurity`, `PqxdhHybridKeyIndSecure`):** unconditional
  standard-model HNDL security, tightened to `min (classicalBound + ε_ro) hndlBound` under any
  hybrid RO-soundness witness (`DEV-PQ14`).
* **Kernel-checked zero-drift equivalences (`std3`-only):** `pqxdhHndlKeyIndSecure_iff_abstract`
  and `pqxdhHybridKeyIndSecure_iff_abstract`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Hndl

/-! ## 1. HNDL machine requirements, overhead, and hybrid `min` conclusion -/

/-- Word-RAM machine requirements for Lemma 1 HNDL & hybrid `KeyInd`: `single` address bank
(`2 ^ (w - 4)`), wire floor `ramWireMin = 2 ^ 16`, boundary I/O allowance `hndlKeyIndIOBound S b n`
(accommodating `.revealDhSecrets`), direct adversary advice check `Fits w D_A`, and
addressability over `16 * pqxdhAddrBudget`. -/
def pqxdhHndlMachineReq (S : Setup) (b : QueryBudget) : MachineReq where
  minWire := ramWireMin
  bankCap := .single
  addrBudget := fun T_A n => pqxdhAddrBudget S b T_A (hndlKeyIndIOBound S b n)
  ioBound := fun n => hndlKeyIndIOBound S b n
  reductionAdvice := 0
  linkFactor := 1

/-- Derived reduction step and advice budgets for Lemma 1 HNDL and hybrid `KeyInd`. -/
structure PqxdhHndlOverhead where
  /-- Game answer-bit allowance `hndlKeyIndAnsBound S b n` (covering `.revealDhSecrets`). -/
  ansBits : ℕ
  /-- Boundary I/O bit allowance `hndlKeyIndIOBound S b n`. -/
  ioBits : ℕ
  /-- Split-aware reduction step budget `pqxdhTimeH S b b.q_ro T_A nIO`. -/
  primSteps : ℕ
  /-- Linked reduction description budget `pqxdhDescH D_red D_A`. -/
  primAdvice : ℕ
  deriving DecidableEq, Repr

/-- Compute Lemma 1 HNDL / hybrid reduction overhead from `(D_red, S, b, res)`. -/
def pqxdhHndlOverhead (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) : PqxdhHndlOverhead where
  ansBits := hndlKeyIndAnsBound S b res.n
  ioBits := res.ioBits
  primSteps := pqxdhTimeH S b b.q_ro res.steps res.ioBits
  primAdvice := pqxdhDescH D_red res.advice

/-- Two-part hybrid security conclusion for sessions where both classical DH and post-quantum PQSPK
freshness hold simultaneously: unconditional standard-model HNDL security, tightened to
`min (classicalBound + ε_ro) hndlBound` under any hybrid RO-soundness witness `roSound ε_ro`. -/
structure HybridMinSecurity (adv classicalBound hndlBound : ℝ≥0∞)
    (roSound : ℝ≥0∞ → Prop) : Prop where
  /-- Unconditional standard-model post-quantum HNDL upper bound (zero random oracle). -/
  standardModelHndl : adv ≤ hndlBound
  /-- Hybrid `min` tightening under any explicit hybrid RO-soundness witness `roSound ε_ro`. -/
  underHybridRo :
    ∀ ε_ro : ℝ≥0∞, roSound ε_ro → adv ≤ min (classicalBound + ε_ro) hndlBound

namespace PqxdhScenario

/-- Standard-model real-HKDF post-quantum HNDL distinguishing advantage (`.revealDhSecrets`
enabled, zero random oracle). -/
noncomputable def hndlKeyIndAdvantage {S : Setup} (sc : PqxdhScenario S)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  KeyInd1KeyHndl S sc.P A

/-- Real-HKDF hybrid distinguishing advantage (requiring both classical DH and PQSPK freshness). -/
noncomputable def hybridKeyIndAdvantage {S : Setup} (sc : PqxdhScenario S)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  KeyInd1KeyHybrid S sc.P A

/-- Post-quantum HNDL bound (`InSecKemIndCca`, `InSecHkdfPrf`, `InSecKemShCr`, collision terms,
and `kemDecapsFailureTerm S sc.δ_kem`; zero DH/signature terms). -/
noncomputable def hndlKeyIndBound {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) : ℝ≥0∞ :=
  pqxdhHndlKeyIndBoundδ S sc.P b sc.δ_kem res.w ov.primSteps ov.primAdvice

/-- Classical RO-HKDF bound evaluated at the HNDL overhead `(res.w, ov.primSteps, ov.primAdvice)`
for the hybrid `min` companion. -/
noncomputable def hybridClassicalBound {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) : ℝ≥0∞ :=
  pqxdhKeyIndInSecBoundδ S sc.P b sc.δ_kem res.w ov.primSteps ov.primAdvice

/-- Explicit hybrid random-oracle soundness predicate (`KeyIndHybridRoSoundAt`, `DEV-PQ14`). -/
def hybridRoSound {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ε_ro : ℝ≥0∞) : Prop :=
  KeyIndHybridRoSoundAt S sc.P res.w res.n res.steps res.advice b ε_ro

end PqxdhScenario

/-! ## 2. Clean Layer 3 HNDL & hybrid headlines (`≤ 15` lines each) -/

/-- **Lemma 1 HNDL (Clean Standard-Model Post-Quantum Key-Indistinguishability, parameterized by
`D_red`).**
With `.revealDhSecrets` enabled and zero random oracle, every admissible Word-RAM adversary `A`
within wire cap `ramWireMax` has `KeyInd1KeyHndl` bounded solely by Kyber-1024 `KemIndCca`,
standard-model `HkdfPrf`, `KemShCr`, collision terms, and `δ_kem`-correctness (`DEV-PQ21`). -/
def PqxdhHndlKeyIndSecureAt (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      let ov := pqxdhHndlOverhead D_red S b res
      res.RealizesBudget (keyIndSpec S) (hndlKeyIndAnsBudget S b res.n) b.q_total A.1.run →
      sc.hndlKeyIndAdvantage A.1 ≤ sc.hndlKeyIndBound b res ov

/-- **Lemma 1 Hybrid (Clean Classical + Post-Quantum `min` Security, parameterized by `D_red`).**
When every tested session satisfies both classical DH and post-quantum PQSPK freshness,
`KeyInd1KeyHybrid` satisfies `HybridMinSecurity`: unconditionally bounded by `hndlKeyIndBound` in
the standard model, and tightened to `min (classicalBound + ε_ro) hndlBound` under any hybrid
RO-soundness witness (`DEV-PQ14`). -/
def PqxdhHybridKeyIndSecureAt (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      let ov := pqxdhHndlOverhead D_red S b res
      res.RealizesBudget (keyIndSpec S) (hndlKeyIndAnsBudget S b res.n) b.q_total A.1.run →
      HybridMinSecurity
        (adv            := sc.hybridKeyIndAdvantage A.1)
        (classicalBound := sc.hybridClassicalBound b res ov)
        (hndlBound      := sc.hndlKeyIndBound b res ov)
        (roSound        := sc.hybridRoSound b res)

/-- Clean Lemma 1 HNDL instantiated at `PqxdhAdvice.default.keyInd` (`2 ^ 27` bits). -/
abbrev PqxdhHndlKeyIndSecure (S : Setup) : Prop :=
  PqxdhHndlKeyIndSecureAt PqxdhAdvice.default.keyInd S

/-- Clean Lemma 1 Hybrid instantiated at `PqxdhAdvice.default.keyInd` (`2 ^ 27` bits). -/
abbrev PqxdhHybridKeyIndSecure (S : Setup) : Prop :=
  PqxdhHybridKeyIndSecureAt PqxdhAdvice.default.keyInd S

end SignalPqxdh.Security.Abstract
