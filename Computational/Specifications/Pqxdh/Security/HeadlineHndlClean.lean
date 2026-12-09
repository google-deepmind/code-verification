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
# Post-Quantum HNDL and Hybrid PQXDH Statements (Lemma 1 Companion)

**Checked by Lean.** Post-quantum harvest-now-decrypt-later (HNDL) and hybrid classical+post-quantum
companions to Lemma 1 (`PqxdhHndlKeyIndSecure`, `PqxdhHybridKeyIndSecure`), reusing `PqxdhScenario`
from `HeadlineClean.lean`.

- **Standard-model HNDL (`PqxdhHndlKeyIndSecure`):** reveals DH secrets and uses no random oracle
  or DH/signature hardness assumptions, reducing solely to Kyber `KemIndCca`, standard-model
  `HkdfPrf`, `KemShCr`, public-key collision bounds, and `δ_kem`-correctness (`DEV-PQ21`).
- **Hybrid companion (`HybridMinSecurity`, `PqxdhHybridKeyIndSecure`):** unconditionally yields the
  standard-model HNDL bound, tightened to `min (classicalBound + ε_ro) hndlBound` under any hybrid
  random-oracle soundness witness (`DEV-PQ14`).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Hndl

/-! ## 1. HNDL machine requirements, overhead, and hybrid `min` conclusion -/

/-- Word-RAM machine requirements for Lemma 1 HNDL and hybrid `KeyInd`, accommodating
`.revealDhSecrets` in the I/O bound. -/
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

/-! ## 2. HNDL and hybrid security predicates -/

/-- **Lemma 1 HNDL (standard-model post-quantum key indistinguishability, parameterized by
`D_red`).** With `.revealDhSecrets` enabled and no random oracle, bounds `KeyInd1KeyHndl` by Kyber
`KemIndCca`, standard-model `HkdfPrf`, `KemShCr`, collision terms, and `δ_kem` (`DEV-PQ21`). -/
def PqxdhHndlKeyIndSecureAt (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      let ov := pqxdhHndlOverhead D_red S b res
      res.RealizesBudget (keyIndSpec S) (hndlKeyIndAnsBudget S b res.n) b.q_total A.1.run →
      sc.hndlKeyIndAdvantage A.1 ≤ sc.hndlKeyIndBound b res ov

/-- **Lemma 1 Hybrid (classical + post-quantum `min` security, parameterized by `D_red`).** When
both classical DH and post-quantum PQSPK freshness hold, yields the standard-model HNDL bound and
tightens to `min (classicalBound + ε_ro) hndlBound` under any hybrid RO witness (`DEV-PQ14`). -/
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

/-- Lemma 1 HNDL at `PqxdhAdvice.default.keyInd` (`2 ^ 27` bits). -/
abbrev PqxdhHndlKeyIndSecure (S : Setup) : Prop :=
  PqxdhHndlKeyIndSecureAt PqxdhAdvice.default.keyInd S

/-- Lemma 1 Hybrid at `PqxdhAdvice.default.keyInd` (`2 ^ 27` bits). -/
abbrev PqxdhHybridKeyIndSecure (S : Setup) : Prop :=
  PqxdhHybridKeyIndSecureAt PqxdhAdvice.default.keyInd S

end SignalPqxdh.Security.Abstract
