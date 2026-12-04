/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.InSec
public import Computational.Specifications.Pqxdh.Security.AbstractInSec

/-!
# Clean Modular One-Key PQXDH Security Statements (Lemma 1)

**Trusted: the statement.** Layer 2 & Layer 3 clean modular specification for Lemma 1
(`PqxdhKeyIndSecure`, `PqxdhAuth1KeySecure`, `PqxdhCorrectAndSecure`), unfolded directly by
`SignalPqxdh.Security.headlineδ` in `Computational/Theorems/Lemmas.lean`. Its import closure
contains only `Complexity/*`, `Assumptions/*`, `Pqxdh/*`, `MainSecurity/*`,
`LibsignalBinary/Specifications/*`, and Mathlib/VCVio — nothing from `ReductionDsl/` or `Proofs/`.

## Structure

* **Cryptographic scenario (`PqxdhScenario`):** bundles `SetupFits32 S`, the abstract primitive
  tuple `P`, the KEM decapsulation-failure bound `δ_kem` (`DEV-PQ21`), `CryptoWellFormedPrimitivesδ`,
  `SpqrOutBounded`, and `KemDeltaCorrect` into one self-documenting record.
* **Machine requirements & reduction overhead (`pqxdhKeyIndMachineReq`, `pqxdhAuthMachineReq`,
  `PqxdhKeyIndOverhead`, `PqxdhAuth1KeyOverhead`):** isolates the Word-RAM parameters (`single`
  bank cap `2 ^ (w - 4)`, wire floor `ramWireMin` / `authWireMin`, wire ceiling `ramWireMax`,
  transdichotomous addressability, split-aware `pqxdhTimeH`, and linked advice `pqxdhDescH`).
* **One-screen Layer 3 headlines (`≤ 15` lines each):** `PqxdhKeyIndSecureAt`,
  `PqxdhAuth1KeySecureAt`, `PqxdhCorrectAndSecureAt`, and their `PqxdhAdvice.default`
  instantiations (`2 ^ 27` / `2 ^ 30` bits), capturing both random-oracle-HKDF key
  indistinguishability (`DEV-PQ14`) and unpartnered first-message payload privacy/authentication
  (`DEV-C5`).
* **Kernel-checked zero-drift equivalences (`std3`-only):** `pqxdhKeyIndSecureAt_iff_abstract`,
  `pqxdhAuth1KeySecureAt_iff_abstract`, and `pqxdhCorrectAndSecure_iff_abstract`
  (`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`) prove exact logical
  equivalence with the retired monolithic statement.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security.Abstract

open scoped ENNReal
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security

/-! ## 1. Cryptographic scenario, machine requirements, and reduction overhead -/

/-- Well-formed classical (`-D DH`) PQXDH cryptographic instantiation at setup `S`: bundles the
32-bit setup capacity bound, abstract primitives `P`, KEM decapsulation-failure bound `δ_kem`
(`DEV-PQ21`), cryptographic well-formedness, unguarded SPQR output growth bound, and
`δ_kem`-correctness. -/
structure PqxdhScenario (S : Setup) where
  /-- Abstract cryptographic primitive implementation (`X25519`, `XEdDSA`, `Kyber-1024`, `HKDF`,
  `AES-CBC`, `HMAC`, `SPQR`). -/
  P : Primitives
  /-- Honest KEM decapsulation-failure upper bound (`DEV-PQ21`). -/
  δ_kem : ℝ≥0∞
  /-- Replication capacities of `S` fit in 32-bit counters (`≤ 2 ^ 32`). -/
  hSetup : SetupFits32 S
  /-- Algebraic and cryptographic well-formedness of `P` without perfect KEM correctness. -/
  hWF : CryptoWellFormedPrimitivesδ P
  /-- Linear output-length growth bound on `spqrInitSend` / `spqrInitRecv` for `primSpec`. -/
  hSpqr : SpqrOutBounded P
  /-- Honest KEM exchange fails with probability at most `δ_kem` (`DEV-PQ21`). -/
  hKem : KemDeltaCorrect P δ_kem

/-- Word-RAM machine requirements for Lemma 1a (`KeyInd`): `single` address bank (`2 ^ (w - 4)`),
wire floor `ramWireMin = 2 ^ 16`, boundary I/O allowance `n + 2 ^ 18`, direct adversary advice
check `Fits w D_A`, and addressability over `16 * pqxdhAddrBudget`. -/
def pqxdhKeyIndMachineReq (S : Setup) (b : QueryBudget) : MachineReq where
  minWire := ramWireMin
  bankCap := .single
  addrBudget := fun T_A n => pqxdhAddrBudget S b T_A (n + 2 ^ 18)
  ioBound := fun n => n + 2 ^ 18
  reductionAdvice := 0
  linkFactor := 1

/-- Word-RAM machine requirements for Lemma 1b (`Auth1Key`): `single` address bank (`2 ^ (w - 4)`),
wire floor `authWireMin = 2 ^ 19` (covering `8192`-byte `PreKeyMsg` blobs), boundary I/O allowance
`max (n + 2 ^ 18) (2 ^ 20)`, direct adversary advice check `Fits w D_A`, and addressability over
`16 * pqxdhAddrBudget`. -/
def pqxdhAuthMachineReq (S : Setup) (b : QueryBudget) : MachineReq where
  minWire := authWireMin
  bankCap := .single
  addrBudget := fun T_A n => pqxdhAddrBudget S b T_A (max (n + 2 ^ 18) (2 ^ 20))
  ioBound := fun n => max (n + 2 ^ 18) (2 ^ 20)
  reductionAdvice := 0
  linkFactor := 1

/-- Derived reduction step and advice budgets for Lemma 1a (`KeyInd`). -/
structure PqxdhKeyIndOverhead where
  /-- Boundary I/O bit allowance `n + 2 ^ 18`. -/
  ioBits : ℕ
  /-- Split-aware reduction step budget `pqxdhTimeH S b b.q_ro T_A nIO`. -/
  primSteps : ℕ
  /-- Linked reduction description budget `pqxdhDescH D_red D_A`. -/
  primAdvice : ℕ
  deriving DecidableEq, Repr

/-- Compute Lemma 1a (`KeyInd`) reduction overhead from `(D_red, S, b, res)`. -/
def pqxdhKeyIndOverhead (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) : PqxdhKeyIndOverhead where
  ioBits := res.ioBits
  primSteps := pqxdhTimeH S b b.q_ro res.steps res.ioBits
  primAdvice := pqxdhDescH D_red res.advice

/-- Derived reduction step and advice budgets for Lemma 1b (`Auth1Key`). -/
structure PqxdhAuth1KeyOverhead where
  /-- Boundary I/O bit allowance `max (n + 2 ^ 18) (2 ^ 20)`. -/
  ioBits : ℕ
  /-- Split-aware reduction step budget `pqxdhTimeH S b (b.q_ro + b.q_roRoot) T_A nIO`. -/
  primSteps : ℕ
  /-- Linked reduction description budget `pqxdhDescH D_red D_A`. -/
  primAdvice : ℕ
  deriving DecidableEq, Repr

/-- Compute Lemma 1b (`Auth1Key`) reduction overhead from `(D_red, S, b, res)`. -/
def pqxdhAuthOverhead (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) : PqxdhAuth1KeyOverhead where
  ioBits := res.ioBits
  primSteps := pqxdhTimeH S b (b.q_ro + b.q_roRoot) res.steps res.ioBits
  primAdvice := pqxdhDescH D_red res.advice

namespace PqxdhScenario

/-- Random-oracle-HKDF 1-key handshake distinguishing advantage (`DEV-PQ14`). -/
noncomputable def keyIndRoAdvantage {S : Setup} (sc : PqxdhScenario S)
    (A : KeyIndAdversary S) : ℝ≥0∞ :=
  KeyInd1KeyRoAdvantage S sc.P A

/-- 1-key first-message payload privacy and authentication advantage (`DEV-C5`). -/
noncomputable def auth1KeyAdvantage {S : Setup} (sc : PqxdhScenario S)
    (A : AuthAdversary S) : ℝ≥0∞ :=
  Auth1KeyAdvantage S sc.P A

/-- Concrete `KeyInd` primitive insecurity bound at `(b, res, ov)` (`GapSig`, `KemShCr`, `GapDh`,
plus `kemDecapsFailureTerm S sc.δ_kem`). -/
noncomputable def keyIndInSecBound {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) : ℝ≥0∞ :=
  pqxdhKeyIndInSecBoundδ S sc.P b sc.δ_kem res.w ov.primSteps ov.primAdvice

/-- Concrete `Auth1Key` 7-primitive insecurity bound at `(b, res, ov)` (`GapSig`, `KemShCr`,
`GapDh`, `PrfCk`, `PrfMsgKeys`, `AeadCpa`, `PrfHmac`, plus `kemDecapsFailureTerm S sc.δ_kem`). -/
noncomputable def auth1KeyInSecBound {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) : ℝ≥0∞ :=
  pqxdhAuthAdvantageBoundδ S b.q_roRoot sc.δ_kem
    (InSecGapSig sc.P res.w ov.primSteps ov.primAdvice
      (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b))
    (InSecKemShCr sc.P res.w (2 * ov.primSteps) ov.primAdvice (primQueryBudget S b))
    (InSecGapDh sc.P res.w ov.primSteps ov.primAdvice
      (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b))
    (InSecPrfCk sc.P res.w ov.primSteps ov.primAdvice (primQueryBudget S b))
    (InSecPrfMsgKeys sc.P res.w ov.primSteps ov.primAdvice
      (S.N_recv_tot + 1) (primQueryBudget S b))
    (InSecAeadCpa sc.P res.w res.n (2 * ov.primSteps) ov.primAdvice (primQueryBudget S b))
    (InSecPrfHmac sc.P res.w ov.primSteps ov.primAdvice
      (S.N_recv_tot + 1) (primQueryBudget S b))

end PqxdhScenario

/-! ## 2. Clean Layer 3 headlines (`≤ 15` lines each) -/

/-- **Lemma 1a (Clean One-Key PQXDH `KeyInd` Security, parameterized by `D_red`).**
In the classical (`-D DH`) single-scalar corruption regime with random-oracle HKDF (`DEV-PQ14`) and
δ-correct KEM (`DEV-PQ21`), every admissible Word-RAM adversary `A` within wire cap `ramWireMax`
has `KeyInd1KeyRoAdvantage` bounded by the 3 standalone primitive insecurities (`GapSig`,
`KemShCr`, `GapDh`) plus KEM decapsulation failure. -/
def PqxdhKeyIndSecureAt (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
      let ov := pqxdhKeyIndOverhead D_red S b res
      sc.keyIndRoAdvantage A.1 ≤ sc.keyIndInSecBound b res ov

/-- **Lemma 1b (Clean One-Key PQXDH `Auth` Security, parameterized by `D_red`).**
Closes unpartnered first-message payload privacy and authentication (`DEV-C5`) in the classical
(`-D DH`) regime with δ-correct KEM (`DEV-PQ21`): every admissible Word-RAM `AuthAdversary` within
wire cap `ramWireMax` has `Auth1KeyAdvantage` bounded by the 7 standalone primitive insecurities
plus KEM decapsulation failure. -/
def PqxdhAuth1KeySecureAt (D_red : ℕ) (S : Setup) : Prop :=
  ∀ (sc : PqxdhScenario S)
    (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)),
    res.n ≤ ramWireMax →
    ∀ (A : BoundedAdv (AuthAdversary S) b),
      res.Realizes (authSpec S) res.n b.q_total A.1.run →
      let ov := pqxdhAuthOverhead D_red S b res
      sc.auth1KeyAdvantage A.1 ≤ sc.auth1KeyInSecBound b res ov

/-- **Lemma 1 (Clean Top-Level PQXDH Correctness and Security, parameterized by `advice`).**
Combines functional correctness (`PqxdhCorrect`) for all well-formed primitives with both `KeyInd`
and 1-key `Auth` (`DEV-C5`) computational security for all setups `S`. -/
def PqxdhCorrectAndSecureAt (advice : PqxdhAdvice) : Prop :=
  (∀ P : Primitives, WellFormedPrimitivesδ P → PqxdhCorrect P) ∧
  (∀ S : Setup, PqxdhKeyIndSecureAt advice.keyInd S ∧ PqxdhAuth1KeySecureAt advice.auth S)

/-- Clean Lemma 1a (`KeyInd`) instantiated at `PqxdhAdvice.default` (`2 ^ 27` bits). -/
abbrev PqxdhKeyIndSecure (S : Setup) : Prop :=
  PqxdhKeyIndSecureAt PqxdhAdvice.default.keyInd S

/-- Clean Lemma 1b (`Auth1Key`) instantiated at `PqxdhAdvice.default` (`2 ^ 30` bits). -/
abbrev PqxdhAuth1KeySecure (S : Setup) : Prop :=
  PqxdhAuth1KeySecureAt PqxdhAdvice.default.auth S

/-- Clean Lemma 1 top-level correctness and security instantiated at `PqxdhAdvice.default`
(`keyInd = 2 ^ 27`, `auth = 2 ^ 30`). -/
abbrev PqxdhCorrectAndSecure : Prop :=
  PqxdhCorrectAndSecureAt PqxdhAdvice.default

end SignalPqxdh.Security.Abstract
