/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.Kyber1024Delta
public import Computational.Specifications.Pqxdh.Security.HeadlineClean

/-!
# Concrete Round-3 Kyber-1024 vs. Generic `δ`-Correct KEM Assumptions (`KemAssumptions`)

**Checked by Lean.** Layer 2 modular assumption module (`Computational/Specifications/Assumptions/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`LibsignalCli/{HeadlineClean,Kyber1024Delta}`, `Pqxdh/Security/HeadlineClean`, `Assumptions/*`,
`Complexity/*`, `MainSecurity/*`, and Mathlib/VCVio — nothing from `Reductions/ReductionDsl/` or
`Proofs/`.

Unifies the two ways KEM decapsulation-failure correctness (`DEV-PQ21`) enters Lemmas 1 & 3 and
the concrete vs. KEM-generic Main CLI headlines:

1. **Concrete Round-3 CRYSTALS-Kyber-1024 (`.kyber1024 ε hGap`):**
   Pins `KemChoice.kyber1024.primitives = modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams`
   and assumes only the single CBD-noise idealization gap `KyberNoiseGap ε`
   (`Assumptions/Kyber1024Correct.lean`), deriving `δ_kem = ε + 1 / 2 ^ 112` via
   `Kyber1024KemDeltaCorrect` (`kyber1024_kem_delta_correct` in `Computational/Theorems/Lemmas.lean`).
2. **Arbitrary valid-length KEM (`.anyValid δ_kem hCorrect`):**
   Accepts any primitive bundle `P` paired with an explicit `KemDeltaCorrect P δ_kem` bound
   (covering Lemma 1 `PqxdhScenario`, Lemma 3 `CompositionScenario`, and KEM-generic CLI
   `CliBinaryCorrectAndSecureAnyKem`).
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoVerification.E2E CryptoVerification.SignalSession

/-! ## 1. Unified `KemAssumption` inductive and `δ_kem` projection -/

/-- Unified KEM correctness assumption (`DEV-PQ21`) indexed by PQXDH primitives `P`:
* `.kyber1024 ε hGap`: concrete Round-3 CRYSTALS-Kyber-1024 at `realPEParams` under
  `KyberNoiseGap ε`, with rigorous `δ_kem = ε + 1 / 2 ^ 112` (`Kyber1024KemDeltaCorrect`).
* `.anyValid δ_kem hCorrect`: arbitrary PQXDH primitive implementation `P` carrying an explicit
  `KemDeltaCorrect P δ_kem` bound. -/
inductive KemAssumption : Primitives → Type where
  | kyber1024 (ε : ℝ≥0∞) (hGap : KyberNoiseGap ε) :
      KemAssumption KemChoice.kyber1024.primitives
  | anyValid {P : Primitives} (δ_kem : ℝ≥0∞) (hCorrect : KemDeltaCorrect P δ_kem) :
      KemAssumption P

namespace KemAssumption

/-- Honest KEM decapsulation-failure bound `δ_kem` associated with `k : KemAssumption P`:
`ε + 1 / 2 ^ 112` for concrete `.kyber1024 ε _`, and `δ_kem` for `.anyValid δ_kem _`. -/
noncomputable def delta {P : Primitives} : KemAssumption P → ℝ≥0∞
  | .kyber1024 ε _ => ε + 1 / (2 : ℝ≥0∞) ^ 112
  | .anyValid δ_kem _ => δ_kem

@[simp] theorem delta_kyber1024 (ε : ℝ≥0∞) (hGap : KyberNoiseGap ε) :
    (KemAssumption.kyber1024 ε hGap).delta = ε + 1 / (2 : ℝ≥0∞) ^ 112 :=
  rfl

@[simp] theorem delta_anyValid {P : Primitives} (δ_kem : ℝ≥0∞) (hCorrect : KemDeltaCorrect P δ_kem) :
    (KemAssumption.anyValid δ_kem hCorrect).delta = δ_kem :=
  rfl

/-- Every `KemAssumption P` yields `KemDeltaCorrect P k.delta` (using `Kyber1024KemDeltaCorrect`
in the concrete Kyber-1024 case, matching `kyber1024_kem_delta_correct`). For the `.anyValid`
branch without a `Kyber1024KemDeltaCorrect` witness, see `toKemDeltaCorrectOfAnyValid`. -/
theorem toKemDeltaCorrect {P : Primitives} (k : KemAssumption P)
    (hKyber : Kyber1024KemDeltaCorrect) :
    KemDeltaCorrect P k.delta := by
  cases k with
  | kyber1024 ε hGap => exact hKyber.2 ε hGap
  | anyValid δ_kem hCorrect => exact hCorrect

/-- Kyber-free `.anyValid` projection to `KemDeltaCorrect P (anyValid δ_kem hCorrect).delta`,
requiring no `Kyber1024KemDeltaCorrect` witness. -/
theorem toKemDeltaCorrectOfAnyValid {P : Primitives} (δ_kem : ℝ≥0∞)
    (hCorrect : KemDeltaCorrect P δ_kem) :
    KemDeltaCorrect P (KemAssumption.anyValid δ_kem hCorrect).delta :=
  hCorrect

/-- Concrete numeric check: whenever the CBD-noise gap satisfies `ε ≤ 1 / 2 ^ 112`, Kyber-1024's
rigorous failure bound satisfies `ε + 1 / 2 ^ 112 ≤ 1 / 2 ^ 110` (discharging the `δ_kem ≤ 1 / 2 ^ 110`
premise of the concrete security corollaries). -/
theorem kyber1024_delta_le_pow110 {ε : ℝ≥0∞} (hGap : KyberNoiseGap ε)
    (hε : ε ≤ 1 / (2 : ℝ≥0∞) ^ 112) :
    (KemAssumption.kyber1024 ε hGap).delta ≤ 1 / (2 : ℝ≥0∞) ^ 110 := by
  dsimp only [delta]
  have h2 : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 112 + 1 / (2 : ℝ≥0∞) ^ 112 =
      (2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 112 := by
    rw [← ENNReal.add_div]
    norm_num
  have hpow : (2 : ℝ≥0∞) ^ 112 = (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 111 := by
    rw [← pow_succ']
  have hdiv : (2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 112 = 1 / (2 : ℝ≥0∞) ^ 111 := by
    rw [hpow]
    simpa using ENNReal.mul_div_mul_left (1 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ 111)
      (by positivity : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  have h111 : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 111 ≤ 1 / (2 : ℝ≥0∞) ^ 110 :=
    ENNReal.div_le_div_left (by gcongr <;> norm_num) 1
  calc
    ε + 1 / (2 : ℝ≥0∞) ^ 112 ≤ 1 / (2 : ℝ≥0∞) ^ 112 + 1 / (2 : ℝ≥0∞) ^ 112 :=
      add_le_add_left hε _
    _ = 1 / (2 : ℝ≥0∞) ^ 111 := h2.trans hdiv
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 110 := h111

/-! ## 2. Bridges to `KemCorrectnessEvidence`, `PqxdhScenario`, and CLI/PQXDH clean headlines -/

/-- Project `KemAssumption kem.primitives` directly from a CLI `KemCorrectnessEvidence kem`. -/
noncomputable def ofCliEvidence {kem : KemChoice} :
    KemCorrectnessEvidence kem → KemAssumption kem.primitives
  | .kyber1024 ε hGap => .kyber1024 ε hGap
  | .anyValid _ _ δ_kem hDelta => .anyValid δ_kem hDelta

/-- `ofCliEvidence` preserves the decapsulation-failure bound `δ_kem` identically. -/
theorem delta_ofCliEvidence {kem : KemChoice} (ev : KemCorrectnessEvidence kem) :
    (ofCliEvidence ev).delta = ev.delta := by
  cases ev <;> rfl

/-- Project `KemAssumption sc.P` from any Lemma 1 `PqxdhScenario S`. -/
def ofPqxdhScenario {S : Setup} (sc : PqxdhScenario S) : KemAssumption sc.P :=
  .anyValid sc.δ_kem sc.hKem

/-- Construct a Lemma 1 `PqxdhScenario S` from any unified `k : KemAssumption P` and
`Kyber1024KemDeltaCorrect`. For `.anyValid` callers that do not use Kyber-1024, see the
Kyber-free helper `toPqxdhScenarioOfAnyValid`. -/
noncomputable def toPqxdhScenario {S : Setup} {P : Primitives} (k : KemAssumption P)
    (hKyber : Kyber1024KemDeltaCorrect) (hSetup : SetupFits32 S)
    (hWF : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) : PqxdhScenario S where
  P := P
  δ_kem := k.delta
  hSetup := hSetup
  hWF := hWF
  hSpqr := hSpqr
  hKem := k.toKemDeltaCorrect hKyber

/-- Kyber-free constructor for a Lemma 1 `PqxdhScenario S` from an explicit generic KEM
decapsulation-failure bound `KemDeltaCorrect P δ_kem` (no `Kyber1024KemDeltaCorrect` witness
required). -/
def toPqxdhScenarioOfAnyValid {S : Setup} {P : Primitives} (δ_kem : ℝ≥0∞)
    (hCorrect : KemDeltaCorrect P δ_kem) (hSetup : SetupFits32 S)
    (hWF : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) : PqxdhScenario S where
  P := P
  δ_kem := δ_kem
  hSetup := hSetup
  hWF := hWF
  hSpqr := hSpqr
  hKem := hCorrect

/-- On the `.anyValid` branch, `toPqxdhScenario` agrees definitionally with the Kyber-free
constructor `toPqxdhScenarioOfAnyValid`. -/
theorem toPqxdhScenario_anyValid {S : Setup} {P : Primitives} (δ_kem : ℝ≥0∞)
    (hCorrect : KemDeltaCorrect P δ_kem) (hKyber : Kyber1024KemDeltaCorrect)
    (hSetup : SetupFits32 S) (hWF : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) :
    (KemAssumption.anyValid δ_kem hCorrect).toPqxdhScenario hKyber hSetup hWF hSpqr =
      toPqxdhScenarioOfAnyValid δ_kem hCorrect hSetup hWF hSpqr :=
  rfl

/-- Build a concrete Kyber-1024 `CliScenario .kyber1024 S ℓ` from `KyberNoiseGap ε`. -/
def toKyberCliScenario {S : Setup} {ℓ : ℕ} (ε : ℝ≥0∞) (hGap : KyberNoiseGap ε)
    (hSetup : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (qep : ℕ)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen KemChoice.kyber1024.primitives; pure (pk == targetPk)]
        {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255) :
    CliScenario .kyber1024 S ℓ where
  hSetup := hSetup
  hℓ := hℓ
  qep := qep
  hKemColl := hKemColl
  kemEvidence := .kyber1024 ε hGap

/-- Build a KEM-generic `CliScenario (.anyValid kg) S ℓ` from `KemDeltaCorrect`. -/
def toAnyValidCliScenario {S : Setup} {ℓ : ℕ} (kg : List UInt8 → List UInt8 × List UInt8)
    (hValid : ∀ seed, (kg seed).1.length = kyberPkLen ∧ (kg seed).2.length = 3168)
    (δ_kem : ℝ≥0∞) (hDelta : KemDeltaCorrect (KemChoice.anyValid kg).primitives δ_kem)
    (hSetup : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (qep : ℕ)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen (KemChoice.anyValid kg).primitives; pure (pk == targetPk)]
        {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255) :
    CliScenario (.anyValid kg) S ℓ where
  hSetup := hSetup
  hℓ := hℓ
  qep := qep
  hKemColl := hKemColl
  kemEvidence := .anyValid kg hValid δ_kem hDelta

/-- Instantiate Lemma 1a (`PqxdhKeyIndSecureAt`) directly from any `k : KemAssumption P`.
For generic `.anyValid` KEMs without a `Kyber1024KemDeltaCorrect` witness, see
`pqxdhKeyInd_of_anyValid`. -/
theorem pqxdhKeyInd_of_kemAssumption {D_red : ℕ} {S : Setup} {P : Primitives}
    (hSec : PqxdhKeyIndSecureAt D_red S) (k : KemAssumption P)
    (hKyber : Kyber1024KemDeltaCorrect) (hSetup : SetupFits32 S)
    (hWF : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax) (A : BoundedAdv (KeyIndAdversary S) b)
    (hRAM : res.Realizes (keyIndSpec S) res.n b.q_total A.1.run) :
    let sc := k.toPqxdhScenario hKyber hSetup hWF hSpqr
    let ov := pqxdhKeyIndOverhead D_red S b res
    sc.keyIndRoAdvantage A.1 ≤ sc.keyIndInSecBound b res ov :=
  hSec (k.toPqxdhScenario hKyber hSetup hWF hSpqr) b res hWire A hRAM

/-- Kyber-free instantiation of Lemma 1a (`PqxdhKeyIndSecureAt`) from any generic
`KemDeltaCorrect P δ_kem` bound (requires no `Kyber1024KemDeltaCorrect` witness). -/
theorem pqxdhKeyInd_of_anyValid {D_red : ℕ} {S : Setup} {P : Primitives}
    (hSec : PqxdhKeyIndSecureAt D_red S) (δ_kem : ℝ≥0∞)
    (hCorrect : KemDeltaCorrect P δ_kem) (hSetup : SetupFits32 S)
    (hWF : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax) (A : BoundedAdv (KeyIndAdversary S) b)
    (hRAM : res.Realizes (keyIndSpec S) res.n b.q_total A.1.run) :
    let sc := toPqxdhScenarioOfAnyValid δ_kem hCorrect hSetup hWF hSpqr
    let ov := pqxdhKeyIndOverhead D_red S b res
    sc.keyIndRoAdvantage A.1 ≤ sc.keyIndInSecBound b res ov :=
  hSec (toPqxdhScenarioOfAnyValid δ_kem hCorrect hSetup hWF hSpqr) b res hWire A hRAM

/-- Instantiate concrete Kyber-1024 `CliRunnerSecure` directly from `KyberNoiseGap ε`
(matching `δ_kem = ε + 1 / 2 ^ 112`). -/
theorem cliRunner_of_kyberAssumption {advice : CliAdvice} {run : CliRun}
    {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice .kyber1024 run exc? S ℓ)
    (ε : ℝ≥0∞) (hGap : KyberNoiseGap ε)
    (hSetup : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (qep : ℕ)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen KemChoice.kyber1024.primitives; pure (pk == targetPk)]
        {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (qp : MultiSessionQueryProfile) :
    (toKyberCliScenario ε hGap hSetup hℓ qep hKemColl).cliRunnerSecure advice run exc? qp :=
  hSec (toKyberCliScenario ε hGap hSetup hℓ qep hKemColl) qp

/-- Instantiate KEM-generic `CliRunnerSecure` directly from arbitrary valid `kg` and
`KemDeltaCorrect`. -/
theorem cliRunner_of_anyValidAssumption {advice : CliAdvice} {run : CliRun}
    {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (kg : List UInt8 → List UInt8 × List UInt8)
    (hSec : CliRunnerSecure advice (.anyValid kg) run exc? S ℓ)
    (hValid : ∀ seed, (kg seed).1.length = kyberPkLen ∧ (kg seed).2.length = 3168)
    (δ_kem : ℝ≥0∞) (hDelta : KemDeltaCorrect (KemChoice.anyValid kg).primitives δ_kem)
    (hSetup : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (qep : ℕ)
    (hKemColl : ∀ targetPk,
      𝒟[do let (pk, _) ← sampleKemKeyGen (KemChoice.anyValid kg).primitives; pure (pk == targetPk)]
        {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
    (qp : MultiSessionQueryProfile) :
    (toAnyValidCliScenario kg hValid δ_kem hDelta hSetup hℓ qep hKemColl).cliRunnerSecure
      advice run exc? qp :=
  hSec (toAnyValidCliScenario kg hValid δ_kem hDelta hSetup hℓ qep hKemColl) qp

end KemAssumption

end CryptoVerification.E2E.Abstract
