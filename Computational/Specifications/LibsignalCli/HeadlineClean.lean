/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.CliBudgets

/-!
# Clean Modular ELF-Direct CLI Security Statements (Main Theorem)

**Trusted: the statement.** Layer 2 & Layer 3 clean modular specification for the Main ELF-Direct CLI
theorem (`CliRunnerSecure`, `CliBinaryCorrectAndSecure`, `CliBinaryCorrectAndSecureAnyKem`),
unfolded directly by `Computational/Theorems/Main.lean`. Its import closure contains only
`Complexity/*`, `Assumptions/*`, `Pqxdh/*`, `Session/*`, `Composition/*`, `Game/*`, `LibsignalCli/*`,
`MainSecurity/*`, `LibsignalBinary/Specifications/*`, and Mathlib/VCVio — nothing from
`ReductionDsl/` or `Proofs/`.

## Structure

* **Direct style — zero `ForRuns` CPS:** eliminates the higher-order continuation parameter of
  `CliPqxdhSecurityForAbstractAt` / `CliPqxdhSecurityForAnyKemAbstractAt` in favor of plain
  direct definitions (`CliRunnerSecure`, `CliBinaryCorrectAndSecure`,
  `CliBinaryCorrectAndSecureAnyKem`).
* **Unified KEM instantiation (`KemChoice`, `KemCorrectnessEvidence`, `CliScenario`):** cleanly
  unifies concrete Round-3 CRYSTALS-Kyber-1024 (`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`,
  `DEV-PQ21`) and arbitrary valid-length KEM key generation (`KemDeltaCorrect P δ_kem`) while
  pinning Curve25519 (`X25519Pt`) and concrete `realPEParams`.
* **Machine requirements & reduction overhead (`CliScenario.machineReq`, `CliOverhead`):**
  isolates the `single` address-bank cap (`2 ^ (w - 4)`), wire floor `cliWireMin = 2 ^ 16`,
  flat-linked advice fit `Fits w (ramLinkFactor * D_A + advice.cli)`, and all adapter + composition
  + session reduction budgets.
* **One-screen Layer 3 headlines (`≤ 20` lines each):** uses `TwoClauseSecurity` to factor out
  the shared session sum, KEM failure terms (`DEV-KFF1`, `DEV-PQ21`), and `SampleNTT` divergence
  excuse (`DEV-CLI22`) across standard-model Clause 1 and shared-lazy-RO Clause 2 (`DEV-CLI16`,
  `DEV-C5`).
* **Kernel-checked zero-drift equivalences (`std3`-only):** `cliBinaryCorrectAndSecure_iff_abstract`
  and `cliBinaryCorrectAndSecureAnyKem_iff_abstract`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.E2E

/-! ## 1. Unified KEM choice, CLI scenario, machine requirements, and overhead -/

/-- KEM key-generation instantiation for the CLI security theorem:
* `.kyber1024`: concrete Round-3 CRYSTALS-Kyber-1024 (`kyber1024KemKeyGen`), discharging
  `δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε` (`DEV-PQ21`).
* `.anyValid kemKeyGen`: arbitrary valid-length KEM key-generation function with explicit
  `KemDeltaCorrect` bound `δ_kem`. -/
inductive KemChoice where
  | kyber1024
  | anyValid (kemKeyGen : List UInt8 → List UInt8 × List UInt8)

namespace KemChoice

/-- Underlying 64-byte-seed to `(pk, sk)` KEM key-generation function. -/
noncomputable def keyGen : KemChoice → (List UInt8 → List UInt8 × List UInt8)
  | .kyber1024 => CryptoGames.MLKEM.kyber1024KemKeyGen
  | .anyValid kg => kg

/-- Concrete Curve25519/XEdDSA unreached PQXDH primitives paired with `kem.keyGen`. -/
noncomputable def unreachedPrims (kem : KemChoice) : UnreachedPqxdhPrimitives :=
  realUnreachedPrims kem.keyGen

/-- Full PQXDH `Primitives` bundle at `realPEParams` and `kem.keyGen`. -/
noncomputable def primitives (kem : KemChoice) : Primitives :=
  modelPrims kem.unreachedPrims realPEParams

/-- Combined handshake + Session `ModelPrimBundle ℓ X25519Pt` at `realPEParams` and `kem.keyGen`. -/
noncomputable def modelPrimsBundle (kem : KemChoice) (ℓ : ℕ) : ModelPrimBundle ℓ X25519Pt :=
  cliModelPrimsA ℓ kem.primitives

end KemChoice

/-- KEM-specific validity and δ-correctness evidence for `kem : KemChoice`:
* for `.kyber1024`: a `KyberNoiseGap ε` idealization gap (`DEV-PQ21`), yielding
  `δ_kem = ε + 1 / 2 ^ 112`;
* for `.anyValid kg`: key-length validity (`1568` / `3168` bytes) plus `KemDeltaCorrect P δ_kem`. -/
inductive KemCorrectnessEvidence : KemChoice → Type where
  | kyber1024 (ε : ℝ≥0∞) (hGap : KyberNoiseGap ε) : KemCorrectnessEvidence .kyber1024
  | anyValid (kg : List UInt8 → List UInt8 × List UInt8)
      (hValid : ∀ seed, (kg seed).1.length = kyberPkLen ∧ (kg seed).2.length = 3168)
      (δ_kem : ℝ≥0∞)
      (hDelta : KemDeltaCorrect (KemChoice.anyValid kg).primitives δ_kem) :
      KemCorrectnessEvidence (.anyValid kg)

/-- Honest KEM decapsulation-failure bound `δ_kem` carried by `KemCorrectnessEvidence`. -/
noncomputable def KemCorrectnessEvidence.delta {kem : KemChoice} :
    KemCorrectnessEvidence kem → ℝ≥0∞
  | .kyber1024 ε _ => ε + 1 / 2 ^ 112
  | .anyValid _ _ δ_kem _ => δ_kem

/-- Well-formed concrete CLI scenario at `kem`, setup `S`, and plaintext length `ℓ`: fixes
Curve25519 (`X25519Pt`) and concrete `realPEParams`, and bundles `SetupFits32 S`, `ℓ < 10 ^ 6`,
epoch depth `qep`, KEM public-key collision bound `2 ^ -255`, and `kemEvidence` (`DEV-PQ21`). -/
structure CliScenario (kem : KemChoice) (S : Setup) (ℓ : ℕ) where
  /-- Replication capacities of `S` fit in 32-bit counters (`≤ 2 ^ 32`). -/
  hSetup : SetupFits32 S
  /-- Plaintext length bound `ℓ < 10 ^ 6` (ensuring honest ciphertexts pass `cliPqLenOk`). -/
  hℓ : ℓ < 10 ^ 6
  /-- Maximum ratchet epoch depth `qep` per promoted session. -/
  qep : ℕ
  /-- Kyber-1024 / KEM public-key collision bound `≤ 2 ^ -255` under uniform 64-byte seeds. -/
  hKemColl : ∀ targetPk,
    𝒟[do let (pk, _) ← sampleKemKeyGen kem.primitives; pure (pk == targetPk)] {true}
      ≤ 1 / (2 : ℝ≥0∞) ^ 255
  /-- KEM validity and δ-correctness evidence (`KyberNoiseGap ε` or `KemDeltaCorrect P δ_kem`). -/
  kemEvidence : KemCorrectnessEvidence kem

/-- Syntactic per-instance query-bound predicate on a multi-session CLI adversary `A`. -/
def MultiSessionQueryProfile.BoundsCli (qp : MultiSessionQueryProfile) {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  CliGameAdversaryPerInstanceBounded A qp.b qp.qStart qp.qs

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms for the Main CLI theorem. -/
structure CliOverhead where
  /-- Intermediate `KeyInd` reduction step budget (`T_A + adapter + kindRed`). -/
  T_ki : ℕ
  /-- Clause-2 PQXDH primitive reduction step budget (`3 * pqxdhTimeH`). -/
  T_prim : ℕ
  /-- Session primitive reduction step budget (`T_A + adapter + prefixRed + Session hops`). -/
  T_sess : ℕ
  /-- Flat-linked Clause-1 CLI advice budget (`ramLinkFactor * D_A + advice.cli`). -/
  D_B : ℕ
  /-- Flat-linked Clause-2 PQXDH primitive advice budget (`ramLinkFactor * D_A + advice.keyIndPrim`). -/
  D_prim : ℕ
  /-- Flat-linked Session reduction advice budget (`ramLinkFactor * D_A + advice.session`). -/
  D_sessH : ℕ
  /-- `MPrimGA` oracle call cap for `adapter + kindRed`. -/
  cAdvK : ℕ
  /-- `MPrimGA` oracle call cap for `adapter + prefixRed + Session hops`. -/
  cSess : ℕ
  /-- Sum of `sessionAbstractBound` across all `qStart` promoted sessions at `realPEParams`. -/
  sessionBoundSum : ℝ≥0∞
  /-- Clause-1 (standard model) protocol-level real-HKDF `KeyInd` insecurity over `MPrimGA`. -/
  inSecKeyIndReal : ℝ≥0∞
  /-- Clause-2 (shared lazy RO) 3-primitive PQXDH insecurity bound over `MPrimGA`. -/
  pqxdhPrimBound : ℝ≥0∞
  /-- Clause-2 shared-lazy-RO soundness predicate `KeyIndRoSoundMPrimAt` (`DEV-CLI16`). -/
  sharedRoSound : ℝ≥0∞ → Prop

namespace CliScenario

variable {kem : KemChoice} {S : Setup} {ℓ : ℕ}

/-- Honest KEM decapsulation-failure bound `δ_kem` for `sc` (`ε + 1 / 2 ^ 112` for `.kyber1024`,
explicit `δ_kem` for `.anyValid`). -/
noncomputable def δ_kem (sc : CliScenario kem S ℓ) : ℝ≥0∞ :=
  sc.kemEvidence.delta

/-- Honest game-side answer-bit allowance `sessionGameAnsBound ℓ sc.qep n`. -/
def gameAnsBound (sc : CliScenario kem S ℓ) (n : ℕ) : ℕ :=
  sessionGameAnsBound ℓ sc.qep n

/-- Per-query honest game-side answer-bit allowance `cliGameAnsBudget S ℓ sc.qep`. -/
def gameAnsBudget (sc : CliScenario kem S ℓ) : (BhCliGA S ℓ).Domain → ℕ :=
  cliGameAnsBudget S ℓ sc.qep

/-- Word-RAM machine requirements for the Main CLI theorem: `single` address bank (`2 ^ (w - 4)`),
wire floor `cliWireMin = 2 ^ 16`, boundary I/O `sessionIOBound ℓ qep n`, flat-linked advice fit
`Fits w (ramLinkFactor * D_A + advice.cli)`, and addressability over `16 * cliAddrBudget`. -/
def machineReq (sc : CliScenario kem S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := cliWireMin
  bankCap := .single
  addrBudget := fun T_A n => cliAddrBudget S ℓ sc.qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ sc.qep n
  reductionAdvice := advice.cli

/-- Compute all CLI reduction budgets and Clause-1 / Clause-2 security terms at
`(advice, qp, res)`. -/
noncomputable def overhead (sc : CliScenario kem S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    CliOverhead :=
  let MP := kem.modelPrimsBundle ℓ
  let b_ki := qp.b_ki S
  let T_ki := cliTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_B := ramLinkFactor * res.advice + advice.cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
  let D_prim := ramLinkFactor * res.advice + advice.keyIndPrim
  let T_sess := cliTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_sessH := ramLinkFactor * res.advice + advice.session
  let cAdvK := cliAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  let cSess := cliSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  { T_ki := T_ki
    T_prim := T_prim
    T_sess := T_sess
    D_B := D_B
    D_prim := D_prim
    D_sessH := D_sessH
    cAdvK := cAdvK
    cSess := cSess
    sessionBoundSum := ∑ k ∈ Finset.range qp.qStart,
      sessionAbstractBound realPEParams.C x25519Dh x25519EncPt sc.qep (qp.qs k) x25519Delta
        (evalSessMPrimInSecs ℓ X25519Pt MP sc.qep (qp.qs k) res.w T_sess D_sessH cSess)
    inSecKeyIndReal := InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP res.w res.n T_ki D_B b_ki cAdvK
    pqxdhPrimBound :=
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki sc.δ_kem res.w T_prim D_prim cAdvK
    sharedRoSound := KeyIndRoSoundMPrimAt ℓ X25519Pt S MP res.w res.n T_ki D_B b_ki cAdvK }

/-- Multi-session CLI wire-game distinguishing advantage of `A` against `run`. -/
noncomputable def advantage (sc : CliScenario kem S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhAdvantage S run kem.unreachedPrims realPEParams ℓ sc.qep x25519DecT x25519EncT A

/-- Explicit SPQR V1 ML-KEM send-tape failure probability (`DEV-KFF1`) in the CLI game. -/
noncomputable def cliKemFailProb (sc : CliScenario kem S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliKemFailProb S run kem.unreachedPrims realPEParams ℓ sc.qep x25519DecT x25519EncT A

/-- Combined KEM failure terms: honest handshake decapsulation failure (`DEV-PQ21`) plus twice
the chosen-coin SPQR V1 send-tape failure probability (`DEV-KFF1`). -/
noncomputable def kemFailureTerms (sc : CliScenario kem S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  kemDecapsFailureTerm S sc.δ_kem + 2 * sc.cliKemFailProb run A

/-- Excused-abort probability term (`0` when `exc? = none`; `2 * CliPqxdhFlagProb` on excused
`SampleNTT` divergence inputs when `exc? = some exc`, per `DEV-CLI22`). -/
noncomputable def excusedAbortTerm (sc : CliScenario kem S ℓ) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  match exc? with
  | none => 0
  | some exc =>
      2 * CliPqxdhFlagProb S run kem.unreachedPrims realPEParams ℓ sc.qep x25519DecT x25519EncT A
        (CliPqxdhExcusedAbort exc run realPEParams)

end CliScenario

/-! ## 2. Clean direct-style Layer 3 CLI runner headline (`≤ 20` lines, zero `ForRuns` CPS) -/

/-- Per-scenario two-clause CLI runner security conclusion for a fixed scenario `sc` and query
profile `qp` (canonical definition of the clean `TwoClauseSecurity` CLI body). -/
abbrev CliScenario.cliRunnerSecure {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (advice : CliAdvice) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (qp : MultiSessionQueryProfile) : Prop :=
  ∀ (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512)),
    qp.BoundsCli A →
    res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
      (adv            := sc.advantage run A)
      (commonTerms    := ov.sessionBoundSum + sc.kemFailureTerms run A
                         + sc.excusedAbortTerm run exc? A)
      (realKeyIndTerm := ov.inSecKeyIndReal)
      (roPrimTerm     := ov.pqxdhPrimBound)
      (roSound        := ov.sharedRoSound)
      (wireBits       := res.n)

/-- **Clean Direct-Style CLI Runner Security** (zero `ForRuns` CPS):
for a concrete CLI runner `run` with optional divergence excuse `exc?` (used only for
non-terminating `SampleNTT` seeds per `DEV-CLI22`), every valid CLI scenario `sc`, multi-session
query profile `qp`, and admissible Word-RAM adversary `A` satisfies `TwoClauseSecurity`
(standard-model Clause 1 and shared-lazy-RO Clause 2 per `DEV-CLI16`, `DEV-C5`, `DEV-KFF1`,
`DEV-PQ21`). -/
def CliRunnerSecure (advice : CliAdvice) (kem : KemChoice)
    (run : CliRun) (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile),
    sc.cliRunnerSecure advice run exc? qp

end CryptoVerification.E2E.Abstract

namespace CryptoVerification.LibsignalCli.Abstract

open Arm64 Arm64.Process
open MainSecurity.Complexity
open SignalPqxdh.Security.Abstract
open CryptoVerification.E2E CryptoVerification.E2E.Abstract CryptoVerification.SignalSession

/-! ## 4. Clean Layer 3 ELF-direct Main Theorem headlines (`≤ 10` lines each) -/

/-- **Main Theorem (Clean Concrete Round-3 Kyber-1024 ELF Correctness & Security, parameterized by
`advice`):** `bytes` parses as an AArch64 ELF image whose unpatched `Program.pureMem` execution
(1 GiB physical memory, zero OOM excuse, only `DEV-CLI22` `SampleNTT` divergence excuse) is
functionally correct and satisfies direct-style `CliRunnerSecure` at `.kyber1024`. -/
def CliBinaryCorrectAndSecureAt (advice : CliAdvice) (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliRunnerSecure advice .kyber1024 (cliRun elf) (some (CliReachesSampleNttStuck elf)) S ℓ

/-- **KEM-Generic Main Theorem (Clean ELF Correctness & Security over arbitrary valid KEMs,
parameterized by `advice`).** -/
def CliBinaryCorrectAndSecureAnyKemAt (advice : CliAdvice) (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ) (kemKeyGen : List UInt8 → List UInt8 × List UInt8),
      CliRunnerSecure advice (.anyValid kemKeyGen) (cliRun elf)
        (some (CliReachesSampleNttStuck elf)) S ℓ

/-- **Main Theorem (Clean Concrete Round-3 Kyber-1024 ELF Correctness & Security)** at
`CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliBinaryCorrectAndSecure (bytes : List (BitVec 8)) : Prop :=
  CliBinaryCorrectAndSecureAt CliAdvice.default bytes

/-- **KEM-Generic Main Theorem (Clean ELF Correctness & Security)** at
`CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliBinaryCorrectAndSecureAnyKem (bytes : List (BitVec 8)) : Prop :=
  CliBinaryCorrectAndSecureAnyKemAt CliAdvice.default bytes

end CryptoVerification.LibsignalCli.Abstract
