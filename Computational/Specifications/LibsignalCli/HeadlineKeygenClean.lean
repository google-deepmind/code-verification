/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.KeygenBudgets

/-!
# Clean Modular ELF-Direct `keygen`-Backed CLI Security Statements (Main Theorem)

**Trusted: the statement.** Layer 3 clean modular specification for the directory-opaque,
`keygen`-backed Main ELF-Direct CLI theorem (`CliKeygenRunnerSecure`, `CliBinaryKeygenSecureAt`,
`CliBinaryKeygenSecure`), unfolded directly by `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_elf_binary`
in `Computational/Theorems/Main.lean`.

## L4-Decoupled TCB Closure

Its import closure contains only `Complexity/*`, `Assumptions/*`, `Pqxdh/*`, `Session/*`,
`Composition/*`, `Game/StatementPqKeygen`, `LibsignalCli/KeygenBudgets`, `MainSecurity/*`,
`LibsignalBinary/Specifications/SignalSession/CliElfRun` (and crypto/protocol specs), and
Mathlib/VCVio — **nothing** from `ReductionDsl/`, `Proofs/`, `CliElf.lean`, `CliBinaryPq.lean`,
`PqDir.lean`, `PqDirNoMatch.lean`, `SmDir.lean`, `RecordCodecs/Proto.lean`, `ElfNative.lean`,
`StatementPq.lean`, `CliBudgets.lean`, or `HeadlineClean.lean`.

## Structure

* **Direct style — zero `ForRuns` CPS:** eliminates the higher-order continuation parameter and
  18-parameter inline `∀` wall of legacy `CliPqxdhSecurityWithKeygenForAbstractAt` in favor of
  plain direct definitions (`CliKeygenRunnerSecure`, `CliBinaryKeygenSecureAt`,
  `CliBinaryKeygenSecure`).
* **`keygen`-backed scenario (`KeygenCliScenario`):** fixes Curve25519 (`X25519Pt`), concrete
  `realPEParamsWithKeygen`, concrete Round-3 CRYSTALS-Kyber-1024 (`δ_kem = ε + 1 / 2 ^ 112` under
  `KyberNoiseGap ε`, `DEV-PQ21`), and the 2-oracle mathematical interface `realMathOracles`
  (`pow8`, `isValidDhTriple`) over `keygen`-realizable setups (`SetupMatchesKeygen S`:
  `SetupFits32 S`, `S.N_recv = 1`, `S.N_opk ≤ 100`), starting from empty directories and running
  `libsignal-cli keygen` on `.initPrin`.
* **Machine requirements & reduction overhead (`KeygenCliScenario.machineReq`,
  `KeygenCliOverhead`):** isolates the `single` address-bank cap (`2 ^ (w - 4)`), wire floor
  `cliKeygenWireMin = 2 ^ 16`, flat-linked advice fit `Fits w (ramLinkFactor * D_A + advice.cli)`,
  and all adapter + composition + session reduction budgets.
* **One-screen Layer 3 headlines (`≤ 20` lines for runner, `≤ 10` lines for binary):** uses
  `TwoClauseSecurity` to factor out the shared session sum, KEM failure terms (`DEV-KFF1`,
  `DEV-PQ21`), and 6-target `SampleNTT` divergence excuse (`CliReachesSampleNttStuckKeygen`,
  `DEV-CLI22`) across standard-model Clause 1 and shared-lazy-RO Clause 2 (`DEV-CLI16`, `DEV-C5`).
* **Kernel-checked zero-drift equivalence (`std3`-only):** `cliBinaryKeygenSecure_iff_abstract`
  in `Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity (Fits ramLinkFactor)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice MachineReq TwoClauseSecurity)
open SignalPqxdh (KyberNoiseGap Primitives Setup sampleKemKeyGen)
open SignalPqxdh.Security (kemDecapsFailureTerm)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliKemFailProbWithKeygen
  CliKeygenExcusedAbort CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb
  SetupMatchesKeygen cliGameAdversaryReassoc modelPrimsWithKeygen
)
open CryptoVerification.SignalSession (CliRun Inputs realPEParamsWithKeygen)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. `keygen`-backed CLI scenario, machine requirements, and overhead -/

/-- Full PQXDH `Primitives` bundle at `realMathOracles` and `realPEParamsWithKeygen`. -/
noncomputable def keygenPrimitives : Primitives :=
  modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen

/-- Combined handshake + Session `ModelPrimBundle ℓ X25519Pt` at `realMathOracles` and
`realPEParamsWithKeygen`. -/
noncomputable def keygenModelPrimsBundle (ℓ : ℕ) : ModelPrimBundle ℓ X25519Pt :=
  cliKeygenModelPrimsA ℓ keygenPrimitives

/-- Well-formed concrete `keygen`-backed CLI scenario at setup `S` and plaintext length `ℓ`: fixes
Curve25519 (`X25519Pt`), `realMathOracles`, and `realPEParamsWithKeygen`, and bundles
`SetupMatchesKeygen S` (`SetupFits32 S`, `S.N_recv = 1`, `S.N_opk ≤ 100`), `ℓ < 10 ^ 6`, epoch
depth `qep`, Kyber-1024 public-key collision bound `2 ^ -255`, and `KyberNoiseGap ε` (`DEV-PQ21`). -/
structure KeygenCliScenario (S : Setup) (ℓ : ℕ) where
  /-- Setup is realizable by stock `libsignal-cli keygen` (`SetupFits32 S`, `N_recv = 1`, `N_opk ≤ 100`). -/
  hSetup : SetupMatchesKeygen S
  /-- Plaintext length bound `ℓ < 10 ^ 6` (ensuring honest ciphertexts pass `cliKeygenLenOk`). -/
  hℓ : ℓ < 10 ^ 6
  /-- Maximum ratchet epoch depth `qep` per promoted session. -/
  qep : ℕ
  /-- Kyber-1024 public-key collision bound `≤ 2 ^ -255` under uniform 64-byte seeds. -/
  hKemColl : ∀ targetPk,
    𝒟[do let (pk, _) ← sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
      ≤ 1 / (2 : ℝ≥0∞) ^ 255
  /-- Kyber-1024 `CBD_2` noise-idealization gap parameter `ε` (`DEV-PQ21`). -/
  ε : ℝ≥0∞
  /-- Proof witness of `KyberNoiseGap ε`, discharging `δ_kem = ε + 1 / 2 ^ 112`. -/
  hGap : KyberNoiseGap ε

/-- Syntactic per-instance query-bound predicate on a multi-session `keygen`-backed CLI adversary. -/
def MultiSessionQueryProfile.BoundsKeygenCli (qp : MultiSessionQueryProfile) {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  CliGameAdversaryPerInstanceBounded A qp.b qp.qStart qp.qs

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms for the `keygen`-backed Main
CLI theorem. -/
structure KeygenCliOverhead where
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
  /-- Sum of `sessionAbstractBound` across all `qStart` promoted sessions at `realPEParamsWithKeygen`. -/
  sessionBoundSum : ℝ≥0∞
  /-- Clause-1 (standard model) protocol-level real-HKDF `KeyInd` insecurity over `MPrimGA`. -/
  inSecKeyIndReal : ℝ≥0∞
  /-- Clause-2 (shared lazy RO) 3-primitive PQXDH insecurity bound over `MPrimGA`. -/
  pqxdhPrimBound : ℝ≥0∞
  /-- Clause-2 shared-lazy-RO soundness predicate `KeyIndRoSoundMPrimAt` (`DEV-CLI16`). -/
  sharedRoSound : ℝ≥0∞ → Prop

namespace KeygenCliScenario

variable {S : Setup} {ℓ : ℕ}

/-- Honest Round-3 Kyber-1024 decapsulation-failure bound `δ_kem = ε + 1 / 2 ^ 112` (`DEV-PQ21`). -/
noncomputable def δ_kem (sc : KeygenCliScenario S ℓ) : ℝ≥0∞ :=
  sc.ε + 1 / 2 ^ 112

/-- Honest game-side answer-bit allowance `sessionGameAnsBound ℓ sc.qep n`. -/
def gameAnsBound (sc : KeygenCliScenario S ℓ) (n : ℕ) : ℕ :=
  sessionGameAnsBound ℓ sc.qep n

/-- Per-query honest game-side answer-bit allowance `cliKeygenGameAnsBudget S ℓ sc.qep`. -/
def gameAnsBudget (sc : KeygenCliScenario S ℓ) : (BhKeygenCliGA S ℓ).Domain → ℕ :=
  cliKeygenGameAnsBudget S ℓ sc.qep

/-- Word-RAM machine requirements for the `keygen`-backed Main CLI theorem: `single` address bank
(`2 ^ (w - 4)`), wire floor `cliKeygenWireMin = 2 ^ 16`, boundary I/O `sessionIOBound ℓ qep n`,
flat-linked advice fit `Fits w (ramLinkFactor * D_A + advice.cli)`, and addressability over
`16 * cliKeygenAddrBudget`. -/
def machineReq (sc : KeygenCliScenario S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := cliKeygenWireMin
  bankCap := .single
  addrBudget := fun T_A n => cliKeygenAddrBudget S ℓ sc.qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ sc.qep n
  reductionAdvice := advice.cli

/-- Compute all `keygen`-backed CLI reduction budgets and Clause-1 / Clause-2 security terms at
`(advice, qp, res)`. -/
noncomputable def overhead (sc : KeygenCliScenario S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    KeygenCliOverhead :=
  let MP := keygenModelPrimsBundle ℓ
  let b_ki := qp.b_ki S
  let T_ki := cliKeygenTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_B := ramLinkFactor * res.advice + advice.cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
  let D_prim := ramLinkFactor * res.advice + advice.keyIndPrim
  let T_sess := cliKeygenTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_sessH := ramLinkFactor * res.advice + advice.session
  let cAdvK := cliKeygenAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  let cSess := cliKeygenSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  { T_ki := T_ki
    T_prim := T_prim
    T_sess := T_sess
    D_B := D_B
    D_prim := D_prim
    D_sessH := D_sessH
    cAdvK := cAdvK
    cSess := cSess
    sessionBoundSum := ∑ k ∈ Finset.range qp.qStart,
      sessionAbstractBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt sc.qep (qp.qs k)
        x25519Delta
        (evalSessMPrimInSecs ℓ X25519Pt MP sc.qep (qp.qs k) res.w T_sess D_sessH cSess)
    inSecKeyIndReal := InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP res.w res.n T_ki D_B b_ki cAdvK
    pqxdhPrimBound :=
      pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki sc.δ_kem res.w T_prim D_prim cAdvK
    sharedRoSound := KeyIndRoSoundMPrimAt ℓ X25519Pt S MP res.w res.n T_ki D_B b_ki cAdvK }

/-- Directory-opaque multi-session `keygen`-backed CLI distinguishing advantage of `A` against
`run` (`cliPqExpWithKeygen`). -/
noncomputable def advantage (sc : KeygenCliScenario S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhWithKeygenAdvantage S run realMathOracles realPEParamsWithKeygen ℓ sc.qep
    x25519DecT x25519EncT A

/-- Explicit SPQR V1 ML-KEM send-tape failure probability (`DEV-KFF1`) in `cliPqExpWithKeygen`. -/
noncomputable def cliKemFailProb (sc : KeygenCliScenario S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliKemFailProbWithKeygen S run realMathOracles realPEParamsWithKeygen ℓ sc.qep
    x25519DecT x25519EncT A

/-- Combined KEM failure terms: honest handshake decapsulation failure (`DEV-PQ21`) plus twice
the chosen-coin SPQR V1 send-tape failure probability (`DEV-KFF1`). -/
noncomputable def kemFailureTerms (sc : KeygenCliScenario S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  kemDecapsFailureTerm S sc.δ_kem + 2 * sc.cliKemFailProb run A

/-- Excused-abort probability term (`0` when `exc? = none`; `2 * CliPqxdhWithKeygenFlagProb` on
excused `SampleNTT` divergence inputs when `exc? = some exc`, per `DEV-CLI22`). -/
noncomputable def excusedAbortTerm (sc : KeygenCliScenario S ℓ) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  match exc? with
  | none => 0
  | some exc =>
      2 * CliPqxdhWithKeygenFlagProb S run realMathOracles realPEParamsWithKeygen ℓ sc.qep
        x25519DecT x25519EncT A (CliKeygenExcusedAbort exc run)

end KeygenCliScenario

/-! ## 2. Clean direct-style Layer 3 `keygen`-backed CLI runner headline (`≤ 20` lines) -/

/-- Per-scenario two-clause `keygen`-backed CLI runner security conclusion for a fixed scenario
`sc` and query profile `qp` (canonical definition of the clean `TwoClauseSecurity` body). -/
abbrev KeygenCliScenario.cliKeygenRunnerSecure {S : Setup} {ℓ : ℕ}
    (sc : KeygenCliScenario S ℓ) (advice : CliAdvice) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (qp : MultiSessionQueryProfile) : Prop :=
  ∀ (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512)),
    qp.BoundsKeygenCli A →
    res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
      (adv            := sc.advantage run A)
      (commonTerms    := ov.sessionBoundSum + sc.kemFailureTerms run A
                         + sc.excusedAbortTerm run exc? A)
      (realKeyIndTerm := ov.inSecKeyIndReal)
      (roPrimTerm     := ov.pqxdhPrimBound)
      (roSound        := ov.sharedRoSound)
      (wireBits       := res.n)

/-- **Clean Direct-Style `keygen`-Backed CLI Runner Security** (zero `ForRuns` CPS):
starting from empty directories and invoking `libsignal-cli keygen` on `.initPrin`, every valid
`keygen`-realizable CLI scenario `sc`, multi-session query profile `qp`, and admissible Word-RAM
adversary `A` satisfies `TwoClauseSecurity` (standard-model Clause 1 and shared-lazy-RO Clause 2
per `DEV-CLI16`, `DEV-C5`, `DEV-KFF1`, `DEV-PQ21`, `DEV-CLI22`). -/
def CliKeygenRunnerSecure (advice : CliAdvice)
    (run : CliRun) (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile),
    sc.cliKeygenRunnerSecure advice run exc? qp

end CryptoVerification.E2E.Abstract

namespace CryptoVerification.LibsignalCli.Abstract

open Arm64.Process (ElfImage)
open MainSecurity.Complexity (CliAdvice)
open CryptoVerification.E2E.Abstract (CliKeygenRunnerSecure)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen cliRun)

/-! ## 3. Clean L4-decoupled Layer 3 ELF-direct Main Theorem headline (`≤ 10` lines) -/

/-- **Main Theorem (Clean `keygen`-Backed, Directory-Opaque, L4-Decoupled Concrete Round-3
Kyber-1024 ELF Security, parameterized by `advice`):** `bytes` parses as an AArch64 ELF image
whose unpatched `Program.pureMem` execution (1 GiB physical memory, zero OOM excuse, only
6-target `DEV-CLI22` `SampleNTT` divergence excuse `CliReachesSampleNttStuckKeygen elf`) satisfies
direct-style `CliKeygenRunnerSecure` starting from empty directories via `libsignal-cli keygen`.
Decoupled from `L4` (`CliPqxdhElfCorrect`), which stays purely proof-side. -/
def CliBinaryKeygenSecureAt (advice : CliAdvice) (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliKeygenRunnerSecure advice (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) S ℓ

/-- **Main Theorem (Clean `keygen`-Backed Concrete Round-3 Kyber-1024 ELF Security)** at
`CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliBinaryKeygenSecure (bytes : List (BitVec 8)) : Prop :=
  CliBinaryKeygenSecureAt CliAdvice.default bytes

end CryptoVerification.LibsignalCli.Abstract
