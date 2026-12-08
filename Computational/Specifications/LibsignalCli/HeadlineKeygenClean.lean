/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect

/-!
# `keygen`-Backed CLI Scenario and Two-Clause Security Predicates

**Trusted: the statement.** Supporting scenario (`KeygenCliScenario`), Word-RAM budgets, and
two-clause security predicates (`CliKeygenRunnerSecure`, `CliBinaryKeygenSecure`) for
directory-opaque `keygen`-backed execution of `libsignal-cli` over Curve25519, Round-3 Kyber-1024
(`DEV-PQ21`), FIPS 203 ML-KEM-768 SPQR V1 (`DEV-SPQR6`), and `realMathOracles`. Used by
`ReadableCommon.lean` and `ReadableHeadlines.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity (Fits ramLinkFactor)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice MachineReq TwoClauseSecurity)
open SignalPqxdh (KyberNoiseGap Primitives Setup sampleKemKeyGen)
open SignalPqxdh.Security (kemDecapsFailureTermActive)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins
  CliKeygenExcusedAbort CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb
  SetupMatchesKeygen cliGameAdversaryReassoc modelPrimsWithKeygen
)
open CryptoVerification.SignalSession (CliRun Inputs realPEParamsWithKeygen)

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
  /-- Average-case SPQR V1 ML-KEM-768 decapsulation-failure bound `δ_spqr` (`DEV-SPQR6`, FIPS 203
  ML-KEM-768 `δ_spqr = 2 ^ -164.8`). -/
  δ_spqr : ℝ≥0∞
  /-- Honest single-exchange SPQR V1 ML-KEM-768 δ-correctness (`MlKem.CorrectWith`, `DEV-SPQR6`). -/
  hSpqrKem : realPEParamsWithKeygen.base.Q.K.CorrectWith δ_spqr

/-- Syntactic per-instance query-bound predicate on a multi-session `keygen`-backed CLI adversary. -/
def MultiSessionQueryProfile.BoundsKeygenCli (qp : MultiSessionQueryProfile) {S : Setup} {ℓ : ℕ}
    (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  CliGameAdversaryPerInstanceBounded A qp.b qp.qStart qp.qs

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms for the `keygen`-backed Main
CLI theorem, unified on `MultiSessionOverhead`. -/
abbrev KeygenCliOverhead := MultiSessionOverhead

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

/-- Word-RAM machine requirements for `keygen`-backed CLI execution. -/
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

/-- Adversary-independent combined KEM decapsulation-failure terms: activity-bounded CLI-to-model
handshake decapsulation failure (`2 * kemDecapsFailureTermActive S qp.b.q_on δ_kem`, `DEV-PQ21`)
plus the linear statistical SPQR V1 ML-KEM-768 failure term (`2 * qp.qDR * δ_spqr`, `DEV-SPQR6`). -/
noncomputable def kemFailureTerms (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  2 * kemDecapsFailureTermActive S qp.b.q_on sc.δ_kem + 2 * (qp.qDR : ℝ≥0∞) * sc.δ_spqr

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

/-! ## 2. `keygen`-backed CLI runner security predicate -/

/-- Per-scenario two-clause `keygen`-backed CLI runner security conclusion. -/
abbrev KeygenCliScenario.cliKeygenRunnerSecure {S : Setup} {ℓ : ℕ}
    (sc : KeygenCliScenario S ℓ) (advice : CliAdvice) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (qp : MultiSessionQueryProfile) : Prop :=
  ∀ (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512)),
    qp.BoundsKeygenCli A →
    CliHonestSendCoins A →
    res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
      (adv            := sc.advantage run A)
      (commonTerms    := ov.sessionBoundSum + sc.kemFailureTerms qp
                         + sc.excusedAbortTerm run exc? A)
      (realKeyIndTerm := ov.inSecKeyIndReal)
      (roPrimTerm     := ov.pqxdhPrimBound)
      (roSound        := ov.sharedRoSound)
      (wireBits       := res.n)

/-- Two-clause `keygen`-backed CLI runner security starting from empty directories via
`libsignal-cli keygen`, quantified over all valid scenarios, query profiles, and admissible
Word-RAM adversaries (`DEV-CLI16`, `DEV-C5`, `DEV-KFF1`, `DEV-PQ21`, `DEV-CLI22`). -/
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

/-! ## 3. ELF-binary `keygen`-backed security predicate -/

/-- `keygen`-backed Round-3 Kyber-1024 ELF security (parameterized by `advice`): `bytes` parses as
an AArch64 ELF whose `Program.pureMem` execution satisfies `CliKeygenRunnerSecure`, up to
`SampleNTT` divergence (`DEV-CLI22`). -/
def CliBinaryKeygenSecureAt (advice : CliAdvice) (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliKeygenRunnerSecure advice (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) S ℓ

/-- `keygen`-backed Round-3 Kyber-1024 ELF security at `CliAdvice.default`. -/
abbrev CliBinaryKeygenSecure (bytes : List (BitVec 8)) : Prop :=
  CliBinaryKeygenSecureAt CliAdvice.default bytes

end CryptoVerification.LibsignalCli.Abstract
