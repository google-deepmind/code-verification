/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets

/-!
# Quarantined Legacy Monolithic Main CLI Statements & `ForRuns` CPS (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` when adopting the modular
`LibsignalCli/HeadlineClean.lean` interface. Retained solely as proof-internal compatibility
scaffolding for existing Word-RAM reduction endpoints and kernel-checked `old ↔ new` equivalences.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.E2E

/-! ## 3. Reduction-free 2-clause per-run CLI conclusion & statements -/

/-- Reduction-free 2-clause conclusion for one `(T_A, D_A)`-bounded CLI adversary `A`, with flat
exponent **`1`** on `ramLinkFactor` across all three advice bounds:
* Clause 1 bounds `CliPqxdhAdvantage` against `InSecKeyInd1KeyRealMPrim` at
  `ramLinkFactor * D_A + D_cli` (no ROM heuristic).
* Clause 2 bounds `CliPqxdhAdvantage` against the 3 PQXDH primitive `InSec*MPrim` terms at
  `(3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18), ramLinkFactor * D_A + D_ki)` + `ε_ro`
  under the unified shared-lazy-RO gap hypothesis `KeyIndRoSoundMPrimAt ... ε_ro` (for
  `n ≤ ramWireMax`; both handshake KDF calls and `MPrimGA`'s `primSpec.hkdfDerive96` share one lazy
  `roCache` in `mprimKeyIndSharedImpl`, so `ε_ro = 0` holds in an idealized black-box ROM and
  `ε_ro = 1` holds unconditionally — see `KeyIndRoSoundMPrimAt` and `DEV-CLI16`; Clause 1 is
  unaffected). -/
def CliAbstractConclusion (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ) (w n T_A D_A : ℕ)
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (P : Primitives)
    (exc? : Option (Inputs → Prop)) (δ_kem δ_spqr : ℝ≥0∞) (qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let MP := cliModelPrimsA ℓ P
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let b_ki := keyIndReductionBudget S qStart b
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n
  let D_B := ramLinkFactor * D_A + D_cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
  let D_prim := ramLinkFactor * D_A + D_ki
  let T_sess := cliTimeSess S ℓ qep b qStart qs T_A n
  let D_sessH := ramLinkFactor * D_A + D_sess
  let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
  let cSess := cliSessMPrimCap S ℓ qep b qStart qs
  let sessSum := ∑ k ∈ Finset.range qStart,
    sessionAbstractBound realPEParams.C x25519Dh x25519EncPt qep (qs k) x25519Delta
      (evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess D_sessH cSess)
  (CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
    withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
      (2 * InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki D_B b_ki cAdvK +
        sessSum + 2 * kemDecapsFailureTermActive S b.q_on δ_kem +
        2 * (qDR : ℝ≥0∞) * δ_spqr)) ∧
  (n ≤ ramWireMax →
    ∀ (ε_ro : ℝ≥0∞),
      KeyIndRoSoundMPrimAt ℓ X25519Pt S MP w n T_ki D_B b_ki cAdvK ε_ro →
      CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
          (2 * (pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK +
                ε_ro) +
            sessSum + 2 * kemDecapsFailureTermActive S b.q_on δ_kem +
            2 * (qDR : ℝ≥0∞) * δ_spqr))

/-- **Abstract Word-RAM CLI PQXDH Security** at concrete `kyber1024KemKeyGen`
(`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`), parameterized by `(D_cli, D_ki, D_sess)`
(`cliWireMin ≤ n`, no `n ≤ 2 ^ 20` cap, per-query game answer budget `cliGameAnsBudget S ℓ qep`). -/
def CliPqxdhSecurityForAbstractAt (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → Option (Inputs → Prop) → Prop) → Prop) : Prop :=
  SetupFits32 S →
  ForRuns fun run exc? =>
    let X := realUnreachedPrims CryptoGames.MLKEM.kyber1024KemKeyGen
    let P := modelPrims X realPEParams
    ∀ (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← sampleKemKeyGen P; pure (pk == targetPk)] {true}
            ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (ε : ℝ≥0∞) (_hGap : KyberNoiseGap ε)
      (δ_spqr : ℝ≥0∞) (_hSpqrKem : realPEParams.Q.K.CorrectWith δ_spqr)
      (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (w n T_A D_A : ℕ)
      (_hwWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
      (_hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
      (_hFitsD : Fits w (ramLinkFactor * D_A + D_cli))
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hCoins : CliHonestSendCoins A)
      (_hRAM : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A)),
      CliAbstractConclusion D_cli D_ki D_sess S ℓ w n T_A D_A run X P exc?
        (ε + 1 / 2 ^ 112) δ_spqr qep b qStart qs A

/-- **Abstract Word-RAM CLI PQXDH Security over an Arbitrary KEM KeyGen**, parameterized by
`(D_cli, D_ki, D_sess)` (`cliWireMin ≤ n`, no `n ≤ 2 ^ 20` cap, per-query game answer budget
`cliGameAnsBudget S ℓ qep`). -/
def CliPqxdhSecurityForAnyKemAbstractAt (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → (List UInt8 → List UInt8 × List UInt8) →
        Option (Inputs → Prop) → Prop) → Prop) : Prop :=
  SetupFits32 S →
  ForRuns fun run kemKeyGen exc? =>
    let X := realUnreachedPrims kemKeyGen
    let P := modelPrims X realPEParams
    ∀ (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = kyberPkLen ∧
          (kemKeyGen seed).2.length = 3168)
      (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← sampleKemKeyGen P; pure (pk == targetPk)] {true}
            ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (δ_kem : ℝ≥0∞) (_hKemBin : KemDeltaCorrect P δ_kem)
      (δ_spqr : ℝ≥0∞) (_hSpqrKem : realPEParams.Q.K.CorrectWith δ_spqr)
      (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (w n T_A D_A : ℕ)
      (_hwWin : RAMWordWindow w) (_hnMin : cliWireMin ≤ n)
      (_hW : RAMWidthOK w (16 * cliAddrBudget S ℓ qep b qStart qs T_A n) (sessionIOBound ℓ qep n))
      (_hFitsD : Fits w (ramLinkFactor * D_A + D_cli))
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hCoins : CliHonestSendCoins A)
      (_hRAM : GameAdvRAMWithinBudget (BhCliGA S ℓ) w n (cliGameAnsBudget S ℓ qep) T_A
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A)),
      CliAbstractConclusion D_cli D_ki D_sess S ℓ w n T_A D_A run X P exc?
        δ_kem δ_spqr qep b qStart qs A

end CryptoVerification.E2E.Abstract

namespace CryptoVerification.LibsignalCli.Abstract

open Arm64 Arm64.Process
open SignalPqxdh.Security.Abstract
open CryptoGames.RFC7748 CryptoVerification.E2E CryptoVerification.E2E.Abstract
  CryptoVerification.SignalSession

/-- Abstract ELF-direct CLI security at `cliRun elf` (`(D_cli, D_ki, D_sess)` parameterized). -/
abbrev CliPqxdhElfSecureAbstractAt (D_cli D_ki D_sess : ℕ) (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhSecurityForAbstractAt D_cli D_ki D_sess S ℓ fun Bound =>
    Bound (cliRun elf) (some (CliReachesSampleNttStuck elf))

/-- Abstract KEM-generic ELF-direct CLI security (`(D_cli, D_ki, D_sess)` parameterized). -/
abbrev CliPqxdhElfSecureAnyKemAbstractAt (D_cli D_ki D_sess : ℕ) (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhSecurityForAnyKemAbstractAt D_cli D_ki D_sess S ℓ fun Bound =>
    ∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8),
      Bound (cliRun elf) kemKeyGen (some (CliReachesSampleNttStuck elf))

/-- **Top-level abstract binary correctness & security** (`(D_cli, D_ki, D_sess)` parameterized). -/
def CliPqxdhBinaryCorrectAndSecureAbstractAt (D_cli D_ki D_sess : ℕ) (bytes : List (BitVec 8)) :
    Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ), CliPqxdhElfSecureAbstractAt D_cli D_ki D_sess S ℓ elf

/-- KEM-generic counterpart of `CliPqxdhBinaryCorrectAndSecureAbstractAt`. -/
def CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt (D_cli D_ki D_sess : ℕ)
    (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliPqxdhElfCorrect elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliPqxdhElfSecureAnyKemAbstractAt D_cli D_ki D_sess S ℓ elf

/-- Default ELF-direct CLI security instantiated at
`(cliAdviceBudget, cliKeyIndPrimAdviceBudget, sessionAdviceBudget) = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliPqxdhElfSecureAbstract (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhElfSecureAbstractAt cliAdviceBudget cliKeyIndPrimAdviceBudget sessionAdviceBudget S ℓ
    elf

/-- Default KEM-generic ELF-direct CLI security. -/
abbrev CliPqxdhElfSecureAnyKemAbstract (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhElfSecureAnyKemAbstractAt cliAdviceBudget cliKeyIndPrimAdviceBudget sessionAdviceBudget
    S ℓ elf

/-- **Top-level abstract binary correctness & security** at default provable advice budgets
`(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliPqxdhBinaryCorrectAndSecureAbstract (bytes : List (BitVec 8)) : Prop :=
  CliPqxdhBinaryCorrectAndSecureAbstractAt cliAdviceBudget cliKeyIndPrimAdviceBudget
    sessionAdviceBudget bytes

/-- KEM-generic top-level abstract binary correctness & security at `(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliPqxdhBinaryCorrectAndSecureAnyKemAbstract (bytes : List (BitVec 8)) : Prop :=
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt cliAdviceBudget cliKeyIndPrimAdviceBudget
    sessionAdviceBudget bytes

end CryptoVerification.LibsignalCli.Abstract
