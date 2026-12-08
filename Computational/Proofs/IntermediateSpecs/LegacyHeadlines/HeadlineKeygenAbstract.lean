/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect

/-!
# Quarantined Legacy Monolithic `keygen`-Backed CLI Statements & `ForRuns` CPS (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` during the clean direct-style
switchover to `Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`. Retained solely
as proof-internal compatibility scaffolding for existing `keygen` Word-RAM reduction endpoints
(`AbstractBridgeKeygen.lean`, `Hop1FlatBound.lean`) and kernel-checked `old ↔ new` equivalences
(`HeadlineEquiv.lean`).
-/

set_option autoImplicit false

public section

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity (
  Fits GameAdvRAMWithinBudget RAMWidthOK RAMWordWindow ramLinkFactor ramWireMax
)
open SignalPqxdh (KyberNoiseGap Primitives QueryBudget Setup sampleKemKeyGen)
open SignalPqxdh.Security (kemDecapsFailureTermActive)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins
  CliPqxdhWithKeygenAdvantage MathPqxdhOracles PEParamsWithKeygen SetupMatchesKeygen
  cliGameAdversaryReassoc keyIndReductionBudget modelPrimsWithKeygen withExcusedAbortTermWithKeygen
)
open CryptoVerification.SignalSession (CliRun Inputs realPEParamsWithKeygen)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-- Default flat-linked 2-stage (`adapter` + `kindRed`) CLI Clause-1 advice budget (`2 ^ 29` bits
= `64 MiB`, flat exponent `1` on `ramLinkFactor`). -/
@[expose] def cliKeygenAdviceBudget : ℕ := 2 ^ 29

/-- Default flat-linked 3-stage (`adapter` + `kindRed` + PQXDH) CLI Clause-2 primitive advice
budget (`2 ^ 31` bits = `256 MiB`, flat exponent `1` on `ramLinkFactor`). -/
@[expose] def cliKeygenKeyIndPrimAdviceBudget : ℕ := 2 ^ 31

/-! ## Quarantined reduction-free 2-clause per-run `keygen`-backed CLI conclusion & statements -/

/-- Reduction-free 2-clause conclusion for one `(T_A, D_A)`-bounded CLI adversary `A` against the
directory-opaque `keygen`-backed CLI game `cliPqExpWithKeygen`, with flat exponent **`1`** on
`ramLinkFactor` across all three advice bounds. -/
@[expose] def CliAbstractKeygenConclusion (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (w n T_A D_A : ℕ) (run : CliRun) (M : MathPqxdhOracles) (W : PEParamsWithKeygen)
    (P : Primitives) (exc? : Option (Inputs → Prop)) (δ_kem δ_spqr : ℝ≥0∞) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let MP := cliKeygenModelPrimsA ℓ P
  let b_ki := keyIndReductionBudget S qStart b
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let T_ki := cliKeygenTimeKi S ℓ qep b qStart qs T_A n
  let D_B := ramLinkFactor * D_A + D_cli
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
  let D_prim := ramLinkFactor * D_A + D_ki
  let T_sess := cliKeygenTimeSess S ℓ qep b qStart qs T_A n
  let D_sessH := ramLinkFactor * D_A + D_sess
  let cAdvK := cliKeygenAdvKMPrimCap S ℓ qep b qStart qs
  let cSess := cliKeygenSessMPrimCap S ℓ qep b qStart qs
  let sessSum := ∑ k ∈ Finset.range qStart,
    sessionAbstractBound W.base.C x25519Dh x25519EncPt qep (qs k) x25519Delta
      (evalSessMPrimInSecs ℓ X25519Pt MP qep (qs k) w T_sess D_sessH cSess)
  (CliPqxdhWithKeygenAdvantage S run M W ℓ qep x25519DecT x25519EncT A ≤
    withExcusedAbortTermWithKeygen S run M W ℓ qep x25519DecT x25519EncT A exc?
      (2 * InSecKeyInd1KeyRealMPrim ℓ X25519Pt S MP w n T_ki D_B b_ki cAdvK +
        sessSum + 2 * kemDecapsFailureTermActive S b.q_on δ_kem +
        2 * (qDR : ℝ≥0∞) * δ_spqr)) ∧
  (n ≤ ramWireMax →
    ∀ (ε_ro : ℝ≥0∞),
      KeyIndRoSoundMPrimAt ℓ X25519Pt S MP w n T_ki D_B b_ki cAdvK ε_ro →
      CliPqxdhWithKeygenAdvantage S run M W ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTermWithKeygen S run M W ℓ qep x25519DecT x25519EncT A exc?
          (2 * (pqxdhKeyIndMPrimInSecBoundδ ℓ X25519Pt S MP b_ki δ_kem w T_prim D_prim cAdvK +
                ε_ro) +
            sessSum + 2 * kemDecapsFailureTermActive S b.q_on δ_kem +
            2 * (qDR : ℝ≥0∞) * δ_spqr))

/-- **Legacy CPS Abstract Word-RAM `keygen`-backed CLI PQXDH Security** at concrete
`realPEParamsWithKeygen` and `realMathOracles` (`δ_kem = ε + 1 / 2 ^ 112` under `KyberNoiseGap ε`,
honest uniform SPQR V1 send coins under `MlKem.CorrectWith δ_spqr`), over setups realizable by
stock `libsignal-cli keygen` (`SetupMatchesKeygen S`), parameterized by `(D_cli, D_ki, D_sess)`. -/
@[expose] def CliPqxdhSecurityWithKeygenForAbstractAt (D_cli D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (ForRuns : (CliRun → Option (Inputs → Prop) → Prop) → Prop) : Prop :=
  SetupMatchesKeygen S →
  ForRuns fun run exc? =>
    let M := realMathOracles
    let W := realPEParamsWithKeygen
    let P := modelPrimsWithKeygen M W
    ∀ (_hKemColl : ∀ targetPk,
          𝒟[do let (pk, _) ← sampleKemKeyGen P; pure (pk == targetPk)] {true}
            ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (ε : ℝ≥0∞) (_hGap : KyberNoiseGap ε)
      (δ_spqr : ℝ≥0∞) (_hSpqrKem : W.base.Q.K.CorrectWith δ_spqr)
      (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (w n T_A D_A : ℕ)
      (_hwWin : RAMWordWindow w) (_hnMin : cliKeygenWireMin ≤ n)
      (_hW : RAMWidthOK w (16 * cliKeygenAddrBudget S ℓ qep b qStart qs T_A n)
        (sessionIOBound ℓ qep n))
      (_hFitsD : Fits w (ramLinkFactor * D_A + D_cli))
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hCoins : CliHonestSendCoins A)
      (_hRAM : GameAdvRAMWithinBudget (BhKeygenCliGA S ℓ) w n (cliKeygenGameAnsBudget S ℓ qep) T_A
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) D_A (cliGameAdversaryReassoc A)),
      CliAbstractKeygenConclusion D_cli D_ki D_sess S ℓ w n T_A D_A run M W P exc?
        (ε + 1 / 2 ^ 112) δ_spqr qep b qStart qs A

end CryptoVerification.E2E.Abstract

namespace CryptoVerification.LibsignalCli.Abstract

open Arm64.Process (ElfImage)
open CryptoVerification.E2E.Abstract (
  CliPqxdhSecurityWithKeygenForAbstractAt cliKeygenAdviceBudget cliKeygenKeyIndPrimAdviceBudget
  sessionAdviceBudget
)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen cliRun)

/-- Legacy abstract ELF-direct `keygen`-backed CLI security at `cliRun elf` (`(D_cli, D_ki, D_sess)`
parameterized). -/
abbrev CliPqxdhElfSecureWithKeygenAbstractAt (D_cli D_ki D_sess : ℕ)
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (elf : ElfImage) : Prop :=
  CliPqxdhSecurityWithKeygenForAbstractAt D_cli D_ki D_sess S ℓ fun Bound =>
    Bound (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf))

/-- Legacy default ELF-direct `keygen`-backed CLI security at `(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliPqxdhElfSecureWithKeygenAbstract (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (elf : ElfImage) : Prop :=
  CliPqxdhElfSecureWithKeygenAbstractAt cliKeygenAdviceBudget cliKeygenKeyIndPrimAdviceBudget
    sessionAdviceBudget S ℓ elf

/-- Legacy top-level abstract `keygen`-backed binary security (`(D_cli, D_ki, D_sess)`
parameterized). -/
@[expose] def CliPqxdhBinarySecureWithKeygenAbstractAt (D_cli D_ki D_sess : ℕ)
    (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    ∀ (S : SignalPqxdh.Setup) (ℓ : ℕ),
      CliPqxdhElfSecureWithKeygenAbstractAt D_cli D_ki D_sess S ℓ elf

/-- Legacy top-level abstract `keygen`-backed binary security at default provable advice budgets
`(2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
abbrev CliPqxdhBinarySecureWithKeygenAbstract (bytes : List (BitVec 8)) : Prop :=
  CliPqxdhBinarySecureWithKeygenAbstractAt cliKeygenAdviceBudget cliKeygenKeyIndPrimAdviceBudget
    sessionAdviceBudget bytes

end CryptoVerification.LibsignalCli.Abstract
