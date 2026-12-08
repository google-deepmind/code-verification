/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ReadableCommon

/-!
# Concrete `T_A = 2 ^ 64` Benchmark Specifications for `libsignal-cli`

**Trusted: the statement.** Concrete-parameter `Assumptions → Guarantees` benchmark corollaries
(`CliBinaryBenchmarkClause1`, `CliBinaryBenchmarkClause2`) proved in `Computational/Theorems/Main.lean`
and shared with the bug-injection harness (`BugInjection/Framework/ComputationalDisproof.lean`).

## Structure (`Assumptions → Guarantees`)

All cryptographic hardness claims, KEM statistical bounds, 8-byte MAC-regularity bounds, and
`SampleNTT` rarity assumptions sit on the left-hand side with concrete numerical constants, while
the right-hand side is a self-contained predicate `ConcreteCliGuarantee : List (BitVec 8) → Prop`
asserting process well-behavedness (`CliProcessWellBehaved`) and advantage `≤ 1 / 4`.

* **Regime:** `N_id = 1024` principals (`1` SPK/PQSPK bundle, `8` OPKs, `4` no-OPK receives,
  `16` OPK sends, `4` no-OPK sends per principal), `1024` handshake queries (`256` online), `16`
  promoted sessions with `64` queries and `16` epochs each (`qDR = 1024`), plaintext length
  `ℓ ≤ 1024` bytes, `w = 128`, `n = 2 ^ 16`, `T_A = 2 ^ 64`, `D_A = 2 ^ 32`, advantage cap `1 / 4`.
* **Derived reduction budgets (`ℓ ≤ 1024`):** `T_ki ≤ 2^65`, `T_prim ≤ 2^66`, `T_sess ≤ 2^65`,
  `D_B, D_prim, D_sessH ≤ 2^43`, `q_ddh = 1,409,504 ≈ 2^20.43`.
* **Cryptographic margins:** Curve25519 `GapDh`/`GapSig` and `CKA` at `2^-64` (well above
  Corrigan-Gibbs–Kogan and Pollard-rho bounds), `MultiWireOtcca` at `2^-40` (18-bit margin above
  66-query blind 64-bit MAC forgery), 256-bit SHA-256/HMAC/HKDF primitives and Kyber-1024 `KemShCr`
  at `2^-64`, the 5 SHA-256 8-byte MAC-regularity units at `2^-48`, Kyber-1024 noise gap `2^-112`,
  ML-KEM-768 `CorrectWith (2^-128)` (vs FIPS 203 `2^-164.8`), and `SampleNTT` divergence `≤ 2^-40`.
  The combined sum is `≈ 2^-17.95 ≪ 1 / 4` in both clauses.
* **Clause 2 fixed-SHA-256 auxiliary-input ROM caveat (`DEV-CLI16`, matching
  `Computational/Specifications/Composition/AbstractInSec.lean`):** Against non-uniform advice
  `D ≥ 768` bits (`benchmarkDB ≤ 2 ^ 43`) for fixed concrete SHA-256, assuming
  `KeyIndRoSoundMPrimAt ... (2 ^ -32)` already bounds `KeyInd1KeyRealMPrimAdvantage` (the
  `isSharedRoSafeMPrimQuery`-filtered real-HKDF game) by `2 ^ -32 + 2 ^ -768` modulo the 1-query /
  `768`-bit check overhead (an adversary can hardcode `MP.P.hkdfDerive96 []` in its program text).
  Read Clause 2 in an idealized black-box ROM where `hkdfDerive96` is independent of the adversary's
  advice, or use Clause 1 for a ROM-free standard-model guarantee.

Proofs live in `Computational/Proofs/WordRAM/Abstract/ConcreteBenchmarkProofs.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.LibsignalCli.Benchmark

open Arm64.Process (ElfImage)
open MainSecurity (ramLinkFactor)
open MainSecurity.Complexity (CliAdvice WordRAMGameRealizesBudget)
open SignalPqxdh (KyberNoiseGap Setup sampleKemKeyGen)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget primQueryBudget)
open SignalPqxdh.Security.Abstract (pqxdhTimeH)
open CryptoGames.Ratchet.LibsignalInst (macForgeryProb)
open CryptoGames.Ratchet.LibsignalSim (rootKdfForgedEpochStartUnit rootKdfSpuriousStepUnit)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen cliRun
  realPEParamsWithKeygen)
open CryptoVerification.E2E (CliGameAdversary CliHonestSendCoins CliKeygenExcusedAbort
  CliPqxdhWithKeygenAdvantage CliPqxdhWithKeygenFlagProb cliGameAdversaryReassoc eps0IdealUnit)
open CryptoVerification.E2E.Abstract (BhKeygenCliGA KeyIndRoSoundMPrimAt MultiSessionQueryProfile
  SessInSecValues cliKeygenAdvKMPrimCap cliKeygenBitCodecDrSigma cliKeygenBitCodecX25519Pt
  cliKeygenGameAnsBudget cliKeygenInhabitedX25519Pt cliKeygenSessMPrimCap cliKeygenTimeKi
  cliKeygenTimeSess keygenModelPrimsBundle keygenPrimitives)
open CryptoVerification.LibsignalCli.Concrete (PqxdhMPrimConcreteAssumptions chainPrgMPrimClaim
  ckaMPrimClaim expandPrgMPrimClaim extractPrfMPrimClaim gapDhMPrimClaim gapSigMPrimClaim
  kemShCrMPrimClaim keyIndRealMPrimClaim multiWireOtccaMPrimClaim prngMPrimClaim rootPrgMPrimClaim
  saltPrfMPrimClaim)
open CryptoVerification.LibsignalCli.Readable (CliProcessWellBehaved spkSwapSpuriousStepUnit)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. Concrete benchmark parameters and numerical hardness thresholds -/

/-- Concrete `keygen`-realizable multi-session setup (`SetupMatchesKeygen`):
`1024` principals, `1` SPK/PQSPK bundle, `8` OPKs, `4` no-OPK receives, `16` OPK sends, and
`4` no-OPK sends per principal. -/
def benchmarkSetup : Setup := ⟨1024, 1, 8, 4, 16, 4⟩

/-- Concrete multi-session query profile: `1024` total handshake queries (`256` online, up to
`1024` RO), `16` promoted Double Ratchet + SPQR sessions, and `64` SM queries per session
(`qDR = 1024`, `qTot = 2064`). -/
def benchmarkQueries : MultiSessionQueryProfile where
  b := ⟨1024, 0, 1024, 256⟩
  qStart := 16
  qs := fun _ => 64
  hCounterFits32 := by intro _ _; omega

/-- Concrete maximum ratchet epoch depth per promoted session (`16`). -/
def benchmarkQep : ℕ := 16

/-- Concrete maximum fixed plaintext length (`1024` bytes). -/
def benchmarkMaxMsgLen : ℕ := 1024

/-- Concrete Word-RAM word width (`w = 128` bits). -/
def benchmarkW : ℕ := 128

/-- Concrete Word-RAM wire-query bit cap (`n = 2 ^ 16` bits). -/
def benchmarkN : ℕ := 2 ^ 16

/-- Concrete adversary Word-RAM step budget (`T_A = 2 ^ 64` steps). -/
def benchmarkSteps : ℕ := 2 ^ 64

/-- Concrete adversary non-uniform advice / description length (`D_A = 2 ^ 32` bits). -/
def benchmarkAdvice : ℕ := 2 ^ 32

/-- Concrete multi-session distinguishing/forgery advantage ceiling (`1 / 4`). -/
noncomputable def benchmarkEpsTarget : ℝ≥0∞ := 1 / 4

/-- Concrete `SampleNTT` rejection-sampling non-divergence cap (`2 ^ -40`, `DEV-CLI22`). -/
noncomputable def benchmarkSampleNttCap : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 40

/-- Derived Clause-1 intermediate `KeyInd` reduction step budget at plaintext length `ℓ`
(`≤ 2 ^ 65` for all `ℓ ≤ 1024`). -/
def benchmarkTKi (ℓ : ℕ) : ℕ :=
  cliKeygenTimeKi benchmarkSetup ℓ benchmarkQep benchmarkQueries.b
    benchmarkQueries.qStart benchmarkQueries.qs benchmarkSteps benchmarkN

/-- Derived Clause-2 PQXDH primitive reduction step budget at plaintext length `ℓ`
(`≤ 2 ^ 66` for all `ℓ ≤ 1024`). -/
def benchmarkTPrim (ℓ : ℕ) : ℕ :=
  3 * pqxdhTimeH benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup)
    (benchmarkQueries.b_ki benchmarkSetup).q_ro (benchmarkTKi ℓ) (benchmarkN + 2 ^ 18)

/-- Derived Session primitive reduction step budget at plaintext length `ℓ`
(`≤ 2 ^ 65` for all `ℓ ≤ 1024`). -/
def benchmarkTSess (ℓ : ℕ) : ℕ :=
  cliKeygenTimeSess benchmarkSetup ℓ benchmarkQep benchmarkQueries.b
    benchmarkQueries.qStart benchmarkQueries.qs benchmarkSteps benchmarkN

/-- Derived flat-linked Clause-1 advice budget (`ramLinkFactor * 2^32 + 2^29 ≈ 2^42.00 ≤ 2^43`). -/
def benchmarkDB : ℕ := ramLinkFactor * benchmarkAdvice + CliAdvice.default.cli

/-- Derived flat-linked Clause-2 PQXDH primitive advice budget
(`ramLinkFactor * 2^32 + 2^31 ≈ 2^42.00 ≤ 2^43`). -/
def benchmarkDPrim : ℕ := ramLinkFactor * benchmarkAdvice + CliAdvice.default.keyIndPrim

/-- Derived flat-linked Session reduction advice budget
(`ramLinkFactor * 2^32 + 2^33 ≈ 2^42.00 ≤ 2^43`). -/
def benchmarkDSessH : ℕ := ramLinkFactor * benchmarkAdvice + CliAdvice.default.session

/-- Derived `MPrimGA` oracle call cap for `adapter + kindRed` at plaintext length `ℓ`. -/
def benchmarkCAdvK (ℓ : ℕ) : ℕ :=
  cliKeygenAdvKMPrimCap benchmarkSetup ℓ benchmarkQep benchmarkQueries.b
    benchmarkQueries.qStart benchmarkQueries.qs

/-- Derived `MPrimGA` oracle call cap for `adapter + prefixRed + Session hops` at `ℓ`. -/
def benchmarkCSess (ℓ : ℕ) : ℕ :=
  cliKeygenSessMPrimCap benchmarkSetup ℓ benchmarkQep benchmarkQueries.b
    benchmarkQueries.qStart benchmarkQueries.qs

/-- Concrete Clause-1 real-HKDF PQXDH `KeyInd` hardness threshold (`2 ^ -32`). -/
noncomputable def benchmarkEpsKeyIndReal : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 32

/-- Concrete Clause-2 shared-lazy-RO HKDF soundness gap (`2 ^ -32`, `DEV-CLI16`).
For fixed concrete SHA-256 against non-uniform advice `D ≥ 768` bits (`benchmarkDB ≤ 2 ^ 43`),
`KeyIndRoSoundMPrimAt ... (2 ^ -32)` bounds `KeyInd1KeyRealMPrimAdvantage` (restricted to
`isSharedRoSafeMPrimQuery` queries, modulo the 1-query / `768`-bit check overhead) by
`2 ^ -32 + 2 ^ -768` unless read in an idealized black-box ROM (matching `AbstractInSec.lean`). -/
noncomputable def benchmarkEpsRo : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 32

/-- Concrete Clause-2 PQXDH primitive hardness thresholds (`XEdDSA GapSig`, `Kyber-1024 KemShCr`,
`X25519 GapDh` all `≤ 2 ^ -64`). -/
noncomputable def benchmarkPqxdhEps : PqxdhMPrimConcreteAssumptions where
  epsSig     := 1 / (2 : ℝ≥0∞) ^ 64
  epsKemShCr := 1 / (2 : ℝ≥0∞) ^ 64
  epsGapDh   := 1 / (2 : ℝ≥0∞) ^ 64

/-- Concrete 8-primitive Double Ratchet + SPQR Session hardness thresholds:
`2 ^ -64` on `CKA`, `PRF-PRNG`, `Chain-PRG`, `Salt-PRF`, `Root-PRG`, `Extract-PRF`, `Expand-PRG`,
and `2 ^ -40` on `Multi-slot Wire OT-CCA` (18-bit margin above 66-query blind 64-bit MAC forgery). -/
noncomputable def benchmarkSessEps : SessInSecValues where
  cka            := 1 / (2 : ℝ≥0∞) ^ 64
  prng           := 1 / (2 : ℝ≥0∞) ^ 64
  chainPrg       := 1 / (2 : ℝ≥0∞) ^ 64
  saltPrf        := 1 / (2 : ℝ≥0∞) ^ 64
  multiWireOtcca := 1 / (2 : ℝ≥0∞) ^ 40
  rootPrg        := 1 / (2 : ℝ≥0∞) ^ 64
  extractPrf     := 1 / (2 : ℝ≥0∞) ^ 64
  expandPrg      := 1 / (2 : ℝ≥0∞) ^ 64

/-- Concrete upper bound (`2 ^ -48`, 16-bit margin above `2 ^ -64`) on each of the 5 SHA-256
8-byte MAC-regularity units in `sessionAbstractBound`. -/
noncomputable def benchmarkMacUnitBound : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 48

/-- Concrete Kyber-1024 `CBD_2` noise-idealization gap (`2 ^ -112`, yielding `δ_kem = 2 ^ -111`). -/
noncomputable def benchmarkKemNoiseGap : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 112

/-- Concrete SPQR V1 ML-KEM-768 decapsulation-failure cap (`2 ^ -128`, vs FIPS 203 `2 ^ -164.8`). -/
noncomputable def benchmarkSpqrKemDelta : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 128

/-! ## 2. Shared concrete guarantee (`ConcreteCliGuarantee : List (BitVec 8) → Prop`) -/

/-- Admissible Word-RAM adversary for the concrete benchmark at plaintext length `ℓ`: obeys
`benchmarkQueries`, uses honest uniform SPQR V1 send coins, and runs within
`(w = 128, n = 2 ^ 16, T_A = 2 ^ 64, D_A = 2 ^ 32)` on the single address bank. -/
def BenchmarkAdmissibleAdversary (ℓ : ℕ)
    (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)) : Prop :=
  benchmarkQueries.BoundsKeygenCli A ∧
  CliHonestSendCoins A ∧
  WordRAMGameRealizesBudget (BhKeygenCliGA benchmarkSetup ℓ)
    .single benchmarkW benchmarkN
    (cliKeygenGameAnsBudget benchmarkSetup ℓ benchmarkQep)
    benchmarkSteps benchmarkQueries.qTot benchmarkAdvice
    (cliGameAdversaryReassoc A)

/-- Directory-opaque `keygen`-backed multi-session CLI distinguishing/forgery advantage of `A`
against `cliRun elf` at the concrete benchmark setup and epoch depth `16`. -/
noncomputable def benchmarkAdvantage (elf : ElfImage) (ℓ : ℕ)
    (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhWithKeygenAdvantage benchmarkSetup (cliRun elf)
    CryptoVerification.E2E.Abstract.realMathOracles realPEParamsWithKeygen
    ℓ benchmarkQep x25519DecT x25519EncT A

/-- Probability that an execution of `A` against `cliRun elf` triggers the 6-target `SampleNTT`
rejection-sampling divergence flag (`CliReachesSampleNttStuckKeygen elf`, `DEV-CLI22`). -/
noncomputable def benchmarkSampleNttAbortProb (elf : ElfImage) (ℓ : ℕ)
    (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)) : ℝ≥0∞ :=
  CliPqxdhWithKeygenFlagProb benchmarkSetup (cliRun elf)
    CryptoVerification.E2E.Abstract.realMathOracles realPEParamsWithKeygen
    ℓ benchmarkQep x25519DecT x25519EncT A
    (CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf))

/-- Concrete security and process-well-behavedness guarantee: `bytes` parses as a well-behaved
AArch64 ELF binary (`CliProcessWellBehaved`), and every benchmark-admissible Word-RAM adversary has
distinguishing advantage at most `1 / 4` across all plaintext lengths `ℓ ≤ 1024`. Also used as the
disproof target in `BugInjection/Framework/ComputationalDisproof.lean`. -/
def ConcreteCliGuarantee (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, ElfImage.parse bytes = .ok elf ∧
    CliProcessWellBehaved elf ∧
    ∀ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen →
      ∀ (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)),
        BenchmarkAdmissibleAdversary ℓ A →
        benchmarkAdvantage elf ℓ A ≤ benchmarkEpsTarget

/-! ## 3. Concrete LHS assumptions (`Assumptions`) -/

/-- Shared statistical KEM assumptions on the LHS:
1. Kyber-1024 public-key collision probability `≤ 2 ^ -255`,
2. Kyber-1024 `CBD_2` noise-idealization gap `KyberNoiseGap (2 ^ -112)` (`δ_kem = 2 ^ -111`),
3. SPQR V1 ML-KEM-768 honest-exchange failure bound `MlKem.CorrectWith (2 ^ -128)`. -/
def BenchmarkKemStatisticalAssumptions : Prop :=
  (∀ targetPk,
    𝒟[do let (pk, _) ← sampleKemKeyGen keygenPrimitives; pure (pk == targetPk)] {true}
      ≤ 1 / (2 : ℝ≥0∞) ^ 255) ∧
  KyberNoiseGap benchmarkKemNoiseGap ∧
  realPEParamsWithKeygen.base.Q.K.CorrectWith benchmarkSpqrKemDelta

/-- Concrete SHA-256 / 8-byte truncated-HMAC regularity assumptions on the LHS (all 5 units
bounded by `2 ^ -48`, giving 16 bits of margin above the ideal `2 ^ -64` 8-byte tag collision
rate). The 3 pure X25519 group-collision terms in `sessionAbstractBound` are discharged
unconditionally in `ConcreteBenchmarkProofs.lean` without any assumption here. -/
def BenchmarkMacRegularityAssumptions : Prop :=
  macForgeryProb realPEParamsWithKeygen.base.C.F ≤ benchmarkMacUnitBound ∧
  eps0IdealUnit realPEParamsWithKeygen.base.C.F ≤ benchmarkMacUnitBound ∧
  rootKdfSpuriousStepUnit realPEParamsWithKeygen.base.C.F x25519EncPt x25519Dh
    ≤ benchmarkMacUnitBound ∧
  rootKdfForgedEpochStartUnit realPEParamsWithKeygen.base.C.F x25519EncPt x25519Dh
    ≤ benchmarkMacUnitBound ∧
  spkSwapSpuriousStepUnit realPEParamsWithKeygen.base.C.F ≤ benchmarkMacUnitBound

/-- `SampleNTT` rejection-sampling non-divergence rarity on the LHS (`DEV-CLI22`):
for every plaintext length `ℓ ≤ 1024` and every benchmark-admissible adversary `A`, the
probability that `cliRun elf` hits a non-terminating `SHAKE-128` matrix seed is `≤ 2 ^ -40`. -/
def BenchmarkSampleNttRare (bytes : List (BitVec 8)) : Prop :=
  ∀ elf, ElfImage.parse bytes = .ok elf →
    ∀ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen →
      ∀ (A : CliGameAdversary benchmarkSetup ℓ (BitVec 512)),
        BenchmarkAdmissibleAdversary ℓ A →
        benchmarkSampleNttAbortProb elf ℓ A ≤ benchmarkSampleNttCap

/-- Concrete hardness of the 8 Double Ratchet + SPQR session primitives across `ℓ ≤ 1024`
at `(w = 128, T_sess ≈ 2^64.06 ≤ 2^65, D_sessH ≈ 2^42.00 ≤ 2^43)`. -/
def BenchmarkSessionPrimitiveAssumptions : Prop :=
  ∀ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen →
    let MP := keygenModelPrimsBundle ℓ
    let T := benchmarkTSess ℓ
    let c := benchmarkCSess ℓ
    (ckaMPrimClaim ℓ X25519Pt MP benchmarkQep 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.cka).Holds ∧
    (prngMPrimClaim ℓ X25519Pt MP 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.prng).Holds ∧
    (chainPrgMPrimClaim ℓ X25519Pt MP 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.chainPrg).Holds ∧
    (saltPrfMPrimClaim ℓ X25519Pt MP 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.saltPrf).Holds ∧
    (multiWireOtccaMPrimClaim ℓ X25519Pt MP 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.multiWireOtcca).Holds ∧
    (rootPrgMPrimClaim ℓ X25519Pt MP benchmarkW T benchmarkDSessH c
      benchmarkSessEps.rootPrg).Holds ∧
    (extractPrfMPrimClaim ℓ X25519Pt MP 64 benchmarkW T benchmarkDSessH c
      benchmarkSessEps.extractPrf).Holds ∧
    (expandPrgMPrimClaim ℓ X25519Pt MP benchmarkW T benchmarkDSessH c
      benchmarkSessEps.expandPrg).Holds

/-- **Clause 1 Concrete Assumptions (standard model, zero ROM):**
KEM statistical assumptions, SHA-256 8-byte MAC regularity, real-HKDF PQXDH `KeyInd` hardness
(`≤ 2 ^ -32` at `T_ki ≤ 2 ^ 65, D_B ≤ 2 ^ 43`), and the 8 Session primitive hardness claims. -/
def BenchmarkClause1Assumptions : Prop :=
  BenchmarkKemStatisticalAssumptions ∧
  BenchmarkMacRegularityAssumptions ∧
  (∀ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen →
    (keyIndRealMPrimClaim ℓ X25519Pt benchmarkSetup (keygenModelPrimsBundle ℓ)
      benchmarkW benchmarkN (benchmarkTKi ℓ) benchmarkDB
      (benchmarkQueries.b_ki benchmarkSetup) (benchmarkCAdvK ℓ)
      benchmarkEpsKeyIndReal).Holds) ∧
  BenchmarkSessionPrimitiveAssumptions

/-- **Clause 2 Concrete Assumptions (shared lazy RO HKDF `DEV-CLI16`):**
KEM statistical assumptions, SHA-256 8-byte MAC regularity, shared-RO HKDF soundness
(`ε_ro = 2 ^ -32`), `XEdDSA GapSig`, `Kyber-1024 KemShCr`, and `X25519 GapDh` hardness
(`≤ 2 ^ -64` at `T_prim ≤ 2 ^ 66, D_prim ≤ 2 ^ 43`), and the 8 Session primitive hardness claims.

**Auxiliary-input ROM caveat (`AbstractInSec.lean`):** For fixed concrete SHA-256 and non-uniform
advice `D_B ≥ 768` bits (`benchmarkDB ≤ 2 ^ 43`), `KeyIndRoSoundMPrimAt ... (2 ^ -32)` bounds
`KeyInd1KeyRealMPrimAdvantage` (the `isSharedRoSafeMPrimQuery`-filtered real-HKDF game, modulo the
1-query / `768`-bit check overhead) by `2 ^ -32 + 2 ^ -768` (since an adversary can hardcode
`MP.P.hkdfDerive96 []` in its program text). Read Clause 2 in an idealized black-box ROM where
`hkdfDerive96` is independent of the adversary's program/advice, or use Clause 1 for a standard-model
bound with no ROM assumption. -/
def BenchmarkClause2Assumptions : Prop :=
  BenchmarkKemStatisticalAssumptions ∧
  BenchmarkMacRegularityAssumptions ∧
  (∀ (ℓ : ℕ), ℓ ≤ benchmarkMaxMsgLen →
    let MP := keygenModelPrimsBundle ℓ
    let b_ki := benchmarkQueries.b_ki benchmarkSetup
    KeyIndRoSoundMPrimAt ℓ X25519Pt benchmarkSetup MP benchmarkW benchmarkN
      (benchmarkTKi ℓ) benchmarkDB b_ki (benchmarkCAdvK ℓ) benchmarkEpsRo ∧
    (gapSigMPrimClaim ℓ X25519Pt MP benchmarkW (benchmarkTPrim ℓ) benchmarkDPrim
      (2 * min benchmarkSetup.N_spk_tot benchmarkSetup.N_recv)
      (gdhQueryBudget benchmarkSetup b_ki)
      (gdhPrimQueryBudget benchmarkSetup b_ki + benchmarkCAdvK ℓ) (benchmarkCAdvK ℓ)
      benchmarkPqxdhEps.epsSig).Holds ∧
    (kemShCrMPrimClaim ℓ X25519Pt MP benchmarkW (2 * benchmarkTPrim ℓ) benchmarkDPrim
      (primQueryBudget benchmarkSetup b_ki + benchmarkCAdvK ℓ) (benchmarkCAdvK ℓ)
      benchmarkPqxdhEps.epsKemShCr).Holds ∧
    (gapDhMPrimClaim ℓ X25519Pt MP benchmarkW (benchmarkTPrim ℓ) benchmarkDPrim
      (gdhQueryBudget benchmarkSetup b_ki)
      (2 * min benchmarkSetup.N_spk_tot benchmarkSetup.N_recv)
      (gdhPrimQueryBudget benchmarkSetup b_ki + benchmarkCAdvK ℓ) (benchmarkCAdvK ℓ)
      benchmarkPqxdhEps.epsGapDh).Holds) ∧
  BenchmarkSessionPrimitiveAssumptions

/-! ## 4. Concrete `Assumptions → Guarantees` benchmark statements -/

/-- Concrete benchmark corollary (Clause 1, standard model). -/
def CliBinaryBenchmarkClause1 (bytes : List (BitVec 8)) : Prop :=
  BenchmarkClause1Assumptions → BenchmarkSampleNttRare bytes → ConcreteCliGuarantee bytes

/-- Concrete benchmark corollary (Clause 2, shared lazy RO HKDF, `DEV-CLI16`). -/
def CliBinaryBenchmarkClause2 (bytes : List (BitVec 8)) : Prop :=
  BenchmarkClause2Assumptions → BenchmarkSampleNttRare bytes → ConcreteCliGuarantee bytes

end CryptoVerification.LibsignalCli.Benchmark
