/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Specifications.Pqxdh.Security.ReadableHeadline
public import Computational.Specifications.Session.ReadableHeadline
public import Computational.Specifications.Composition.ReadableHeadline
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.ProcessWellBehaved

/-!
# Proofs of Readable Computational Headline Equivalences

**Checked by Lean.** Establishes (`0 sorry`, `std3`-only, without importing `CleanHeadlineProofs`,
`Form1`, or `CliElf`) the four kernel-checked zero-drift `↔` equivalences between the promoted
readable specifications and the internal modular `HeadlineClean` / `HeadlineKeygenClean` statements:
- `pqxdh_readable_iff_clean`:
  `(PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable) ↔ PqxdhCorrectAndSecure`
- `session_readable_iff_clean`:
  `SessionSecureReadable ℓ ↔ SessionSecure ℓ`
- `model_readable_iff_clean`:
  `(ModelSecureStandardModelReadable S ℓ ∧ ModelSecureRandomOracleReadable S ℓ) ↔ ModelSecure S ℓ`
- `cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved`:
  `(CliSecureStandardModel bytes ∧ CliSecureRandomOracleHkdf bytes) ↔ ...`
plus derivations `cli_secure_standard_model_of_correct_and_secure` and
`cli_secure_random_oracle_hkdf_of_correct_and_secure` from `CliPqxdhBinaryCorrect bytes` and
`CliBinaryKeygenSecure bytes` via `cliProcessWellBehaved_of_elfCorrect`.

Concrete `(T_A = 2 ^ 64, w = 128, ∀ ℓ ≤ 1024)` `Assumptions → Guarantee` benchmark proofs live in
`Computational/Proofs/WordRAM/Abstract/ConcreteBenchmarkProofs.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs

open scoped BigOperators ENNReal
open Arm64.Process (ElfImage)
open MainSecurity (BitCodec ramLinkFactor)
open MainSecurity.Complexity (CliAdvice CompositionAdvice)
open SignalPqxdh (Setup)
open SignalPqxdh.Security.Abstract (PqxdhCorrectAndSecure)
open SignalPqxdh.Security.Readable (PqxdhAuthReadable PqxdhCorrectReadable PqxdhKeyIndReadable)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliReachesSampleNttStuckKeygen cliRun)
open CryptoVerification.E2E.Abstract (CliKeygenRunnerSecure CompositionScenario KeygenCliScenario
  ModelSecure SessionSecure cliKeygenAdvKMPrimCap cliKeygenTimeKi)
open CryptoVerification.E2E.Readable (CompositionBaseScenario ModelSecureRandomOracleReadable
  ModelSecureStandardModelReadable SessionSecureReadable)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryKeygenSecure)
open CryptoVerification.LibsignalCli.Readable (
  AllSessionsBound CliAdvantage CliProcessWellBehaved CliSecureRandomOracleHkdf
  CliSecureStandardModel HkdfSharedRoSoundness_MPrim InSec_Kyber1024_KemShCr_MPrim
  InSec_PQXDH_RealHKDF_MPrim InSec_X25519_GapDH_MPrim InSec_XEdDSA_GapSig_MPrim KeygenDeployment
  KeygenWordRAMAdversary KeygenWordRAMBudget SampleNttDivergenceProb
)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (kemDeltaCorrect_one)
open Computational.Proofs.LibsignalCli.ProcessWellBehaved (cliProcessWellBehaved_of_elfCorrect)

/-! ## Kernel-checked zero-drift `↔` equivalences (Lemmas 1, 2, 3, and Main Theorems 2a & 2b) -/

/-- **Lemma 1 exact equivalence:** `(1c ∧ 1a ∧ 1b) ↔ PqxdhCorrectAndSecure`. -/
theorem pqxdh_readable_iff_clean :
    (PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable) ↔
      PqxdhCorrectAndSecure := by
  constructor
  · rintro ⟨hCorr, hKi, hAuth⟩
    exact ⟨hCorr, fun S => ⟨fun sc b res hWire A hReal => hKi S sc b res hWire A hReal,
                            fun sc b res hWire A hReal => hAuth S sc b res hWire A hReal⟩⟩
  · rintro ⟨hCorr, hSec⟩
    exact ⟨hCorr,
      fun S sc b res hWire A hReal => (hSec S).1 sc b res hWire A hReal,
      fun S sc b res hWire A hReal => (hSec S).2 sc b res hWire A hReal⟩

/-- **Lemma 2 exact equivalence:** `SessionSecureReadable ℓ ↔ SessionSecure ℓ`. -/
theorem session_readable_iff_clean {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureReadable (Pt := Pt) ℓ ↔ SessionSecure (Pt := Pt) ℓ := by
  constructor
  · intro h sc qp res A hQ hCoins hReal
    exact h sc qp res A hQ hCoins hReal
  · intro h sc qp res A hQ hCoins hReal
    exact h sc qp res A hQ hCoins hReal

/-- **Lemma 3 exact equivalence:** `(Lemma 3a ∧ Lemma 3b) ↔ ModelSecure` (using
`kemDeltaCorrect_one` in the backward direction to drop the unused `δ_kem` hypothesis from 3a). -/
theorem model_readable_iff_clean {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    (ModelSecureStandardModelReadable (Pt := Pt) S ℓ ∧
     ModelSecureRandomOracleReadable (Pt := Pt) S ℓ) ↔
      ModelSecure (Pt := Pt) S ℓ := by
  constructor
  · rintro ⟨hStd, hRo⟩ sc qp res A hBnd hCoins hReal
    refine ⟨?_, ?_⟩
    · have h1 := hStd (CompositionBaseScenario.ofScenario sc) qp res A hBnd hCoins hReal
      simpa [CompositionBaseScenario.ofScenario, CompositionBaseScenario.composedAdvantage,
        CompositionBaseScenario.primBundle, CompositionScenario.composedAdvantage,
        CompositionScenario.overhead, CompositionScenario.spqrKemFailTerm,
        CompositionScenario.primBundle, CompositionAdvice.default, ramLinkFactor,
        add_assoc] using h1
    · intro hWire ε_ro hRoSound
      have hRoSound' :
          CryptoVerification.E2E.Abstract.KeyIndRoSoundMPrimAt ℓ Pt S sc.primBundle res.w res.n
            (CryptoVerification.E2E.Abstract.modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n)
            (2 ^ 10 * res.advice + 2 ^ 28) (qp.b_ki S)
            (CryptoVerification.E2E.Abstract.modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs) ε_ro := by
        simpa [CompositionScenario.overhead, CompositionAdvice.default, ramLinkFactor] using hRoSound
      have h2 := hRo sc qp res hWire A hBnd hCoins hReal ε_ro hRoSound'
      simpa [CompositionScenario.composedAdvantage, CompositionScenario.overhead,
        CompositionScenario.spqrKemFailTerm, CompositionScenario.primBundle,
        CompositionAdvice.default, ramLinkFactor,
        CryptoVerification.E2E.Abstract.pqxdhKeyIndMPrimInSecBoundδ,
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ, add_assoc] using h2
  · intro h
    refine ⟨?_, ?_⟩
    · intro sc qp res A hBnd hCoins hReal
      let scFull : CompositionScenario Pt S ℓ :=
        { ptCodec := sc.ptCodec
          hSetup := sc.hSetup
          P := sc.P
          C := sc.C
          K := sc.K
          qep := sc.qep
          decT := sc.decT
          encT := sc.encT
          Dh := sc.Dh
          encPt := sc.encPt
          δ_kem := 1
          δ_dh := sc.δ_dh
          δ_spqr := sc.δ_spqr
          hWF := sc.hWF
          hSpqr := sc.hSpqr
          hKem := kemDeltaCorrect_one sc.P
          hGroupKem := sc.hGroupKem
          hSpqrKem := sc.hSpqrKem }
      have h1 := (h scFull qp res A hBnd hCoins hReal).standardModel
      simpa [scFull, CompositionScenario.composedAdvantage, CompositionScenario.overhead,
        CompositionScenario.spqrKemFailTerm, CompositionScenario.primBundle,
        CompositionBaseScenario.composedAdvantage, CompositionBaseScenario.primBundle,
        CompositionAdvice.default, ramLinkFactor, add_assoc] using h1
    · intro sc qp res hWire A hBnd hCoins hReal
      dsimp only
      intro ε_ro hRoSound
      have hRoSound' : (sc.overhead CompositionAdvice.default qp res).sharedRoSound ε_ro := by
        simpa [CompositionScenario.overhead, CompositionAdvice.default, ramLinkFactor] using hRoSound
      have h2 := (h sc qp res A hBnd hCoins hReal).underSharedRo hWire ε_ro hRoSound'
      simpa [CompositionScenario.composedAdvantage, CompositionScenario.overhead,
        CompositionScenario.spqrKemFailTerm, CompositionScenario.primBundle,
        CompositionAdvice.default, ramLinkFactor,
        CryptoVerification.E2E.Abstract.pqxdhKeyIndMPrimInSecBoundδ,
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ, add_assoc] using h2

/-- **Main Theorem exact equivalence:** `(CliSecureStandardModel bytes ∧ CliSecureRandomOracleHkdf bytes)`
holds if and only if `bytes` parses as an `ElfImage` satisfying `CliProcessWellBehaved elf` and
`CliKeygenRunnerSecure CliAdvice.default (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf))`. -/
theorem cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved (bytes : List (BitVec 8)) :
    (CliSecureStandardModel bytes ∧ CliSecureRandomOracleHkdf bytes) ↔
      (∃ elf, ElfImage.parse bytes = .ok elf ∧
        CliProcessWellBehaved elf ∧
        ∀ (S : Setup) (ℓ : ℕ),
          CliKeygenRunnerSecure CliAdvice.default (cliRun elf)
            (some (CliReachesSampleNttStuckKeygen elf)) S ℓ) := by
  constructor
  · rintro ⟨⟨elf₁, hParse₁, hWB₁, hStd⟩, ⟨elf₂, hParse₂, _, hRo⟩⟩
    have hElf : elf₁ = elf₂ := Except.ok.inj (hParse₁.symm.trans hParse₂)
    subst hElf
    refine ⟨elf₁, hParse₁, hWB₁, fun S ℓ sc qp res A hBnd hCoins hReal => ?_⟩
    let d : KeygenDeployment :=
      { setup := S
        hSetup := sc.hSetup
        msgLen := ℓ
        hMsgLen := sc.hℓ
        maxEpochs := sc.qep
        queries := qp }
    let budget : KeygenWordRAMBudget d := res
    let advW : KeygenWordRAMAdversary d budget :=
      { adv := A
        hQueryBounded := hBnd
        hWordRAM := hReal }
    refine ⟨?_, ?_⟩
    · have h1 := hStd d budget advW hCoins sc.hKemColl sc.ε sc.hGap sc.δ_spqr sc.hSpqrKem
      simpa [d, budget, advW, KeygenCliScenario.advantage, KeygenCliScenario.overhead,
        KeygenCliScenario.kemFailureTerms, KeygenCliScenario.excusedAbortTerm,
        KeygenCliScenario.δ_kem, CliAdvice.default, ramLinkFactor, CliAdvantage, AllSessionsBound,
        InSec_PQXDH_RealHKDF_MPrim, SampleNttDivergenceProb, KeygenDeployment.b_ki,
        add_assoc] using h1
    · intro hWire ε_ro hRoSound
      have hRoSound' :
          HkdfSharedRoSoundness_MPrim d budget.w budget.n
            (cliKeygenTimeKi d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart d.queries.qs
              budget.steps budget.n)
            (2 ^ 10 * budget.advice + 2 ^ 29)
            (cliKeygenAdvKMPrimCap d.setup d.msgLen d.maxEpochs d.queries.b d.queries.qStart
              d.queries.qs) ε_ro := by
        simpa [d, budget, KeygenCliScenario.overhead, CliAdvice.default, ramLinkFactor,
          HkdfSharedRoSoundness_MPrim, KeygenDeployment.b_ki] using hRoSound
      have h2 := hRo d budget hWire advW hCoins sc.hKemColl sc.ε sc.hGap sc.δ_spqr sc.hSpqrKem
        ε_ro hRoSound'
      simpa [d, budget, advW, KeygenCliScenario.advantage, KeygenCliScenario.overhead,
        KeygenCliScenario.kemFailureTerms, KeygenCliScenario.excusedAbortTerm,
        KeygenCliScenario.δ_kem, CliAdvice.default, ramLinkFactor,
        CryptoVerification.E2E.Abstract.pqxdhKeyIndMPrimInSecBoundδ,
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ, CliAdvantage,
        AllSessionsBound, InSec_XEdDSA_GapSig_MPrim, InSec_Kyber1024_KemShCr_MPrim,
        InSec_X25519_GapDH_MPrim, SampleNttDivergenceProb, KeygenDeployment.b_ki,
        add_assoc] using h2
  · rintro ⟨elf, hParse, hWB, hRun⟩
    refine ⟨⟨elf, hParse, hWB, ?_⟩, ⟨elf, hParse, hWB, ?_⟩⟩
    · intro d budget A hCoins hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem
      let sc : KeygenCliScenario d.setup d.msgLen :=
        d.toScenario hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem
      have h1 := (hRun d.setup d.msgLen sc d.queries budget A.adv A.hQueryBounded hCoins
        A.hWordRAM).standardModel
      simpa [sc, KeygenDeployment.toScenario, KeygenCliScenario.advantage,
        KeygenCliScenario.overhead, KeygenCliScenario.kemFailureTerms,
        KeygenCliScenario.excusedAbortTerm, KeygenCliScenario.δ_kem, CliAdvice.default,
        ramLinkFactor, CliAdvantage, AllSessionsBound, InSec_PQXDH_RealHKDF_MPrim,
        SampleNttDivergenceProb, KeygenDeployment.b_ki, add_assoc] using h1
    · intro d budget hWire A hCoins hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem
      dsimp only
      intro ε_ro hRoSound
      let sc : KeygenCliScenario d.setup d.msgLen :=
        d.toScenario hKemColl ε_kyber hKyberNoise δ_spqr hSpqrKem
      have hRoSound' : (sc.overhead CliAdvice.default d.queries budget).sharedRoSound ε_ro := by
        simpa [sc, KeygenDeployment.toScenario, KeygenCliScenario.overhead, CliAdvice.default,
          ramLinkFactor, HkdfSharedRoSoundness_MPrim, KeygenDeployment.b_ki] using hRoSound
      have h2 := (hRun d.setup d.msgLen sc d.queries budget A.adv A.hQueryBounded hCoins
        A.hWordRAM).underSharedRo hWire ε_ro hRoSound'
      simpa [sc, KeygenDeployment.toScenario, KeygenCliScenario.advantage,
        KeygenCliScenario.overhead, KeygenCliScenario.kemFailureTerms,
        KeygenCliScenario.excusedAbortTerm, KeygenCliScenario.δ_kem, CliAdvice.default,
        ramLinkFactor, CryptoVerification.E2E.Abstract.pqxdhKeyIndMPrimInSecBoundδ,
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ, CliAdvantage,
        AllSessionsBound, InSec_XEdDSA_GapSig_MPrim, InSec_Kyber1024_KemShCr_MPrim,
        InSec_X25519_GapDH_MPrim, SampleNttDivergenceProb, KeygenDeployment.b_ki,
        add_assoc] using h2

/-- Derive **Theorem 2a (`CliSecureStandardModel`)** from whole-binary correctness
`CliPqxdhBinaryCorrect bytes` and clean security `CliBinaryKeygenSecure bytes`. -/
theorem cli_secure_standard_model_of_correct_and_secure {bytes : List (BitVec 8)}
    (hCorr : CliPqxdhBinaryCorrect bytes) (hSec : CliBinaryKeygenSecure bytes) :
    CliSecureStandardModel bytes := by
  rcases hCorr with ⟨elf₁, hParse₁, hElfCorr⟩
  rcases hSec with ⟨elf₂, hParse₂, hRun⟩
  have hElf : elf₁ = elf₂ := Except.ok.inj (hParse₁.symm.trans hParse₂)
  subst hElf
  exact ((cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved bytes).mpr
    ⟨elf₁, hParse₁, cliProcessWellBehaved_of_elfCorrect hElfCorr, hRun⟩).1

/-- Derive **Theorem 2b (`CliSecureRandomOracleHkdf`)** from whole-binary correctness
`CliPqxdhBinaryCorrect bytes` and clean security `CliBinaryKeygenSecure bytes`. -/
theorem cli_secure_random_oracle_hkdf_of_correct_and_secure {bytes : List (BitVec 8)}
    (hCorr : CliPqxdhBinaryCorrect bytes) (hSec : CliBinaryKeygenSecure bytes) :
    CliSecureRandomOracleHkdf bytes := by
  rcases hCorr with ⟨elf₁, hParse₁, hElfCorr⟩
  rcases hSec with ⟨elf₂, hParse₂, hRun⟩
  have hElf : elf₁ = elf₂ := Except.ok.inj (hParse₁.symm.trans hParse₂)
  subst hElf
  exact ((cliSecure_std_and_ro_iff_keygenSecure_and_wellBehaved bytes).mpr
    ⟨elf₁, hParse₁, cliProcessWellBehaved_of_elfCorrect hElfCorr, hRun⟩).2

end Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs
