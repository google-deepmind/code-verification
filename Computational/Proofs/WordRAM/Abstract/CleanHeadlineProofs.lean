/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.Composition.ReadableHeadline
import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineEquiv
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ConcreteProfilesPreKeygen
public import Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.ReadableHeadline
public import Computational.Specifications.Session.HeadlineClean
public import Computational.Specifications.Session.ReadableHeadline
import Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen
import Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound
import Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs
import Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed
import Computational.Proofs.WordRAM.Session.SessionHeadlineClosed

/-!
# Unconditionally Proved Clean Headlines and Concrete `(t, ε) → (t', ε')` Corollaries

**Checked by Lean.** Untrusted proof-side companion (`Computational/Proofs/`, zero `sorry`,
strictly standard Lean kernel foundations `propext`, `Classical.choice`, `Quot.sound`, zero
`native_decide`, strictly disjoint from `CliElfLib`). Wires the four unconditional closed
Word-RAM proofs (`PqxdhHeadlineClosed`, `SessionHeadlineClosed`, `ModelHeadlineClosed`,
`CliHeadlineClosed`) through the kernel-checked `old ↔ new` equivalences of
`Computational/Specifications/**/HeadlineClean.lean` and the concrete combinators of
`Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`.

## Contents

1. **Section 1 — Unconditionally Proved Clean Headlines (Lemmas 1–3 & Binary Main Theorems):**
   `pqxdh_keyInd_secure_clean`, `pqxdh_auth1Key_secure_clean`, `pqxdh_correct_and_secure_clean`,
   `session_secure_clean`, `model_secure_clean`, `cli_binary_correct_and_secure_clean`,
   `cli_binary_correct_and_secure_any_kem_clean`, and `cli_binary_keygen_secure_clean`.
2. **Section 2 — Unconditionally Proved General `(t, ε) → (t', ε')` & Contrapositive Refutation:**
   discharges the security premise of `ConcreteProfiles.lean` across Lemma 1a (`KeyInd`),
   pre-`keygen` Main CLI Clauses 1 & 2, and `keygen`-backed Main CLI Clauses 1 & 2, so callers
   supply only concrete primitive `(t_i, ε_i)` hardness assumptions.
3. **Section 3 — Concrete Numerical Showcase Corollaries (Zero Symbolic Budget Plumbing):**
   explicit power-of-2 security bounds and contrapositive attack-refutation corollaries at
   `smallSetup` (`w = 64`, target `1 / 2 ^ 60` for Lemma 1a and `1 / 2 ^ 40` for pre-`keygen` CLI
   Clause 1), `keygenSmallSetup` (`w = 64`, `SetupMatchesKeygen`, target `1 / 2 ^ 40` for
   `keygen`-backed CLI Clause 1), and `moderateTeamSetup` (`w = 96`, target `1 / 2 ^ 64` for
   Lemma 1a).

## Canonical Switchover Status

Promoted onto `main`: `Computational/Theorems/Lemmas.lean` (Lemmas 1–3) and
`Computational/Theorems/Main.lean` (`keygen`-backed Main CLI theorem `CliBinaryKeygenSecure` +
4 `keygen`-backed concrete `(t, ε) → (t', ε')` / refutation corollaries via `CliElfLib`) directly
state these clean modular headlines, backed by the 23 kernel-checked `old ↔ new` equivalences in
`Computational/Proofs/IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs

open scoped BigOperators ENNReal
open Arm64.Process (ElfImage)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK linkOverhead ramQueryIOK ramTime ramTime0
  ramTimeK ramWireMax)
open _root_.MainSecurity.Complexity (AdmissibleBudget CliAdvice PqxdhAdvice ramWidthOK_iff_lt_pow)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup activeDhCount activeIdCount
  activeOpkCount activeSendCount activeSendOpkCount activeSpkCount authMaxWireLen keyIndSpec
  pqxdhKeyIndBoundActive)
open _root_.SignalPqxdh.Security (kemDecapsFailureTermActive pqxdhKeyIndAdvantageBoundActiveδ
  stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAuth1KeySecure PqxdhCorrectAndSecure
  PqxdhKeyIndSecure PqxdhScenario pqxdhAddrBudget pqxdhAuth1KeySecure_iff_abstract
  pqxdhCorrectAndSecure_iff_abstract pqxdhKeyIndMachineReq pqxdhKeyIndOverhead
  pqxdhKeyIndSecure_iff_abstract)
open _root_.SignalPqxdh.Security.Readable (PqxdhAuthReadable PqxdhCorrectReadable
  PqxdhKeyIndReadable)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen cliRun)
open CryptoVerification.E2E (CliGameAdversary CliHonestSendCoins cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhCliGA BhKeygenCliGA CliScenario KemChoice
  KeygenCliScenario ModelSecure MultiSessionQueryProfile SessionSecure keygenModelPrimsBundle
  modelSecure_iff_abstract sessionSecure_iff_abstract)
open CryptoVerification.E2E.Readable (ModelSecureRandomOracleReadable
  ModelSecureStandardModelReadable SessionSecureReadable)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecure
  CliBinaryCorrectAndSecureAnyKem CliBinaryKeygenSecure
  cliBinaryCorrectAndSecureAnyKem_iff_abstract cliBinaryCorrectAndSecure_iff_abstract
  cliBinaryKeygenSecure_iff_abstract)
open CryptoVerification.LibsignalCli.Concrete (CliBinaryAttackBreaksClause1
  CliBinaryAttackBreaksClause2 CliBinaryConcreteSecureClause1 CliBinaryConcreteSecureClause2
  PqxdhMPrimConcreteAssumptions SessionMPrimConcreteAssumptions keyIndRealMPrimClaim)
open Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs (PqxdhConcreteAssumptions
  cliBinaryKeygen_attack_breaks_clause1 cliBinaryKeygen_attack_breaks_clause2
  cliBinaryKeygen_concrete_secure_clause1 cliBinaryKeygen_concrete_secure_clause2
  cliKeygen_attack_breaks_clause2_or_roSound cliScenario_machineReq_eq
  cli_attack_breaks_clause1 cli_attack_breaks_clause2 cli_attack_breaks_clause2_or_roSound
  cli_concrete_secure_clause1 cli_concrete_secure_clause2 keygenCliScenario_machineReq_eq
  keygenSmallCliBudget64 keygenSmallSetup moderateTeamQueryProfile moderateTeamSetup
  pqxdhAddrBudget_le_unsplit pqxdhKeyInd_attack_breaks_assumption pqxdhKeyInd_concrete_secure
  ramWidthOK_mono_steps smallCliBudget64 smallQueryProfile smallSetup)
open Computational.Proofs.LibsignalCli.Keygen.AbstractBridgeKeygen
  (cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FlatBound (cliKeygenAbstractLinks_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqxdhHeadlineClosed
  (pqxdhAuth1KeyAbstractδ_closed pqxdhCorrectAndSecureAbstractδ_closed
   pqxdhKeyIndAbstractδ_closed)
open Computational.Proofs.WordRAM.Session.SessionHeadlineClosed (sessionSecureAbstract_closed)
open Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed
  (modelSecureAbstract_closed)
open Computational.Proofs.WordRAM.Form1.Cli.CliHeadlineClosed
  (cliPqxdhBinaryCorrectAndSecureAbstract_closed
   cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_closed)

/-! ## §1. Unconditionally Proved Clean Headlines (Lemmas 1–3 & Binary Main Theorem) -/

/-- **Unconditional Clean Lemma 1a (`PqxdhKeyIndSecure S`)** at `PqxdhAdvice.default.keyInd = 2 ^ 27`
(`16 MiB`), wired from `PqxdhHeadlineClosed.pqxdhKeyIndAbstractδ_closed`. -/
theorem pqxdh_keyInd_secure_clean (S : Setup) : PqxdhKeyIndSecure S :=
  (pqxdhKeyIndSecure_iff_abstract S).mpr (pqxdhKeyIndAbstractδ_closed S)

/-- **Unconditional Clean Lemma 1b (`PqxdhAuth1KeySecure S`)** at `PqxdhAdvice.default.auth = 2 ^ 30`
(`128 MiB`), wired from `PqxdhHeadlineClosed.pqxdhAuth1KeyAbstractδ_closed`. -/
theorem pqxdh_auth1Key_secure_clean (S : Setup) : PqxdhAuth1KeySecure S :=
  (pqxdhAuth1KeySecure_iff_abstract S).mpr (pqxdhAuth1KeyAbstractδ_closed S)

/-- **Unconditional Clean Lemma 1 (`PqxdhCorrectAndSecure`)** at `PqxdhAdvice.default`, wired from
`PqxdhHeadlineClosed.pqxdhCorrectAndSecureAbstractδ_closed`. -/
theorem pqxdh_correct_and_secure_clean : PqxdhCorrectAndSecure :=
  pqxdhCorrectAndSecure_iff_abstract.mpr pqxdhCorrectAndSecureAbstractδ_closed

/-- **Unconditional Clean Lemma 2 (`SessionSecure ℓ`)** at `SessionAdvice.default = 2 ^ 33`
(`1 GiB`), wired from `SessionHeadlineClosed.sessionSecureAbstract_closed`. -/
theorem session_secure_clean {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecure (Pt := Pt) ℓ :=
  (sessionSecure_iff_abstract (Pt := Pt) ℓ).mpr (sessionSecureAbstract_closed ℓ)

/-- **Unconditional Clean Lemma 3 (`ModelSecure S ℓ`)** at `CompositionAdvice.default`
(`2 ^ 28`, `2 ^ 31`, `2 ^ 33`), wired from `ModelHeadlineClosed.modelSecureAbstract_closed`. -/
theorem model_secure_clean {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecure (Pt := Pt) S ℓ :=
  (modelSecure_iff_abstract (Pt := Pt) S ℓ).mpr (modelSecureAbstract_closed S ℓ)

/-- **Unconditional Clean Main CLI Binary Theorem (`CliBinaryCorrectAndSecure bytes`)** at
`CliAdvice.default` (`2 ^ 29`, `2 ^ 31`, `2 ^ 33`) for any AArch64 ELF binary satisfying Lemma 4
(`CliPqxdhBinaryCorrect bytes`), wired from `CliHeadlineClosed`. -/
theorem cli_binary_correct_and_secure_clean {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryCorrectAndSecure bytes :=
  (cliBinaryCorrectAndSecure_iff_abstract bytes).mpr
    (cliPqxdhBinaryCorrectAndSecureAbstract_closed hL4)

/-- **Unconditional Clean KEM-Generic Main CLI Binary Theorem
(`CliBinaryCorrectAndSecureAnyKem bytes`)** at `CliAdvice.default` for any AArch64 ELF binary
satisfying Lemma 4 (`CliPqxdhBinaryCorrect bytes`), wired from `CliHeadlineClosed`. -/
theorem cli_binary_correct_and_secure_any_kem_clean {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryCorrectAndSecureAnyKem bytes :=
  (cliBinaryCorrectAndSecureAnyKem_iff_abstract bytes).mpr
    (cliPqxdhBinaryCorrectAndSecureAnyKemAbstract_closed hL4)

/-- **Unconditional Clean `keygen`-Backed Main CLI Binary Theorem (`CliBinaryKeygenSecure bytes`)**
at `CliAdvice.default` (`2 ^ 29`, `2 ^ 31`, `2 ^ 33`) for any AArch64 ELF binary satisfying
Lemma 4 (`CliPqxdhBinaryCorrect bytes`), wired from `AbstractBridgeKeygen` + `Hop1FlatBound`. -/
theorem cli_binary_keygen_secure_clean {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryKeygenSecure bytes :=
  (cliBinaryKeygenSecure_iff_abstract bytes).mpr
    (cliPqxdhBinarySecureWithKeygenAbstract_of_cliLink hL4 cliKeygenAbstractLinks_closed)

/-! ## §2. Unconditionally Proved General `(t, ε) → (t', ε')` & Contrapositive Refutations -/

/-- **Unconditional Lemma 1a forward concrete `(t, ε) → (t', ε')` theorem:**
supplying only concrete primitive hardness for `GapSig`, `KemShCr`, and `GapDh` at
`PqxdhAdvice.default.keyInd` (`2 ^ 27`), every admissible Word-RAM adversary `A` achieves
`sc.keyIndRoAdvantage A.1 ≤ epsTarget`. -/
theorem pqxdh_keyInd_concrete_secure_proved {S : Setup}
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc b res (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd S b res))
    (hBudget : assump.totalBound sc b ≤ epsTarget) :
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
      sc.keyIndRoAdvantage A.1 ≤ epsTarget :=
  pqxdhKeyInd_concrete_secure (pqxdh_keyInd_secure_clean S) sc b res hWire assump hHolds hBudget

/-- **Unconditional Lemma 1a contrapositive refutation theorem:**
any admissible Word-RAM adversary `A` achieving `epsTarget < sc.keyIndRoAdvantage A.1` (for any
`epsTarget` dominating `assump.totalBound sc b`) witnesses an explicit admissible Word-RAM
adversary breaking `GapSig`, `KemShCr`, or `GapDh` beyond its stated concrete bound. -/
theorem pqxdh_keyInd_attack_breaks_assumption_proved {S : Setup}
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc b ≤ epsTarget)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hRAM : res.Realizes (keyIndSpec S) res.n b.q_total A.1.run)
    (hAttack : epsTarget < sc.keyIndRoAdvantage A.1) :
    assump.AnyBroken sc b res (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd S b res) :=
  pqxdhKeyInd_attack_breaks_assumption (pqxdh_keyInd_secure_clean S) sc b res hWire assump
    hBudget A hRAM hAttack

/-- **Unconditional Main CLI Clause 1 (standard model) forward concrete `(t, ε) → (t', ε')`
theorem** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes` (zero ROM heuristic). -/
theorem cli_binary_concrete_secure_clause1_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        ∀ (epsKeyIndReal epsTarget : ℝ≥0∞) (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          (keyIndRealMPrimClaim ℓ X25519Pt S (KemChoice.kyber1024.modelPrimsBundle ℓ) res.w res.n
            ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds →
          sessAssump.Holds sc qp res.w ov →
          2 * epsKeyIndReal +
            (sessAssump.boundSum sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
            epsTarget →
          sc.advantage (cliRun elf) A ≤ epsTarget := by
  rcases cli_binary_correct_and_secure_clean hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun S ℓ sc qp res A hBnd hHC hRAM epsKi epsT sessA hKi hS hBud =>
      cli_concrete_secure_clause1 (hSec S ℓ) sc qp res A hBnd hHC hRAM sessA hKi hS hBud⟩

/-- **Unconditional Main CLI Clause 1 (standard model) contrapositive refutation theorem** for any
ELF binary satisfying `CliPqxdhBinaryCorrect bytes` (zero ROM caveat). -/
theorem cli_binary_attack_breaks_clause1_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        ∀ (epsKeyIndReal epsTarget : ℝ≥0∞) (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          2 * epsKeyIndReal +
            (sessAssump.boundSum sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
            epsTarget →
          epsTarget < sc.advantage (cliRun elf) A →
          (keyIndRealMPrimClaim ℓ X25519Pt S (KemChoice.kyber1024.modelPrimsBundle ℓ) res.w res.n
            ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
          sessAssump.AnyBroken sc qp res.w ov := by
  rcases cli_binary_correct_and_secure_clean hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun S ℓ sc qp res A hBnd hHC hRAM epsKi epsT sessA hBud hAtk =>
      cli_attack_breaks_clause1 (hSec S ℓ) sc qp res A hBnd hHC hRAM sessA hBud hAtk⟩

/-- **Unconditional Main CLI Clause 2 (shared lazy RO, `DEV-CLI16`) forward concrete
`(t, ε) → (t', ε')` theorem** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_concrete_secure_clause2_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (_hWire : res.n ≤ ramWireMax)
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        ∀ (ε_ro epsTarget : ℝ≥0∞)
          (pqAssump : PqxdhMPrimConcreteAssumptions)
          (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          ov.sharedRoSound ε_ro →
          pqAssump.Holds (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov →
          sessAssump.Holds sc qp res.w ov →
          2 * (pqAssump.totalBound sc qp + ε_ro) +
            (sessAssump.boundSum sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
            epsTarget →
          sc.advantage (cliRun elf) A ≤ epsTarget := by
  rcases cli_binary_correct_and_secure_clean hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hRo hPq hS hBud =>
      cli_concrete_secure_clause2 (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA sessA hRo hPq hS
        hBud⟩

/-- **Unconditional Main CLI Clause 2 contrapositive refutation theorem (given `sharedRoSound`)**
for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_attack_breaks_clause2_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (_hWire : res.n ≤ ramWireMax)
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        ∀ (ε_ro epsTarget : ℝ≥0∞)
          (pqAssump : PqxdhMPrimConcreteAssumptions)
          (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          ov.sharedRoSound ε_ro →
          2 * (pqAssump.totalBound sc qp + ε_ro) +
            (sessAssump.boundSum sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
            epsTarget →
          epsTarget < sc.advantage (cliRun elf) A →
          pqAssump.AnyBroken (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov ∨
            sessAssump.AnyBroken sc qp res.w ov := by
  rcases cli_binary_correct_and_secure_clean hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hRo hBud hAtk =>
      cli_attack_breaks_clause2 (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA sessA hRo hBud hAtk⟩

/-- **Unconditional Main CLI Clause 2 contrapositive refutation theorem (with explicit
`¬ ov.sharedRoSound ε_ro` disjunct)** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`:
any admissible Word-RAM CLI attack strictly beating `epsTarget` refutes either the `DEV-CLI16`
shared-RO soundness claim `ov.sharedRoSound ε_ro`, one of the 3 PQXDH `MPrim` primitives, or one of
the `qStart` session primitives. -/
theorem cli_binary_attack_breaks_clause2_or_roSound_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (_hWire : res.n ≤ ramWireMax)
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        ∀ (ε_ro epsTarget : ℝ≥0∞)
          (pqAssump : PqxdhMPrimConcreteAssumptions)
          (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          2 * (pqAssump.totalBound sc qp + ε_ro) +
            (sessAssump.boundSum sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤
            epsTarget →
          epsTarget < sc.advantage (cliRun elf) A →
          ¬ ov.sharedRoSound ε_ro ∨
            pqAssump.AnyBroken (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov ∨
            sessAssump.AnyBroken sc qp res.w ov := by
  rcases cli_binary_correct_and_secure_clean hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hBud hAtk =>
      cli_attack_breaks_clause2_or_roSound (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA sessA
        hBud hAtk⟩

/-- **Unconditional `keygen`-backed Main CLI Clause 1 (standard model) forward concrete
`(t, ε) → (t', ε')` theorem** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_keygen_concrete_secure_clause1_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryConcreteSecureClause1 bytes :=
  cliBinaryKeygen_concrete_secure_clause1 (cli_binary_keygen_secure_clean hL4)

/-- **Unconditional `keygen`-backed Main CLI Clause 1 (standard model) contrapositive refutation
theorem** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_keygen_attack_breaks_clause1_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryAttackBreaksClause1 bytes :=
  cliBinaryKeygen_attack_breaks_clause1 (cli_binary_keygen_secure_clean hL4)

/-- **Unconditional `keygen`-backed Main CLI Clause 2 (shared lazy RO, `DEV-CLI16`) forward
concrete `(t, ε) → (t', ε')` theorem** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_keygen_concrete_secure_clause2_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryConcreteSecureClause2 bytes :=
  cliBinaryKeygen_concrete_secure_clause2 (cli_binary_keygen_secure_clean hL4)

/-- **Unconditional `keygen`-backed Main CLI Clause 2 contrapositive refutation theorem (given
`sharedRoSound`)** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_keygen_attack_breaks_clause2_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    CliBinaryAttackBreaksClause2 bytes :=
  cliBinaryKeygen_attack_breaks_clause2 (cli_binary_keygen_secure_clean hL4)

/-- **Unconditional `keygen`-backed Main CLI Clause 2 contrapositive refutation theorem (with
explicit `¬ ov.sharedRoSound ε_ro` disjunct)** for any ELF binary satisfying
`CliPqxdhBinaryCorrect bytes`. -/
theorem cli_binary_keygen_attack_breaks_clause2_or_roSound_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      ∀ (S : Setup) (ℓ : ℕ)
        (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (_hWire : res.n ≤ ramWireMax)
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsKeygenCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
          (cliGameAdversaryReassoc A) →
        ∀ (ε_ro epsTarget : ℝ≥0∞)
          (pqAssump : PqxdhMPrimConcreteAssumptions)
          (sessAssump : SessionMPrimConcreteAssumptions),
          let ov := sc.overhead CliAdvice.default qp res
          2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
            (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
            epsTarget →
          epsTarget < sc.advantage (cliRun elf) A →
          ¬ ov.sharedRoSound ε_ro ∨
            pqAssump.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
            sessAssump.AnyBrokenKeygen sc qp res.w ov := by
  rcases cli_binary_keygen_secure_clean hL4 with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hBud hAtk =>
      cliKeygen_attack_breaks_clause2_or_roSound (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA
        sessA hBud hAtk⟩

/-! ## §3. Concrete Numerical Showcase Corollaries (Zero Symbolic Budget Plumbing) -/

theorem ennreal_nat_mul_one_div_pow_le {c k m : ℕ}
    (hmk : m ≤ k) (hc : c ≤ 2 ^ (k - m)) :
    (c : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ k) ≤ 1 / (2 : ℝ≥0∞) ^ m := by
  have hpow : (2 : ℝ≥0∞) ^ k = (2 : ℝ≥0∞) ^ (k - m) * (2 : ℝ≥0∞) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmk]
  have hc' : (c : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (k - m) := by exact_mod_cast hc
  have hne0 : (2 : ℝ≥0∞) ^ (k - m) ≠ 0 := by positivity
  have hneTop : (2 : ℝ≥0∞) ^ (k - m) ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  calc
    (c : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ k)
        ≤ (2 : ℝ≥0∞) ^ (k - m) * (1 / (2 : ℝ≥0∞) ^ k) := by gcongr
    _ = (2 : ℝ≥0∞) ^ (k - m) / ((2 : ℝ≥0∞) ^ (k - m) * (2 : ℝ≥0∞) ^ m) := by
      rw [mul_one_div, hpow]
    _ = 1 / (2 : ℝ≥0∞) ^ m := by
      simpa using ENNReal.mul_div_mul_left (1 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ m) hne0 hneTop

theorem ennreal_nat_div_pow_le {c k m : ℕ}
    (hmk : m ≤ k) (hc : c ≤ 2 ^ (k - m)) :
    (c : ℝ≥0∞) / (2 : ℝ≥0∞) ^ k ≤ 1 / (2 : ℝ≥0∞) ^ m := by
  rw [← mul_one_div]
  exact ennreal_nat_mul_one_div_pow_le hmk hc

theorem ennreal_sum6_le_pow_div {a b c d e f : ℝ≥0∞} {k : ℕ}
    (ha : a ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3)) (hb : b ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3))
    (hc : c ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3)) (hd : d ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3))
    (he : e ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3)) (hf : f ≤ 1 / (2 : ℝ≥0∞) ^ (k + 3)) :
    a + b + c + d + e + f ≤ 1 / (2 : ℝ≥0∞) ^ k := by
  have h6 :
      (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) +
        (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) +
        (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) =
        (6 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ (k + 3)) := by
    have hx : ∀ x : ℝ≥0∞, x + x + x + x + x + x = (6 : ℝ≥0∞) * x := fun x => by
      have h6eq : (6 : ℝ≥0∞) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
      rw [h6eq]
      simp only [add_mul, one_mul]
    exact hx _
  calc
    a + b + c + d + e + f
        ≤ (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) +
          (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) +
          (1 / (2 : ℝ≥0∞) ^ (k + 3)) + (1 / (2 : ℝ≥0∞) ^ (k + 3)) := by gcongr
    _ = (6 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ (k + 3)) := h6
    _ ≤ 1 / (2 : ℝ≥0∞) ^ k := by
      simpa using ennreal_nat_mul_one_div_pow_le (c := 6) (k := k + 3) (m := k)
        (by omega) (by norm_num)

/-! ### 3.1. Concrete `w = 64` Small PQXDH `KeyInd` Showcase (`target = 1 / 2 ^ 60`) -/

/-- Transdichotomous addressability witness for Lemma 1a (`KeyInd`) at `smallSetup` (`w = 64`). -/
theorem smallPqxdh_widthOK64 :
    RAMWidthOK 64
      (16 * pqxdhAddrBudget smallSetup smallQueryProfile.b (2 ^ 20) (2 ^ 16 + 2 ^ 18))
      (2 ^ 16 + 2 ^ 18) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (pqxdhAddrBudget_le_unsplit smallSetup smallQueryProfile.b
      (2 ^ 20) (2 ^ 16 + 2 ^ 18))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog22 : Nat.log 2 22 = 4 := by decide
  have hLog24 : Nat.log 2 24 = 4 := by decide
  dsimp only [stepCostBudgetRAM, ramTime, ramTimeK, ramQueryIOK, ramTime0,
    linkOverhead, smallSetup, smallQueryProfile, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh, authMaxWireLen]
  norm_num [hLog22, hLog24]

/-- Concrete `w = 64` Word-RAM budget for Lemma 1a (`KeyInd`) at `smallSetup` and
`smallQueryProfile.b` (`n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`). -/
@[expose] def smallPqxdhBudget64 :
    AdmissibleBudget (pqxdhKeyIndMachineReq smallSetup smallQueryProfile.b) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := smallPqxdh_widthOK64
  hAdviceFits := by
    dsimp [Fits, pqxdhKeyIndMachineReq]
    norm_num

/-- Concrete `(2 ^ -64, 2 ^ -64, 2 ^ -64)` primitive hardness thresholds for Lemma 1a at
`smallSetup` (`w = 64`). -/
@[expose] noncomputable def smallPqxdhAssumptions64 : PqxdhConcreteAssumptions where
  epsSig := 1 / (2 : ℝ≥0∞) ^ 64
  epsKemShCr := 1 / (2 : ℝ≥0∞) ^ 64
  epsGapDh := 1 / (2 : ℝ≥0∞) ^ 64

private theorem smallPqxdh_totalBound_le {sc : PqxdhScenario smallSetup}
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110) :
    smallPqxdhAssumptions64.totalBound sc smallQueryProfile.b ≤ 1 / (2 : ℝ≥0∞) ^ 60 := by
  have hId : activeIdCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  have hSpk : activeSpkCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  have hOpk : activeOpkCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  have hSend : activeSendCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  have hSendOpk : activeSendOpkCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  have hDh : activeDhCount smallSetup smallQueryProfile.b.q_on = 1 := by decide
  dsimp only [PqxdhConcreteAssumptions.totalBound, smallPqxdhAssumptions64,
    pqxdhKeyIndAdvantageBoundActiveδ, pqxdhKeyIndBoundActive, kemDecapsFailureTermActive]
  rw [hId, hSpk, hOpk, hSend, hSendOpk, hDh]
  have hZero : 1 * (1 - 1) + 1 * (1 - 1) = 0 := by decide
  have hZero2 : 1 * (1 - 1) = 0 := by decide
  rw [hZero, hZero2]
  have hDhCoef :
      (2 : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞)) +
        ((1 : ℕ) : ℝ≥0∞) * ((1 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) * ((1 : ℕ) : ℝ≥0∞)) =
        (8 : ℝ≥0∞) := by norm_num
  have h10 :
      (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 + (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 +
        (8 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) =
        (10 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h10eq : (10 : ℝ≥0∞) = 1 + 1 + 8 := by norm_num
    rw [h10eq]
    simp only [add_mul, one_mul]
  have hKem1 : sc.δ_kem ≤ (1 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    rw [one_mul]
    calc
      sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110 := hδ
      _ ≤ 1 / (2 : ℝ≥0∞) ^ 64 := by
        simpa using ennreal_nat_mul_one_div_pow_le (c := 1) (k := 110) (m := 64) (by omega)
          (by norm_num)
  rw [hDhCoef]
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, ENNReal.zero_div, add_zero]
  calc
    1 / (2 : ℝ≥0∞) ^ 64 + 1 / (2 : ℝ≥0∞) ^ 64 + 8 * (1 / (2 : ℝ≥0∞) ^ 64) + sc.δ_kem
        = (10 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) + sc.δ_kem := by rw [h10]
    _ ≤ (10 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) + (1 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by gcongr
    _ = (11 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
      rw [← add_mul]
      norm_num
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 60 :=
      ennreal_nat_mul_one_div_pow_le (c := 11) (k := 64) (m := 60) (by omega) (by norm_num)

/-- **Concrete `w = 64` PQXDH `KeyInd` numerical security theorem:**
at `smallSetup` (`w = 64, n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20, q_ro = 1, q_total = 2, q_on = 1`),
if `GapSig`, `KemShCr`, and `GapDh` each have insecurity `≤ 1 / 2 ^ 64` at the derived reduction
budget and `sc.δ_kem ≤ 1 / 2 ^ 110`, then every admissible Word-RAM adversary `A` achieves
`sc.keyIndRoAdvantage A.1 ≤ 1 / 2 ^ 60`. -/
theorem pqxdh_small64_concrete_secure_proved
    (sc : PqxdhScenario smallSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (hHolds :
      smallPqxdhAssumptions64.Holds sc smallQueryProfile.b smallPqxdhBudget64
        (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd smallSetup smallQueryProfile.b
          smallPqxdhBudget64)) :
    ∀ (A : BoundedAdv (KeyIndAdversary smallSetup) smallQueryProfile.b),
      smallPqxdhBudget64.Realizes (keyIndSpec smallSetup) smallPqxdhBudget64.n
        smallQueryProfile.b.q_total A.1.run →
      sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 60 :=
  pqxdh_keyInd_concrete_secure_proved sc smallQueryProfile.b smallPqxdhBudget64
    (by dsimp [smallPqxdhBudget64, ramWireMax]; decide)
    smallPqxdhAssumptions64 hHolds (smallPqxdh_totalBound_le hδ)

/-- **Concrete `w = 64` PQXDH `KeyInd` contrapositive disproof corollary:**
any admissible Word-RAM adversary `A` within `smallPqxdhBudget64` achieving advantage
`> 1 / 2 ^ 60` (for any scenario with `sc.δ_kem ≤ 1 / 2 ^ 110`) yields an explicit admissible
Word-RAM adversary breaking `GapSig`, `KemShCr`, or `GapDh` strictly beyond `1 / 2 ^ 64`. -/
theorem pqxdh_small64_attack_refutes_hardness
    (sc : PqxdhScenario smallSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (A : BoundedAdv (KeyIndAdversary smallSetup) smallQueryProfile.b)
    (hRAM :
      smallPqxdhBudget64.Realizes (keyIndSpec smallSetup) smallPqxdhBudget64.n
        smallQueryProfile.b.q_total A.1.run)
    (hAttack : 1 / (2 : ℝ≥0∞) ^ 60 < sc.keyIndRoAdvantage A.1) :
    smallPqxdhAssumptions64.AnyBroken sc smallQueryProfile.b smallPqxdhBudget64
      (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd smallSetup smallQueryProfile.b
        smallPqxdhBudget64) :=
  pqxdh_keyInd_attack_breaks_assumption_proved sc smallQueryProfile.b smallPqxdhBudget64
    (by dsimp [smallPqxdhBudget64, ramWireMax]; decide)
    smallPqxdhAssumptions64 (smallPqxdh_totalBound_le hδ) A hRAM hAttack

/-! ### 3.2. Concrete `w = 96` Moderate-Team PQXDH `KeyInd` Showcase (`target = 1 / 2 ^ 64`) -/

/-- Transdichotomous addressability witness for Lemma 1a (`KeyInd`) at `moderateTeamSetup`
(`w = 96`). -/
theorem moderateTeamPqxdh_widthOK96 :
    RAMWidthOK 96
      (16 * pqxdhAddrBudget moderateTeamSetup moderateTeamQueryProfile.b
        (2 ^ 40) (2 ^ 16 + 2 ^ 18))
      (2 ^ 16 + 2 ^ 18) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (pqxdhAddrBudget_le_unsplit moderateTeamSetup moderateTeamQueryProfile.b
      (2 ^ 40) (2 ^ 16 + 2 ^ 18))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog58368 : Nat.log 2 58368 = 15 := by decide
  have hLog69632 : Nat.log 2 69632 = 16 := by decide
  dsimp only [stepCostBudgetRAM, ramTime, ramTimeK, ramQueryIOK, ramTime0,
    linkOverhead, moderateTeamSetup, moderateTeamQueryProfile, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh, authMaxWireLen]
  norm_num [hLog58368, hLog69632]

/-- Concrete `w = 96` Word-RAM budget for Lemma 1a (`KeyInd`) at `moderateTeamSetup`
(`1024` principals, `q_ro = 2 ^ 10, q_total = 2 ^ 10, q_on = 2 ^ 8, n = 2 ^ 16, T_A = 2 ^ 40,
D_A = 2 ^ 32`). -/
@[expose] def moderateTeamPqxdhBudget96 :
    AdmissibleBudget (pqxdhKeyIndMachineReq moderateTeamSetup moderateTeamQueryProfile.b) where
  w := 96
  n := 2 ^ 16
  steps := 2 ^ 40
  advice := 2 ^ 32
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := moderateTeamPqxdh_widthOK96
  hAdviceFits := by
    dsimp [Fits, pqxdhKeyIndMachineReq]
    norm_num

/-- Concrete `(2 ^ -96, 2 ^ -96, 2 ^ -96)` primitive hardness thresholds for Lemma 1a at
`moderateTeamSetup` (`w = 96`). -/
@[expose] noncomputable def moderateTeamPqxdhAssumptions96 : PqxdhConcreteAssumptions where
  epsSig := 1 / (2 : ℝ≥0∞) ^ 96
  epsKemShCr := 1 / (2 : ℝ≥0∞) ^ 96
  epsGapDh := 1 / (2 : ℝ≥0∞) ^ 96

private theorem moderateTeamPqxdh_totalBound_le {sc : PqxdhScenario moderateTeamSetup}
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110) :
    moderateTeamPqxdhAssumptions96.totalBound sc moderateTeamQueryProfile.b ≤
      1 / (2 : ℝ≥0∞) ^ 64 := by
  dsimp only [PqxdhConcreteAssumptions.totalBound, moderateTeamPqxdhAssumptions96,
    pqxdhKeyIndAdvantageBoundActiveδ, pqxdhKeyIndBoundActive, kemDecapsFailureTermActive,
    activeIdCount, activeSpkCount, activeOpkCount, activeSendCount, activeSendOpkCount,
    activeDhCount, moderateTeamSetup, moderateTeamQueryProfile, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_dh]
  refine ennreal_sum6_le_pow_div (k := 64) ?_ ?_ ?_ ?_ ?_ ?_
  · have hc : min (2 ^ 8) (2 ^ 10) = 256 := by decide
    rw [hc]
    exact ennreal_nat_mul_one_div_pow_le (c := 256) (k := 96) (m := 67) (by omega) (by norm_num)
  · have hc :
        min (2 ^ 8) (2 ^ 10 + 2 ^ 10 * 4 + 2 ^ 10 * 4 * 8 + (2 ^ 10 * 16 + 2 ^ 10 * 4)) *
            (min (2 ^ 8) (2 ^ 10 + 2 ^ 10 * 4 + 2 ^ 10 * 4 * 8 + (2 ^ 10 * 16 + 2 ^ 10 * 4)) - 1) +
          min (2 ^ 8) (2 ^ 10 * 16 + 2 ^ 10 * 4) *
            (min (2 ^ 8) (2 ^ 10 * 16 + 2 ^ 10 * 4) - 1) = 130560 := by decide
    rw [hc]
    exact ennreal_nat_div_pow_le (c := 130560) (k := 251) (m := 67) (by omega) (by norm_num)
  · have h1 : min (2 ^ 8) (2 ^ 10 * 4) = 256 := by decide
    have h2 : min (2 ^ 8) (2 ^ 10 * 16 + 2 ^ 10 * 4) = 256 := by decide
    rw [h1, h2]
    have hmul : ((256 : ℕ) : ℝ≥0∞) * ((256 : ℕ) : ℝ≥0∞) = ((65536 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hmul]
    exact ennreal_nat_mul_one_div_pow_le (c := 65536) (k := 96) (m := 67) (by omega) (by norm_num)
  · have hc : min (2 ^ 8) (2 ^ 10 * 4) * (min (2 ^ 8) (2 ^ 10 * 4) - 1) = 65280 := by decide
    rw [hc]
    exact ennreal_nat_div_pow_le (c := 65280) (k := 256) (m := 67) (by omega) (by norm_num)
  · have h1 : min (2 ^ 8) (2 ^ 10) = 256 := by decide
    have h2 : min (2 ^ 8) (2 ^ 10 * 4) = 256 := by decide
    have h3 : min (2 ^ 8) (2 ^ 10 * 4 * 8) = 256 := by decide
    have h4 : min (2 ^ 8) (2 ^ 10 * 16 + 2 ^ 10 * 4) = 256 := by decide
    have h5 : min (2 ^ 8) (2 ^ 10 * 16) = 256 := by decide
    rw [h1, h2, h3, h4, h5]
    have hcoef :
        (2 : ℝ≥0∞) *
            (((256 : ℕ) : ℝ≥0∞) * (((256 : ℕ) : ℝ≥0∞) + ((256 : ℕ) : ℝ≥0∞)) +
              ((256 : ℕ) : ℝ≥0∞) * ((256 : ℕ) : ℝ≥0∞) +
              ((256 : ℕ) : ℝ≥0∞) * ((256 : ℕ) : ℝ≥0∞)) =
          ((524288 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hcoef]
    exact ennreal_nat_mul_one_div_pow_le (c := 524288) (k := 96) (m := 67) (by omega) (by norm_num)
  · have h1 : min (2 ^ 8) (2 ^ 10 * 16 + 2 ^ 10 * 4) = 256 := by decide
    have h2 : min (2 ^ 8) (2 ^ 10 * 4) = 256 := by decide
    rw [h1, h2]
    have hcoef :
        ((256 : ℕ) : ℝ≥0∞) * ((256 : ℕ) : ℝ≥0∞) = (65536 : ℝ≥0∞) := by norm_num
    rw [hcoef]
    calc
      (65536 : ℝ≥0∞) * sc.δ_kem ≤ (65536 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 110) := by gcongr
      _ ≤ 1 / (2 : ℝ≥0∞) ^ 67 :=
        ennreal_nat_mul_one_div_pow_le (c := 65536) (k := 110) (m := 67)
          (by omega) (by norm_num)

/-- **Concrete `w = 96` moderate-team PQXDH `KeyInd` numerical security theorem:**
at `moderateTeamSetup` (`1024` principals, `w = 96, n = 2 ^ 16, T_A = 2 ^ 40, D_A = 2 ^ 32,
q_ro = 2 ^ 10, q_total = 2 ^ 10, q_on = 2 ^ 8`), if `GapSig`, `KemShCr`, and `GapDh` each have
insecurity `≤ 1 / 2 ^ 96` at the derived reduction budget and `sc.δ_kem ≤ 1 / 2 ^ 110`, then every
admissible Word-RAM adversary `A` achieves `sc.keyIndRoAdvantage A.1 ≤ 1 / 2 ^ 64`. -/
theorem pqxdh_moderateTeam_concrete_secure_proved
    (sc : PqxdhScenario moderateTeamSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (hHolds :
      moderateTeamPqxdhAssumptions96.Holds sc moderateTeamQueryProfile.b moderateTeamPqxdhBudget96
        (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd moderateTeamSetup
          moderateTeamQueryProfile.b moderateTeamPqxdhBudget96)) :
    ∀ (A : BoundedAdv (KeyIndAdversary moderateTeamSetup) moderateTeamQueryProfile.b),
      moderateTeamPqxdhBudget96.Realizes (keyIndSpec moderateTeamSetup)
        moderateTeamPqxdhBudget96.n moderateTeamQueryProfile.b.q_total A.1.run →
      sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 64 :=
  pqxdh_keyInd_concrete_secure_proved sc moderateTeamQueryProfile.b moderateTeamPqxdhBudget96
    (by dsimp [moderateTeamPqxdhBudget96, ramWireMax]; decide)
    moderateTeamPqxdhAssumptions96 hHolds (moderateTeamPqxdh_totalBound_le hδ)

/-- **Concrete `w = 96` moderate-team PQXDH `KeyInd` contrapositive disproof corollary:**
any admissible Word-RAM adversary `A` within `moderateTeamPqxdhBudget96` achieving advantage
`> 1 / 2 ^ 64` (for any scenario with `sc.δ_kem ≤ 1 / 2 ^ 110`) yields an explicit admissible
Word-RAM adversary breaking `GapSig`, `KemShCr`, or `GapDh` strictly beyond `1 / 2 ^ 96`. -/
theorem pqxdh_moderateTeam_attack_refutes_hardness
    (sc : PqxdhScenario moderateTeamSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (A : BoundedAdv (KeyIndAdversary moderateTeamSetup) moderateTeamQueryProfile.b)
    (hRAM :
      moderateTeamPqxdhBudget96.Realizes (keyIndSpec moderateTeamSetup)
        moderateTeamPqxdhBudget96.n moderateTeamQueryProfile.b.q_total A.1.run)
    (hAttack : 1 / (2 : ℝ≥0∞) ^ 64 < sc.keyIndRoAdvantage A.1) :
    moderateTeamPqxdhAssumptions96.AnyBroken sc moderateTeamQueryProfile.b
      moderateTeamPqxdhBudget96
      (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd moderateTeamSetup
        moderateTeamQueryProfile.b moderateTeamPqxdhBudget96) :=
  pqxdh_keyInd_attack_breaks_assumption_proved sc moderateTeamQueryProfile.b
    moderateTeamPqxdhBudget96
    (by dsimp [moderateTeamPqxdhBudget96, ramWireMax]; decide)
    moderateTeamPqxdhAssumptions96 (moderateTeamPqxdh_totalBound_le hδ) A hRAM hAttack

/-! ### 3.3. Concrete `w = 64` Binary CLI Clause 1 Showcase (`target = 1 / 2 ^ 40`) -/

/-- Concrete `w = 64` CLI `AdmissibleBudget` (`n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`) specialized
to any `CliScenario .kyber1024 smallSetup 64` with `sc.qep = 1`. -/
@[expose] def smallCliBudget64For (sc : CliScenario .kyber1024 smallSetup 64) (hqep : sc.qep = 1) :
    AdmissibleBudget (sc.machineReq CliAdvice.default smallQueryProfile) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := smallCliBudget64.hWindow
  hWireMin := smallCliBudget64.hWireMin
  hWidthOK := by
    rw [cliScenario_machineReq_eq, hqep]
    exact smallCliBudget64.hWidthOK
  hAdviceFits := by
    rw [cliScenario_machineReq_eq, hqep]
    exact smallCliBudget64.hAdviceFits

private theorem cli_small64_clause1_budget_le {s k e : ℝ≥0∞}
    (hs : s ≤ 1 / (2 : ℝ≥0∞) ^ 43) (hk : k ≤ 1 / (2 : ℝ≥0∞) ^ 43)
    (he : e ≤ 1 / (2 : ℝ≥0∞) ^ 43) :
    2 * (1 / (2 : ℝ≥0∞) ^ 43) + (s + k + e) ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
  have h5 :
      2 * (1 / (2 : ℝ≥0∞) ^ 43) +
        (1 / (2 : ℝ≥0∞) ^ 43 + 1 / (2 : ℝ≥0∞) ^ 43 + 1 / (2 : ℝ≥0∞) ^ 43) =
        (5 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 43) := by
    have h5eq : (5 : ℝ≥0∞) = 2 + (1 + 1 + 1) := by norm_num
    rw [h5eq]
    simp only [add_mul, one_mul]
  calc
    2 * (1 / (2 : ℝ≥0∞) ^ 43) + (s + k + e)
        ≤ 2 * (1 / (2 : ℝ≥0∞) ^ 43) +
          (1 / (2 : ℝ≥0∞) ^ 43 + 1 / (2 : ℝ≥0∞) ^ 43 + 1 / (2 : ℝ≥0∞) ^ 43) := by gcongr
    _ = (5 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 43) := h5
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 40 :=
      ennreal_nat_mul_one_div_pow_le (c := 5) (k := 43) (m := 40) (by omega) (by norm_num)

/-- **Concrete `w = 64` Binary CLI Clause 1 (standard model) numerical security theorem:**
for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`, at `smallSetup` (`ℓ = 64, qep = 1,
w = 64, n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20, qStart = 1, qs = 1`), if the real-HKDF `KeyInd`
`MPrim` claim holds at `1 / 2 ^ 43` and all session, KEM-failure, and excused-abort terms are each
at most `1 / 2 ^ 43`, then every admissible Word-RAM CLI adversary `A` achieves
`sc.advantage (cliRun elf) A ≤ 1 / 2 ^ 40` (zero ROM heuristic). -/
theorem cli_small64_clause1_concrete_secure_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (sc : CliScenario .kyber1024 smallSetup 64) (hqep : sc.qep = 1)
        (A : CliGameAdversary smallSetup 64 (BitVec 512)),
        let res := smallCliBudget64For sc hqep
        let ov := sc.overhead CliAdvice.default smallQueryProfile res
        smallQueryProfile.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA smallSetup 64) sc.gameAnsBudget smallQueryProfile.qTot
          (cliGameAdversaryReassoc A) →
        ∀ (sessAssump : SessionMPrimConcreteAssumptions),
          (keyIndRealMPrimClaim 64 X25519Pt smallSetup (KemChoice.kyber1024.modelPrimsBundle 64)
            res.w res.n ov.T_ki ov.D_B (smallQueryProfile.b_ki smallSetup) ov.cAdvK
            (1 / (2 : ℝ≥0∞) ^ 43)).Holds →
          sessAssump.Holds sc smallQueryProfile res.w ov →
          sessAssump.boundSum sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A ≤
            1 / (2 : ℝ≥0∞) ^ 43 →
          sc.advantage (cliRun elf) A ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
  rcases cli_binary_concrete_secure_clause1_proved hL4 with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr,
    fun sc hqep A hBnd hHC hRAM sessAssump hKi hSess hSessBud hKem hExc =>
      hSec smallSetup 64 sc smallQueryProfile (smallCliBudget64For sc hqep) A hBnd hHC hRAM
        (1 / (2 : ℝ≥0∞) ^ 43) (1 / (2 : ℝ≥0∞) ^ 40) sessAssump hKi hSess
        (cli_small64_clause1_budget_le hSessBud hKem hExc)⟩

/-- **Concrete `w = 64` Binary CLI Clause 1 contrapositive disproof corollary:**
any admissible Word-RAM CLI adversary `A` within `smallCliBudget64For sc hqep` achieving advantage
`> 1 / 2 ^ 40` (with session, KEM-failure, and excused-abort terms each `≤ 1 / 2 ^ 43`) yields an
explicit admissible Word-RAM adversary refuting either the real-HKDF `KeyInd` `MPrim` claim at
`1 / 2 ^ 43` or one of the 8 Session `MPrim` primitive claims in `sessAssump`. -/
theorem cli_small64_clause1_attack_refutes_hardness {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      CliPqxdhElfCorrect elf ∧
      ∀ (sc : CliScenario .kyber1024 smallSetup 64) (hqep : sc.qep = 1)
        (A : CliGameAdversary smallSetup 64 (BitVec 512)),
        let res := smallCliBudget64For sc hqep
        let ov := sc.overhead CliAdvice.default smallQueryProfile res
        smallQueryProfile.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA smallSetup 64) sc.gameAnsBudget smallQueryProfile.qTot
          (cliGameAdversaryReassoc A) →
        ∀ (sessAssump : SessionMPrimConcreteAssumptions),
          sessAssump.boundSum sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A ≤
            1 / (2 : ℝ≥0∞) ^ 43 →
          1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage (cliRun elf) A →
          (keyIndRealMPrimClaim 64 X25519Pt smallSetup (KemChoice.kyber1024.modelPrimsBundle 64)
            res.w res.n ov.T_ki ov.D_B (smallQueryProfile.b_ki smallSetup) ov.cAdvK
            (1 / (2 : ℝ≥0∞) ^ 43)).Broken ∨
          sessAssump.AnyBroken sc smallQueryProfile res.w ov := by
  rcases cli_binary_attack_breaks_clause1_proved hL4 with ⟨elf, hParse, hCorr, hAtk⟩
  refine ⟨elf, hParse, hCorr,
    fun sc hqep A hBnd hHC hRAM sessAssump hSessBud hKem hExc hBreak =>
      hAtk smallSetup 64 sc smallQueryProfile (smallCliBudget64For sc hqep) A hBnd hHC hRAM
        (1 / (2 : ℝ≥0∞) ^ 43) (1 / (2 : ℝ≥0∞) ^ 40) sessAssump
        (cli_small64_clause1_budget_le hSessBud hKem hExc) hBreak⟩

/-! ### 3.4. Concrete `w = 64` `keygen`-Backed Binary CLI Clause 1 Showcase (`target = 1 / 2 ^ 40`) -/

/-- Concrete `w = 64` `keygen`-backed CLI `AdmissibleBudget` (`n = 2 ^ 16, T_A = 2 ^ 20,
D_A = 2 ^ 20`) specialized to any `KeygenCliScenario keygenSmallSetup 64` with `sc.qep = 1`. -/
@[expose] def keygenSmallCliBudget64For (sc : KeygenCliScenario keygenSmallSetup 64)
    (hqep : sc.qep = 1) :
    AdmissibleBudget (sc.machineReq CliAdvice.default smallQueryProfile) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := keygenSmallCliBudget64.hWindow
  hWireMin := keygenSmallCliBudget64.hWireMin
  hWidthOK := by
    rw [keygenCliScenario_machineReq_eq, hqep]
    exact keygenSmallCliBudget64.hWidthOK
  hAdviceFits := by
    rw [keygenCliScenario_machineReq_eq, hqep]
    exact keygenSmallCliBudget64.hAdviceFits

/-- **Concrete `w = 64` `keygen`-Backed Binary CLI Clause 1 (standard model) numerical security
theorem:** for any ELF binary satisfying `CliPqxdhBinaryCorrect bytes`, at `keygenSmallSetup`
(`SetupMatchesKeygen`: `N_id = 2, N_recv = 1, N_opk = 2 ≤ 100`, `ℓ = 64, qep = 1, w = 64,
n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20, qStart = 1, qs = 1`), if the real-HKDF `KeyInd` `MPrim`
claim holds at `1 / 2 ^ 43` and all session, KEM-failure, and excused-abort terms are each at most
`1 / 2 ^ 43`, then every admissible Word-RAM CLI adversary `A` achieves
`sc.advantage (cliRun elf) A ≤ 1 / 2 ^ 40` (zero ROM heuristic). -/
theorem cli_keygen_small64_clause1_concrete_secure_proved {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      ∀ (sc : KeygenCliScenario keygenSmallSetup 64) (hqep : sc.qep = 1)
        (A : CliGameAdversary keygenSmallSetup 64 (BitVec 512)),
        let res := keygenSmallCliBudget64For sc hqep
        let ov := sc.overhead CliAdvice.default smallQueryProfile res
        smallQueryProfile.BoundsKeygenCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhKeygenCliGA keygenSmallSetup 64) sc.gameAnsBudget
          smallQueryProfile.qTot (cliGameAdversaryReassoc A) →
        ∀ (sessAssump : SessionMPrimConcreteAssumptions),
          (keyIndRealMPrimClaim 64 X25519Pt keygenSmallSetup (keygenModelPrimsBundle 64)
            res.w res.n ov.T_ki ov.D_B (smallQueryProfile.b_ki keygenSmallSetup) ov.cAdvK
            (1 / (2 : ℝ≥0∞) ^ 43)).Holds →
          sessAssump.HoldsKeygen sc smallQueryProfile res.w ov →
          sessAssump.boundSumKeygen sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A ≤
            1 / (2 : ℝ≥0∞) ^ 43 →
          sc.advantage (cliRun elf) A ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
  rcases cli_binary_keygen_concrete_secure_clause1_proved hL4 with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse,
    fun sc hqep A hBnd hHC hRAM sessAssump hKi hSess hSessBud hKem hExc =>
      hSec keygenSmallSetup 64 sc smallQueryProfile (keygenSmallCliBudget64For sc hqep) A hBnd hHC
        hRAM (1 / (2 : ℝ≥0∞) ^ 43) (1 / (2 : ℝ≥0∞) ^ 40) sessAssump hKi hSess
        (cli_small64_clause1_budget_le hSessBud hKem hExc)⟩

/-- **Concrete `w = 64` `keygen`-Backed Binary CLI Clause 1 contrapositive disproof corollary:**
any admissible Word-RAM CLI adversary `A` within `keygenSmallCliBudget64For sc hqep` achieving
advantage `> 1 / 2 ^ 40` (with session, KEM-failure, and excused-abort terms each `≤ 1 / 2 ^ 43`)
yields an explicit admissible Word-RAM adversary refuting either the real-HKDF `KeyInd` `MPrim`
claim at `1 / 2 ^ 43` or one of the 8 Session `MPrim` primitive claims in `sessAssump`. -/
theorem cli_keygen_small64_clause1_attack_refutes_hardness {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      ∀ (sc : KeygenCliScenario keygenSmallSetup 64) (hqep : sc.qep = 1)
        (A : CliGameAdversary keygenSmallSetup 64 (BitVec 512)),
        let res := keygenSmallCliBudget64For sc hqep
        let ov := sc.overhead CliAdvice.default smallQueryProfile res
        smallQueryProfile.BoundsKeygenCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhKeygenCliGA keygenSmallSetup 64) sc.gameAnsBudget
          smallQueryProfile.qTot (cliGameAdversaryReassoc A) →
        ∀ (sessAssump : SessionMPrimConcreteAssumptions),
          sessAssump.boundSumKeygen sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A ≤
            1 / (2 : ℝ≥0∞) ^ 43 →
          1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage (cliRun elf) A →
          (keyIndRealMPrimClaim 64 X25519Pt keygenSmallSetup (keygenModelPrimsBundle 64)
            res.w res.n ov.T_ki ov.D_B (smallQueryProfile.b_ki keygenSmallSetup) ov.cAdvK
            (1 / (2 : ℝ≥0∞) ^ 43)).Broken ∨
          sessAssump.AnyBrokenKeygen sc smallQueryProfile res.w ov := by
  rcases cli_binary_keygen_attack_breaks_clause1_proved hL4 with ⟨elf, hParse, hAtk⟩
  refine ⟨elf, hParse,
    fun sc hqep A hBnd hHC hRAM sessAssump hSessBud hKem hExc hBreak =>
      hAtk keygenSmallSetup 64 sc smallQueryProfile (keygenSmallCliBudget64For sc hqep) A hBnd hHC
        hRAM (1 / (2 : ℝ≥0∞) ^ 43) (1 / (2 : ℝ≥0∞) ^ 40) sessAssump
        (cli_small64_clause1_budget_le hSessBud hKem hExc) hBreak⟩


/-- Rule-3 proof wrapper for promoted `SignalPqxdh.Security.headlineδ`. -/
theorem headlineδ_proof :
    PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable :=
  Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.pqxdh_readable_iff_clean.mpr
    pqxdh_correct_and_secure_clean

/-- Rule-3 proof wrapper for promoted `CryptoVerification.E2E.session_secure`. -/
theorem session_secure_proof {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) :
    SessionSecureReadable (Pt := Pt) ℓ :=
  (Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.session_readable_iff_clean
    (Pt := Pt) ℓ).mpr (session_secure_clean (Pt := Pt) ℓ)

/-- Rule-3 proof wrapper for promoted `CryptoVerification.E2E.model_secure_abstract`. -/
theorem model_secure_abstract_proof {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureStandardModelReadable (Pt := Pt) S ℓ ∧
      ModelSecureRandomOracleReadable (Pt := Pt) S ℓ :=
  (Computational.Proofs.WordRAM.Abstract.ReadableHeadlineProofs.model_readable_iff_clean
    (Pt := Pt) S ℓ).mpr (model_secure_clean (Pt := Pt) S ℓ)

end Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs
