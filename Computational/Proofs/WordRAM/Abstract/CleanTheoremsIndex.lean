/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.HeadlineConcrete
public import Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.HeadlineEquiv
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ConcreteProfilesPreKeygen
public import Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HeadlineHndlClean
public import Computational.Specifications.Session.HeadlineClean
import Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs
import Computational.Proofs.WordRAM.Abstract.FullConcreteProofs

/-!
# Curated Reviewer's Index of Proved Clean Headlines, `old ↔ new` Equivalences, and Concrete Bounds

**Checked by Lean.** Single-file reader's index under `Computational/Proofs/WordRAM/Abstract/`
(zero `sorry`, standard Lean kernel foundations `propext`, `Classical.choice`, `Quot.sound` only,
strictly disjoint from `CliElfLib`). Publicly re-exports the clean headlines and the 23
kernel-checked `old ↔ new` equivalences (`IntermediateSpecs/LegacyHeadlines/HeadlineEquiv.lean`).

## Reading Guide (Four Sections)

1. **§1 — Unconditionally Proved Clean Headlines (8 theorems):** Lemmas 1a/1b/1 (PQXDH), Lemma 2
   (Session), Lemma 3 (Model), `keygen`-backed Main CLI Binary Theorem (`CliBinaryKeygenSecure`),
   pre-`keygen` Main CLI Binary Theorem (Kyber-1024), and KEM-Generic Main CLI Theorem, delegating
   in one line to `CleanHeadlineProofs`.
2. **§2 — All 23 Kernel-Checked `old ↔ new` Equivalences (6 family bundles):**
   * **Lemma 1 PQXDH (6):** `pqxdhKeyIndSecure{At,}_iff_abstract`,
     `pqxdhAuth1KeySecure{At,}_iff_abstract`, `pqxdhCorrectAndSecure{At,}_iff_abstract`.
   * **Lemma 1 HNDL/Hybrid (4):** `pqxdhHndlKeyIndSecure{At,}_iff_abstract`,
     `pqxdhHybridKeyIndSecure{At,}_iff_abstract` *(proved unconditionally in native Word-RAM by
     `Computational/Proofs/Hndl/WordRAM/Pqxdh/HeadlineClosed.lean`, and composed end-to-end with
     the zero-DDH CLI session reduction in
     `Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`)*.
   * **Lemma 2 Session (2):** `sessionSecure{At,}_iff_abstract`.
   * **Lemma 3 Model (2):** `modelSecure{At,}_iff_abstract`.
   * **Main CLI pre-`keygen` (6):** `cliRunnerSecure_{kyber1024,anyKem}_iff_abstract`,
     `cliBinaryCorrectAndSecure{At,}_iff_abstract`,
     `cliBinaryCorrectAndSecureAnyKem{At,}_iff_abstract`.
   * **Main CLI `keygen`-backed (3):** `cliKeygenRunnerSecure_iff_abstract`,
     `cliBinaryKeygenSecure{At,}_iff_abstract`.
3. **§3 — General Concrete `(t, ε) → (t', ε')` Security & Contrapositive Attack Refutations:**
   PQXDH `KeyInd`, PQXDH `Auth1Key`, single-session `Session`, multi-session `Model` Clauses 1 & 2,
   and Main CLI Clauses 1 & 2 (`keygen`-backed and pre-`keygen`; every theorem pairs forward
   security with contrapositive refutation).
4. **§4 — Concrete-Number Numerical Showcases (7 profiles, forward + refutation):**
   million-user (`N_id = 2 ^ 20`, `w = 128`) PQXDH `≤ 1 / 2 ^ 50` (`T_H < 2 ^ 71`), `w = 96`
   1,024-principal team PQXDH `≤ 1 / 2 ^ 64`, `w = 64` PQXDH `≤ 1 / 2 ^ 60`, `w = 64` `Auth1Key`
   (`≤ 1 / 2 ^ 62 + 1 / 2 ^ 59` MAC term), `w = 64` `Session` `≤ 1 / 2 ^ 40`, `w = 64`
   pre-`keygen` CLI Clause 1 `≤ 1 / 2 ^ 40`, and `w = 64` `keygen`-backed CLI Clause 1
   `≤ 1 / 2 ^ 40` at `keygenSmallSetup` (`SetupMatchesKeygen`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.CleanTheoremsIndex

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.MainSecurity (BitCodec ramWireMax)
open _root_.MainSecurity.Complexity (AdmissibleBudget CliAdvice CompositionAdvice PqxdhAdvice
  SessionAdvice)
open _root_.MainSecurity.Complexity.HeadlineConcrete (modelKeyIndRealMPrimClaim)
open Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs (ModelPqxdhMPrimAssumptions
  ModelSessionMPrimAssumptions PqxdhAuthConcreteAssumptions SessionConcreteAssumptions
  pqxdhAuthMacForgeryTerm)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv KeyIndAdversary QueryBudget Setup authSpec
  gdhQueryBudget keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAuth1KeyAbstractδ PqxdhAuth1KeyAbstractδAt
  PqxdhAuth1KeySecure PqxdhAuth1KeySecureAt PqxdhCorrectAndSecure PqxdhCorrectAndSecureAbstractδ
  PqxdhCorrectAndSecureAbstractδAt PqxdhCorrectAndSecureAt PqxdhHndlKeyIndAbstractδ
  PqxdhHndlKeyIndAbstractδAt PqxdhHndlKeyIndSecure PqxdhHndlKeyIndSecureAt
  PqxdhHybridKeyIndAbstractδ PqxdhHybridKeyIndAbstractδAt PqxdhHybridKeyIndSecure
  PqxdhHybridKeyIndSecureAt PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt PqxdhKeyIndSecure
  PqxdhKeyIndSecureAt PqxdhScenario pqxdhAuth1KeySecureAt_iff_abstract
  pqxdhAuth1KeySecure_iff_abstract pqxdhAuthMachineReq pqxdhAuthOverhead
  pqxdhCorrectAndSecureAt_iff_abstract pqxdhCorrectAndSecure_iff_abstract
  pqxdhHndlKeyIndSecureAt_iff_abstract pqxdhHndlKeyIndSecure_iff_abstract
  pqxdhHybridKeyIndSecureAt_iff_abstract pqxdhHybridKeyIndSecure_iff_abstract
  pqxdhKeyIndMachineReq pqxdhKeyIndOverhead pqxdhKeyIndSecureAt_iff_abstract
  pqxdhKeyIndSecure_iff_abstract)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen CliRun Inputs cliRun)
open CryptoVerification.E2E (Bytes CliGameAdversary CliHonestSendCoins ModelHonestSendCoins
  SMHonestSendCoins cliGameAdversaryReassoc composedSpec modelAdvRun)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA BhKeygenCliGA CliKeygenRunnerSecure
  CliPqxdhSecurityForAbstractAt CliPqxdhSecurityForAnyKemAbstractAt
  CliPqxdhSecurityWithKeygenForAbstractAt CliRunnerSecure CliScenario CompositionScenario KemChoice
  KeygenCliScenario ModelSecure ModelSecureAbstract ModelSecureAbstractAt ModelSecureAt
  MultiSessionQueryProfile SessAdvA SessGA SessionQueryProfile SessionScenario SessionSecure
  SessionSecureAbstract SessionSecureAbstractAt SessionSecureAt cliKeygenRunnerSecure_iff_abstract
  cliRunnerSecure_anyKem_iff_abstract cliRunnerSecure_kyber1024_iff_abstract keygenModelPrimsBundle
  modelSecureAt_iff_abstract modelSecure_iff_abstract sessionSecureAt_iff_abstract
  sessionSecure_iff_abstract)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecure
  CliBinaryCorrectAndSecureAnyKem CliBinaryCorrectAndSecureAnyKemAt CliBinaryCorrectAndSecureAt
  CliBinaryKeygenSecure CliBinaryKeygenSecureAt CliPqxdhBinaryCorrectAndSecureAbstract
  CliPqxdhBinaryCorrectAndSecureAbstractAt CliPqxdhBinaryCorrectAndSecureAnyKemAbstract
  CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt CliPqxdhBinarySecureWithKeygenAbstract
  CliPqxdhBinarySecureWithKeygenAbstractAt cliBinaryCorrectAndSecureAnyKemAt_iff_abstract
  cliBinaryCorrectAndSecureAnyKem_iff_abstract cliBinaryCorrectAndSecureAt_iff_abstract
  cliBinaryCorrectAndSecure_iff_abstract cliBinaryKeygenSecureAt_iff_abstract
  cliBinaryKeygenSecure_iff_abstract)
open CryptoVerification.LibsignalCli.Concrete (PqxdhMPrimConcreteAssumptions
  SessionMPrimConcreteAssumptions keyIndRealMPrimClaim)
open Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs (PqxdhConcreteAssumptions
  keygenSmallSetup moderateTeamQueryProfile moderateTeamSetup smallQueryProfile smallSetup)
open Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs (
  cli_binary_attack_breaks_clause1_proved cli_binary_attack_breaks_clause2_or_roSound_proved
  cli_binary_attack_breaks_clause2_proved cli_binary_concrete_secure_clause1_proved
  cli_binary_concrete_secure_clause2_proved cli_binary_correct_and_secure_any_kem_clean
  cli_binary_correct_and_secure_clean cli_binary_keygen_attack_breaks_clause1_proved
  cli_binary_keygen_attack_breaks_clause2_or_roSound_proved
  cli_binary_keygen_attack_breaks_clause2_proved cli_binary_keygen_concrete_secure_clause1_proved
  cli_binary_keygen_concrete_secure_clause2_proved cli_binary_keygen_secure_clean
  cli_keygen_small64_clause1_attack_refutes_hardness
  cli_keygen_small64_clause1_concrete_secure_proved cli_small64_clause1_attack_refutes_hardness
  cli_small64_clause1_concrete_secure_proved keygenSmallCliBudget64For moderateTeamPqxdhBudget96
  model_secure_clean pqxdh_auth1Key_secure_clean pqxdh_correct_and_secure_clean
  pqxdh_keyInd_attack_breaks_assumption_proved pqxdh_keyInd_concrete_secure_proved
  pqxdh_keyInd_secure_clean pqxdh_moderateTeam_attack_refutes_hardness
  pqxdh_moderateTeam_concrete_secure_proved pqxdh_small64_attack_refutes_hardness
  pqxdh_small64_concrete_secure_proved session_secure_clean smallCliBudget64For
  smallPqxdhBudget64)
open Computational.Proofs.WordRAM.Abstract.FullConcreteProofs (
  millionUserPqxdhBudget128 millionUserPqxdh_gdhQueries_eq millionUserPqxdh_timeH_eq
  model_attack_breaks_clause1_proved model_attack_breaks_clause2_or_roSound_proved
  model_attack_breaks_clause2_proved model_concrete_secure_clause1_proved
  model_concrete_secure_clause2_proved pqxdhAuthMacForgeryTerm_smallSetup
  pqxdh_auth1Key_attack_breaks_assumption_proved pqxdh_auth1Key_concrete_secure_proved
  pqxdh_auth1Key_small64_attack_refutes_hardness pqxdh_auth1Key_small64_concrete_secure_proved
  pqxdh_millionUser_attack_refutes_hardness pqxdh_millionUser_concrete_secure_proved
  session_attack_breaks_assumption_proved session_concrete_secure_proved
  session_small64_attack_refutes_hardness session_small64_concrete_secure_proved
  smallAuthBudget64 smallSessionBudget64For)

/-! ## §1. Unconditionally Proved Clean Headlines (7 Theorems) -/

/-- Lemma 1a (PQXDH `KeyInd`, `D_red = 2 ^ 27`). -/
theorem lemma1a_pqxdh_keyInd_secure (S : Setup) : PqxdhKeyIndSecure S :=
  pqxdh_keyInd_secure_clean S

/-- Lemma 1b (PQXDH `Auth1Key`, `D_red = 2 ^ 30`). -/
theorem lemma1b_pqxdh_auth1Key_secure (S : Setup) : PqxdhAuth1KeySecure S :=
  pqxdh_auth1Key_secure_clean S

/-- Lemma 1 (PQXDH Correctness + `KeyInd` + `Auth1Key`). -/
theorem lemma1_pqxdh_correct_and_secure : PqxdhCorrectAndSecure :=
  pqxdh_correct_and_secure_clean

/-- Lemma 2 (Single-Session Double Ratchet + SPQR V1, `D_sess = 2 ^ 33`). -/
theorem lemma2_session_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : SessionSecure (Pt := Pt) ℓ :=
  session_secure_clean ℓ

/-- Lemma 3 (Multi-Session Composed Model, Clauses 1 & 2). -/
theorem lemma3_model_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : ModelSecure (Pt := Pt) S ℓ :=
  model_secure_clean S ℓ

/-- Main Theorem (`keygen`-backed, directory-opaque, L4-decoupled Round-3 Kyber-1024 AArch64 ELF
Security). -/
theorem main_cli_binary_keygen_secure {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) : CliBinaryKeygenSecure bytes :=
  cli_binary_keygen_secure_clean hL4

/-- Pre-`keygen` Main Theorem (Concrete Round-3 Kyber-1024 AArch64 ELF Correctness & Security). -/
theorem main_cli_binary_correct_and_secure {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) : CliBinaryCorrectAndSecure bytes :=
  cli_binary_correct_and_secure_clean hL4

/-- KEM-Generic Main Theorem (Arbitrary Valid-Length KEM AArch64 ELF Correctness & Security). -/
theorem main_cli_binary_correct_and_secure_any_kem {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) : CliBinaryCorrectAndSecureAnyKem bytes :=
  cli_binary_correct_and_secure_any_kem_clean hL4

/-! ## §2. All 23 Kernel-Checked `old ↔ new` Equivalences (6 Family Bundles) -/

/-- All 6 Lemma 1 (classical PQXDH) `old ↔ new` equivalences (`Pqxdh/Security/HeadlineClean.lean`). -/
theorem equivs_lemma1_pqxdh (D_red : ℕ) (advice : PqxdhAdvice) (S : Setup) :
    (PqxdhKeyIndSecureAt D_red S ↔ PqxdhKeyIndAbstractδAt D_red S) ∧
    (PqxdhKeyIndSecure S ↔ PqxdhKeyIndAbstractδ S) ∧
    (PqxdhAuth1KeySecureAt D_red S ↔ PqxdhAuth1KeyAbstractδAt D_red S) ∧
    (PqxdhAuth1KeySecure S ↔ PqxdhAuth1KeyAbstractδ S) ∧
    (PqxdhCorrectAndSecureAt advice ↔ PqxdhCorrectAndSecureAbstractδAt advice.keyInd advice.auth) ∧
    (PqxdhCorrectAndSecure ↔ PqxdhCorrectAndSecureAbstractδ) :=
  ⟨pqxdhKeyIndSecureAt_iff_abstract D_red S, pqxdhKeyIndSecure_iff_abstract S,
   pqxdhAuth1KeySecureAt_iff_abstract D_red S, pqxdhAuth1KeySecure_iff_abstract S,
   pqxdhCorrectAndSecureAt_iff_abstract advice, pqxdhCorrectAndSecure_iff_abstract⟩

/-- All 4 Lemma 1 HNDL/Hybrid `old ↔ new` equivalences (`Pqxdh/Security/HeadlineHndlClean.lean`). -/
theorem equivs_lemma1_hndl (D_red : ℕ) (S : Setup) :
    (PqxdhHndlKeyIndSecureAt D_red S ↔ PqxdhHndlKeyIndAbstractδAt D_red S) ∧
    (PqxdhHndlKeyIndSecure S ↔ PqxdhHndlKeyIndAbstractδ S) ∧
    (PqxdhHybridKeyIndSecureAt D_red S ↔ PqxdhHybridKeyIndAbstractδAt D_red S) ∧
    (PqxdhHybridKeyIndSecure S ↔ PqxdhHybridKeyIndAbstractδ S) :=
  ⟨pqxdhHndlKeyIndSecureAt_iff_abstract D_red S, pqxdhHndlKeyIndSecure_iff_abstract S,
   pqxdhHybridKeyIndSecureAt_iff_abstract D_red S, pqxdhHybridKeyIndSecure_iff_abstract S⟩

/-- Both Lemma 2 (Session) `old ↔ new` equivalences (`Session/HeadlineClean.lean`). -/
theorem equivs_lemma2_session {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : SessionAdvice) (ℓ : ℕ) :
    (SessionSecureAt (Pt := Pt) advice ℓ ↔ SessionSecureAbstractAt (Pt := Pt) advice.session ℓ) ∧
    (SessionSecure (Pt := Pt) ℓ ↔ SessionSecureAbstract (Pt := Pt) ℓ) :=
  ⟨sessionSecureAt_iff_abstract advice ℓ, sessionSecure_iff_abstract ℓ⟩

/-- Both Lemma 3 (Model) `old ↔ new` equivalences (`Composition/HeadlineClean.lean`). -/
theorem equivs_lemma3_model {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : CompositionAdvice) (S : Setup) (ℓ : ℕ) :
    (ModelSecureAt (Pt := Pt) advice S ℓ ↔
      ModelSecureAbstractAt (Pt := Pt) advice.comp advice.keyIndPrim advice.session S ℓ) ∧
    (ModelSecure (Pt := Pt) S ℓ ↔ ModelSecureAbstract (Pt := Pt) S ℓ) :=
  ⟨modelSecureAt_iff_abstract advice S ℓ, modelSecure_iff_abstract S ℓ⟩

/-- All 6 Main CLI `old ↔ new` equivalences (`LibsignalCli/HeadlineClean.lean`). -/
theorem equivs_main_cli (advice : CliAdvice) (run : CliRun) (exc? : Option (Inputs → Prop))
    (S : Setup) (ℓ : ℕ) (bytes : List (BitVec 8)) :
    (CliRunnerSecure advice .kyber1024 run exc? S ℓ ↔
      CliPqxdhSecurityForAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => Bound run exc?)) ∧
    ((∀ kg, CliRunnerSecure advice (.anyValid kg) run exc? S ℓ) ↔
      CliPqxdhSecurityForAnyKemAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => ∀ kg, Bound run kg exc?)) ∧
    (CliBinaryCorrectAndSecureAt advice bytes ↔
      CliPqxdhBinaryCorrectAndSecureAbstractAt advice.cli advice.keyIndPrim advice.session bytes) ∧
    (CliBinaryCorrectAndSecure bytes ↔ CliPqxdhBinaryCorrectAndSecureAbstract bytes) ∧
    (CliBinaryCorrectAndSecureAnyKemAt advice bytes ↔
      CliPqxdhBinaryCorrectAndSecureAnyKemAbstractAt advice.cli advice.keyIndPrim advice.session
        bytes) ∧
    (CliBinaryCorrectAndSecureAnyKem bytes ↔ CliPqxdhBinaryCorrectAndSecureAnyKemAbstract bytes) :=
  ⟨cliRunnerSecure_kyber1024_iff_abstract advice run exc? S ℓ,
   cliRunnerSecure_anyKem_iff_abstract advice run exc? S ℓ,
   cliBinaryCorrectAndSecureAt_iff_abstract advice bytes,
   cliBinaryCorrectAndSecure_iff_abstract bytes,
   cliBinaryCorrectAndSecureAnyKemAt_iff_abstract advice bytes,
   cliBinaryCorrectAndSecureAnyKem_iff_abstract bytes⟩

/-- All 3 `keygen`-backed Main CLI `old ↔ new` equivalences
(`LibsignalCli/HeadlineKeygenClean.lean` ↔ `LegacyHeadlines/HeadlineKeygenAbstract.lean`). -/
theorem equivs_main_cli_keygen (advice : CliAdvice) (run : CliRun)
    (exc? : Option (Inputs → Prop)) (S : Setup) (ℓ : ℕ) (bytes : List (BitVec 8)) :
    (CliKeygenRunnerSecure advice run exc? S ℓ ↔
      CliPqxdhSecurityWithKeygenForAbstractAt advice.cli advice.keyIndPrim advice.session S ℓ
        (fun Bound => Bound run exc?)) ∧
    (CliBinaryKeygenSecureAt advice bytes ↔
      CliPqxdhBinarySecureWithKeygenAbstractAt advice.cli advice.keyIndPrim advice.session bytes) ∧
    (CliBinaryKeygenSecure bytes ↔ CliPqxdhBinarySecureWithKeygenAbstract bytes) :=
  ⟨cliKeygenRunnerSecure_iff_abstract advice run exc? S ℓ,
   cliBinaryKeygenSecureAt_iff_abstract advice bytes,
   cliBinaryKeygenSecure_iff_abstract bytes⟩

/-! ## §3. General Concrete `(t, ε) → (t', ε')` Security & Contrapositive Refutations -/

/-- Lemma 1a (`KeyInd`): forward concrete security + contrapositive primitive refutation. -/
theorem concrete_pqxdh_keyInd {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhConcreteAssumptions) {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc b ≤ epsTarget) :
    let ov := pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd S b res
    (assump.Holds sc b res ov →
      ∀ A : BoundedAdv (KeyIndAdversary S) b,
        res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
        sc.keyIndRoAdvantage A.1 ≤ epsTarget) ∧
    (∀ A : BoundedAdv (KeyIndAdversary S) b,
      res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
      epsTarget < sc.keyIndRoAdvantage A.1 → assump.AnyBroken sc b res ov) :=
  ⟨fun hH => pqxdh_keyInd_concrete_secure_proved sc b res hWire assump hH hBudget,
   fun A hR hAtk => pqxdh_keyInd_attack_breaks_assumption_proved sc b res hWire assump hBudget A hR
     hAtk⟩

/-- Lemma 1b (`Auth1Key`): forward concrete security + contrapositive refutation (8-byte MAC
forgery term `pqxdhAuthMacForgeryTerm S` separated explicitly). -/
theorem concrete_pqxdh_auth1Key {S : Setup} (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhAuthConcreteAssumptions) {epsTarget : ℝ≥0∞}
    (hBudget : assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget) :
    let ov := pqxdhAuthOverhead PqxdhAdvice.default.auth S b res
    (assump.Holds sc b res ov →
      ∀ A : BoundedAdv (AuthAdversary S) b,
        res.Realizes (authSpec S) res.n b.q_total A.1.run →
        sc.auth1KeyAdvantage A.1 ≤ epsTarget) ∧
    (∀ A : BoundedAdv (AuthAdversary S) b,
      res.Realizes (authSpec S) res.n b.q_total A.1.run →
      epsTarget < sc.auth1KeyAdvantage A.1 → assump.AnyBroken sc b res ov) :=
  ⟨fun hH => pqxdh_auth1Key_concrete_secure_proved sc b res hWire assump hH hBudget,
   fun A hR hAtk => pqxdh_auth1Key_attack_breaks_assumption_proved sc b res hWire assump hBudget A
     hR hAtk⟩

/-- Lemma 2 (`SessionSecure`): forward concrete security + contrapositive primitive refutation. -/
theorem concrete_session {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp)) (A : SessAdvA ℓ)
    (hQ : MakesAtMostQueries A qp.q) (hHC : SMHonestSendCoins A)
    (hRAM : res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A)
    (assump : SessionConcreteAssumptions) {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget) :
    let ov := sc.overhead SessionAdvice.default qp res
    (assump.Holds sc qp res.w ov → sc.advantage A ≤ epsTarget) ∧
    (epsTarget < sc.advantage A → assump.AnyBroken sc qp res.w ov) :=
  ⟨fun hH => session_concrete_secure_proved sc qp res A hQ hHC hRAM assump hH hBudget,
   fun hAtk => session_attack_breaks_assumption_proved sc qp res A hQ hHC hRAM assump hBudget hAtk⟩

/-- Lemma 3 (`ModelSecure`, Clause 1 — standard model): forward + contrapositive refutation. -/
theorem concrete_model_clause1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A) (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {epsKeyIndReal epsTarget : ℝ≥0∞} (sessAssump : ModelSessionMPrimAssumptions)
    (hBudget : 2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    let ov := sc.overhead CompositionAdvice.default qp res
    let ki := modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n ov.T_ki ov.D_B
      (qp.b_ki S) ov.cAdvK epsKeyIndReal
    (ki.Holds → sessAssump.Holds sc qp res.w ov → sc.composedAdvantage A ≤ epsTarget) ∧
    (epsTarget < sc.composedAdvantage A → ki.Broken ∨ sessAssump.AnyBroken sc qp res.w ov) :=
  ⟨fun hK hS => model_concrete_secure_clause1_proved sc qp res A hBnd hHC hRAM sessAssump hK hS hBudget,
   fun hAtk => model_attack_breaks_clause1_proved sc qp res A hBnd hHC hRAM sessAssump hBudget hAtk⟩

/-- Lemma 3 (`ModelSecure`, Clause 2 — shared lazy RO `DEV-CLI16`): forward + contrapositive
refutations (both conditional on `sharedRoSound` and with explicit `¬ sharedRoSound` disjunct). -/
theorem concrete_model_clause2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A) (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions) (sessAssump : ModelSessionMPrimAssumptions)
    (hBudget : 2 * (pqAssump.totalBound sc qp + ε_ro) +
      (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    let ov := sc.overhead CompositionAdvice.default qp res
    (ov.sharedRoSound ε_ro → pqAssump.Holds sc qp res.w ov → sessAssump.Holds sc qp res.w ov →
      sc.composedAdvantage A ≤ epsTarget) ∧
    (ov.sharedRoSound ε_ro → epsTarget < sc.composedAdvantage A →
      pqAssump.AnyBroken sc qp res.w ov ∨ sessAssump.AnyBroken sc qp res.w ov) ∧
    (epsTarget < sc.composedAdvantage A →
      ¬ ov.sharedRoSound ε_ro ∨ pqAssump.AnyBroken sc qp res.w ov ∨
        sessAssump.AnyBroken sc qp res.w ov) :=
  ⟨fun hRo hP hS => model_concrete_secure_clause2_proved sc qp res hWire A hBnd hHC hRAM pqAssump
     sessAssump hRo hP hS hBudget,
   fun hRo hAtk => model_attack_breaks_clause2_proved sc qp res hWire A hBnd hHC hRAM pqAssump
     sessAssump hRo hBudget hAtk,
   fun hAtk => model_attack_breaks_clause2_or_roSound_proved sc qp res hWire A hBnd hHC hRAM pqAssump
     sessAssump hBudget hAtk⟩

/-- **`keygen`-backed Main CLI (`CliBinaryKeygenSecure`, Clauses 1 & 2):** forward + contrapositive
refutations starting from empty directories via `libsignal-cli keygen` over `SetupMatchesKeygen S`,
decoupled from `L4` (`CliPqxdhElfCorrect`). -/
theorem concrete_cli_keygen_binary {bytes : List (BitVec 8)} (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsKeygenCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
          (cliGameAdversaryReassoc A) →
        let ov := sc.overhead CliAdvice.default qp res
        (∀ (epsKi epsT : ℝ≥0∞) (sessA : SessionMPrimConcreteAssumptions),
          2 * epsKi + (sessA.boundSumKeygen sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤ epsT →
          let ki := keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ)
            res.w res.n ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKi
          (ki.Holds → sessA.HoldsKeygen sc qp res.w ov → sc.advantage (cliRun elf) A ≤ epsT) ∧
          (epsT < sc.advantage (cliRun elf) A → ki.Broken ∨ sessA.AnyBrokenKeygen sc qp res.w ov)) ∧
        (res.n ≤ ramWireMax →
          ∀ (ε_ro epsT : ℝ≥0∞) (pqA : PqxdhMPrimConcreteAssumptions)
            (sessA : SessionMPrimConcreteAssumptions),
            2 * (pqA.totalBoundKeygen sc qp + ε_ro) + (sessA.boundSumKeygen sc qp +
              sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
              epsT →
            (ov.sharedRoSound ε_ro → pqA.HoldsKeygen (S := S) (ℓ := ℓ) qp res.w ov →
              sessA.HoldsKeygen sc qp res.w ov → sc.advantage (cliRun elf) A ≤ epsT) ∧
            (ov.sharedRoSound ε_ro → epsT < sc.advantage (cliRun elf) A →
              pqA.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
                sessA.AnyBrokenKeygen sc qp res.w ov) ∧
            (epsT < sc.advantage (cliRun elf) A →
              ¬ ov.sharedRoSound ε_ro ∨
                pqA.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
                sessA.AnyBrokenKeygen sc qp res.w ov)) := by
  rcases cli_binary_keygen_concrete_secure_clause1_proved hL4 with ⟨elf, hParse, hC1⟩
  rcases cli_binary_keygen_attack_breaks_clause1_proved hL4 with ⟨elf1, hP1, hA1⟩
  rcases cli_binary_keygen_concrete_secure_clause2_proved hL4 with ⟨elf2, hP2, hC2⟩
  rcases cli_binary_keygen_attack_breaks_clause2_proved hL4 with ⟨elf3, hP3, hA2⟩
  rcases cli_binary_keygen_attack_breaks_clause2_or_roSound_proved hL4 with ⟨elf4, hP4, hA2r⟩
  have h1 : elf1 = elf := Except.ok.inj (hP1.symm.trans hParse)
  have h2 : elf2 = elf := Except.ok.inj (hP2.symm.trans hParse)
  have h3 : elf3 = elf := Except.ok.inj (hP3.symm.trans hParse)
  have h4 : elf4 = elf := Except.ok.inj (hP4.symm.trans hParse)
  subst elf1; subst elf2; subst elf3; subst elf4
  refine ⟨elf, hParse, fun S ℓ sc qp res A hB hHC hR => ⟨fun epsKi epsT sessA hBud =>
    ⟨fun hKi hS => hC1 S ℓ sc qp res A hB hHC hR epsKi epsT sessA hKi hS hBud,
     fun hAtk => hA1 S ℓ sc qp res A hB hHC hR epsKi epsT sessA hBud hAtk⟩,
    fun hW ε_ro epsT pqA sessA hBud =>
    ⟨fun hRo hPq hS => hC2 S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hRo hPq hS hBud,
     fun hRo hAtk => hA2 S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hRo hBud hAtk,
     fun hAtk => hA2r S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hBud hAtk⟩⟩⟩

/-- Pre-`keygen` Main CLI (`CliBinaryCorrectAndSecure`, Clauses 1 & 2): forward + contrapositive
refutations. -/
theorem concrete_cli_binary {bytes : List (BitVec 8)} (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧ CliPqxdhElfCorrect elf ∧
      ∀ (S : Setup) (ℓ : ℕ) (sc : CliScenario .kyber1024 S ℓ) (qp : MultiSessionQueryProfile)
        (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
        (A : CliGameAdversary S ℓ (BitVec 512)),
        qp.BoundsCli A →
        CliHonestSendCoins A →
        res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot (cliGameAdversaryReassoc A) →
        let ov := sc.overhead CliAdvice.default qp res
        (∀ (epsKi epsT : ℝ≥0∞) (sessA : SessionMPrimConcreteAssumptions),
          2 * epsKi + (sessA.boundSum sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤ epsT →
          let ki := keyIndRealMPrimClaim ℓ X25519Pt S (KemChoice.kyber1024.modelPrimsBundle ℓ)
            res.w res.n ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKi
          (ki.Holds → sessA.Holds sc qp res.w ov → sc.advantage (cliRun elf) A ≤ epsT) ∧
          (epsT < sc.advantage (cliRun elf) A → ki.Broken ∨ sessA.AnyBroken sc qp res.w ov)) ∧
        (res.n ≤ ramWireMax →
          ∀ (ε_ro epsT : ℝ≥0∞) (pqA : PqxdhMPrimConcreteAssumptions)
            (sessA : SessionMPrimConcreteAssumptions),
            2 * (pqA.totalBound sc qp + ε_ro) + (sessA.boundSum sc qp +
              sc.kemFailureTerms qp +
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A) ≤ epsT →
            (ov.sharedRoSound ε_ro → pqA.Holds (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov →
              sessA.Holds sc qp res.w ov → sc.advantage (cliRun elf) A ≤ epsT) ∧
            (ov.sharedRoSound ε_ro → epsT < sc.advantage (cliRun elf) A →
              pqA.AnyBroken (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov ∨
                sessA.AnyBroken sc qp res.w ov) ∧
            (epsT < sc.advantage (cliRun elf) A →
              ¬ ov.sharedRoSound ε_ro ∨
                pqA.AnyBroken (kem := .kyber1024) (S := S) (ℓ := ℓ) qp res.w ov ∨
                sessA.AnyBroken sc qp res.w ov)) := by
  rcases cli_binary_concrete_secure_clause1_proved hL4 with ⟨elf, hParse, hCorr, hC1⟩
  rcases cli_binary_attack_breaks_clause1_proved hL4 with ⟨elf1, hP1, _, hA1⟩
  rcases cli_binary_concrete_secure_clause2_proved hL4 with ⟨elf2, hP2, _, hC2⟩
  rcases cli_binary_attack_breaks_clause2_proved hL4 with ⟨elf3, hP3, _, hA2⟩
  rcases cli_binary_attack_breaks_clause2_or_roSound_proved hL4 with ⟨elf4, hP4, _, hA2r⟩
  have h1 : elf1 = elf := Except.ok.inj (hP1.symm.trans hParse)
  have h2 : elf2 = elf := Except.ok.inj (hP2.symm.trans hParse)
  have h3 : elf3 = elf := Except.ok.inj (hP3.symm.trans hParse)
  have h4 : elf4 = elf := Except.ok.inj (hP4.symm.trans hParse)
  subst elf1; subst elf2; subst elf3; subst elf4
  refine ⟨elf, hParse, hCorr, fun S ℓ sc qp res A hB hHC hR => ⟨fun epsKi epsT sessA hBud =>
    ⟨fun hKi hS => hC1 S ℓ sc qp res A hB hHC hR epsKi epsT sessA hKi hS hBud,
     fun hAtk => hA1 S ℓ sc qp res A hB hHC hR epsKi epsT sessA hBud hAtk⟩,
    fun hW ε_ro epsT pqA sessA hBud =>
    ⟨fun hRo hPq hS => hC2 S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hRo hPq hS hBud,
     fun hRo hAtk => hA2 S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hRo hBud hAtk,
     fun hAtk => hA2r S ℓ sc qp res hW A hB hHC hR ε_ro epsT pqA sessA hBud hAtk⟩⟩⟩

/-! ## §4. Concrete-Number Numerical Showcases (Zero `Proofs/` Symbols in Exported Types) -/

/-- Showcase 1 — Million-user (`N_id = 2 ^ 20`, `w = 128`, `T_A = 2 ^ 50`, `T_H < 2 ^ 71`,
`q_ddh < 2 ^ 39`) PQXDH `KeyInd` `≤ 1 / 2 ^ 50` + contrapositive refutation. -/
theorem showcase_pqxdh_millionUser_128 :
    let S : Setup := ⟨2 ^ 20, 32, 32, 32, 512, 512⟩
    let b : QueryBudget := ⟨2 ^ 20, 0, 2 ^ 20, 2 ^ 16⟩
    let a : PqxdhConcreteAssumptions :=
      ⟨1 / (2 : ℝ≥0∞) ^ 88, 1 / (2 : ℝ≥0∞) ^ 96, 1 / (2 : ℝ≥0∞) ^ 88⟩
    gdhQueryBudget S b = 288872071168 ∧
    ∃ res : AdmissibleBudget (pqxdhKeyIndMachineReq S b),
      res.w = 128 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 50 ∧ res.advice = 2 ^ 20 ∧
      (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd S b res).primSteps =
        1993340305286633366528 ∧
      ∀ sc : PqxdhScenario S, sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110 →
        let ov := pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd S b res
        (a.Holds sc b res ov → ∀ A : BoundedAdv (KeyIndAdversary S) b,
          res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
          sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 50) ∧
        (∀ A : BoundedAdv (KeyIndAdversary S) b,
          res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
          1 / (2 : ℝ≥0∞) ^ 50 < sc.keyIndRoAdvantage A.1 → a.AnyBroken sc b res ov) :=
  ⟨millionUserPqxdh_gdhQueries_eq, millionUserPqxdhBudget128, rfl, rfl, rfl, rfl,
   millionUserPqxdh_timeH_eq, fun sc hδ =>
    ⟨pqxdh_millionUser_concrete_secure_proved sc hδ,
     pqxdh_millionUser_attack_refutes_hardness sc hδ⟩⟩

/-- Showcase 2 — Moderate-team (`N_id = 1,024`, `w = 96`, `T_A = 2 ^ 40`) PQXDH `KeyInd`
`≤ 1 / 2 ^ 64` + contrapositive refutation. -/
theorem showcase_pqxdh_moderateTeam_96 :
    let a : PqxdhConcreteAssumptions :=
      ⟨1 / (2 : ℝ≥0∞) ^ 96, 1 / (2 : ℝ≥0∞) ^ 96, 1 / (2 : ℝ≥0∞) ^ 96⟩
    ∃ res : AdmissibleBudget (pqxdhKeyIndMachineReq moderateTeamSetup moderateTeamQueryProfile.b),
      res.w = 96 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 40 ∧ res.advice = 2 ^ 32 ∧
      ∀ sc : PqxdhScenario moderateTeamSetup, sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110 →
        let ov := pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd moderateTeamSetup
          moderateTeamQueryProfile.b res
        (a.Holds sc moderateTeamQueryProfile.b res ov →
          ∀ A : BoundedAdv (KeyIndAdversary moderateTeamSetup) moderateTeamQueryProfile.b,
            res.Realizes (keyIndSpec moderateTeamSetup) res.n moderateTeamQueryProfile.b.q_total
              A.1.run →
            sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 64) ∧
        (∀ A : BoundedAdv (KeyIndAdversary moderateTeamSetup) moderateTeamQueryProfile.b,
          res.Realizes (keyIndSpec moderateTeamSetup) res.n moderateTeamQueryProfile.b.q_total
            A.1.run →
          1 / (2 : ℝ≥0∞) ^ 64 < sc.keyIndRoAdvantage A.1 →
            a.AnyBroken sc moderateTeamQueryProfile.b res ov) :=
  ⟨moderateTeamPqxdhBudget96, rfl, rfl, rfl, rfl, fun sc hδ =>
    ⟨pqxdh_moderateTeam_concrete_secure_proved sc hδ,
     pqxdh_moderateTeam_attack_refutes_hardness sc hδ⟩⟩

/-- Showcase 3 — Small `w = 64` PQXDH `KeyInd` `≤ 1 / 2 ^ 60` + contrapositive refutation. -/
theorem showcase_pqxdh_small_64 :
    let a : PqxdhConcreteAssumptions :=
      ⟨1 / (2 : ℝ≥0∞) ^ 64, 1 / (2 : ℝ≥0∞) ^ 64, 1 / (2 : ℝ≥0∞) ^ 64⟩
    ∃ res : AdmissibleBudget (pqxdhKeyIndMachineReq smallSetup smallQueryProfile.b),
      res.w = 64 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 20 ∧ res.advice = 2 ^ 20 ∧
      ∀ sc : PqxdhScenario smallSetup, sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110 →
        let ov := pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd smallSetup smallQueryProfile.b res
        (a.Holds sc smallQueryProfile.b res ov →
          ∀ A : BoundedAdv (KeyIndAdversary smallSetup) smallQueryProfile.b,
            res.Realizes (keyIndSpec smallSetup) res.n smallQueryProfile.b.q_total A.1.run →
            sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 60) ∧
        (∀ A : BoundedAdv (KeyIndAdversary smallSetup) smallQueryProfile.b,
          res.Realizes (keyIndSpec smallSetup) res.n smallQueryProfile.b.q_total A.1.run →
          1 / (2 : ℝ≥0∞) ^ 60 < sc.keyIndRoAdvantage A.1 →
            a.AnyBroken sc smallQueryProfile.b res ov) :=
  ⟨smallPqxdhBudget64, rfl, rfl, rfl, rfl, fun sc hδ =>
    ⟨pqxdh_small64_concrete_secure_proved sc hδ,
     pqxdh_small64_attack_refutes_hardness sc hδ⟩⟩

/-- Showcase 4 — Small `w = 64` PQXDH `Auth1Key` `≤ 1 / 2 ^ 62 + pqxdhAuthMacForgeryTerm smallSetup`
(with exact `pqxdhAuthMacForgeryTerm smallSetup = 1 / 2 ^ 59`) + contrapositive refutation. -/
theorem showcase_pqxdh_auth1Key_small_64 :
    let b : QueryBudget := ⟨1, 1, 2, 1⟩
    let a : PqxdhAuthConcreteAssumptions :=
      ⟨1 / (2 : ℝ≥0∞) ^ 72, 1 / (2 : ℝ≥0∞) ^ 72, 1 / (2 : ℝ≥0∞) ^ 72, 1 / (2 : ℝ≥0∞) ^ 72,
       1 / (2 : ℝ≥0∞) ^ 72, 1 / (2 : ℝ≥0∞) ^ 72, 1 / (2 : ℝ≥0∞) ^ 72⟩
    pqxdhAuthMacForgeryTerm smallSetup = 1 / (2 : ℝ≥0∞) ^ 59 ∧
    ∃ res : AdmissibleBudget (pqxdhAuthMachineReq smallSetup b),
      res.w = 64 ∧ res.n = 2 ^ 19 ∧ res.steps = 2 ^ 20 ∧ res.advice = 2 ^ 20 ∧
      ∀ sc : PqxdhScenario smallSetup, sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110 →
        let ov := pqxdhAuthOverhead PqxdhAdvice.default.auth smallSetup b res
        (a.Holds sc b res ov → ∀ A : BoundedAdv (AuthAdversary smallSetup) b,
          res.Realizes (authSpec smallSetup) res.n b.q_total A.1.run →
          sc.auth1KeyAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 62 + pqxdhAuthMacForgeryTerm smallSetup) ∧
        (∀ A : BoundedAdv (AuthAdversary smallSetup) b,
          res.Realizes (authSpec smallSetup) res.n b.q_total A.1.run →
          1 / (2 : ℝ≥0∞) ^ 62 + pqxdhAuthMacForgeryTerm smallSetup < sc.auth1KeyAdvantage A.1 →
            a.AnyBroken sc b res ov) :=
  ⟨pqxdhAuthMacForgeryTerm_smallSetup, smallAuthBudget64, rfl, rfl, rfl, rfl, fun sc hδ =>
    ⟨pqxdh_auth1Key_small64_concrete_secure_proved sc hδ,
     pqxdh_auth1Key_small64_attack_refutes_hardness sc hδ⟩⟩

/-- Showcase 5 — Small `w = 64` single-session `SessionSecure` (`ℓ = 64, qep = 1, q = 1`)
`≤ 1 / 2 ^ 40` + contrapositive refutation. -/
theorem showcase_session_small_64 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (sc : SessionScenario Pt 64) (hqep : sc.qep = 1) :
    let qp : SessionQueryProfile := ⟨1, by omega⟩
    ∃ res : AdmissibleBudget (sc.machineReq qp),
      res.w = 64 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 20 ∧ res.advice = 2 ^ 20 ∧
      ∀ (A : SessAdvA 64), MakesAtMostQueries A qp.q → SMHonestSendCoins A →
        res.RealizesBudget (SessGA 64) sc.gameAnsBudget qp.q A →
        ∀ (assump : SessionConcreteAssumptions),
          assump.totalBound sc qp ≤ 1 / (2 : ℝ≥0∞) ^ 41 →
          sc.δ_spqr ≤ 1 / (2 : ℝ≥0∞) ^ 42 →
          let ov := sc.overhead SessionAdvice.default qp res
          (assump.Holds sc qp res.w ov → sc.advantage A ≤ 1 / (2 : ℝ≥0∞) ^ 40) ∧
          (1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage A → assump.AnyBroken sc qp res.w ov) :=
  ⟨smallSessionBudget64For sc hqep, rfl, rfl, rfl, rfl, fun A hQ hHC hR assump hB hK =>
    ⟨fun hH => session_small64_concrete_secure_proved sc hqep A hQ hHC hR assump hH hB hK,
     fun hAtk => session_small64_attack_refutes_hardness sc hqep A hQ hHC hR assump hB hK hAtk⟩⟩

/-- Showcase 6 — Small `w = 64` Main CLI Clause 1 (`≤ 1 / 2 ^ 40`, zero ROM heuristic)
+ contrapositive refutation. -/
theorem showcase_cli_small64_clause1 {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧ CliPqxdhElfCorrect elf ∧
      ∀ (sc : CliScenario .kyber1024 smallSetup 64), sc.qep = 1 →
        ∃ res : AdmissibleBudget (sc.machineReq CliAdvice.default smallQueryProfile),
          res.w = 64 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 20 ∧ res.advice = 2 ^ 20 ∧
          ∀ (A : CliGameAdversary smallSetup 64 (BitVec 512)),
            smallQueryProfile.BoundsCli A →
            CliHonestSendCoins A →
            res.RealizesBudget (BhCliGA smallSetup 64) sc.gameAnsBudget smallQueryProfile.qTot
              (cliGameAdversaryReassoc A) →
            ∀ (sessAssump : SessionMPrimConcreteAssumptions),
              let ov := sc.overhead CliAdvice.default smallQueryProfile res
              let ki := keyIndRealMPrimClaim 64 X25519Pt smallSetup
                (KemChoice.kyber1024.modelPrimsBundle 64) res.w res.n ov.T_ki ov.D_B
                (smallQueryProfile.b_ki smallSetup) ov.cAdvK (1 / (2 : ℝ≥0∞) ^ 43)
              sessAssump.boundSum sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
              sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuck elf)) A ≤
                1 / (2 : ℝ≥0∞) ^ 43 →
              (ki.Holds → sessAssump.Holds sc smallQueryProfile res.w ov →
                sc.advantage (cliRun elf) A ≤ 1 / (2 : ℝ≥0∞) ^ 40) ∧
              (1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage (cliRun elf) A →
                ki.Broken ∨ sessAssump.AnyBroken sc smallQueryProfile res.w ov) := by
  rcases cli_small64_clause1_concrete_secure_proved hL4 with ⟨elf, hParse, hCorr, hSec⟩
  rcases cli_small64_clause1_attack_refutes_hardness hL4 with ⟨elf', hParse', _, hAtk⟩
  have hElf : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst elf'
  refine ⟨elf, hParse, hCorr, fun sc hqep =>
    ⟨smallCliBudget64For sc hqep, rfl, rfl, rfl, rfl,
      fun A hBnd hHC hRAM sessAssump hSessBud hKem hExc =>
        ⟨fun hKi hSess => hSec sc hqep A hBnd hHC hRAM sessAssump hKi hSess hSessBud hKem hExc,
         fun hBreak => hAtk sc hqep A hBnd hHC hRAM sessAssump hSessBud hKem hExc hBreak⟩⟩⟩

/-- Showcase 7 — Small `w = 64` `keygen`-backed Main CLI Clause 1 at `keygenSmallSetup`
(`SetupMatchesKeygen`: `N_id = 2, N_recv = 1, N_opk = 2 ≤ 100`, `≤ 1 / 2 ^ 40`, zero ROM
heuristic) + contrapositive refutation. -/
theorem showcase_cli_keygen_small64_clause1 {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes) :
    ∃ elf, ElfImage.parse bytes = .ok elf ∧
      ∀ (sc : KeygenCliScenario keygenSmallSetup 64), sc.qep = 1 →
        ∃ res : AdmissibleBudget (sc.machineReq CliAdvice.default smallQueryProfile),
          res.w = 64 ∧ res.n = 2 ^ 16 ∧ res.steps = 2 ^ 20 ∧ res.advice = 2 ^ 20 ∧
          ∀ (A : CliGameAdversary keygenSmallSetup 64 (BitVec 512)),
            smallQueryProfile.BoundsKeygenCli A →
            CliHonestSendCoins A →
            res.RealizesBudget (BhKeygenCliGA keygenSmallSetup 64) sc.gameAnsBudget
              smallQueryProfile.qTot (cliGameAdversaryReassoc A) →
            ∀ (sessAssump : SessionMPrimConcreteAssumptions),
              let ov := sc.overhead CliAdvice.default smallQueryProfile res
              let ki := keyIndRealMPrimClaim 64 X25519Pt keygenSmallSetup
                (keygenModelPrimsBundle 64) res.w res.n ov.T_ki ov.D_B
                (smallQueryProfile.b_ki keygenSmallSetup) ov.cAdvK (1 / (2 : ℝ≥0∞) ^ 43)
              sessAssump.boundSumKeygen sc smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
              sc.kemFailureTerms smallQueryProfile ≤ 1 / (2 : ℝ≥0∞) ^ 43 →
              sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A ≤
                1 / (2 : ℝ≥0∞) ^ 43 →
              (ki.Holds → sessAssump.HoldsKeygen sc smallQueryProfile res.w ov →
                sc.advantage (cliRun elf) A ≤ 1 / (2 : ℝ≥0∞) ^ 40) ∧
              (1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage (cliRun elf) A →
                ki.Broken ∨ sessAssump.AnyBrokenKeygen sc smallQueryProfile res.w ov) := by
  rcases cli_keygen_small64_clause1_concrete_secure_proved hL4 with ⟨elf, hParse, hSec⟩
  rcases cli_keygen_small64_clause1_attack_refutes_hardness hL4 with ⟨elf', hParse', hAtk⟩
  have hElf : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
  subst elf'
  refine ⟨elf, hParse, fun sc hqep =>
    ⟨keygenSmallCliBudget64For sc hqep, rfl, rfl, rfl, rfl,
      fun A hBnd hHC hRAM sessAssump hSessBud hKem hExc =>
        ⟨fun hKi hSess => hSec sc hqep A hBnd hHC hRAM sessAssump hKi hSess hSessBud hKem hExc,
         fun hBreak => hAtk sc hqep A hBnd hHC hRAM sessAssump hSessBud hKem hExc hBreak⟩⟩⟩

end Computational.Proofs.WordRAM.Abstract.CleanTheoremsIndex
