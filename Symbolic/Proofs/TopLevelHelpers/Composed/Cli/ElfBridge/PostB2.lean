/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ModelB2 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Transfer -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.Statement
import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers

/-!
# Whole-Process `PqModelPostB2` and `CompRefinesCli` Bridge (`ElfBridge.PostB2`)

Discharges all 16 clauses of `PqModelPostB2 interp realPEParams` on non-`none` outcomes of
`cliRun elf` from `CliExtendedElfCorrect elf` and lifts `comp_refines_cli_model_b2` across
`RealHooksAgreeOnInput` to `CompRefinesCli HooksMatchPlaced (elfRel elf)`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (wirePrekey wireWhisper)
open CryptoVerification.SignalSession (
  CliHooks Inputs Outcome cliRun filesOf pqRecvInputs realPEParams
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli (
  CliTurn CompRefinesCli CompRefinesCliForAt ExternContractsHoldCli FilesVisible
  HooksMatchInterpretation HooksMatchPlaced PqModelPostB2 PqModelRelB2 TraceInv
  comp_refines_cli_model_b2 comp_refines_cli_model_b2_real compRefinesCliR_of_inv elfRelGuarded
  initDirs parseBundleFiles realCliHooks runFnToRelation traces_transfer_sim
)
open LibsignalBinary.Proofs.Cli.Spec (
  CliExtendedElfCorrect SessMatchesPm pkToE? pqSessionOf
)
open Symbolic.Proofs.Refinement.Composed.Cli (pksmParse_parsePreKey_cases)
open Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge (traceInv_of_real_postB2)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers (
  defaultExtras exited_of_outcomeOrExcusedAbort exited_of_outcomeOrExcusedAbort_eq_self
  filesVisibleRaw_of_filesVisible filesVisibleRaw_pqInitInputs filesVisibleRaw_pqRecvInputs
  filesVisibleRaw_pqSendInputs loadableFiles_of_filesVisible parseBundleFiles_eq_parseBundleDir
  pqFieldsMatch_iff_sessMatchesPm pqRecvMatchingFieldsModel_eq_pqRecvMatchingPmModel
  preKeyOfBody?_eq_pksmParse_bind_pkToE? scrubAgree_of_eq
)

/-! ## `PqModelPostB2` at `realPEParams` -/

/-- Discharges all 16 clauses of `PqModelPostB2 interp realPEParams i o` from
`CliExtendedElfCorrect elf`, `FilesVisible i.files`, and `cliRun elf i = some o`. -/
theorem pqModelPostB2_of_extendedCorrect {elf : ElfImage}
    (hext : CliExtendedElfCorrect elf)
    (interp : ExternInterpretation)
    {i : Inputs} {o : Outcome}
    (hvis : FilesVisible i.files)
    (hr : cliRun elf i = some o) :
    PqModelPostB2 interp realPEParams i o :=
  { init := fun X st b t hwf hsess heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (((hext.pqxdh_correct X).1 st hwf).1 b t hsess) heq hvis
        (filesVisibleRaw_pqInitInputs realPEParams st b t)
      exact hout
    send := fun st m coins hwf hlen heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (((hext.pqxdh_correct defaultExtras).1 st hwf).2.1 m coins hlen) heq hvis
        (filesVisibleRaw_pqSendInputs realPEParams st m coins)
      exact hout
    recvWhisper := fun st body rc hwf hlen heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (((hext.pqxdh_correct defaultExtras).1 st hwf).2.2.1 body rc hlen) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wireWhisper :: body) rc)
      exact hout
    recvPrekey := fun X st m rc hwf hlen hmatch heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (((hext.pqxdh_correct X).1 st hwf).2.2.2.1 m rc hlen hmatch) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      exact hout
    recvPrekeyNoMatch := fun X st x g m rc hwf hsess hlen hnomatch heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        ((hext.pqxdh_correct X).2.1 st hwf x g hsess m rc hlen hnomatch) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      exact hout
    recvOther := fun st c rc hwf hlen hw hp heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (((hext.pqxdh_correct defaultExtras).1 st hwf).2.2.2.2.1 c rc hlen hw hp) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st c rc)
      exact hout
    recvPrekeyNoMatchSession := fun X st x g m rc hwf hsess hlen hcap hnomatch heq => by
      have hout := exited_of_outcomeOrExcusedAbort hr
        (hext.canonicalNoMatch X st hwf x g hsess m rc hlen hnomatch) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      simp only [Nat.not_lt.mpr hcap, ↓reduceIte] at hout
      exact hout.2
    recvOverStdinCap := fun st body rc hwf hlen hover heq =>
      exited_of_outcomeOrExcusedAbort
        (Pred := (· = .exited 2 []
          (filesOf (pqRecvInputs realPEParams st (wirePrekey :: body) rc).files)))
        hr (hext.recvOverStdinCap st hwf body rc hlen hover) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
    recvPrekeyReject := fun st body rc hwf hlen hcap hnone heq => by
      have hpnone : pksmParse body = none := by
        rcases pksmParse_parsePreKey_cases body with ⟨hp, _⟩ | ⟨_, _, _, hq, _⟩
        · exact hp
        · rw [hnone] at hq
          cases hq
      have hout := exited_of_outcomeOrExcusedAbort hr
        (hext.pksmParseNone st hwf body rc hlen hpnone) heq hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
      simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using hout
    recvPrekeyUntyped := fun st body _ rc hwf hlen hcap hq hnone hnomatch heq => by
      rcases pksmParse_parsePreKey_cases body with ⟨_, hq_none⟩ | ⟨pm, _, hpm, hq', _⟩
      · rw [hq] at hq_none
        cases hq_none
      · cases hq.symm.trans hq'
        have huntyped : pkToE? pm = none := by
          have hb := (preKeyOfBody?_eq_pksmParse_bind_pkToE? body).symm.trans hnone
          simpa [hpm] using hb
        have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm :=
          fun x g hs hsm =>
            hnomatch x g hs ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mpr hsm)
        have hout := exited_of_outcomeOrExcusedAbort hr
          (hext.untypedReject st hwf body pm rc hlen hpm huntyped hnsm) heq hvis
          (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
        simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using hout
    recvPrekeyMatching := fun st x g body _ rc hwf hsess hlen hcap hq hfm heq => by
      rcases pksmParse_parsePreKey_cases body with ⟨_, hq_none⟩ | ⟨pm, _, hpm, hq', _⟩
      · rw [hq] at hq_none
        cases hq_none
      · cases hq.symm.trans hq'
        have hsm : SessMatchesPm (pqSessionOf x g) pm :=
          (pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp hfm
        rw [pqRecvMatchingFieldsModel_eq_pqRecvMatchingPmModel realPEParams st x g rc hq hpm]
        have hout := exited_of_outcomeOrExcusedAbort hr
          (hext.matchingPathB st x g body pm rc hwf hsess hlen hpm hsm) heq hvis
          (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
        simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using hout
    recvPrekeyParsed := fun X st body m rc hwf hlen hcap hm hinner hmatch heq => by
      have hbind := (preKeyOfBody?_eq_pksmParse_bind_pkToE? body).symm.trans hm
      cases hpm : pksmParse body with
      | none =>
        rw [hpm] at hbind
        cases hbind
      | some pm =>
        rw [hpm] at hbind
        have hout := exited_of_outcomeOrExcusedAbort hr
          (hext.validMatch X st hwf body pm m rc hlen hpm hbind hinner hmatch) heq hvis
          (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
        simpa only [Nat.not_lt.mpr hcap, ↓reduceIte] using hout
    recvPrekeyParsedNoMatch := fun X st x g body m rc hwf hsess hlen hcap hm hinner hnomatch heq => by
      have hbind := (preKeyOfBody?_eq_pksmParse_bind_pkToE? body).symm.trans hm
      cases hpm : pksmParse body with
      | none =>
        rw [hpm] at hbind
        cases hbind
      | some pm =>
        rw [hpm] at hbind
        have hout := exited_of_outcomeOrExcusedAbort hr
          (hext.validOver X st hwf x g hsess body pm m rc hlen hpm hbind hinner hnomatch) heq hvis
          (filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc)
        simp only [Nat.not_lt.mpr hcap, ↓reduceIte] at hout
        exact hout
    initFiles := fun X st files b t hwf hsess hb hcap hparse heq =>
      scrubAgree_of_eq (exited_of_outcomeOrExcusedAbort_eq_self hr
        (hext.initFiles X st files b t i heq
          (filesVisibleRaw_of_filesVisible hvis) (loadableFiles_of_filesVisible hvis)
          hwf hsess hb hcap ((parseBundleFiles_eq_parseBundleDir (filesOf files)).symm.trans hparse)))
    initOverFileCap := fun st files t hwf hsess hb hover heq =>
      exited_of_outcomeOrExcusedAbort_eq_self hr
        (hext.initOverFileCap st files t i heq
          (filesVisibleRaw_of_filesVisible hvis) (loadableFiles_of_filesVisible hvis)
          hwf hsess hb hover)
    initReject := fun st files t hwf hsess hb hparse heq =>
      exited_of_outcomeOrExcusedAbort_eq_self hr
        (hext.initReject st files t i heq
          (filesVisibleRaw_of_filesVisible hvis) (loadableFiles_of_filesVisible hvis)
          hwf hsess hb ((parseBundleFiles_eq_parseBundleDir (filesOf files)).symm.trans hparse)) }

/-! ## Lifting `comp_refines_cli_model_b2` across `RealHooksAgreeOnInput` -/

theorem traceInv_elfRel_pqModelRelB2 {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    (hext : ExternContractsHoldCli interp)
    (hAgree : HooksMatchInterpretation interp W)
    (hr : ProtocolSetupWF r) :
    ∃ I : CliTurn → Prop,
      I (CliTurn.init (initDirs interp r)) ∧
      TraceInv (elfRelGuarded elf interp W) (PqModelRelB2 interp ⟨W.C, W.Q⟩) interp r I :=
  traceInv_of_real_postB2
    (Rel₀ := runFnToRelation (cliRun elf))
    (P := ⟨W.C, W.Q⟩) (P₀ := realPEParams)
    hext hAgree hr
    (fun hvis hRel => pqModelPostB2_of_extendedCorrect hextElf interp hvis hRel)

theorem compRefinesCli_elfRel_of_extendedCorrect {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf) :
    CompRefinesCli HooksMatchPlaced (elfRelGuarded elf) :=
  compRefinesCliR_of_inv
    (fun _interp W hext ⟨hAgree, _, _⟩ =>
      ⟨⟨W.C, W.Q⟩, hAgree, fun _r hr => traceInv_elfRel_pqModelRelB2 hextElf hext hAgree hr⟩)
    comp_refines_cli_model_b2

theorem compRefinesCliReal_elfRel_of_extendedCorrect {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf) :
    CompRefinesCliForAt (fun interp => elfRelGuarded elf interp realCliHooks) := by
  intro interp hext hmatch r hr
  obtain ⟨T, hS⟩ := comp_refines_cli_model_b2_real interp hext hmatch r hr
  obtain ⟨I, hI0, hI⟩ := traceInv_elfRel_pqModelRelB2 hextElf hext hmatch hr
  exact ⟨T, fun evs htr hinv =>
    hS evs (traces_transfer_sim hI.toTraceSim ⟨rfl, hI0⟩ htr) hinv⟩

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2
