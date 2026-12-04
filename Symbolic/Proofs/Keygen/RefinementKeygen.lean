/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Specifications.Security.Binary
public import Symbolic.Specifications.Security.Model
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Misc.Fixpoint
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Misc.Fixpoint
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity
import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import Symbolic.Proofs.Keygen.BootBridge
import Symbolic.Proofs.Keygen.MilestoneN0
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Keygen.PqPartyInvN
import Symbolic.Proofs.Keygen.Preservation
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Keygen.SlotEnv
import Symbolic.Proofs.Keygen.SlotInit
import Symbolic.Proofs.Keygen.SlotRecvNo
import Symbolic.Proofs.Keygen.SlotRecvProm
import Symbolic.Proofs.Keygen.SlotRecvWTop
import Symbolic.Proofs.Keygen.SlotSend
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Parametric Directory-Opaque `keygen` Refinement & Security Assembly (`S07`)

Assembles the parametric (ELF-bytes-generic, zero `CliElf.lean` import!) proofs of:
1. `real_prims_admissible_kg_proof : RealPrimsAdmissibleKg`;
2. `comp_refines_cli_keygen_of_extendedCorrect`: lifts `CliExtendedBinaryCorrect bytes` (extended
   with `keygen` + `DirReadEquiv` in `C19`) via `S01`–`S06` to `CompRefinesCliKeygenBinary bytes`;
3. `signal_session_secure_keygen_of_refines`: transfers `AllModelSecurityQueriesHold` across
   `CompRefinesCliKeygenBinary bytes` via `S04` (`setupActN_reachable_and_secure`) to
   `SignalSessionSecureKeygen bytes`;
4. `signal_session_secure_full_of_both`: `0-sorry` conjunction combining `SignalSessionSecure` and
   `SignalSessionSecureKeygen` into `SignalSessionSecureFull bytes`.

Instantiation at pinned `cliElfBytes` lives exclusively in existing `CliElfLib` modules
(`RefinementElf.lean`, `RealPrims.lean`, `Symbolic/Theorems/{Refinement,Security}.lean`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.RefinementKeygen

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics OpkNetOK Step StepsWF VisByteLayout VisEntry VisKnown
  aliceVis_known bobOpkPk bobOpkPk_known bobVis_known decVis_known encDraws encDraws_kind
  encSendEntry exposures_known lastSent lastSent_known newSent_known opkNetOK_append_other
  opkNetOK_nil pendingPreKey runSteps stepView visKnown_of_kind
)
open DY.Libsignal.Composed.Refinement.Keygen (
  AllSecurityQueriesHoldOnHwTraceKeygen BundlePreKeyIdsKg CliEventKg CompRefinesCliKeygenBinary
  ExplainsKeygen HwAttackerKnowsKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen
  RealPrimsAdmissibleKg invertEntryKg runTraceN setupTraceN
)
open DY.Libsignal.Composed.Security (
  AllModelSecurityQueriesHold SignalSessionSecure
)
open DY.Libsignal.PQXDH (
  PQXDHEvent breakDH breakKEM invertDH invertKEM registerCorruptIdentity
)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedBinaryCorrect)
open Symbolic.Proofs.Keygen.Preservation (comp_refinement_preservation_cli_keygen)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness (real_prims_admissible_witness)
open Symbolic.Swarm.COMPOSED.CompInv (spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE NetMsgAt Preserves composed_reachable_induction)

/-! ## Bridge 1 & Bridge 2: `KeygenRunMatchesModel`, Boot Progress, and `PostBootCliCorrectFor` -/

private theorem keygen_inputsEquivRaw_of_keygenInputsFor
    (addr : CryptoVerification.SignalSession.Address) {n : Nat} (hn : n ≤ 100)
    (coins : HwBytes) (hlen : coins.length = CryptoVerification.SignalSession.keygenTapeLen n)
    {i : Inputs}
    (hin : DY.Libsignal.Composed.Refinement.Keygen.KeygenInputsFor addr n coins i) :
    let inp := CryptoVerification.SignalSession.pqKeygenInputsFor addr n ⟨coins, hlen⟩
    LibsignalBinary.Proofs.SignalSession.Cli.Parity.InputsEquivRaw i inp ∧
    LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesVisibleRaw i.files ∧
    LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesVisibleRaw inp.files ∧
    (∀ f ∈ i.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f) ∧
    (∀ f ∈ inp.files, LibsignalBinary.Proofs.SignalSession.Cli.Parity.LoadableFile f) := by
  dsimp only
  refine ⟨⟨hin.1, hin.2.1, hin.2.2.1, fun p => ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_cases hstd : p ∈ CryptoVerification.SignalSession.stdioPaths
    · have hstd_m : Arm64.normalizePath p ∈
          CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath :=
        List.mem_map_of_mem hstd
      simp [CryptoVerification.SignalSession.filesOf, CryptoVerification.SignalSession.fsView, hstd_m]
    · exact hin.2.2.2.1 p hstd
  · intro f hf
    exact ⟨(hin.2.2.2.2 f hf).1, (hin.2.2.2.2 f hf).2.1⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.pqKeygenInputsFor, List.mem_singleton] at hf
    subst hf; dsimp only
    exact ⟨by decide, by decide⟩
  · intro f hf
    exact ⟨⟨(hin.2.2.2.2 f hf).2.2.1, (hin.2.2.2.2 f hf).2.2.2.1⟩, (hin.2.2.2.2 f hf).2.2.2.2⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.pqKeygenInputsFor, List.mem_singleton] at hf
    subst hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show Arm64.hasLeadingSlash CryptoVerification.SignalSession.coinsFile = false; decide
    · show Arm64.hasDotDot CryptoVerification.SignalSession.coinsFile = false; decide
    · show coins.length ≤ Arm64.MAX_LFS_FILESIZE
      unfold Arm64.MAX_LFS_FILESIZE
      rw [hlen]
      unfold CryptoVerification.SignalSession.keygenTapeLen
      omega

private theorem keygenRunMatchesModel_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf) :
    Symbolic.Proofs.Keygen.BootBridge.KeygenRunMatchesModel
      (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) := by
  intro P addr n coins i rawDir haddr hn hlen hin hrel
  obtain ⟨heq, hvis_i, hvis_inp, hload_i, hload_inp⟩ :=
    keygen_inputsEquivRaw_of_keygenInputsFor addr hn coins hlen hin
  have hrun_eq : CryptoVerification.SignalSession.cliRun elf i =
      CryptoVerification.SignalSession.cliRun elf
        (CryptoVerification.SignalSession.pqKeygenInputsFor addr n ⟨coins, hlen⟩) :=
    LibsignalBinary.Proofs.Cli.Spec.cliRun_eq_of_inputsEquivRaw elf heq hvis_i hvis_inp hload_i hload_inp
  have hrun_inp : CryptoVerification.SignalSession.cliRun elf
      (CryptoVerification.SignalSession.pqKeygenInputsFor addr n ⟨coins, hlen⟩) =
      some (.exited 0 [] rawDir) :=
    hrun_eq.symm.trans hrel
  have hup := hext.keygenFor P addr n haddr hn ⟨coins, hlen⟩
  rcases hup with ⟨o, ho_run, ho_eq⟩ | ⟨hnone, _⟩
  · have hEq : Outcome.exited 0 [] rawDir =
        LibsignalBinary.Proofs.Cli.AddressParamDefs.pqKeygenExpectedOutcomeFor
          CryptoVerification.SignalSession.realPEParams P addr n ⟨coins, hlen⟩ :=
      (Option.some.inj (hrun_inp.symm.trans ho_run)).trans ho_eq
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqKeygenExpectedOutcomeFor at hEq
    dsimp only at hEq ⊢
    injection hEq
  · cases hrun_inp.symm.trans hnone

private theorem cliElfProgressKeygen_boot {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf) :
    ∀ (me : CryptoVerification.SignalSession.Address) (n : Nat) (coins : HwBytes) (i : Inputs),
      DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress me → n ≤ 100 →
      coins.length = DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen n →
      DY.Libsignal.Composed.Refinement.Keygen.KeygenInputsFor me n coins i →
      (∃ d, CryptoVerification.SignalSession.cliRun elf i = some (.exited 0 [] d)) ∨
        CryptoVerification.SignalSession.CliReachesSampleNttStuckKeygen elf i := by
  intro me n coins i haddr hn hlen hin
  have hlen' : coins.length = CryptoVerification.SignalSession.keygenTapeLen n := hlen
  obtain ⟨heq, hvis_i, hvis_inp, hload_i, hload_inp⟩ :=
    keygen_inputsEquivRaw_of_keygenInputsFor me hn coins hlen' hin
  have hrun_eq :=
    LibsignalBinary.Proofs.Cli.Spec.cliRun_eq_of_inputsEquivRaw elf heq hvis_i hvis_inp hload_i hload_inp
  have hstuck_iff :=
    LibsignalBinary.Proofs.Cli.Spec.cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw elf
      heq hvis_i hvis_inp hload_i hload_inp
  rcases hext.keygenFor .A me n haddr hn ⟨coins, hlen'⟩ with ⟨o, ho_run, ho_eq⟩ | ⟨_, hstuck⟩
  · left
    rw [hrun_eq, ho_run, ho_eq]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqKeygenExpectedOutcomeFor
    exact ⟨_, rfl⟩
  · exact Or.inr (hstuck_iff.mpr hstuck)

private theorem vec32_drop1_of_take33_eq_rk {b : HwBytes} {v : List.Vector (BitVec 8) 32}
    (h : b.take 33 = 5#8 :: v.toList) :
    DY.Libsignal.Composed.Refinement.vec32 (b.drop 1) = v := by
  rcases v with ⟨l, hl_v⟩
  cases b with
  | nil => cases h
  | cons _ rest =>
    dsimp only [List.Vector.toList] at h
    have hrest : rest.take 32 = l := (List.cons.inj h).2
    have hlen : 32 ≤ rest.length := by
      have hl := congrArg List.length hrest
      rw [List.length_take, hl_v] at hl
      omega
    have heq : (rest ++ List.replicate 32 0#8).take 32 = l := by
      rw [List.take_append_of_le_length hlen, hrest]
    dsimp only [List.drop_succ_cons, List.drop_zero, DY.Libsignal.Composed.Refinement.vec32]
    exact Subtype.ext heq

private theorem pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    (st : CryptoVerification.SignalSession.PqParty)
    (x : CryptoVerification.E2E.RecordExtras) (g : CryptoGames.LibsignalSession.GhostState HwBytes)
    {body : HwBytes} {q : DY.Libsignal.Composed.Refinement.PreKeyFields}
    {pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage} (rc : BitVec 256)
    (hq : DY.Libsignal.Composed.Refinement.parsePreKey body = some q)
    (hpm : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = some pm) :
    Symbolic.Proofs.Keygen.SlotEnv.pqRecvMatchingFieldsModelFor W aA aB st x g q rc =
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvMatchingPmModelFor W aA aB st x g pm rc := by
  rcases Symbolic.Proofs.Refinement.Composed.Cli.pksmParse_parsePreKey_cases body with
    ⟨hnone, _⟩ | ⟨pm', q', hpm', hq', ha⟩
  · rw [hpm] at hnone; cases hnone
  · cases hpm.symm.trans hpm'
    cases hq.symm.trans hq'
    have hik : (⟨⟨DY.Libsignal.Composed.Refinement.vec32 (q.identityKey.drop 1)⟩⟩ :
        CryptoGames.LibsignalSession.IdentityKey) = pm.identityKey := by
      rcases pm with ⟨_, _, _, _, _, _, ⟨⟨ikBytes⟩⟩, _, _⟩
      exact congrArg (fun v => (⟨⟨v⟩⟩ : CryptoGames.LibsignalSession.IdentityKey))
        (vec32_drop1_of_take33_eq_rk ha.identityKey_take33_eq)
    unfold Symbolic.Proofs.Keygen.SlotEnv.pqRecvMatchingFieldsModelFor
      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvMatchingPmModelFor
    rw [hik, ha.inner_eq]; rfl

private theorem postBootCliCorrectFor_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf) :
    Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor
      (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) := by
  refine
    { init := fun aA aB hpair X st b t i code out files hwf hsess hval hargv hstdin hfs hrel => ?_
      send := fun aA aB hpair st m coins i code out files hwf hm hval hargv hstdin hfs hrel => ?_
      recvWhisper := fun aA aB hpair st body rc i code out files hwf hbody hval hargv hstdin hfs hrel => ?_
      recvOther := fun aA aB hpair st c rc i code out files hwf hc hnw hnp hval hargv hstdin hfs hrel => ?_
      recvOverStdinCap := fun aA aB hpair st body rc i code out files hwf hlen hover hval hargv hstdin hfs hrel => ?_
      recvPrekeyReject := fun aA aB hpair st body rc i code out files hwf hbody hle hpnone hval hargv hstdin hfs hrel => ?_
      recvPrekeyUntyped := fun aA aB hpair st body q rc i code out files hwf hbody hle hq hpre hnomatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyMatching := fun aA aB hpair st x g body q rc i code out files hwf hsess hbody hle hq hmatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyParsed := fun aA aB hpair X st body m rc i code out files hwf hbody hle hpre hmlt hmatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyParsedNoMatch := fun aA aB hpair X st x g body m rc i code out files hwf hsess hbody hle hpre hmlt hnomatch hval hargv hstdin hfs hrel => ?_ }
  · have hflat := LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b
    obtain ⟨hcap, hparse⟩ := LibsignalBinary.Proofs.Cli.MainBridge3.publicBundleOf_withinCap_and_parse b
    exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.initFilesFor X hpair st _ b t i hwf hsess hflat hcap hparse
        ⟨hval, hargv, hstdin, hfs⟩)
  · exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.sendFor hpair st hwf m coins i hm ⟨hval, hargv, hstdin, hfs⟩)
  · exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.recvWhisperFor hpair st hwf body rc i hbody ⟨hval, hargv, hstdin, hfs⟩)
  · exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.recvOtherFor hpair st hwf c rc i hc hnw hnp ⟨hval, hargv, hstdin, hfs⟩)
  · exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.recvOverStdinCapFor hpair st hwf body rc i (by omega) hover
        ⟨hval, hargv, hstdin, hfs⟩)
  · have hpm_none : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body = none := by
      rcases Symbolic.Proofs.Refinement.Composed.Cli.pksmParse_parsePreKey_cases body with
        ⟨h1, _⟩ | ⟨_, _, _, hq, _⟩
      · exact h1
      · rw [hpnone] at hq; cases hq
    have hres := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
      hrel (hext.extendedFor.pksmParseNoneFor hpair st hwf body rc i hbody hpm_none
        ⟨hval, hargv, hstdin, hfs⟩)
    rw [ite_eq_right (by omega)] at hres
    exact hres
  · rcases Symbolic.Proofs.Refinement.Composed.Cli.pksmParse_parsePreKey_cases body with
      ⟨_, hqnone⟩ | ⟨pm, q', hpm, hq', _⟩
    · rw [hq] at hqnone; cases hqnone
    · cases Option.some.inj (hq.symm.trans hq')
      have hpk_none : LibsignalBinary.Proofs.Cli.Spec.pkToE? pm = none := by
        have h := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.preKeyOfBody?_eq_pksmParse_bind_pkToE? body
        rw [hpre, hpm] at h; exact h.symm
      have hnsm : ∀ x g, st.session = some (x, g) →
          ¬ LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g) pm :=
        fun x g hs hsm => hnomatch x g hs
          ((Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.pqFieldsMatch_iff_sessMatchesPm
            x g hq hpm).mpr hsm)
      have hres := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
        hrel (hext.extendedFor.untypedRejectFor hpair st hwf body pm rc i hbody hpm hpk_none hnsm
          ⟨hval, hargv, hstdin, hfs⟩)
      rw [ite_eq_right (by omega)] at hres
      exact hres
  · rcases Symbolic.Proofs.Refinement.Composed.Cli.pksmParse_parsePreKey_cases body with
      ⟨_, hqnone⟩ | ⟨pm, q', hpm, hq', _⟩
    · rw [hq] at hqnone; cases hqnone
    · cases Option.some.inj (hq.symm.trans hq')
      have hsm : LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm
          (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g) pm :=
        (Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.pqFieldsMatch_iff_sessMatchesPm
          x g hq hpm).mp hmatch
      have hres := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
        hrel (hext.extendedFor.matchingPathBFor hpair st x g body pm rc i hwf hsess hbody hpm hsm
          ⟨hval, hargv, hstdin, hfs⟩)
      rw [pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor _ _ _ _ _ _ _ hq hpm]
      rw [ite_eq_right (by omega)] at hres
      exact hres
  · have hbind := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.preKeyOfBody?_eq_pksmParse_bind_pkToE? body
    rw [hpre] at hbind
    cases hpm : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body with
    | none => rw [hpm] at hbind; cases hbind
    | some pm =>
      rw [hpm] at hbind
      have hpk : LibsignalBinary.Proofs.Cli.Spec.pkToE? pm = some m := hbind.symm
      have hres := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
        hrel (hext.extendedFor.validMatchFor X hpair st hwf body pm m rc i hbody hpm hpk hmlt hmatch
          ⟨hval, hargv, hstdin, hfs⟩)
      rw [ite_eq_right (by omega)] at hres
      exact hres
  · have hbind := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.preKeyOfBody?_eq_pksmParse_bind_pkToE? body
    rw [hpre] at hbind
    cases hpm : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse body with
    | none => rw [hpm] at hbind; cases hbind
    | some pm =>
      rw [hpm] at hbind
      have hpk : LibsignalBinary.Proofs.Cli.Spec.pkToE? pm = some m := hbind.symm
      obtain ⟨o₁, hcond, hodeq⟩ :=
        Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.exited_of_outcomeOrExcusedAbort_self
          hrel (hext.extendedFor.validOverFor X hpair st hwf x g hsess body pm m rc i hbody hpm hpk hmlt hnomatch
            ⟨hval, hargv, hstdin, hfs⟩)
      rw [ite_eq_right (by omega)] at hcond
      exact ⟨o₁, hcond.1, hcond.2, hodeq⟩

/-! ## Bridge 3: Unified `FsReadEquiv`, `PqxdhPartyInSpecDomainFor`, and Post-Boot Progress -/

private def dirsFold_rk (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) a

private def filesFold_rk (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private theorem dirsFold_rk_cons (d : String) (ds : List String) (a : Arm64.FsState) :
    dirsFold_rk (d :: ds) a =
      dirsFold_rk ds ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a) := rfl

private theorem filesFold_rk_cons (p : String) (bs : HwBytes) (rest : List (String × HwBytes))
    (a : Arm64.FsState) :
    filesFold_rk ((p, bs) :: rest) a =
      filesFold_rk rest
        ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))) := rfl

private theorem initFsState_cliProcessInputs_files_rk (i : Inputs) (p : String) :
    (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs i)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold_rk i.files (dirsFold_rk i.dirs {})).entries (Arm64.normalizePath p) :=
  rfl

private theorem dropLast_map_rk {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (by simp : y :: rest ≠ [])]
    rw [List.dropLast_cons_of_ne_nil (by simp : (f y :: List.map f rest) ≠ [])]
    exact congrArg (f x :: ·) (dropLast_map_rk f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_props_rk : ∀ (p q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast → q ≠ [] ∧ q <+: p ∧ q.length < p.length
  | [], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | [_], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | s :: t :: rest, q, h => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes at h
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_rk] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q', hq', rfl⟩
    · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
    · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_rk (t :: rest) q' hq'
      rcases hpre with ⟨suf, hsuf⟩
      exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp only [List.length_cons] at hlt ⊢; omega⟩

private theorem mem_nonEmptyPrefixes_dropLast_of_prefix_rk : ∀ (p q : Arm64.FsPath),
    q ≠ [] → q <+: p → q.length < p.length →
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast
  | [], _, _, _, hlt => by simp at hlt
  | [_], q, hq, _, hlt => by
    rcases q with _ | ⟨_, _⟩
    · exact absurd rfl hq
    · simp at hlt
  | s :: t :: rest, q, hq, hpre, hlt => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_rk]
    simp only [List.mem_cons, List.mem_map]
    rcases q with _ | ⟨x, xs⟩
    · exact absurd rfl hq
    · rcases hpre with ⟨suf, hsuf⟩
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, hsuf'⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        refine Or.inr ⟨y :: ys, mem_nonEmptyPrefixes_dropLast_of_prefix_rk (t :: rest) (y :: ys)
          (by simp) ⟨suf, hsuf'⟩ (by simp at hlt ⊢; omega), rfl⟩

private theorem setEntry_dir_foldl_eq_rk (ps : List Arm64.FsPath) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    (ps.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries q =
      if q ∈ ps then some .dir else a.entries q := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    by_cases hmem : q ∈ ps
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false, Arm64.FsState.setEntry]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]

private theorem filesFold_rk_step_entries (p : String) (bs : HwBytes) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))).entries q =
      if q = Arm64.normalizePath p then some (.file bs)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast then some .dir
      else a.entries q := by
  change (if q == Arm64.normalizePath p then some (.file bs)
    else (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = _
  rw [setEntry_dir_foldl_eq_rk]
  by_cases hq : q = Arm64.normalizePath p <;> simp [hq]

private theorem empty_fs_entries_ne_nil_rk (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = none
  have : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr hq
  simp [this]

private theorem filesFold_rk_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold_rk files a).entries q =
        match (filesFold_rk files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil =>
    intro a
    simp only [filesFold_rk, List.foldl_nil, empty_fs_entries_ne_nil_rk q hq]
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    intro a
    rw [filesFold_rk_cons, filesFold_rk_cons]
    have ih1 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs)))
    have ih0 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ({} : Arm64.FsState)).setFile p (some (.file bs)))
    rw [ih1, ih0]
    cases hrest : (filesFold_rk rest {}).entries q with
    | some e => rfl
    | none =>
      rw [filesFold_rk_step_entries, filesFold_rk_step_entries, empty_fs_entries_ne_nil_rk q hq]
      split_ifs <;> rfl

private theorem filesFold_rk_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_rk files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir →
      (filesFold_rk l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l
    induction l with
    | nil => intro a ha h; exact absurd h ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha h
      rw [filesFold_rk_cons] at h
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      by_cases hstep : step.entries q = some .dir
      · rw [filesFold_rk_step_entries] at hstep
        split_ifs at hstep with h1 h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_rk (Arm64.normalizePath p) q h2
          exact ⟨(p, bs), List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih step hstep h
        exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil_rk q hq]; simp) hdir

private theorem filesFold_rk_maximal_is_file (files : List (String × HwBytes))
    {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold_rk files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold_rk l a).entries q = some (.file bs) := by
    intro l
    induction l with
    | nil =>
      intro a ha _
      rcases ha with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha hno
      rw [filesFold_rk_cons]
      have hnp : q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast :=
        hno (p, bs) (List.mem_cons_self ..)
      have hno_rest : ∀ g ∈ rest,
          q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
        fun g hg => hno g (List.mem_cons_of_mem _ hg)
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      have hstep_e : step.entries q =
          if q = Arm64.normalizePath p then some (.file bs) else a.entries q := by
        rw [filesFold_rk_step_entries]; simp [hnp]
      by_cases hqp : q = Arm64.normalizePath p
      · exact ih step (Or.inl ⟨bs, by rw [hstep_e]; simp [hqp]⟩) hno_rest
      · apply ih step _ hno_rest
        rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hstep_e]; simp [hqp, hbs0]⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact absurd hfq.symm hqp
          · exact Or.inr ⟨f, hf', hfq⟩
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_filesOf_below_of_entries_dir_rk {files : List (String × HwBytes)}
    (hvis : DY.Libsignal.Composed.Refinement.Keygen.FilesVisibleKg files) {q : Arm64.FsPath}
    (hq : q ≠ []) (hdir : (filesFold_rk files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      CryptoVerification.SignalSession.filesOf files p' = some bs := by
  obtain ⟨f0, hf0, hpre0, hlt0⟩ := filesFold_rk_dir_exists_strict_ext files hq hdir
  have hmax : ∀ (S : List (String × HwBytes)),
      (∃ f ∈ S, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length) →
      ∃ fm ∈ S, q <+: Arm64.normalizePath fm.1 ∧ q.length < (Arm64.normalizePath fm.1).length ∧
        ∀ g ∈ S, q <+: Arm64.normalizePath g.1 →
          (Arm64.normalizePath g.1).length ≤ (Arm64.normalizePath fm.1).length := by
    intro S
    induction S with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons x xs ih =>
      intro hex
      by_cases hxs : ∃ f ∈ xs, q <+: Arm64.normalizePath f.1 ∧
          q.length < (Arm64.normalizePath f.1).length
      · obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := ih hxs
        by_cases hx_ok : q <+: Arm64.normalizePath x.1 ∧
            (Arm64.normalizePath fm.1).length < (Arm64.normalizePath x.1).length
        · refine ⟨x, List.mem_cons_self .., hx_ok.1, by omega, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hfm_max g hg' hgp) (Nat.le_of_lt hx_ok.2)
        · refine ⟨fm, List.mem_cons_of_mem _ hfm_mem, hfm_pre, hfm_lt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · by_contra hgt; exact hx_ok ⟨hgp, by omega⟩
          · exact hfm_max g hg' hgp
      · obtain ⟨f, hf, hpre, hlt⟩ := hex
        rcases List.mem_cons.mp hf with rfl | hf'
        · refine ⟨f, List.mem_cons_self .., hpre, hlt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · by_cases hltg : q.length < (Arm64.normalizePath g.1).length
            · exact absurd ⟨g, hg', hgp, hltg⟩ hxs
            · omega
        · exact absurd ⟨f, hf', hpre, hlt⟩ hxs
  obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := hmax files ⟨f0, hf0, hpre0, hlt0⟩
  have hnoext : ∀ g ∈ files,
      Arm64.normalizePath fm.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast := by
    intro g hg hdrop
    obtain ⟨_, hpg, hltg⟩ := nonEmptyPrefixes_dropLast_props_rk (Arm64.normalizePath g.1) _ hdrop
    have hqg : q <+: Arm64.normalizePath g.1 := List.IsPrefix.trans hfm_pre hpg
    have hle := hfm_max g hg hqg
    omega
  obtain ⟨bs, hbs⟩ := filesFold_rk_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold CryptoVerification.SignalSession.filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne : (Arm64.normalizePath fm.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr hfm_vis.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (match (filesFold_rk files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

private theorem dirsFold_entries_rk {dirs : List String}
    (hp : ∀ d ∈ dirs, ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
      pref ∈ dirs.map Arm64.normalizePath)
    (hself : ∀ d ∈ dirs, Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d))
    (q : Arm64.FsPath) :
    (dirsFold_rk dirs {}).entries q =
      if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none := by
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold_rk ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds
    induction ds with
    | nil => intro a; simp [dirsFold_rk]
    | cons d ds ih =>
      intro a
      rw [dirsFold_rk_cons, ih, setEntry_dir_foldl_eq_rk]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) <;> simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ dirs.map Arm64.normalizePath := by
    constructor
    · rintro ⟨d, hd, hq'⟩; exact hp d hd q hq'
    · intro hq'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'
      exact ⟨d, hd, hself d hd⟩
  by_cases hm : q ∈ dirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · have hnm : ¬ ∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) :=
      fun h => hm (hiff.mp h)
    simp only [hnm, hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) =
      if q = [] then some (Arm64.FsEntry.dir) else none
    cases q <;> rfl

private theorem filesOf_eq_fileOfEntry_filesFold_rk (files : List (String × HwBytes)) (p : String)
    (hnstd : Arm64.normalizePath p ∉ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    CryptoVerification.SignalSession.filesOf files p =
      match (filesFold_rk files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs
      | _ => none := by
  unfold CryptoVerification.SignalSession.filesOf CryptoVerification.SignalSession.fsView
  simp only [hnstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne' : (Arm64.normalizePath p).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesFold_rk_not_file_of_forall_ne (l : List (String × HwBytes)) (q : Arm64.FsPath)
    (hne_l : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) :
    ∀ bs, (filesFold_rk l {}).entries q ≠ some (.file bs) := by
  have hgen : ∀ l : List (String × HwBytes), (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      ∀ a : Arm64.FsState, (∀ bs0, a.entries q ≠ some (.file bs0)) →
        ∀ bs1, (filesFold_rk l a).entries q ≠ some (.file bs1) := by
    intro l
    induction l with
    | nil => intro _ a ha bs1; exact ha bs1
    | cons kv rest ih =>
      intro hne' a ha
      apply ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
      intro bs0
      rw [filesFold_rk_step_entries]
      have hne_kv : q ≠ Arm64.normalizePath kv.1 := (hne' kv (List.mem_cons_self ..)).symm
      simp only [hne_kv, ↓reduceIte]
      split_ifs
      · intro hc; cases hc
      · exact ha bs0
  refine hgen l hne_l {} fun bs0 => ?_
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

private theorem fsReadEquiv_of_dirReadEquiv_dirs_rk
    {dirs : List String} {ref i : Inputs}
    (hdirs_cases : dirs = CryptoVerification.SignalSession.partyDirs ∨
      dirs = CryptoVerification.SignalSession.partyDirs ++ [CryptoVerification.SignalSession.bundleDir])
    (href_dirs : ref.dirs = dirs) (hi_dirs : i.dirs = dirs)
    (hreg : Symbolic.Swarm.CREF.Cli.RegularFileList ref.files)
    (hpref_in : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ dirs.map Arm64.normalizePath)
    (hvis : DY.Libsignal.Composed.Refinement.Keygen.FilesVisibleKg i.files)
    (hdeq : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf ref.files)
      (CryptoVerification.SignalSession.filesOf i.files)) :
    CryptoVerification.SignalSession.FsReadEquiv
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs ref))
      (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs i)) := by
  have hdirs_fold : ∀ q : Arm64.FsPath,
      (dirsFold_rk dirs {}).entries q =
        if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none := by
    rcases hdirs_cases with rfl | rfl
    · exact dirsFold_entries_rk (by decide) (by decide)
    · exact dirsFold_entries_rk (by decide) (by decide)
  have hlr_in_dirs : ["last-resort-kyber-pre-keys"] ∈ dirs.map Arm64.normalizePath := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have hdirs_len_or_pub : ∀ q ∈ dirs.map Arm64.normalizePath,
      q.length = 1 ∨ q.head? = some "public" := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have hstd_not_dirs : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
      q ∉ dirs.map Arm64.normalizePath := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have href_not_dir : ∀ {q : Arm64.FsPath}, q ≠ [] → q ∉ dirs.map Arm64.normalizePath →
      (filesFold_rk ref.files {}).entries q ≠ some .dir := by
    intro q hq hnd hdir
    obtain ⟨f, hf, hpre, hlt⟩ := filesFold_rk_dir_exists_strict_ext ref.files hq hdir
    exact hnd (hpref_in f hf q (mem_nonEmptyPrefixes_dropLast_of_prefix_rk _ q hq hpre hlt))
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ dirs.map Arm64.normalizePath → q.head? ≠ some "public" →
      (filesFold_rk i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir_rk hvis hq hdir
    have hnpub' : CryptoVerification.SignalSession.isPublicPath p' = false := by
      unfold CryptoVerification.SignalSession.isPublicPath
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨suf, hsuf⟩
        rw [← hsuf]
        have hq0 : q0 ≠ "public" := fun h => hnpub (by simp [h])
        simp [hq0]
    have hnbk' : ¬ CryptoVerification.SignalSession.isBaseKeysPath p' := by
      rintro ⟨id, heq⟩
      have hnp : Arm64.normalizePath p' =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        rw [heq]; unfold CryptoVerification.SignalSession.baseKeysFile
        exact Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases qs with _ | ⟨q1, qs'⟩
        · rcases hpre' with ⟨suf, hsuf⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          have hq0 : q0 = "last-resort-kyber-pre-keys" := hsuf.1
          subst hq0; exact hnd hlr_in_dirs
        · simp at hlt'
    have hfo_ref : CryptoVerification.SignalSession.filesOf ref.files p' = some bs' := by
      rw [hdeq.1 p' hnpub' hnbk']; exact hfo_i
    obtain ⟨f, hf, hfp, _⟩ := Symbolic.Swarm.CREF.Cli.mem_of_filesOf_eq_some hreg hfo_ref
    have hq_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [hfp]
      exact mem_nonEmptyPrefixes_dropLast_of_prefix_rk (Arm64.normalizePath p') q hq hpre' hlt'
    exact hnd (hpref_in f hf q hq_dl)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files_rk, initFsState_cliProcessInputs_files_rk,
        href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [filesFold_rk_entries_vs_empty ref.files (Arm64.normalizePath p) hne,
          filesFold_rk_entries_vs_empty i.files (Arm64.normalizePath p) hne]
      have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
        unfold CryptoVerification.SignalSession.isPublicPath at hnpub
        cases hnp : Arm64.normalizePath p with
        | nil => simp
        | cons x xs =>
          rw [hnp] at hnpub; simp only [List.head?_cons]
          intro hx; injection hx with hx'; subst hx'; simp at hnpub
      by_cases hstd : Arm64.normalizePath p ∈
          CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath
      · have hnotdir := hstd_not_dirs _ hstd
        have hnone_ref : (filesFold_rk ref.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_rk ref.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (href_not_dir hne hnotdir)
            | file bs =>
              exact absurd h (filesFold_rk_not_file_of_forall_ne ref.files _
                (fun f hf he => (hreg f hf).2.1 (he ▸ hstd)) bs)
        have hnone_i : (filesFold_rk i.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_rk i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (hno_extra_dir_i _ hne hnotdir hnpub_hd)
            | file bs =>
              exact absurd h (filesFold_rk_not_file_of_forall_ne i.files _
                (fun f hf he => (hvis f hf).2.1 (he ▸ hstd)) bs)
        rw [hnone_ref, hnone_i]
      · have hfo_eq : CryptoVerification.SignalSession.filesOf ref.files p =
            CryptoVerification.SignalSession.filesOf i.files p := hdeq.1 p hnpub hnbk
        rw [filesOf_eq_fileOfEntry_filesFold_rk ref.files p hstd hne,
            filesOf_eq_fileOfEntry_filesFold_rk i.files p hstd hne] at hfo_eq
        cases href_e : (filesFold_rk ref.files {}).entries (Arm64.normalizePath p) with
        | some e1 =>
          cases e1 with
          | file bs1 =>
            rw [href_e] at hfo_eq
            cases hi_e : (filesFold_rk i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hi_e] at hfo_eq; cases hfo_eq
            | some e2 =>
              cases e2 with
              | dir => rw [hi_e] at hfo_eq; cases hfo_eq
              | file bs2 => rw [hi_e] at hfo_eq; injection hfo_eq with hbs; subst hbs; rfl
          | dir =>
            rw [href_e] at hfo_eq
            have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath := by
              by_contra hnd; exact href_not_dir hne hnd href_e
            cases hi_e : (filesFold_rk i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hdirs_fold]; simp [hpd]
            | some e2 =>
              cases e2 with
              | dir => rfl
              | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
        | none =>
          rw [href_e] at hfo_eq
          cases hi_e : (filesFold_rk i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e2 =>
            cases e2 with
            | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
            | dir =>
              have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath := by
                by_contra hnd; exact hno_extra_dir_i _ hne hnd hnpub_hd hi_e
              rw [hdirs_fold]; simp [hpd]
  · intro id
    have hbk_norm : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      unfold CryptoVerification.SignalSession.baseKeysFile
      exact Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
    have hne : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ≠ [] := by
      rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ∉
        dirs.map Arm64.normalizePath := by
      intro hm
      rcases hdirs_len_or_pub _ hm with h1 | h2 <;> (rw [hbk_norm] at *; simp at *)
    have hnpub_hd :
        (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ≠
          some "public" := by
      rw [hbk_norm]; simp
    have hstd : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ∉
        CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath := by
      rw [hbk_norm]; intro hm
      have : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
          q.length = 1 := by decide
      have h1 := this _ hm; simp at h1
    rw [initFsState_cliProcessInputs_files_rk, initFsState_cliProcessInputs_files_rk,
        href_dirs, hi_dirs]
    have hemp : (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hne
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_rk_entries_vs_empty ref.files _ hne,
        filesFold_rk_entries_vs_empty i.files _ hne, hdirs_fold]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold_rk ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold_rk i.files _ hstd hne] at hget
    cases href_e : (filesFold_rk ref.files {}).entries
        (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
    | none =>
      rw [href_e] at hget
      cases hi_e : (filesFold_rk i.files {}).entries
          (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
      | none => exact Or.inl rfl
      | some e2 =>
        cases e2 with
        | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
        | file bs2 =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inl rfl, Or.inr (by rw [← hget])⟩
    | some e1 =>
      cases e1 with
      | dir => exact absurd href_e (href_not_dir hne hnd)
      | file bs1 =>
        rw [href_e] at hget
        cases hi_e : (filesFold_rk i.files {}).entries
            (Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)) with
        | none =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inr (by rw [hget]), Or.inl rfl⟩
        | some e2 =>
          cases e2 with
          | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
          | file bs2 =>
            rw [hi_e] at hget; dsimp only [Option.getD] at hget
            exact Or.inl (by rw [hget])

private theorem reachablePqxdhSessionWithAddrs_of_for_rk
    {W : CryptoVerification.E2E.PEParams} {aA aB : CryptoVerification.SignalSession.Address}
    {me : CryptoVerification.E2E.LocalIdentity} {x : CryptoVerification.E2E.RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState HwBytes}
    (h : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.ReachablePqxdhSessionWithAddrs W
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA)
      me x g := by
  induction h with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

private theorem textBytes_validCliAddress_le_fileCap_rk
    {a : CryptoVerification.SignalSession.Address}
    (ha : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress a) :
    (CryptoVerification.SignalSession.textBytes a.text).length ≤
      CryptoVerification.SignalSession.fileCapBytes := by
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha]
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha).2
  unfold CryptoVerification.SignalSession.fileCapBytes; omega

private theorem addrOfParty_eq_addrOfPair_rk {ks : KeygenSetup} {p : Participant}
    {st : CryptoVerification.SignalSession.PqParty}
    (hp : st.party = Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf ks p) :
    LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party =
      DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr p ∧
    LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other =
      DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr p := by
  rw [hp]
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf
    DY.Libsignal.Composed.Refinement.Cli.addrOfPair
    DY.Libsignal.Composed.Refinement.Cli.peerOfPair
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem wfPqFor_of_partyInvFor_rk {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    {accepted : List HwBytes} {p : Participant}
    {st : CryptoVerification.SignalSession.PqParty}
    {d : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hP : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp CryptoVerification.SignalSession.realPEParams
      ks accepted p st d)
    (hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg d) :
    LibsignalBinary.Proofs.Cli.AddressParamDefs.PqxdhPartyInSpecDomainFor
      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st := by
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
  refine Symbolic.Proofs.Keygen.SlotEnv.wfPqFor_of_partyInvFor hwf hP hbnd ?_
  rw [← hmy_eq, ← hpr_eq]
  have hmy_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party) := by
    cases st.party
    · exact hwf.2.1.1
    · exact hwf.2.1.2.1
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      CryptoVerification.SignalSession.realPEParams
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
      (textBytes_validCliAddress_le_fileCap_rk hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.aliceAddr ks.bobAddr)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.bobAddr ks.aliceAddr) st
      (fun x g hsess => by
        obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _⟩ := hP.session_reach x g hsess
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_for_rk hR₀, hs₀⟩)
  intro f hf hnbk
  apply hcap f _ hnbk
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
  unfold LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf ⊢
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · left; rw [Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; left; exact h
  · right; right; right; right; left; exact h
  · right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; right; left; exact h
  · right; right; right; right; right; right; right; right
    rcases h with ⟨l, ⟨⟨i, k, seen⟩, hmem, rfl⟩, hl⟩
    refine ⟨_, ⟨(i, k, seen), hmem, rfl⟩, ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact List.mem_cons_self ..
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

private theorem regularFileList_encodeDirFor_rk (W : CryptoVerification.E2E.PEParams)
    (aA aB : CryptoVerification.SignalSession.Address) (st : CryptoVerification.SignalSession.PqParty)
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other)) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) ∧
    ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
  have h1 : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      (Arm64.normalizePath f.1 ≠ [] ∧
       Arm64.normalizePath f.1 ∉ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath ∧
       (∀ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
       (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
         ∃ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, pref = [d])) ∧
      (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath) := by
    intro f hf
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.addressFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.identityKeyPairFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by
          simp [CryptoVerification.SignalSession.registrationIdFile, Arm64.normalizePath,
            Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h
        have hnp := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · cases hs : st.session with
      | none => simp [hs] at h
      | some _ =>
        simp only [hs, List.mem_singleton] at h; subst h
        have hnp := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
          ["signed-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
            i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
          ["one-time-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
            i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
      · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _
          (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
  exact ⟨fun f hf => (h1 f hf).1, fun f hf => (h1 f hf).2⟩

private theorem regularFileList_coins_rk (bs : HwBytes) :
    Symbolic.Swarm.CREF.Cli.RegularFileList [(CryptoVerification.SignalSession.coinsFile, bs)] ∧
    ∀ f ∈ [(CryptoVerification.SignalSession.coinsFile, bs)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath := by
  refine ⟨Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro f hf pref hp
  rw [List.mem_singleton.mp hf] at hp
  simp [CryptoVerification.SignalSession.coinsFile, Arm64.normalizePath, Arm64.splitSlash,
    Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp

private theorem regularFileList_of_bundleFilesFlat_rk {files : List (String × HwBytes)}
    (hflat : LibsignalBinary.Proofs.Cli.Spec.BundleFilesFlatRaw files) :
    Symbolic.Swarm.CREF.Cli.RegularFileList files ∧
    (∀ f ∈ files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ∈ (CryptoVerification.SignalSession.partyDirs ++
        [CryptoVerification.SignalSession.bundleDir]).map Arm64.normalizePath) ∧
    (∀ id : BitVec 32, CryptoVerification.SignalSession.filesOf files
      (CryptoVerification.SignalSession.baseKeysFile id) = none) := by
  have hreg : Symbolic.Swarm.CREF.Cli.RegularFileList files := by
    intro f hf
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  refine ⟨hreg, ?_, ?_⟩
  · intro f hf pref hp
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf
    rw [hnp] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map_cons, List.map_nil,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.mem_singleton] at hp
    subst hp; decide
  · intro id
    apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
    intro f hf heq
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf
    have hbk : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      simpa [CryptoVerification.SignalSession.baseKeysFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
          (by decide) (by decide) (by decide) (by decide)
    rw [hbk, hnp] at heq
    exact absurd (List.cons.inj heq).1 (by decide)

private theorem regularFileList_bundleFromPublic_rk
    (d : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      (DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic d kpkChoice opkChoice) ∧
    ∀ id : BitVec 32, CryptoVerification.SignalSession.filesOf
      (DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic d kpkChoice opkChoice)
      (CryptoVerification.SignalSession.baseKeysFile id) = none := by
  have h1 : ∀ f ∈ DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic d kpkChoice opkChoice,
      ∃ nm, Arm64.normalizePath f.1 = [CryptoVerification.SignalSession.bundleDir, nm] := by
    intro f hf
    unfold DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic at hf
    cases opkChoice with
    | none =>
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h | h | h | h <;> (rw [h]; dsimp only)
      · exact ⟨"identity-key", by decide⟩
      · exact ⟨"registration-id", by decide⟩
      · exact ⟨"signed-pre-key", by decide⟩
      · exact ⟨"kyber-pre-key", by decide⟩
    | some oid =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (h | h | h | h) | h <;> (rw [h]; dsimp only)
      · exact ⟨"identity-key", by decide⟩
      · exact ⟨"registration-id", by decide⟩
      · exact ⟨"signed-pre-key", by decide⟩
      · exact ⟨"kyber-pre-key", by decide⟩
      · exact ⟨"one-time-pre-key", by decide⟩
  have hreg : Symbolic.Swarm.CREF.Cli.RegularFileList
      (DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic d kpkChoice opkChoice) := by
    intro f hf
    obtain ⟨nm, hnp⟩ := h1 f hf
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  refine ⟨hreg, fun id => Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg fun f hf heq => ?_⟩
  obtain ⟨nm, hnp⟩ := h1 f hf
  have hbk : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
    simpa [CryptoVerification.SignalSession.baseKeysFile] using
      Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
  rw [hbk, hnp] at heq
  exact absurd (List.cons.inj heq).1 (by decide)

private theorem regularFileList_encodeDirForAddrs_rk
    (W : CryptoVerification.E2E.PEParams) (myAddr : CryptoVerification.SignalSession.Address)
    {peerAddr : CryptoVerification.SignalSession.Address}
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress peerAddr)
    (st : CryptoVerification.SignalSession.PqParty) :
    Symbolic.Swarm.CREF.Cli.RegularFileList
      (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact Symbolic.Swarm.CREF.Cli.regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact Symbolic.Swarm.CREF.Cli.regularFile_two
        (Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact Symbolic.Swarm.CREF.Cli.regularFile_two
        (Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)

private theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    (st : CryptoVerification.SignalSession.PqParty)
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st))
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)) := by
  have hreg2 := regularFileList_encodeDirForAddrs_rk W
    (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party) hpeer st
  cases hseen : seen with
  | cons hd tl =>
    have heq : LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st =
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st := by
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]; rfl
    rw [heq]; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | nil =>
    have heq : LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st =
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st ++
          [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])] := by
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor
        Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
      simp [CryptoVerification.SignalSession.baseKeysBytes, List.append_assoc]; rfl
    have hreg_bk : Symbolic.Swarm.CREF.Cli.RegularFileList
        [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])] := by
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32) =
          ["last-resort-kyber-pre-keys", toString (1#32 : BitVec 32).toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") (1#32 : BitVec 32).toNat
            (by decide) (by decide) (by decide) (by decide)
      exact Symbolic.Swarm.CREF.Cli.regularFile_two hnp (by decide)
    rw [heq]
    constructor
    · intro p _ hnbk
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk p]
      have hnone : CryptoVerification.SignalSession.filesOf
          [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])] p = none := by
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_bk
        intro f hf heq_p; rw [List.mem_singleton.mp hf] at heq_p; exact hnbk ⟨1#32, heq_p⟩
      rw [hnone, Option.none_or]
    · intro i
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg2 hreg_bk
        (CryptoVerification.SignalSession.baseKeysFile i)]
      have hnone2 : CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)
          (CryptoVerification.SignalSession.baseKeysFile i) = none := by
        have hnp_i : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
              (by decide) (by decide) (by decide) (by decide)
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg2
        intro f hf heq_p
        rw [hnp_i] at heq_p
        unfold Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs at hf
        rw [hklr, hseen] at hf
        simp only [List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | rfl
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.addressFile = ["address"] by decide] at heq_p
          simp at heq_p
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.identityKeyPairFile = ["identity-key-pair"] by decide] at heq_p
          simp at heq_p
        · dsimp only at heq_p
          rw [show Arm64.normalizePath CryptoVerification.SignalSession.registrationIdFile = ["registration-id"] by decide] at heq_p
          simp at heq_p
        · cases hp' : st.peerId with
          | none => simp [hp'] at h
          | some _ =>
            simp only [hp', List.mem_singleton] at h; subst h
            rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at heq_p
            simp at heq_p
        · cases hs : st.session with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs, List.mem_singleton] at h; subst h
            rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at heq_p
            simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile j) =
              ["signed-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
                j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile j) =
              ["one-time-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
                j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile j) =
              ["one-time-kyber-pre-keys", toString j.toNat] := by
            simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
              Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
                (d := "one-time-kyber-pre-keys") (suf := "") j.toNat
                (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · have hne_lr := Symbolic.Swarm.CREF.Cli.baseKeysFile_norm_ne_lr 1#32 i
          rw [hnp_i] at hne_lr; exact hne_lr heq_p.symm
      rw [hnone2]
      by_cases hi : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32)
      · rw [Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg_bk]; simp [hi]
      · have hnone_bk : CryptoVerification.SignalSession.filesOf
            [(CryptoVerification.SignalSession.baseKeysFile 1#32, [])]
            (CryptoVerification.SignalSession.baseKeysFile i) = none := by
          apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_bk
          intro f hf heq_p; rw [List.mem_singleton.mp hf] at heq_p; exact hi heq_p
        rw [hnone_bk]; rfl

private theorem isFsTwin_pqInputsFor_of_inputsForKg_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    {st : CryptoVerification.SignalSession.PqParty}
    {d : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    {cmd : CryptoVerification.SignalSession.Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes}
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : CryptoVerification.SignalSession.DirReadEquiv d
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)))
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hcmd_eq : c.cmd = cmd)
    (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = CryptoVerification.SignalSession.bundleDir)
    (hstdin_eq : c.stdin = stdin)
    (hcoins_eq : c.coins = coins)
    (hreg_refExtra : Symbolic.Swarm.CREF.Cli.RegularFileList refExtra)
    (hpref_refExtra : ∀ f ∈ refExtra,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor
          W aA aB st cmd refExtra coins stdin).dirs.map Arm64.normalizePath)
    (hreg_cbun : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hbun_eq : CryptoVerification.SignalSession.filesOf c.bundle =
      CryptoVerification.SignalSession.filesOf refExtra)
    (hbun_bk_none : ∀ id : BitVec 32,
      CryptoVerification.SignalSession.filesOf refExtra
        (CryptoVerification.SignalSession.baseKeysFile id) = none) :
    LibsignalBinary.Proofs.Cli.Spec.IsFsTwin
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin)
      i := by
  let ref := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin
  have hval : CryptoVerification.SignalSession.InputsFsValid i :=
    Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin hdir_init
  have hargv : i.argv = ref.argv := by rw [hin.1, hcmd_eq]; rfl
  have hstdin : i.stdin = ref.stdin := by rw [hin.2.2.1, hstdin_eq]; rfl
  have hdirs_cases : ref.dirs = CryptoVerification.SignalSession.partyDirs ∨
      ref.dirs = CryptoVerification.SignalSession.partyDirs ++ [CryptoVerification.SignalSession.bundleDir] := by
    have h1 : ∀ c₀ : CryptoVerification.SignalSession.Cmd,
        (∀ peer dir, c₀ = .init peer dir → dir = CryptoVerification.SignalSession.bundleDir) →
        (CryptoVerification.SignalSession.partyDirs ++
          match c₀ with | .init _ dir => [dir] | _ => []) =
            CryptoVerification.SignalSession.partyDirs ∨
        (CryptoVerification.SignalSession.partyDirs ++
          match c₀ with | .init _ dir => [dir] | _ => []) =
            CryptoVerification.SignalSession.partyDirs ++ [CryptoVerification.SignalSession.bundleDir] := by
      intro c₀ hc₀
      cases c₀ with
      | init peer dir => exact Or.inr (by rw [hc₀ peer dir rfl])
      | keygen _ _ | send _ | recv _ => exact Or.inl (by simp)
    exact h1 cmd (fun peer dir hc => hdir_init peer dir (hcmd_eq.trans hc))
  have hi_dirs : i.dirs = ref.dirs := by rw [hin.2.1, hcmd_eq]; rfl
  obtain ⟨hreg_ed, hpref_ed⟩ := regularFileList_encodeDirFor_rk W aA aB st hpeer
  obtain ⟨hreg_c, hpref_c⟩ := regularFileList_coins_rk coins
  have hreg_ref : Symbolic.Swarm.CREF.Cli.RegularFileList ref.files :=
    (hreg_ed.append hreg_refExtra).append hreg_c
  have hpref_sub : ∀ q ∈ CryptoVerification.SignalSession.partyDirs.map Arm64.normalizePath,
      q ∈ ref.dirs.map Arm64.normalizePath := by
    intro q hq
    rcases hdirs_cases with h | h <;> rw [h]
    · exact hq
    · simp only [List.map_append, List.mem_append]; exact Or.inl hq
  have hpref_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ ref.dirs.map Arm64.normalizePath := by
    intro f hf pref hp
    simp only [ref, LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor,
      List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hpref_sub pref (hpref_ed f h1 pref hp)
    · exact hpref_refExtra f h2 pref hp
    · exact hpref_sub pref (hpref_c f h3 pref hp)
  have hdeq_ed : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st)) d :=
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_rk W aA aB st hpeer hklr)
      (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_symm hdeq_d)
  have hdeq_files : CryptoVerification.SignalSession.DirReadEquiv
      (CryptoVerification.SignalSession.filesOf ref.files)
      (CryptoVerification.SignalSession.filesOf i.files) := by
    have href_fo : ∀ p, CryptoVerification.SignalSession.filesOf ref.files p =
        (CryptoVerification.SignalSession.filesOf [(CryptoVerification.SignalSession.coinsFile, coins)] p).or
        ((CryptoVerification.SignalSession.filesOf refExtra p).or
          (CryptoVerification.SignalSession.filesOf
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) p)) := fun p => by
      change CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++ refExtra ++
          [(CryptoVerification.SignalSession.coinsFile, coins)]) p = _
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
          Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_refExtra p]
    have hi_fo : ∀ p, p ∉ CryptoVerification.SignalSession.stdioPaths →
        CryptoVerification.SignalSession.filesOf i.files p =
        (CryptoVerification.SignalSession.filesOf [(CryptoVerification.SignalSession.coinsFile, coins)] p).or
        ((CryptoVerification.SignalSession.filesOf refExtra p).or (d p)) := fun p hp => by
      rw [hin.2.2.2.1 p hp]
      unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
      rw [hcoins_eq, Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_cbun hreg_c p, hbun_eq]
      cases CryptoVerification.SignalSession.filesOf [(CryptoVerification.SignalSession.coinsFile, coins)] p <;>
        cases CryptoVerification.SignalSession.filesOf refExtra p <;> rfl
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ CryptoVerification.SignalSession.stdioPaths
      · have hstd_m : Arm64.normalizePath p ∈
            CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath :=
          List.mem_map_of_mem hstd
        simp [CryptoVerification.SignalSession.filesOf, CryptoVerification.SignalSession.fsView, hstd_m]
      · rw [href_fo p, hi_fo p hstd, hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : CryptoVerification.SignalSession.baseKeysFile id ∉
          CryptoVerification.SignalSession.stdioPaths := by
        intro hm
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
              (by decide) (by decide) (by decide) (by decide)
        have h1 : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
            q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm); rw [hnp] at this; simp at this
      have hcoins_none : CryptoVerification.SignalSession.filesOf
          [(CryptoVerification.SignalSession.coinsFile, coins)]
          (CryptoVerification.SignalSession.baseKeysFile id) = none := by
        apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_c
        intro f hf heq
        rw [List.mem_singleton.mp hf] at heq
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
              (by decide) (by decide) (by decide) (by decide)
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide] at heq
        simp at heq
      rw [href_fo, hi_fo _ hstd, hcoins_none, hbun_bk_none id, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hval, hargv, hstdin,
    fsReadEquiv_of_dirReadEquiv_dirs_rk hdirs_cases rfl hi_dirs hreg_ref hpref_ref
      hin.2.2.2.2 hdeq_files⟩

private theorem progress_of_pqDirInvFor {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    (kb : KeygenBoot (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) ks)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg} {accepted : List HwBytes}
    (hdir : Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp
      CryptoVerification.SignalSession.realPEParams ks t accepted)
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    (hval : DY.Libsignal.Composed.Refinement.Keygen.ValidCallKeygen ks kb.rawDirB t c)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c (t.dirs c.party) i) :
    CryptoVerification.SignalSession.cliRun elf i ≠ none ∨
      CryptoVerification.SignalSession.CliReachesSampleNttStuck elf i := by
  obtain ⟨hcoins_len, hsb, hbnd, hbo, hguard⟩ := hval
  have hcaller_of : c.party = ks.alice ∨ c.party = ks.bob →
      ∃ st : CryptoVerification.SignalSession.PqParty,
        Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp CryptoVerification.SignalSession.realPEParams
          ks accepted c.party st (t.dirs c.party) := fun hp => by
    rcases hp with hca | hcb
    · rw [hca]; exact hdir.1
    · have hboF : t.bobOff = false := by
        cases h : t.bobOff
        · rfl
        · exact absurd hcb (hbo h)
      obtain ⟨stB, hB⟩ := hdir.2.1
      rw [hboF] at hB
      unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hB
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      exact ⟨stB, hcb ▸ hB⟩
  cases hcmd : c.cmd with
  | keygen _ _ => rw [hcmd] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hca, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbun_eq⟩ :=
      hguard
    obtain ⟨st, hP⟩ := hcaller_of (Or.inl hca)
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hsess_none : st.session = none := by
      have hr := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP
      rw [hca, hrec_none] at hr
      cases hs : st.session with
      | none => rfl
      | some _ => rw [hs] at hr; cases hr
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr
      exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    obtain ⟨b, hb_eq⟩ := Symbolic.Proofs.Keygen.BootBridge.keygenBoot_bundleFromPublic_eq
      (keygenRunMatchesModel_of_extendedCorrect hext) ks hwf kb kpkChoice opkChoice hchoice
    have hflat := LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b
    obtain ⟨hcap, hparse⟩ := LibsignalBinary.Proofs.Cli.MainBridge3.publicBundleOf_withinCap_and_parse b
    obtain ⟨hreg_pb, hpref_pb, hbk_pb⟩ := regularFileList_of_bundleFilesFlat_rk hflat
    have hreg_cbun := (regularFileList_bundleFromPublic_rk kb.rawDirB kpkChoice opkChoice).1
    let tape : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen := ⟨c.coins, hcoins_len⟩
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .init
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
        CryptoVerification.SignalSession.bundleDir := by
      rw [hcmd, hpeer_eq, hdir_eq, hpr_eq, hca]
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg_rk
      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hcmd_st
      (fun _ _ hc => by rw [hcmd] at hc; injection hc with _ hd; exact hd.symm.trans hdir_eq)
      hstdin_eq rfl hreg_pb hpref_pb (hbun_eq ▸ hreg_cbun) (hbun_eq ▸ hb_eq) hbk_pb
    exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
      (hext.extendedFor.initFilesFor
        Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
        hwf.2.1 st _ b tape i hwf_st hsess_none hflat hcap hparse htwin)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb
      rw [hcmd] at hsb; exact hsb
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hparty, hpeer_eq, hbun_eq, _, _⟩ := hguard
    obtain ⟨st, hP⟩ := hcaller_of hparty
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr
      exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .send
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hcmd, hpeer_eq, hpr_eq]
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg_rk (refExtra := [])
      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hcmd_st (fun _ _ hc => by rw [hcmd] at hc; cases hc)
      rfl rfl (fun _ h => by cases h) (fun _ h _ _ => by cases h)
      (by rw [hbun_eq]; exact fun _ h => by cases h) (by rw [hbun_eq])
      (fun _ => Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne
        (fun _ h => by cases h) (fun _ h _ => by cases h))
    exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
      (hext.extendedFor.sendFor hwf.2.1 st hwf_st c.stdin coinsVec i hsb' htwin)
  | recv peer =>
    have hcoins32 : c.coins.length = 32 := by rw [hcmd] at hcoins_len; exact hcoins_len
    rw [hcmd] at hguard
    obtain ⟨hparty, hpeer_eq, hbun_eq, _⟩ := hguard
    obtain ⟨st, hP⟩ := hcaller_of hparty
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr
      exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have hcoins_rc : c.coins = CryptoGames.HMAC.keyToBytes32 rc :=
      (Symbolic.Swarm.CREF.Cli.keyToBytes32_bytesToKey32 hcoins32).symm
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .recv
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hcmd, hpeer_eq, hpr_eq]
    have htwin_of : ∀ s : HwBytes, c.stdin = s →
        LibsignalBinary.Proofs.Cli.Spec.IsFsTwin
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st s rc) i := fun s hs =>
      isFsTwin_pqInputsFor_of_inputsForKg_rk (refExtra := [])
        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
        hpeer_valid hklr hdeq_d hin hcmd_st (fun _ _ hc => by rw [hcmd] at hc; cases hc)
        hs hcoins_rc (fun _ h => by cases h) (fun _ h _ _ => by cases h)
        (by rw [hbun_eq]; exact fun _ h => by cases h) (by rw [hbun_eq])
        (fun _ => Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne
          (fun _ h => by cases h) (fun _ h _ => by cases h))
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb
    rw [hcmd] at hsb
    by_cases hw : ∃ body, c.stdin = DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      have hbody_lt : body.length < 2 ^ 32 := hsb.1 body hstdin
      have hstdin_w : c.stdin = CryptoVerification.E2E.wireWhisper :: body := by
        rwa [DY.Libsignal.Composed.Refinement.Cli.ParD3.wireWhisper_eq_wireWhisperTag]
      exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
        (hext.extendedFor.recvWhisperFor hwf.2.1 st hwf_st body rc i hbody_lt (htwin_of _ hstdin_w))
    · have hnw_tag : c.stdin.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
        intro hh; cases hcs : c.stdin with
        | nil => simp [hcs] at hh
        | cons b tl =>
          simp only [hcs, List.head?_cons, Option.some.injEq] at hh
          exact hw ⟨tl, hh ▸ hcs⟩
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      by_cases hpk : ∃ body, c.stdin = CryptoVerification.E2E.wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have htwin := htwin_of _ hstdin
        rcases Symbolic.Proofs.Refinement.Composed.Cli.pksmParse_parsePreKey_cases body with
          ⟨hpnone, _⟩ | ⟨pm, q, hpm, hq, _⟩
        · exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
            (hext.extendedFor.pksmParseNoneFor hwf.2.1 st hwf_st body rc i hbody_lt hpnone htwin)
        · by_cases hsm_ex : ∃ x g, st.session = some (x, g) ∧
              LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g) pm
          · obtain ⟨x, g, hsess, hsm⟩ := hsm_ex
            exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
              (hext.extendedFor.matchingPathBFor hwf.2.1 st x g body pm rc i hwf_st hsess hbody_lt
                hpm hsm htwin)
          · have hnsm : ∀ x g, st.session = some (x, g) →
                ¬ LibsignalBinary.Proofs.Cli.Spec.SessMatchesPm (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf x g) pm :=
              fun x g hs hsm => hsm_ex ⟨x, g, hs, hsm⟩
            cases hm_pk : LibsignalBinary.Proofs.Cli.Spec.pkToE? pm with
            | none =>
              exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
                (hext.extendedFor.untypedRejectFor hwf.2.1 st hwf_st body pm rc i hbody_lt hpm hm_pk
                  hnsm htwin)
            | some m =>
              have hpre : DY.Libsignal.Composed.Refinement.Cli.preKeyOfBody? body = some m := by
                rw [Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.preKeyOfBody?_eq_pksmParse_bind_pkToE?,
                    hpm]
                exact hm_pk
              obtain ⟨q₁, hq₁, _, hminner, _, _, _, _, _, _, _⟩ :=
                DY.Libsignal.Composed.Refinement.Cli.ParD3.preKeyOfBody?_some_inv hpre
              cases Option.some.inj (hq.symm.trans hq₁)
              have hp_b : DY.Libsignal.Composed.Refinement.parsePreKeyWire
                  (CryptoVerification.E2E.wirePrekey :: body) = some q := by
                rw [DY.Libsignal.Composed.Refinement.Cli.ParD3.parsePreKeyWire_wirePrekey_cons]; exact hq
              have hmlt : m.inner.length + 2048 < 2 ^ 32 :=
                hminner ▸ hsb.2.2.1 q (hstdin ▸ hp_b)
              cases hsess : st.session with
              | none =>
                exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
                  (hext.extendedFor.validMatchFor
                    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                    hwf.2.1 st hwf_st body pm m rc i hbody_lt hpm hm_pk hmlt
                    (fun _ _ hs => by rw [hsess] at hs; cases hs) htwin)
              | some xg =>
                rcases xg with ⟨x, g⟩
                have hno_fm : ¬ DY.Libsignal.Composed.Refinement.Cli.PqFieldsMatch x g q :=
                  fun hfm => hnsm x g hsess
                    ((Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.pqFieldsMatch_iff_sessMatchesPm
                      x g hq hpm).mp hfm)
                have hnomatch : ¬ CryptoVerification.SignalSession.PqSessionMatches x g m :=
                  fun hsm => hno_fm
                    ((DY.Libsignal.Composed.Refinement.Cli.ParD3.pqFieldsMatch_iff_pqSessionMatches
                      x g hq hpre).mpr hsm)
                exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
                  (hext.extendedFor.validOverFor
                    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                    hwf.2.1 st hwf_st x g hsess body pm m rc i hbody_lt hpm hm_pk hmlt hnomatch htwin)
      · have hnw : c.stdin.head? ≠ some CryptoVerification.E2E.wireWhisper := by
          rwa [DY.Libsignal.Composed.Refinement.Cli.ParD3.wireWhisper_eq_wireWhisperTag]
        have hnp : c.stdin.head? ≠ some CryptoVerification.E2E.wirePrekey := by
          intro hh; cases hcs : c.stdin with
          | nil => simp [hcs] at hh
          | cons b tl =>
            simp only [hcs, List.head?_cons, Option.some.injEq] at hh
            exact hpk ⟨tl, hh ▸ hcs⟩
        exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.progress_of_outcomeOrExcusedAbort_self
          (hext.extendedFor.recvOtherFor hwf.2.1 st hwf_st c.stdin rc i hlen_lt hnw hnp
            (htwin_of c.stdin rfl))

/-! ## Bridge 3c: `PqDirInvFor` Reachability and `CliElfProgressKeygen` -/

private theorem peerId_eq_of_trusts_rk {st : CryptoVerification.SignalSession.PqParty}
    {pk remote : CryptoGames.LibsignalSession.IdentityKey}
    (hp : st.peerId = some pk) (ht : st.trusts remote = true) :
    remote = pk := by
  unfold CryptoVerification.SignalSession.PqParty.trusts at ht
  rw [hp] at ht
  exact (beq_iff_eq.mp (by simpa using ht)).symm

private theorem filesOf_encodeDirFor_coins_none_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    (st : CryptoVerification.SignalSession.PqParty)
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {p : String}
    (hp : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true) :
    CryptoVerification.SignalSession.filesOf
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_rk W aA aB st hpeer).1
  have hpc : Arm64.normalizePath p = ["coins"] := (beq_iff_eq.mp hp).trans (by decide)
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq; rw [hpc] at heq
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at heq; simp at heq
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq

private theorem filesOf_encodeDirFor_bundle_none_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    (st : CryptoVerification.SignalSession.PqParty)
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    {p : String} (hp : (Arm64.normalizePath p).head? = some CryptoVerification.SignalSession.bundleDir) :
    CryptoVerification.SignalSession.filesOf
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_rk W aA aB st hpeer).1
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hhd : (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir := heq ▸ hp
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_identityFile_of_valid hpeer] at hhd
      exact absurd (Option.some.inj hhd) (by decide)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer] at hhd
      exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; exact absurd (Option.some.inj hhd) (by decide)
    · have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; exact absurd (Option.some.inj hhd) (by decide)

private theorem filesOf_eq_none_of_not_samePath_coins_rk {bs : HwBytes} {p : String}
    (h : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false) :
    CryptoVerification.SignalSession.filesOf
      [(CryptoVerification.SignalSession.coinsFile, bs)] p = none := by
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne (regularFileList_coins_rk bs).1
  intro f hf heq
  rw [List.mem_singleton.mp hf] at heq
  exact absurd (beq_iff_eq.mpr heq) (by simpa [DY.Libsignal.Composed.Refinement.Keygen.samePath] using h)

private theorem filesOf_bundle_none_of_head_ne_rk {files : List (String × HwBytes)}
    (hreg : Symbolic.Swarm.CREF.Cli.RegularFileList files)
    (hhead : ∀ f ∈ files, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    {p : String} (hp : (Arm64.normalizePath p).head? ≠ some CryptoVerification.SignalSession.bundleDir) :
    CryptoVerification.SignalSession.filesOf files p = none := by
  apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  exact hp (heq ▸ hhead f hf)

private theorem filesOf_eq_none_of_same_paths_rk {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : Symbolic.Swarm.CREF.Cli.RegularFileList l₁)
    (hreg₂ : Symbolic.Swarm.CREF.Cli.RegularFileList l₂)
    (hpaths : ∀ f ∈ l₁, ∃ g ∈ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnone : CryptoVerification.SignalSession.filesOf l₂ p = none) :
    CryptoVerification.SignalSession.filesOf l₁ p = none := by
  by_cases hstd : Arm64.normalizePath p ∈
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath
  · simp [CryptoVerification.SignalSession.filesOf, CryptoVerification.SignalSession.fsView, hstd]
  · apply Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg₁
    intro f hf heq
    obtain ⟨g, hg, hfg⟩ := hpaths f hf
    have hmem_fold : ∀ (init : Option HwBytes) (l : List (String × HwBytes)),
        (∃ x ∈ l, Arm64.normalizePath p = Arm64.normalizePath x.1) →
        (l.foldl (fun acc x =>
          if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) init).isSome = true := by
      intro init l
      induction l generalizing init with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
        rintro ⟨x, hx, hxp⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp only [beq_iff_eq.mpr hxp, ↓reduceIte]
          have hsome : ∀ (l' : List (String × HwBytes)) (v : HwBytes),
              (l'.foldl (fun acc x =>
                if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) (some v)).isSome = true := by
            intro l'; induction l' with
            | nil => intro v; rfl
            | cons a tl' ih2 => intro v; simp only [List.foldl_cons]; split_ifs <;> [exact ih2 a.2; exact ih2 v]
          exact hsome tl x.2
        · exact ih _ ⟨x, hxt, hxp⟩
    have hsome := hmem_fold none l₂ ⟨g, hg, heq.trans hfg⟩
    rw [← Symbolic.Swarm.CREF.Cli.filesOf_eq_optFold hreg₂ p, hnone] at hsome
    cases hsome

private theorem scrubDir_public_eq_of_outcome_rk
    {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hreg_cbun : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    (hpub_out : ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      files path = CryptoVerification.SignalSession.filesOf i.files path) :
    ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = d path := by
  intro path hpub
  have hhd : (Arm64.normalizePath path).head? = some "public" := by
    unfold CryptoVerification.SignalSession.isPublicPath at hpub
    split at hpub
    · rename_i heq; rw [heq]; rfl
    · cases hpub
  have hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath path
      CryptoVerification.SignalSession.coinsFile = false := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
    rw [show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]
    cases h : Arm64.normalizePath path with
    | nil => rw [h] at hhd; cases hhd
    | cons x xs => rw [h] at hhd; injection hhd with hx; subst hx; rfl
  have hsb : ((Arm64.normalizePath path).head? == some CryptoVerification.SignalSession.bundleDir) = false := by
    rw [hhd]; rfl
  have hstd : path ∉ CryptoVerification.SignalSession.stdioPaths := by
    intro hm
    have h1 : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath,
        q.head? ≠ some "public" := by decide
    exact h1 _ (List.mem_map_of_mem hm) hhd
  unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
  simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hpub_out path hpub, hin.2.2.2.1 path hstd]
  unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
  rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_cbun (regularFileList_coins_rk c.coins).1 path,
      filesOf_eq_none_of_not_samePath_coins_rk hsc,
      filesOf_bundle_none_of_head_ne_rk hreg_cbun hhead_cbun (by rw [hhd]; decide),
      Option.none_or, Option.none_or]

private theorem scrubDir_after_reject_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    {st : CryptoVerification.SignalSession.PqParty}
    {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    {cmd : CryptoVerification.SignalSession.Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes} {c₁ code : Nat} {out : HwBytes}
    {k : CryptoVerification.SignalSession.PqKyberKey}
    {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : CryptoVerification.SignalSession.DirReadEquiv d
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other) st)))
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hreg_refExtra : Symbolic.Swarm.CREF.Cli.RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    (hreg_cbun : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    (hodeq : CryptoVerification.SignalSession.OutcomeDirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (CryptoVerification.SignalSession.filesOf i.files)
      (.exited c₁ [] (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin).files))
      (.exited code out files)) :
    code = c₁ ∧
    CryptoVerification.SignalSession.DirReadEquiv (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) d ∧
    ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = d path := by
  obtain ⟨hcode, _, hdeq_out, hpub_out⟩ := hodeq
  have hreg_ed := (regularFileList_encodeDirFor_rk W aA aB st hpeer).1
  have hreg_c := (regularFileList_coins_rk coins).1
  have hdeq_scrub_ed : CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st)) := by
    constructor
    · intro p hnpub hnbk
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      by_cases hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        exact (filesOf_encodeDirFor_coins_none_rk W aA aB st hpeer hsc).symm
      · have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false :=
          Bool.eq_false_iff.mpr hsc
        by_cases hsb : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = true
        · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
          exact (filesOf_encodeDirFor_bundle_none_rk W aA aB st hpeer (beq_iff_eq.mp hsb)).symm
        · have hsbF : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = false :=
            Bool.eq_false_iff.mpr hsb
          simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk]
          change CryptoVerification.SignalSession.filesOf
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++ refExtra ++
              [(CryptoVerification.SignalSession.coinsFile, coins)]) p = _
          rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
              Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_refExtra p,
              filesOf_eq_none_of_not_samePath_coins_rk hscF,
              filesOf_bundle_none_of_head_ne_rk hreg_refExtra hhead_refExtra (beq_eq_false_iff_ne.mp hsbF),
              Option.none_or, Option.none_or]
    · intro id
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
      have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath
          (CryptoVerification.SignalSession.baseKeysFile id) CryptoVerification.SignalSession.coinsFile = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
      have hsbF : ((Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ==
          some CryptoVerification.SignalSession.bundleDir) = false := by
        rw [hnp]; rfl
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id]
      change (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++ refExtra ++
          [(CryptoVerification.SignalSession.coinsFile, coins)]) _).getD [] = _
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c,
          Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_refExtra,
          filesOf_eq_none_of_not_samePath_coins_rk hscF,
          filesOf_bundle_none_of_head_ne_rk hreg_refExtra hhead_refExtra (beq_eq_false_iff_ne.mp hsbF),
          Option.none_or, Option.none_or]
  refine ⟨hcode.symm,
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans
      (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans hdeq_scrub_ed
        (dirReadEquiv_encodeDirFor_encodeDirForAddrs_rk W aA aB st hpeer hklr))
      (Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_symm hdeq_d),
    scrubDir_public_eq_of_outcome_rk hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

private theorem scrubDir_after_ok_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    {st st' : CryptoVerification.SignalSession.PqParty}
    {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    {cmd : CryptoVerification.SignalSession.Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin expOut : HwBytes} {code : Nat} {out : HwBytes}
    {k' : CryptoVerification.SignalSession.PqKyberKey}
    {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hparty_eq : st'.party = st.party)
    (hklr' : st'.kyberLastResort = [(1#32, k', seen')])
    (hsame_paths : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∃ f' ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st',
        Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hreg_refExtra : Symbolic.Swarm.CREF.Cli.RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    (hreg_cbun : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir)
    (hodeq : CryptoVerification.SignalSession.OutcomeDirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (CryptoVerification.SignalSession.filesOf i.files)
      (.exited 0 expOut (CryptoVerification.SignalSession.filesOf
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin).files ++
          LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    CryptoVerification.SignalSession.DirReadEquiv (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party)
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
      DY.Libsignal.Composed.Refinement.Keygen.scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have hpeer' : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other) := by
    rw [hparty_eq]; exact hpeer
  have hreg_ed := (regularFileList_encodeDirFor_rk W aA aB st hpeer).1
  have hreg_ed' := (regularFileList_encodeDirFor_rk W aA aB st' hpeer').1
  have hreg_c := (regularFileList_coins_rk coins).1
  have hmerge : ∀ p,
      DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false →
      (Arm64.normalizePath p).head? ≠ some CryptoVerification.SignalSession.bundleDir →
      CryptoVerification.SignalSession.filesOf
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor W aA aB st cmd refExtra coins stdin).files ++
          LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p =
      CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p := by
    intro p hsc hsb
    change CryptoVerification.SignalSession.filesOf
      ((LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++ refExtra ++
        [(CryptoVerification.SignalSession.coinsFile, coins)]) ++
        LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p = _
    rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular ((hreg_ed.append hreg_refExtra).append hreg_c) hreg_ed' p,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
        Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_refExtra p,
        filesOf_eq_none_of_not_samePath_coins_rk hsc,
        filesOf_bundle_none_of_head_ne_rk hreg_refExtra hhead_refExtra hsb,
        Option.none_or, Option.none_or]
    cases h' : CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p with
    | some v => rfl
    | none => exact filesOf_eq_none_of_same_paths_rk hreg_ed hreg_ed' hsame_paths h'
  have hdeq_scrub_ed' : CryptoVerification.SignalSession.DirReadEquiv
      (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st')) := by
    constructor
    · intro p hnpub hnbk
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      by_cases hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        exact (filesOf_encodeDirFor_coins_none_rk W aA aB st' hpeer' hsc).symm
      · have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false :=
          Bool.eq_false_iff.mpr hsc
        by_cases hsb : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = true
        · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
          exact (filesOf_encodeDirFor_bundle_none_rk W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
        · have hsbF : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = false :=
            Bool.eq_false_iff.mpr hsb
          simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, hmerge p hscF (beq_eq_false_iff_ne.mp hsbF)]
    · intro id
      have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
      have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath
          (CryptoVerification.SignalSession.baseKeysFile id) CryptoVerification.SignalSession.coinsFile = false := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
        rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
      have hsbF : ((Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ==
          some CryptoVerification.SignalSession.bundleDir) = false := by
        rw [hnp]; rfl
      unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
      simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, hmerge _ hscF (beq_eq_false_iff_ne.mp hsbF)]
  exact ⟨hcode.symm, hout.symm,
    Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans hdeq_scrub_ed'
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_rk W aA aB st' hpeer' hklr'),
    scrubDir_public_eq_of_outcome_rk hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

private theorem scrubDir_after_nomatch_ok_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    {st st' : CryptoVerification.SignalSession.PqParty}
    {d files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    {body expOut : HwBytes} {rc : BitVec 256} {code : Nat} {out : HwBytes}
    {k' : CryptoVerification.SignalSession.PqKyberKey}
    {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    {o₁ : Outcome}
    (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
    (hparty_eq : st'.party = st.party)
    (hklr' : st'.kyberLastResort = [(1#32, k', seen')])
    (hsame_paths : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∃ f' ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st',
        Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hbun : c.bundle = [])
    (hagree : CryptoVerification.SignalSession.Outcome.AgreeExcept
      (CryptoVerification.SignalSession.sessionFile
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other))
      o₁
      (.exited 0 expOut (CryptoVerification.SignalSession.filesOf
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor W aA aB st
          (CryptoVerification.E2E.wirePrekey :: body) rc).files ++
          LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st'))))
    (hodeq : CryptoVerification.SignalSession.OutcomeDirReadEquiv
      (CryptoVerification.SignalSession.filesOf
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor W aA aB st
          (CryptoVerification.E2E.wirePrekey :: body) rc).files)
      (CryptoVerification.SignalSession.filesOf i.files)
      o₁ (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    ∃ d₀ : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot,
      (∀ q, DY.Libsignal.Composed.Refinement.Keygen.samePath q
          (CryptoVerification.SignalSession.sessionFile
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other)) = false →
        DY.Libsignal.Composed.Refinement.Keygen.scrubDir files q = d₀ q) ∧
      CryptoVerification.SignalSession.DirReadEquiv d₀
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs W
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other) st')) ∧
      ∀ path, CryptoVerification.SignalSession.isPublicPath path = true → d₀ path = d path := by
  cases o₁ with
  | aborted => cases hagree
  | exited c₁ out₁ fs₁ =>
    obtain ⟨hc₁, hout₁, hfs₁⟩ := hagree
    subst hc₁; subst hout₁
    obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
    have hpeer' : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st'.party.other) := by
      rw [hparty_eq]; exact hpeer
    have hreg_ed := (regularFileList_encodeDirFor_rk W aA aB st hpeer).1
    have hreg_ed' := (regularFileList_encodeDirFor_rk W aA aB st' hpeer').1
    have hreg_c := (regularFileList_coins_rk (CryptoGames.HMAC.keyToBytes32 rc)).1
    let sp := CryptoVerification.SignalSession.sessionFile
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty aA aB st.party.other)
    let d₀ : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot := fun p =>
      if DY.Libsignal.Composed.Refinement.Keygen.samePath p sp then
        CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p
      else DY.Libsignal.Composed.Refinement.Keygen.scrubDir files p
    have hmerge : ∀ p,
        DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false →
        (Arm64.normalizePath p).head? ≠ some CryptoVerification.SignalSession.bundleDir →
        CryptoVerification.SignalSession.filesOf
          ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor W aA aB st
            (CryptoVerification.E2E.wirePrekey :: body) rc).files ++
            LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p =
        CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p := by
      intro p hsc hsb
      change CryptoVerification.SignalSession.filesOf
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st ++ [] ++
          [(CryptoVerification.SignalSession.coinsFile, CryptoGames.HMAC.keyToBytes32 rc)]) ++
          LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p = _
      simp only [List.append_nil]
      rw [Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular (hreg_ed.append hreg_c) hreg_ed' p,
          Symbolic.Swarm.CREF.Cli.filesOf_append_of_regular hreg_ed hreg_c p,
          filesOf_eq_none_of_not_samePath_coins_rk hsc, Option.none_or]
      cases h' : CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st') p with
      | some v => rfl
      | none => exact filesOf_eq_none_of_same_paths_rk hreg_ed hreg_ed' hsame_paths h'
    have hdeq_d₀ : CryptoVerification.SignalSession.DirReadEquiv d₀
        (CryptoVerification.SignalSession.filesOf
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st')) := by
      constructor
      · intro p hnpub hnbk
        dsimp only [d₀]
        by_cases hsp : DY.Libsignal.Composed.Refinement.Keygen.samePath p sp = true
        · simp [hsp]
        · have hspF : DY.Libsignal.Composed.Refinement.Keygen.samePath p sp = false :=
            Bool.eq_false_iff.mpr hsp
          simp only [hspF, Bool.false_eq_true, ↓reduceIte]
          have hne_sp : Arm64.normalizePath p ≠ Arm64.normalizePath sp :=
            beq_eq_false_iff_ne.mp hspF
          unfold DY.Libsignal.Composed.Refinement.Keygen.scrubDir
          by_cases hsc : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = true
          · simp only [hsc, Bool.true_or, ↓reduceIte]
            exact (filesOf_encodeDirFor_coins_none_rk W aA aB st' hpeer' hsc).symm
          · have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath p CryptoVerification.SignalSession.coinsFile = false :=
              Bool.eq_false_iff.mpr hsc
            by_cases hsb : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = true
            · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
              exact (filesOf_encodeDirFor_bundle_none_rk W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
            · have hsbF : ((Arm64.normalizePath p).head? == some CryptoVerification.SignalSession.bundleDir) = false :=
                Bool.eq_false_iff.mpr hsb
              simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              rw [← hdeq_out.1 p hnpub hnbk, hfs₁ p hne_sp,
                  hmerge p hscF (beq_eq_false_iff_ne.mp hsbF)]
      · intro id
        have hnp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [CryptoVerification.SignalSession.baseKeysFile] using
            Symbolic.Swarm.CREF.Cli.normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
              (by decide) (by decide) (by decide) (by decide)
        have hsp_np := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer
        have hne_sp : Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id) ≠
            Arm64.normalizePath sp := by rw [hnp, hsp_np]; simp
        have hspF : DY.Libsignal.Composed.Refinement.Keygen.samePath
            (CryptoVerification.SignalSession.baseKeysFile id) sp = false :=
          beq_false_of_ne hne_sp
        have hscF : DY.Libsignal.Composed.Refinement.Keygen.samePath
            (CryptoVerification.SignalSession.baseKeysFile id) CryptoVerification.SignalSession.coinsFile = false := by
          unfold DY.Libsignal.Composed.Refinement.Keygen.samePath
          rw [hnp, show Arm64.normalizePath CryptoVerification.SignalSession.coinsFile = ["coins"] by decide]; rfl
        have hsbF : ((Arm64.normalizePath (CryptoVerification.SignalSession.baseKeysFile id)).head? ==
            some CryptoVerification.SignalSession.bundleDir) = false := by
          rw [hnp]; rfl
        dsimp only [d₀]
        simp only [hspF, Bool.false_eq_true, ↓reduceIte,
          DY.Libsignal.Composed.Refinement.Keygen.scrubDir, hscF, hsbF, Bool.or_self]
        rw [← hdeq_out.2 id, hfs₁ _ hne_sp, hmerge _ hscF (beq_eq_false_iff_ne.mp hsbF)]
    have hpub_d₀ : ∀ path, CryptoVerification.SignalSession.isPublicPath path = true → d₀ path = d path := by
      intro path hpub
      have hhd : (Arm64.normalizePath path).head? = some "public" := by
        unfold CryptoVerification.SignalSession.isPublicPath at hpub
        split at hpub
        · rename_i heq; rw [heq]; rfl
        · cases hpub
      have hsp_np := Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_sessionFile_of_valid hpeer
      have hspF : DY.Libsignal.Composed.Refinement.Keygen.samePath path sp = false :=
        beq_false_of_ne fun heq => by
          have := congrArg List.head? heq
          rw [hhd, hsp_np] at this; exact absurd (Option.some.inj this) (by decide)
      dsimp only [d₀]
      simp only [hspF, Bool.false_eq_true, ↓reduceIte]
      exact scrubDir_public_eq_of_outcome_rk hin (by rw [hbun]; exact fun _ h => by cases h)
        (by rw [hbun]; exact fun _ h => by cases h) (fun p hp => (hpub_out p hp).2) path hpub
    exact ⟨hcode.symm, hout.symm, d₀,
      fun q hq => by
        dsimp only [d₀, sp]
        simp only [hq, Bool.false_eq_true, ↓reduceIte],
      Symbolic.Proofs.Keygen.PqPartyInvN.dirReadEquiv_trans hdeq_d₀
        (dirReadEquiv_encodeDirFor_encodeDirForAddrs_rk W aA aB st' hpeer' hklr'),
      hpub_d₀⟩

private theorem same_paths_of_session_update_rk
    (W : CryptoVerification.E2E.PEParams) (aA aB : CryptoVerification.SignalSession.Address)
    (st st' : CryptoVerification.SignalSession.PqParty)
    (hp : st'.party = st.party) (hpid : st'.peerId = st.peerId)
    (hsess : st.session = none ∨ st'.session.isSome = true)
    (hsig : st'.signed.map Prod.fst = st.signed.map Prod.fst)
    (hot : st'.oneTime.map Prod.fst = st.oneTime.map Prod.fst)
    (hkot : st'.kyberOneTime.map Prod.fst = st.kyberOneTime.map Prod.fst)
    (hklr : st'.kyberLastResort.map Prod.fst = st.kyberLastResort.map Prod.fst) :
    ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st,
      ∃ f' ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor W aA aB st',
        Arm64.normalizePath f.1 = Arm64.normalizePath f'.1 := by
  intro f hf
  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf ⊢
  simp only [hp, hpid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatten, or_assoc] at hf ⊢
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inl h))), rfl⟩
  · rcases hsess with hs0 | hs1
    · rw [hs0] at h; cases h
    · cases hs' : st'.session with
      | none => rw [hs'] at hs1; cases hs1
      | some xg' =>
        cases hs0 : st.session with
        | none => rw [hs0] at h; cases h
        | some xg =>
          rw [hs0] at h; simp only [List.mem_singleton] at h; subst h
          exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_singleton.mpr rfl))))), rfl⟩
  · rcases h with ⟨⟨j, k⟩, hmem, rfl⟩
    have hj : j ∈ st'.signed.map Prod.fst := hsig ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp hj
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩))))), rfl⟩
  · rcases h with ⟨⟨j, k⟩, hmem, rfl⟩
    have hj : j ∈ st'.oneTime.map Prod.fst := hot ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp hj
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩)))))), rfl⟩
  · rcases h with ⟨⟨j, k⟩, hmem, rfl⟩
    have hj : j ∈ st'.kyberOneTime.map Prod.fst := hkot ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp hj
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩))))))), rfl⟩
  · rcases h with ⟨l, ⟨⟨j, k, s⟩, hmem, rfl⟩, hl⟩
    have hj : j ∈ st'.kyberLastResort.map Prod.fst := hklr ▸ List.mem_map.mpr ⟨(j, k, s), hmem, rfl⟩
    obtain ⟨⟨j', k', s'⟩, hmem', hj'⟩ := List.mem_map.mp hj
    dsimp only at hj'; subst hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j', k', s'), hmem', rfl⟩, List.mem_cons_self ..⟩))))))), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j', k', s'), hmem', rfl⟩, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩))))))), rfl⟩

private theorem not_eligible_of_not_pqFieldsMatch_rk
    {W : CryptoVerification.E2E.PEParams} {aA aB : CryptoVerification.SignalSession.Address}
    {st : CryptoVerification.SignalSession.PqParty} {x : CryptoVerification.E2E.RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState HwBytes} {body : HwBytes}
    {q : DY.Libsignal.Composed.Refinement.PreKeyFields}
    {m : CryptoVerification.E2E.PreKeyMessageFields}
    (hwf : LibsignalBinary.Proofs.Cli.AddressParamDefs.PqxdhPartyInSpecDomainFor W aA aB st)
    (hsess : st.session = some (x, g))
    (hq : DY.Libsignal.Composed.Refinement.parsePreKey body = some q)
    (hpre : DY.Libsignal.Composed.Refinement.Cli.preKeyOfBody? body = some m)
    (hnomatch : ¬ CryptoVerification.SignalSession.PqSessionMatches x g m) :
    ¬ DY.Libsignal.Rust.EligibleForSessionPromotion
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g)
      (CryptoVerification.E2E.wirePrekey :: body) := by
  intro ⟨rr, p, hrec_eq, _, hp_wire, habk⟩
  have hp_q : DY.Libsignal.Composed.Refinement.parsePreKeyWire
      (CryptoVerification.E2E.wirePrekey :: body) = some q := by
    rw [DY.Libsignal.Composed.Refinement.Cli.ParD3.parsePreKeyWire_wirePrekey_cons]; exact hq
  cases Option.some.inj (hp_q.symm.trans hp_wire)
  have hlen31 := (hwf.1 x g hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩).length < 2 ^ 63 := by
    rw [← henc]; omega
  have hrb := Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
    (Symbolic.Swarm.CREF.Cli.pqSession x g) hlt63
  have hrb_eq : DY.Libsignal.Composed.Refinement.recordBytes rr =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
          (Symbolic.Swarm.CREF.Cli.pqSession x g)) :=
    hrec_eq.symm.trans (henc.trans hrb.symm)
  have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective hrb_eq
  have habk_eq := congrArg (fun r => r.current.aliceBaseKey) hnp
  have habk_rr : (Symbolic.Swarm.CREF.TR.normPending rr).current.aliceBaseKey = rr.current.aliceBaseKey := rfl
  have habk_sx : (Symbolic.Swarm.CREF.TR.normPending
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending
        (Symbolic.Swarm.CREF.Cli.pqSession x g))).current.aliceBaseKey = x.aliceBaseKey := rfl
  rw [habk_rr, habk_sx] at habk_eq
  have hver4 : g.session.sessionVersion = 4#32 :=
    (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).1.1
  have hqv4 : q.version = 4 := by
    obtain ⟨q₁, hq₁, hv4, _, _, _, _, _, _, _, _⟩ :=
      DY.Libsignal.Composed.Refinement.Cli.ParD3.preKeyOfBody?_some_inv hpre
    cases Option.some.inj (hq.symm.trans hq₁); exact hv4
  have hfm : DY.Libsignal.Composed.Refinement.Cli.PqFieldsMatch x g q := by
    refine ⟨habk_eq.symm.trans habk, ?_⟩
    rw [hver4, hqv4]; rfl
  exact hnomatch ((DY.Libsignal.Composed.Refinement.Cli.ParD3.pqFieldsMatch_iff_pqSessionMatches
    x g hq hpre).mp hfm)

private theorem pqDirInvFor_step_rk {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    (kb : KeygenBoot (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) ks)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg} {accepted : List HwBytes}
    (hdir : Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp
      CryptoVerification.SignalSession.realPEParams ks t accepted)
    {c : DY.Libsignal.Composed.Refinement.Keygen.CliCallKg} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    (hval : DY.Libsignal.Composed.Refinement.Keygen.ValidCallKeygen ks kb.rawDirB t c)
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c (t.dirs c.party) i)
    (hrel : DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf i (some (.exited code out files))) :
    ∃ accepted', Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp
      CryptoVerification.SignalSession.realPEParams ks (t.after ks c code out files) accepted' := by
  have hpost := postBootCliCorrectFor_of_extendedCorrect hext
  obtain ⟨hcoins_len, hsb, hbnd, hbo, hguard⟩ := hval
  have hcaller_of : c.party = ks.alice ∨ c.party = ks.bob →
      ∃ st : CryptoVerification.SignalSession.PqParty,
        Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp CryptoVerification.SignalSession.realPEParams
          ks accepted c.party st (t.dirs c.party) := fun hp => by
    rcases hp with hca | hcb
    · rw [hca]; exact hdir.1
    · have hboF : t.bobOff = false := by
        cases h : t.bobOff
        · rfl
        · exact absurd hcb (hbo h)
      obtain ⟨stB, hB⟩ := hdir.2.1
      rw [hboF] at hB
      unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hB
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      exact ⟨stB, hcb ▸ hB⟩
  have hupdate_dir : ∀ {accepted' : List HwBytes} {st' : CryptoVerification.SignalSession.PqParty},
      c.party = ks.alice ∨ c.party = ks.bob →
      (t.after ks c code out files).bobOff = t.bobOff →
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp CryptoVerification.SignalSession.realPEParams
        ks accepted' c.party st' (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) →
      (c.party = ks.alice → accepted' = accepted) →
      Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp CryptoVerification.SignalSession.realPEParams
        ks (t.after ks c code out files) accepted' := by
    intro accepted' st' hparty hbo_eq hP' haccA
    rcases hparty with hca | hcb
    · have hacc_eq := haccA hca; subst hacc_eq
      refine ⟨⟨st', by simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hca] using hP'⟩,
        ?_, fun q hqa hqb => by
          simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hca, hqa] using hdir.2.2 q hqa hqb⟩
      rw [hbo_eq]
      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hca, hwf.1.symm] using hdir.2.1
    · have hboF : t.bobOff = false := by
        cases h : t.bobOff
        · rfl
        · exact absurd hcb (hbo h)
      refine ⟨?_, ⟨st', ?_⟩, fun q hqa hqb => by
          simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩
      · obtain ⟨stA, hA⟩ := hdir.1
        refine ⟨stA, ?_⟩
        have hA' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
            CryptoVerification.SignalSession.realPEParams ks accepted' ks.alice stA (t.dirs ks.alice) :=
          { party_eq := hA.party_eq, me_eq := hA.me_eq, peerId_eq := hA.peerId_eq,
            signed_eq := hA.signed_eq, oneTime_len := hA.oneTime_len,
            oneTime_entries := hA.oneTime_entries, kyberOneTime_len := hA.kyberOneTime_len,
            kyberOneTime_entries := hA.kyberOneTime_entries,
            kyberLastResort_inv := by
              obtain ⟨seen, h1, h2, _⟩ := hA.kyberLastResort_inv
              exact ⟨seen, h1, h2, fun h => absurd h hwf.1⟩,
            session_reach := hA.session_reach, dir_read_equiv := hA.dir_read_equiv,
            public_matches := hA.public_matches }
        simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb, hwf.1] using hA'
      · unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
        rw [hbo_eq, hboF]
        simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb] using hP'
  cases hcmd : c.cmd with
  | keygen _ _ => rw [hcmd] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hca, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbun_eq⟩ :=
      hguard
    obtain ⟨st, hP⟩ := hcaller_of (Or.inl hca)
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hsess_none : st.session = none := by
      have hr := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hP
      rw [hca, hrec_none] at hr
      cases hs : st.session with | none => rfl | some _ => rw [hs] at hr; cases hr
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    obtain ⟨b, hb_eq⟩ := Symbolic.Proofs.Keygen.BootBridge.keygenBoot_bundleFromPublic_eq
      (keygenRunMatchesModel_of_extendedCorrect hext) ks hwf kb kpkChoice opkChoice hchoice
    have hflat := LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b
    obtain ⟨hreg_pb, hpref_pb, hbk_pb⟩ := regularFileList_of_bundleFilesFlat_rk hflat
    have hhead_pb : ∀ f ∈ (CryptoVerification.SignalSession.publicBundleOf b).files
        CryptoVerification.SignalSession.bundleDir,
        (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir := by
      intro f hf; obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf; rw [hnp]; rfl
    have hreg_cbun := (regularFileList_bundleFromPublic_rk kb.rawDirB kpkChoice opkChoice).1
    have hhead_cbun : ∀ f ∈ c.bundle,
        (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir := by
      intro f hf; rw [hbun_eq] at hf
      unfold DY.Libsignal.Composed.Refinement.Keygen.bundleFromPublic at hf
      cases opkChoice with
      | none =>
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h | h | h | h <;> (rw [h]; dsimp only; decide)
      | some oid =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (h | h | h | h) | h <;> (rw [h]; dsimp only; decide)
    let tape : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen := ⟨c.coins, hcoins_len⟩
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .init
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
        CryptoVerification.SignalSession.bundleDir := by rw [hcmd, hpeer_eq, hdir_eq, hpr_eq, hca]
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg_rk
      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hcmd_st
      (fun _ _ hc => by rw [hcmd] at hc; injection hc with _ hd; exact hd.symm.trans hdir_eq)
      hstdin_eq rfl hreg_pb hpref_pb (hbun_eq ▸ hreg_cbun) (hbun_eq ▸ hb_eq) hbk_pb
    have hodeq := hpost.init ks.aliceAddr ks.bobAddr hwf.2.1
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
      st b tape i code out files hwf_st hsess_none htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
    rcases hmod : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitModelFor
        Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
        CryptoVerification.SignalSession.realPEParams st b tape with _ | _ | ⟨st', out'⟩
    · rw [hmod] at hodeq; exact False.elim hodeq
    · rw [hmod] at hodeq
      obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
        hin hreg_pb hhead_pb (hbun_eq ▸ hreg_cbun) hhead_cbun hodeq
      exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
        (Or.inl hca) hdir hbo hdeq_r hpub_r⟩
    · rw [hmod] at hodeq
      unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitModelFor
        CryptoVerification.SignalSession.pqInitModel at hmod
      cases ht : st.trusts ⟨⟨b.idPub⟩⟩
      · simp [ht] at hmod
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
        cases hinit : CryptoVerification.E2E.initiateState
            Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
            CryptoVerification.SignalSession.realPEParams st.party st.me b tape with
        | none => rw [hinit] at hmod; cases hmod
        | some xg =>
          rcases xg with ⟨x, g_s⟩
          rw [hinit] at hmod
          rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
          have hpid_eq : st.peerId = some ⟨⟨b.idPub⟩⟩ := by
            rw [peerId_eq_of_trusts_rk hP.peerId_eq ht]; exact hP.peerId_eq
          have hst'_eq : ({ st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g_s) } :
              CryptoVerification.SignalSession.PqParty) = { st with session := some (x, g_s) } := by
            cases st; dsimp only at hpid_eq ⊢; rw [hpid_eq]
          rw [hst'_eq] at hodeq
          dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
            LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFor] at hodeq
          obtain ⟨hcode0, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok_rk
            (st' := { st with session := some (x, g_s) })
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid rfl hklr
            (same_paths_of_session_update_rk CryptoVerification.SignalSession.realPEParams
              ks.aliceAddr ks.bobAddr st { st with session := some (x, g_s) }
              rfl rfl (Or.inl hsess_none) rfl rfl rfl rfl)
            hin hreg_pb hhead_pb (by rw [hbun_eq]; exact hreg_cbun) hhead_cbun hodeq
          have hg_party : g_s.party = st.party := by
            unfold CryptoVerification.E2E.initiateState at hinit
            split at hinit
            · cases hinit
            · dsimp only at hinit
              split at hinit
              · cases hinit
              · simp only [Option.some.injEq, Prod.mk.injEq] at hinit
                rw [← hinit.2]
          have hP' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
              CryptoVerification.SignalSession.realPEParams ks accepted c.party
              { st with session := some (x, g_s) }
              (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) :=
            { party_eq := hP.party_eq, me_eq := hP.me_eq, peerId_eq := hP.peerId_eq,
              signed_eq := hP.signed_eq, oneTime_len := hP.oneTime_len,
              oneTime_entries := hP.oneTime_entries, kyberOneTime_len := hP.kyberOneTime_len,
              kyberOneTime_entries := hP.kyberOneTime_entries,
              kyberLastResort_inv := hP.kyberLastResort_inv,
              session_reach := fun x' g' hs' => by
                injection hs' with hp; injection hp with hx' hg'; subst hx'; subst hg'
                exact ⟨⟨g_s, .initiate _ _ _ _ _ _ _ hinit, rfl, rfl⟩, hg_party⟩,
              dir_read_equiv := by simpa only [hmy_eq, hpr_eq] using hdeq_ok,
              public_matches := by
                rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨coinsP, nP⟩
                have hpm := hP.public_matches; rw [hc] at hpm
                exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub_ok).mpr hpm }
          have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by
            unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
            have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c :=
              fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr
            simp [hnm]
          exact ⟨accepted, hupdate_dir (Or.inl hca) hbo_eq hP' (fun _ => rfl)⟩
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb; rw [hcmd] at hsb; exact hsb
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hparty, hpeer_eq, hbun_eq, _, _⟩ := hguard
    obtain ⟨st, hP⟩ := hcaller_of hparty
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .send
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hcmd, hpeer_eq, hpr_eq]
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg_rk (refExtra := [])
      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin hcmd_st (fun _ _ hc => by rw [hcmd] at hc; cases hc)
      rfl rfl (fun _ h => by cases h) (fun _ h _ _ => by cases h)
      (by rw [hbun_eq]; exact fun _ h => by cases h) (by rw [hbun_eq])
      (fun _ => Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne
        (fun _ h => by cases h) (fun _ h _ => by cases h))
    have hodeq := hpost.send ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin coinsVec i code out files
      hwf_st hsb' htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
    have hreg_nil : Symbolic.Swarm.CREF.Cli.RegularFileList [] := fun _ h => by cases h
    have hhead_nil : ∀ f ∈ ([] : List (String × HwBytes)),
        (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir := fun _ h => by cases h
    by_cases hcap : c.stdin.length > CryptoVerification.SignalSession.stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hodeq
      obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
        hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
      exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
        hparty hdir hbo hdeq_r hpub_r⟩
    · simp only [hcap, ↓reduceIte] at hodeq
      by_cases hmax : c.stdin.length > CryptoVerification.SignalSession.maxPlaintextBytes
      · simp only [hmax, ↓reduceIte] at hodeq
        obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
          CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
          hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
        exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
          hparty hdir hbo hdeq_r hpub_r⟩
      · simp only [hmax, ↓reduceIte] at hodeq
        rcases hmod : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendModelFor
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec.toList with
          _ | _ | ⟨st', wire⟩
        · rw [hmod] at hodeq; exact False.elim hodeq
        · rw [hmod] at hodeq
          obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
            hparty hdir hbo hdeq_r hpub_r⟩
        · rw [hmod] at hodeq
          unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendModelFor at hmod
          cases hsess : st.session with
          | none => rw [hsess] at hmod; cases hmod
          | some xg =>
            rcases xg with ⟨x, g_s⟩
            rw [hsess] at hmod; dsimp only at hmod
            cases hsp : CryptoGames.LibsignalSession.SessionState.messageEncrypt
                CryptoVerification.SignalSession.realPEParams.C
                CryptoVerification.LibsignalProtoCodec.protoSignalCodec
                (CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams)
                ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                  CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_s.party)
                c.stdin coinsVec.toList g_s.session with
            | mk res s' =>
              cases res with
              | error e =>
                cases e <;> (rw [hsp] at hmod; cases hmod)
              | ok inner =>
                rw [hsp] at hmod; dsimp only at hmod
                cases hrem : g_s.session.remoteIdentity with
                | none => rw [hrem] at hmod; cases hmod
                | some remote =>
                  rw [hrem] at hmod; dsimp only at hmod
                  cases ht : st.trusts remote
                  · simp [ht] at hmod
                  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
                    rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
                    have hpid_eq : st.peerId = some remote := by
                      rw [peerId_eq_of_trusts_rk hP.peerId_eq ht]; exact hP.peerId_eq
                    have hst'_eq : ({ st with peerId := some remote, session := some (x, { g_s with session := s' }) } :
                        CryptoVerification.SignalSession.PqParty) =
                        { st with session := some (x, { g_s with session := s' }) } := by
                      cases st; dsimp only at hpid_eq ⊢; rw [hpid_eq]
                    rw [hst'_eq] at hodeq
                    dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
                      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor] at hodeq
                    obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok_rk
                      (st' := { st with session := some (x, { g_s with session := s' }) })
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid rfl hklr
                      (same_paths_of_session_update_rk CryptoVerification.SignalSession.realPEParams
                        ks.aliceAddr ks.bobAddr st { st with session := some (x, { g_s with session := s' }) }
                        rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
                      hin hreg_nil hhead_nil (by rw [hbun_eq]; exact hreg_nil) (by rw [hbun_eq]; exact hhead_nil) hodeq
                    have hreach_new : (∃ g₁, LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor
                        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st.me x g₁ ∧
                        g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
                      obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen31⟩ := hwf_st.1 x g_s hsess
                      have hlen31_g0 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
                        have heq : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g₀ =
                            CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_s := by
                          rw [Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession,
                              Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession]
                          apply congrArg (fun sess => CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩)
                          simp [Symbolic.Swarm.CREF.Cli.pqSession, hs₀]
                        rwa [heq]
                      have hsp₀ : CryptoGames.LibsignalSession.SessionState.messageEncrypt
                          CryptoVerification.SignalSession.realPEParams.C
                          CryptoVerification.LibsignalProtoCodec.protoSignalCodec
                          (CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams)
                          ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g₀.party)
                          c.stdin coinsVec.toList g₀.session = (.ok inner, s') := by rwa [hp₀, hs₀]
                      refine ⟨⟨((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                          CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).send
                          g₀ c.stdin coinsVec.toList).1, .send c.stdin coinsVec.toList hR₀ hlen31_g0, ?_, ?_⟩, hgp⟩
                      · unfold CryptoGames.LibsignalSession.Params.send
                        rw [show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).C =
                            CryptoVerification.SignalSession.realPEParams.C from rfl,
                            show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).codec =
                            CryptoVerification.LibsignalProtoCodec.protoSignalCodec from rfl,
                            show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).spqr =
                            CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams from rfl,
                            hsp₀]
                        exact hp₀
                      · unfold CryptoGames.LibsignalSession.Params.send
                        rw [show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).C =
                            CryptoVerification.SignalSession.realPEParams.C from rfl,
                            show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).codec =
                            CryptoVerification.LibsignalProtoCodec.protoSignalCodec from rfl,
                            show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).spqr =
                            CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams from rfl,
                            hsp₀]
                    have hP' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                        CryptoVerification.SignalSession.realPEParams ks accepted c.party
                        { st with session := some (x, { g_s with session := s' }) }
                        (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) :=
                      { party_eq := hP.party_eq, me_eq := hP.me_eq, peerId_eq := hP.peerId_eq,
                        signed_eq := hP.signed_eq, oneTime_len := hP.oneTime_len,
                        oneTime_entries := hP.oneTime_entries, kyberOneTime_len := hP.kyberOneTime_len,
                        kyberOneTime_entries := hP.kyberOneTime_entries,
                        kyberLastResort_inv := hP.kyberLastResort_inv,
                        session_reach := fun x' g' hs' => by
                          injection hs' with hp; injection hp with hx' hg'; subst hx'; subst hg'
                          exact hreach_new,
                        dir_read_equiv := by simpa only [hmy_eq, hpr_eq] using hdeq_ok,
                        public_matches := by
                          rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨coinsP, nP⟩
                          have hpm := hP.public_matches; rw [hc] at hpm
                          exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub_ok).mpr hpm }
                    have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by
                      unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
                      have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c :=
                        fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr
                      simp [hnm]
                    exact ⟨accepted, hupdate_dir hparty hbo_eq hP' (fun _ => rfl)⟩
  | recv peer =>
    have hcoins32 : c.coins.length = 32 := by rw [hcmd] at hcoins_len; exact hcoins_len
    rw [hcmd] at hguard
    obtain ⟨hparty, hpeer_eq, hbun_eq, hrecv_guard⟩ := hguard
    obtain ⟨st, hP⟩ := hcaller_of hparty
    obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair_rk hP.party_eq
    have hpeer_valid : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hpr_eq]; exact Symbolic.Proofs.Keygen.PqPartyInvN.validCliAddress_of_peerOfPair hwf c.party
    have hwf_st := wfPqFor_of_partyInvFor_rk hwf hP hbnd
    have hklr_ex : ∃ k seen, st.kyberLastResort = [(1#32, k, seen)] := by
      have hklr := hP.kyberLastResort_inv
      rcases Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨_, _⟩
      obtain ⟨seen, hklr_eq, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
    obtain ⟨k_lr, seen_lr, hklr⟩ := hklr_ex
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have hcoins_rc : c.coins = CryptoGames.HMAC.keyToBytes32 rc :=
      (Symbolic.Swarm.CREF.Cli.keyToBytes32_bytesToKey32 hcoins32).symm
    have hdeq_d : CryptoVerification.SignalSession.DirReadEquiv (t.dirs c.party)
        (CryptoVerification.SignalSession.filesOf
          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
            CryptoVerification.SignalSession.realPEParams
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party)
            (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
      rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv
    have hcmd_st : c.cmd = .recv
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
      rw [hcmd, hpeer_eq, hpr_eq]
    have hreg_nil : Symbolic.Swarm.CREF.Cli.RegularFileList [] := fun _ h => by cases h
    have hhead_nil : ∀ f ∈ ([] : List (String × HwBytes)),
        (Arm64.normalizePath f.1).head? = some CryptoVerification.SignalSession.bundleDir := fun _ h => by cases h
    have htwin_of : ∀ s : HwBytes, c.stdin = s →
        LibsignalBinary.Proofs.Cli.Spec.IsFsTwin
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st s rc) i := fun s hs =>
      isFsTwin_pqInputsFor_of_inputsForKg_rk (refExtra := [])
        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
        hpeer_valid hklr hdeq_d hin hcmd_st (fun _ _ hc => by rw [hcmd] at hc; cases hc)
        hs hcoins_rc hreg_nil (fun _ h _ _ => by cases h)
        (hbun_eq ▸ hreg_nil) (by rw [hbun_eq])
        (fun _ => Symbolic.Swarm.CREF.Cli.filesOf_eq_none_of_forall_ne hreg_nil (fun _ h _ => by cases h))
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb
    rw [hcmd] at hsb
    by_cases hw : ∃ body, c.stdin = DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      have hbody_lt : body.length < 2 ^ 32 := hsb.1 body hstdin
      have hstdin_w : c.stdin = CryptoVerification.E2E.wireWhisper :: body := by
        rwa [DY.Libsignal.Composed.Refinement.Cli.ParD3.wireWhisper_eq_wireWhisperTag]
      have htwin := htwin_of _ hstdin_w
      have hodeq := hpost.recvWhisper ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files
        hwf_st hbody_lt htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
      by_cases hcap : (CryptoVerification.E2E.wireWhisper :: body).length > CryptoVerification.SignalSession.stdinCapBytes
      · simp only [hcap, ↓reduceIte] at hodeq
        obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
          CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
          hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
        exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
          hparty hdir hbo hdeq_r hpub_r⟩
      · simp only [hcap, ↓reduceIte] at hodeq
        rcases hmod : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvWhisperModelFor
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st body rc with
          _ | _ | ⟨st', pt⟩
        · rw [hmod] at hodeq; exact False.elim hodeq
        · rw [hmod] at hodeq
          obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
            hparty hdir hbo hdeq_r hpub_r⟩
        · rw [hmod] at hodeq
          unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvWhisperModelFor at hmod
          cases hsess : st.session with
          | none => rw [hsess] at hmod; cases hmod
          | some xg =>
            rcases xg with ⟨x, g_s⟩
            rw [hsess] at hmod; dsimp only at hmod
            cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
                CryptoVerification.LibsignalProtoCodec.protoSignalCodec body with
            | error _ => rw [htry] at hmod; cases hmod
            | ok msg =>
              rw [htry] at hmod; dsimp only at hmod
              unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionDecryptModelFor at hmod
              cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
                  CryptoVerification.SignalSession.realPEParams.C
                  (CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams)
                  ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                    CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
                  msg .whisper rc g_s.session with
              | mk res s' =>
                cases res with
                | error e => cases e <;> (rw [hdec] at hmod; cases hmod)
                | ok pt' =>
                  rw [hdec] at hmod; dsimp only at hmod
                  cases hrem : s'.remoteIdentity with
                  | none => rw [hrem] at hmod; cases hmod
                  | some k =>
                    rw [hrem] at hmod; dsimp only at hmod
                    cases ht : st.trusts k
                    · simp [ht] at hmod
                    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
                      rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
                      have hpid_eq : st.peerId = some k := by
                        rw [peerId_eq_of_trusts_rk hP.peerId_eq ht]; exact hP.peerId_eq
                      have hst'_eq : ({ st with peerId := some k, session := some (x, { g_s with session := s' }) } :
                          CryptoVerification.SignalSession.PqParty) =
                          { st with session := some (x, { g_s with session := s' }) } := by
                        cases st; dsimp only at hpid_eq ⊢; rw [hpid_eq]
                      rw [hst'_eq] at hodeq
                      dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
                        LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor] at hodeq
                      obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok_rk
                        (st' := { st with session := some (x, { g_s with session := s' }) })
                        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid rfl hklr
                        (same_paths_of_session_update_rk CryptoVerification.SignalSession.realPEParams
                          ks.aliceAddr ks.bobAddr st { st with session := some (x, { g_s with session := s' }) }
                          rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
                        hin hreg_nil hhead_nil (by rw [hbun_eq]; exact hreg_nil) (by rw [hbun_eq]; exact hhead_nil) hodeq
                      have hreach_new : (∃ g₁, LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor
                          CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st.me x g₁ ∧
                          g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
                        obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen31⟩ := hwf_st.1 x g_s hsess
                        have hlen31_g0 : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
                          have heq : CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g₀ =
                              CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_s := by
                            rw [Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession,
                                Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession]
                            apply congrArg (fun sess => CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩)
                            simp [Symbolic.Swarm.CREF.Cli.pqSession, hs₀]
                          rwa [heq]
                        have hdec₀ : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
                            CryptoVerification.SignalSession.realPEParams.C
                            (CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams)
                            ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                              CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g₀.party)
                            msg .whisper rc g₀.session = (.ok pt, s') := by rwa [hp₀, hs₀]
                        let idx := g₀.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)
                        let trip := match idx with
                          | some j => (g₀.chainEpochs.getD j 0, g₀.chainEpochs, g₀.epoch)
                          | none => (g₀.epoch + 1, g₀.chainEpochs ++ [g₀.epoch + 1], g₀.epoch + 1)
                        let g₁ : CryptoGames.LibsignalSession.GhostState HwBytes :=
                          { g₀ with
                              session := s',
                              epoch := trip.2.2,
                              chainEpochs := trip.2.1.drop (trip.2.1.length - s'.receiverChains.length) }
                        have hrecv : (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).receive g₀ body rc =
                            some (g₁, trip.1, msg.counter.toNat + 1, pt) := by
                          unfold CryptoGames.LibsignalSession.Params.receive
                          rw [show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                              CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).codec =
                              CryptoVerification.LibsignalProtoCodec.protoSignalCodec from rfl, htry]
                          dsimp only
                          rw [show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                              CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).C =
                              CryptoVerification.SignalSession.realPEParams.C from rfl,
                              show (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                              CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).spqr =
                              CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams from rfl,
                              hdec₀]
                          rfl
                        exact ⟨⟨g₁, .recv hR₀ hlen31_g0 hrecv, hp₀, rfl⟩, hgp⟩
                      have hP' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                          CryptoVerification.SignalSession.realPEParams ks accepted c.party
                          { st with session := some (x, { g_s with session := s' }) }
                          (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files) :=
                        { party_eq := hP.party_eq, me_eq := hP.me_eq, peerId_eq := hP.peerId_eq,
                          signed_eq := hP.signed_eq, oneTime_len := hP.oneTime_len,
                          oneTime_entries := hP.oneTime_entries, kyberOneTime_len := hP.kyberOneTime_len,
                          kyberOneTime_entries := hP.kyberOneTime_entries,
                          kyberLastResort_inv := hP.kyberLastResort_inv,
                          session_reach := fun x' g' hs' => by
                            injection hs' with hp; injection hp with hx' hg'; subst hx'; subst hg'
                            exact hreach_new,
                          dir_read_equiv := by simpa only [hmy_eq, hpr_eq] using hdeq_ok,
                          public_matches := by
                            rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks c.party with ⟨coinsP, nP⟩
                            have hpm := hP.public_matches; rw [hc] at hpm
                            exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub_ok).mpr hpm }
                      have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by
                        unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
                        have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c :=
                          fun h => h.2.2.1 (by rw [hstdin]; rfl)
                        simp [hnm]
                      exact ⟨accepted, hupdate_dir hparty hbo_eq hP' (fun _ => rfl)⟩
    · have hnw_tag : c.stdin.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
        intro hh; cases hcs : c.stdin with
        | nil => simp [hcs] at hh
        | cons b tl =>
          simp only [hcs, List.head?_cons, Option.some.injEq] at hh
          exact hw ⟨tl, hh ▸ hcs⟩
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      have hcb : c.party = ks.bob := by
        rcases hrecv_guard with ⟨_, body', hwh, _⟩ | ⟨hb, _⟩
        · exact absurd ⟨body', hwh⟩ hw
        · exact hb
      have hboF : t.bobOff = false := by
        cases h : t.bobOff
        · rfl
        · exact absurd hcb (hbo h)
      have hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
          CryptoVerification.SignalSession.realPEParams ks accepted ks.bob st (t.dirs ks.bob) := hcb ▸ hP
      by_cases hpk : ∃ body, c.stdin = CryptoVerification.E2E.wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have htwin := htwin_of _ hstdin
        by_cases hover : (CryptoVerification.E2E.wirePrekey :: body).length > CryptoVerification.SignalSession.stdinCapBytes
        · have hodeq := hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files
            hwf_st (hstdin ▸ hlen_lt) hover htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
          obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
            hparty hdir hbo hdeq_r hpub_r⟩
        · have hle_cap : (CryptoVerification.E2E.wirePrekey :: body).length ≤ CryptoVerification.SignalSession.stdinCapBytes := by
            omega
          cases hq : DY.Libsignal.Composed.Refinement.parsePreKey body with
          | none =>
            have hodeq := hpost.recvPrekeyReject ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files
              hwf_st hbody_lt hle_cap hq htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
            obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
              CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
              hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
            exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
              hparty hdir hbo hdeq_r hpub_r⟩
          | some q =>
            by_cases hfm_ex : ∃ x g, st.session = some (x, g) ∧
                DY.Libsignal.Composed.Refinement.Cli.PqFieldsMatch x g q
            · obtain ⟨x, g_s, hsess, hfm⟩ := hfm_ex
              have hodeq := hpost.recvPrekeyMatching ks.aliceAddr ks.bobAddr hwf.2.1 st x g_s body q rc
                i code out files hwf_st hsess hbody_lt hle_cap hq hfm htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
              unfold Symbolic.Proofs.Keygen.SlotEnv.pqRecvMatchingFieldsModelFor at hodeq
              by_cases htrust : st.trusts ⟨⟨DY.Libsignal.Composed.Refinement.vec32 (q.identityKey.drop 1)⟩⟩ = true
              · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
                by_cases hrem : g_s.session.remoteIdentity =
                    some ⟨⟨DY.Libsignal.Composed.Refinement.vec32 (q.identityKey.drop 1)⟩⟩
                · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte] at hodeq
                  cases hdec : CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
                      CryptoVerification.SignalSession.realPEParams.C
                      (CryptoVerification.E2E.pqxdhSpqrSession CryptoVerification.SignalSession.realPEParams)
                      ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                        CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
                      q.inner .preKey rc g_s.session with
                  | mk res s' =>
                    rw [hdec] at hodeq
                    cases res with
                    | error e =>
                      cases e with
                      | panic => exact False.elim hodeq
                      | _ =>
                        obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                          CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                          hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                        exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                          hparty hdir hbo hdeq_r hpub_r⟩
                    | ok pt =>
                      obtain ⟨hcode0, hout_pt, hB'⟩ :=
                        Symbolic.Proofs.Keygen.SlotRecvProm.partyInvFor_of_promote_accept
                          hwf hB hsess (hcb ▸ hbnd) hbun_eq hcoins32 (hcb ▸ hin) hq htrust hdec hodeq
                      subst hcode0; subst hout_pt
                      have hrecB : t.records ks ks.bob =
                          some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_s) := by
                        simpa [hsess] using Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
                      have hdir_sess := Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
                      rw [hsess] at hdir_sess
                      have hlen31 := (hcb ▸ hbnd) _ _ hdir_sess
                      have hnot_nm := (Symbolic.Proofs.Keygen.SlotRecvProm.not_preKeyNoMatchKg_of_pqFieldsMatch
                        hstdin hq hrecB rfl hlen31 hfm).2
                      exact ⟨accepted, (Symbolic.Proofs.Keygen.SlotRecvProm.pqDirInvFor_of_promote_accept
                        hwf hdir hcb hboF hnot_nm hB').1⟩
                · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte] at hodeq
                  obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                    CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                    hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                  exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                    hparty hdir hbo hdeq_r hpub_r⟩
              · have htf : st.trusts ⟨⟨DY.Libsignal.Composed.Refinement.vec32 (q.identityKey.drop 1)⟩⟩ = false :=
                  Bool.eq_false_iff.mpr htrust
                simp only [htf, Bool.not_false, ↓reduceIte] at hodeq
                obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                  CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                  hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                  hparty hdir hbo hdeq_r hpub_r⟩
            · have hnofm : ∀ x g, st.session = some (x, g) →
                  ¬ DY.Libsignal.Composed.Refinement.Cli.PqFieldsMatch x g q :=
                fun x g hs hfm => hfm_ex ⟨x, g, hs, hfm⟩
              cases hpre : DY.Libsignal.Composed.Refinement.Cli.preKeyOfBody? body with
              | none =>
                have hodeq := hpost.recvPrekeyUntyped ks.aliceAddr ks.bobAddr hwf.2.1 st body q rc
                  i code out files hwf_st hbody_lt hle_cap hq hpre hnofm
                  htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
                obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                  CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                  hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                  hparty hdir hbo hdeq_r hpub_r⟩
              | some m =>
                obtain ⟨q₁, hq₁, _, hminner, _, _, _, _, _, _, _⟩ :=
                  DY.Libsignal.Composed.Refinement.Cli.ParD3.preKeyOfBody?_some_inv hpre
                cases Option.some.inj (hq.symm.trans hq₁)
                have hp_b : DY.Libsignal.Composed.Refinement.parsePreKeyWire
                    (CryptoVerification.E2E.wirePrekey :: body) = some q := by
                  rw [DY.Libsignal.Composed.Refinement.Cli.ParD3.parsePreKeyWire_wirePrekey_cons]; exact hq
                have hmlt : m.inner.length + 2048 < 2 ^ 32 := hminner ▸ hsb.2.2.1 q (hstdin ▸ hp_b)
                -- Common fresh-model extraction on `{ st with session := none }`
                have hfresh_extract : ∀ (st' : CryptoVerification.SignalSession.PqParty) (pt : HwBytes),
                    LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvPrekeyModelFor
                      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
                      { st with session := none } m rc = some (some (st', pt)) →
                    st'.party = st.party ∧ st'.peerId = st.peerId ∧ st'.session.isSome = true ∧
                    st'.signed.map Prod.fst = st.signed.map Prod.fst ∧
                    st'.oneTime.map Prod.fst = st.oneTime.map Prod.fst ∧
                    st'.kyberOneTime.map Prod.fst = st.kyberOneTime.map Prod.fst ∧
                    st'.kyberLastResort.map Prod.fst = st.kyberLastResort.map Prod.fst ∧
                    (∃ k' seen', st'.kyberLastResort = [(1#32, k', seen')]) ∧
                    ∃ accepted', ∀ d' : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot,
                      CryptoVerification.SignalSession.DirReadEquiv d'
                        (CryptoVerification.SignalSession.filesOf
                          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
                            CryptoVerification.SignalSession.realPEParams
                            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            st')) →
                      (∀ path, CryptoVerification.SignalSession.isPublicPath path = true →
                        d' path = t.dirs ks.bob path) →
                      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                        CryptoVerification.SignalSession.realPEParams ks accepted' ks.bob st' d' := by
                  intro st' pt hmod
                  unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvPrekeyModelFor at hmod
                  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
                      CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner with
                  | error _ => rw [htry] at hmod; cases hmod
                  | ok inner =>
                    rw [htry] at hmod; dsimp only at hmod
                    cases ht : ({ st with session := none } : CryptoVerification.SignalSession.PqParty).trusts ⟨⟨m.idPub⟩⟩
                    · simp [ht] at hmod
                    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
                      cases hpk_n : CryptoVerification.SignalSession.preKeysNamedBy { st with session := none } m with
                      | none => rw [hpk_n] at hmod; cases hmod
                      | some k_resp =>
                        rw [hpk_n] at hmod; dsimp only at hmod
                        cases hrp : LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor
                            Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
                            st.party st.me k_resp m rc with
                        | none => rw [hrp] at hmod; cases hmod
                        | some res_rp =>
                          cases res_rp with
                          | none => rw [hrp] at hmod; cases hmod
                          | some xgp =>
                            rcases xgp with ⟨x', g', pt'⟩
                            rw [hrp] at hmod; dsimp only at hmod
                            cases hmk : CryptoVerification.SignalSession.markKyberUsed { st with session := none } m with
                            | none => rw [hmk] at hmod; cases hmod
                            | some st1 =>
                              rw [hmk] at hmod; dsimp only at hmod
                              rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
                              have ht_st : st.trusts ⟨⟨m.idPub⟩⟩ = true := ht
                              have hpid_eq : st.peerId = some ⟨⟨m.idPub⟩⟩ := by
                                rw [peerId_eq_of_trusts_rk hB.peerId_eq ht_st]; exact hB.peerId_eq
                              have hspk1 : m.spkId = 1#32 := by
                                unfold CryptoVerification.SignalSession.preKeysNamedBy at hpk_n
                                have hsigB := hB.signed_eq
                                simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte] at hsigB
                                dsimp only at hpk_n; rw [hsigB] at hpk_n
                                simp only [List.lookup] at hpk_n
                                cases hbeq : (m.spkId == 1#32) with
                                | false => rw [hbeq] at hpk_n; cases hpk_n
                                | true => exact beq_iff_eq.mp hbeq
                              have hg'_party : g'.party = st.party := by
                                unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor at hrp
                                split at hrp
                                · cases hrp
                                · split at hrp
                                  · cases hrp
                                  · split at hrp
                                    · cases hrp
                                    · dsimp only at hrp
                                      split at hrp
                                      · simp only [Option.some.injEq, Prod.mk.injEq] at hrp
                                        rw [← hrp.2.1]
                                      · cases hrp
                                      · cases hrp
                              have hrem_ot_map : ∀ (s0 : CryptoVerification.SignalSession.PqParty),
                                  (CryptoVerification.SignalSession.removeOpk s0 m).oneTime.map Prod.fst =
                                    s0.oneTime.map Prod.fst := fun s0 => by
                                unfold CryptoVerification.SignalSession.removeOpk
                                cases m.opkId with
                                | none => rfl
                                | some j =>
                                  rw [List.map_map]; apply List.map_congr_left
                                  rintro ⟨a, b⟩ _; simp only [Function.comp_def]; split_ifs <;> rfl
                              have hrem_ot_len : ∀ (s0 : CryptoVerification.SignalSession.PqParty),
                                  (CryptoVerification.SignalSession.removeOpk s0 m).oneTime.length = s0.oneTime.length := fun s0 => by
                                unfold CryptoVerification.SignalSession.removeOpk
                                cases m.opkId <;> simp
                              have hrem_ot_ent : ∀ (s0 : CryptoVerification.SignalSession.PqParty) (k : Nat) (id0 : BitVec 32)
                                  (v : List.Vector (BitVec 8) 32),
                                  (s0.oneTime[k]? = some (id0, some v) ∨ s0.oneTime[k]? = some (id0, none)) →
                                  ((CryptoVerification.SignalSession.removeOpk s0 m).oneTime[k]? = some (id0, some v) ∨
                                   (CryptoVerification.SignalSession.removeOpk s0 m).oneTime[k]? = some (id0, none)) := by
                                intro s0 k id0 v hor
                                unfold CryptoVerification.SignalSession.removeOpk
                                cases m.opkId with
                                | none => exact hor
                                | some j =>
                                  dsimp only; rw [List.getElem?_map]
                                  rcases hor with h1 | h1 <;> rw [h1]
                                  · simp only [Option.map_some]; split_ifs
                                    · exact Or.inr rfl
                                    · exact Or.inl rfl
                                  · simp only [Option.map_some]; split_ifs <;> exact Or.inr rfl
                              -- Analyze `markKyberUsed`
                              have hmk_props : st1.party = st.party ∧ st1.me = st.me ∧
                                  st1.signed = st.signed ∧ st1.oneTime = st.oneTime ∧
                                  st1.kyberOneTime.length = st.kyberOneTime.length ∧
                                  st1.kyberOneTime.map Prod.fst = st.kyberOneTime.map Prod.fst ∧
                                  (∀ k < ks.nB,
                                    st1.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2),
                                      some (Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                        (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                                        (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB k)
                                        (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce ks.coinsB k))) ∨
                                    st1.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)) ∧
                                  st1.kyberLastResort.map Prod.fst = st.kyberLastResort.map Prod.fst ∧
                                  (∃ k' seen', st1.kyberLastResort = [(1#32, k', seen')]) ∧
                                  ∃ accepted' : List HwBytes,
                                    let (coins, _) := Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks ks.bob
                                    ∃ seen',
                                      st1.kyberLastResort = [(1#32,
                                        Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec coins)
                                          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed coins)
                                          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce coins), seen')] ∧
                                      (∀ q ∈ seen', q.1 = 1#32) ∧
                                      (ks.bob = ks.bob → ∀ bk : HwBytes, bk ∈ accepted' ↔
                                        ∃ v : List.Vector (BitVec 8) 32,
                                          bk = CryptoVerification.E2E.djbKey v ∧ (1#32, v) ∈ seen') := by
                                unfold CryptoVerification.SignalSession.markKyberUsed at hmk
                                dsimp only at hmk
                                have hkot_ent := hB.kyberOneTime_entries
                                simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte] at hkot_ent
                                cases hlu : List.lookup m.kpkId st.kyberOneTime with
                                | some optk =>
                                  cases optk with
                                  | some _ =>
                                    rw [hlu] at hmk; injection hmk with hst1; subst hst1
                                    refine ⟨rfl, rfl, rfl, rfl, List.length_map .., ?_, ?_, rfl, ⟨k_lr, seen_lr, hklr⟩,
                                      accepted, hB.kyberLastResort_inv⟩
                                    · rw [List.map_map]; apply List.map_congr_left
                                      rintro ⟨a, b⟩ _; simp only [Function.comp_def]; split_ifs <;> rfl
                                    · intro k hk
                                      rw [List.getElem?_map]
                                      rcases hkot_ent k hk with h1 | h1 <;> rw [h1]
                                      · simp only [Option.map_some]; split_ifs
                                        · exact Or.inr rfl
                                        · exact Or.inl rfl
                                      · simp only [Option.map_some]; split_ifs <;> exact Or.inr rfl
                                  | none =>
                                    rw [hlu] at hmk
                                    have hklrB := hB.kyberLastResort_inv
                                    simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte] at hklrB
                                    obtain ⟨seenB, hklr_eqB, hall1, hacc_iff⟩ := hklrB
                                    rw [hklr_eqB] at hmk; simp only [List.lookup] at hmk
                                    cases hbeq : (m.kpkId == 1#32) with
                                    | false => rw [hbeq] at hmk; cases hmk
                                    | true =>
                                      have hk1 : m.kpkId = 1#32 := beq_iff_eq.mp hbeq
                                      rw [hbeq] at hmk; dsimp only at hmk
                                      split at hmk
                                      · cases hmk
                                      · injection hmk with hst1; subst hst1
                                        have hklr_new : (List.map (fun (i, k, s) =>
                                            if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s))
                                            [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB), seenB)]) =
                                            [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
                                              (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB),
                                              seenB ++ [(1#32, m.baseKey)])] := by simp [hk1, hspk1]
                                        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_ent, ?_, ⟨_, _, hklr_new⟩,
                                          CryptoVerification.E2E.djbKey m.baseKey :: accepted, ?_⟩
                                        · rw [hklr_new, hklr_eqB]; rfl
                                        · simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte]
                                          refine ⟨seenB ++ [(1#32, m.baseKey)], hklr_new, ?_, fun _ bk => ?_⟩
                                          · intro q hq; rcases List.mem_append.mp hq with h1 | h2
                                            · exact hall1 q h1
                                            · rw [List.mem_singleton.mp h2]
                                          · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
                                            constructor
                                            · rintro (rfl | hmem)
                                              · exact ⟨m.baseKey, rfl, Or.inr rfl⟩
                                              · obtain ⟨v, rfl, hv⟩ := (hacc_iff trivial bk).mp hmem
                                                exact ⟨v, rfl, Or.inl hv⟩
                                            · rintro ⟨v, rfl, hv | rfl⟩
                                              · exact Or.inr ((hacc_iff trivial _).mpr ⟨v, rfl, hv⟩)
                                              · exact Or.inl rfl
                                | none =>
                                  rw [hlu] at hmk
                                  have hklrB := hB.kyberLastResort_inv
                                  simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte] at hklrB
                                  obtain ⟨seenB, hklr_eqB, hall1, hacc_iff⟩ := hklrB
                                  rw [hklr_eqB] at hmk; simp only [List.lookup] at hmk
                                  cases hbeq : (m.kpkId == 1#32) with
                                  | false => rw [hbeq] at hmk; cases hmk
                                  | true =>
                                    have hk1 : m.kpkId = 1#32 := beq_iff_eq.mp hbeq
                                    rw [hbeq] at hmk; dsimp only at hmk
                                    split at hmk
                                    · cases hmk
                                    · injection hmk with hst1; subst hst1
                                      have hklr_new : (List.map (fun (i, k, s) =>
                                          if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s))
                                          [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB), seenB)]) =
                                          [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
                                            (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB),
                                            seenB ++ [(1#32, m.baseKey)])] := by simp [hk1, hspk1]
                                      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hkot_ent, ?_, ⟨_, _, hklr_new⟩,
                                        CryptoVerification.E2E.djbKey m.baseKey :: accepted, ?_⟩
                                      · rw [hklr_new, hklr_eqB]; rfl
                                      · simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte]
                                        refine ⟨seenB ++ [(1#32, m.baseKey)], hklr_new, ?_, fun _ bk => ?_⟩
                                        · intro q hq; rcases List.mem_append.mp hq with h1 | h2
                                          · exact hall1 q h1
                                          · rw [List.mem_singleton.mp h2]
                                        · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
                                          constructor
                                          · rintro (rfl | hmem)
                                            · exact ⟨m.baseKey, rfl, Or.inr rfl⟩
                                            · obtain ⟨v, rfl, hv⟩ := (hacc_iff trivial bk).mp hmem
                                              exact ⟨v, rfl, Or.inl hv⟩
                                          · rintro ⟨v, rfl, hv | rfl⟩
                                            · exact Or.inr ((hacc_iff trivial _).mpr ⟨v, rfl, hv⟩)
                                            · exact Or.inl rfl
                              obtain ⟨h1p, h1me, h1sig, h1ot, h1kot_l, h1kot_m, h1kot_e, h1klr_m, h1klr_ex, accepted', h1klr_inv⟩ := hmk_props
                              have hrem_fields : ∀ (s0 : CryptoVerification.SignalSession.PqParty),
                                  (CryptoVerification.SignalSession.removeOpk s0 m).party = s0.party ∧
                                  (CryptoVerification.SignalSession.removeOpk s0 m).me = s0.me ∧
                                  (CryptoVerification.SignalSession.removeOpk s0 m).signed = s0.signed ∧
                                  (CryptoVerification.SignalSession.removeOpk s0 m).kyberOneTime = s0.kyberOneTime ∧
                                  (CryptoVerification.SignalSession.removeOpk s0 m).kyberLastResort = s0.kyberLastResort := fun s0 => by
                                unfold CryptoVerification.SignalSession.removeOpk; cases m.opkId <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                              obtain ⟨hrp', hrme', hrsig', hrkot', hrklr'⟩ := hrem_fields st1
                              refine ⟨hrp'.trans h1p, hpid_eq.symm, rfl,
                                by rw [hrsig', h1sig], by rw [hrem_ot_map, h1ot],
                                by rw [hrkot', h1kot_m], by rw [hrklr', h1klr_m],
                                by rw [hrklr']; exact h1klr_ex, accepted', fun d' hdeq_d' hpub_d' => ?_⟩
                              refine
                                { party_eq := by rw [hrp', h1p]; exact hB.party_eq
                                  me_eq := by rw [hrme', h1me]; exact hB.me_eq
                                  peerId_eq := by rw [← hpid_eq]; exact hB.peerId_eq
                                  signed_eq := by rw [hrsig', h1sig]; exact hB.signed_eq
                                  oneTime_len := by rw [hrem_ot_len, h1ot]; exact hB.oneTime_len
                                  oneTime_entries := by
                                    simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte]
                                    intro k hk
                                    have hote := hB.oneTime_entries
                                    simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte] at hote
                                    exact hrem_ot_ent st1 k _ _ (by rw [h1ot]; exact hote k hk)
                                  kyberOneTime_len := by
                                    rw [hrkot', h1kot_l]; exact hB.kyberOneTime_len
                                  kyberOneTime_entries := by
                                    simp only [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty, hwf.1.symm, ↓reduceIte]
                                    rw [hrkot']; exact h1kot_e
                                  kyberLastResort_inv := by rw [hrklr']; exact h1klr_inv
                                  session_reach := fun x0 g0 hs0 => by
                                    injection hs0 with hp0; injection hp0 with hx0 hg0; subst hx0; subst hg0
                                    rw [hrme', h1me, hrp', h1p]
                                    exact ⟨⟨g', .recvPrekey _ _ _ _ _ _ _ _ _ hrp, rfl, rfl⟩, hg'_party⟩
                                  dir_read_equiv := hdeq_d'
                                  public_matches := by
                                    rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks ks.bob with ⟨coinsB, nB⟩
                                    have hpm := hB.public_matches; rw [hc] at hpm
                                    exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub_d').mpr hpm }
                cases hsess : st.session with
                | none =>
                  have hodeq := hpost.recvPrekeyParsed ks.aliceAddr ks.bobAddr hwf.2.1
                    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                    st body m rc i code out files hwf_st hbody_lt hle_cap hpre hmlt
                    (fun _ _ hs => by rw [hsess] at hs; cases hs)
                    htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
                  have hst_none_eq : ({ st with session := none } : CryptoVerification.SignalSession.PqParty) = st := by
                    cases st; dsimp only at hsess ⊢; rw [hsess]
                  rcases hmod : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvPrekeyModelFor
                      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr st m rc with
                    _ | _ | ⟨st', pt⟩
                  · rw [hmod] at hodeq; exact False.elim hodeq
                  · rw [hmod] at hodeq
                    obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                      hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                    exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                      hparty hdir hbo hdeq_r hpub_r⟩
                  · rw [hmod] at hodeq
                    dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor,
                      LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor] at hodeq
                    obtain ⟨hp', hpid', hss', hsig', hot', hkot', hklr_m', ⟨k', seen', hklr'⟩, accepted', hmkB⟩ :=
                      hfresh_extract st' pt (by rwa [hst_none_eq])
                    obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok_rk
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hp' hklr'
                      (same_paths_of_session_update_rk CryptoVerification.SignalSession.realPEParams
                        ks.aliceAddr ks.bobAddr st st' hp' hpid' (Or.inl hsess) hsig' hot' hkot' hklr_m')
                      hin hreg_nil hhead_nil (by rw [hbun_eq]; exact hreg_nil) (by rw [hbun_eq]; exact hhead_nil) hodeq
                    have hdeq_pair : CryptoVerification.SignalSession.DirReadEquiv
                        (DY.Libsignal.Composed.Refinement.Keygen.scrubDir files)
                        (CryptoVerification.SignalSession.filesOf
                          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
                            CryptoVerification.SignalSession.realPEParams
                            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            st')) := by
                      simpa only [hp', hmy_eq, hpr_eq, hcb] using hdeq_ok
                    have hB' := hmkB _ hdeq_pair (hcb ▸ hpub_ok)
                    have hrec_none : t.records ks ks.bob = none := by
                      have hr := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
                      rw [hsess] at hr; exact hr
                    have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by
                      unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
                      have hnm : ¬ DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c :=
                        fun h => by obtain ⟨_, _, _, rec_, hrec, _⟩ := h; rw [hrec_none] at hrec; cases hrec
                      simp [hnm]
                    exact ⟨accepted', hupdate_dir hparty hbo_eq (hcb.symm ▸ hB') (fun hca => absurd (hca.symm.trans hcb) hwf.1)⟩
                | some xg =>
                  rcases xg with ⟨x, g_s⟩
                  have hnomatch : ¬ CryptoVerification.SignalSession.PqSessionMatches x g_s m :=
                    fun hsm => hnofm x g_s hsess
                      ((DY.Libsignal.Composed.Refinement.Cli.ParD3.pqFieldsMatch_iff_pqSessionMatches
                        x g_s hq hpre).mpr hsm)
                  obtain ⟨o₁, hmo₁, _, hodeq⟩ := hpost.recvPrekeyParsedNoMatch ks.aliceAddr ks.bobAddr hwf.2.1
                    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                    st x g_s body m rc i code out files hwf_st hsess hbody_lt hle_cap hpre hmlt hnomatch
                    htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
                  rcases hmod : LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvPrekeyModelFor
                      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers.defaultExtras
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr
                      { st with session := none } m rc with _ | _ | ⟨st', pt⟩
                  · unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.OutcomeMatchesModelExceptPathFor at hmo₁
                    rw [hmod] at hmo₁; rw [hmo₁] at hodeq; exact False.elim hodeq
                  · unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.OutcomeMatchesModelExceptPathFor at hmo₁
                    rw [hmod] at hmo₁; rw [hmo₁] at hodeq
                    obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
                      hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                    exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
                      hparty hdir hbo hdeq_r hpub_r⟩
                  · unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.OutcomeMatchesModelExceptPathFor at hmo₁
                    rw [hmod] at hmo₁
                    obtain ⟨hp', hpid', hss', hsig', hot', hkot', hklr_m', ⟨k', seen', hklr'⟩, accepted', hmkB⟩ :=
                      hfresh_extract st' pt hmod
                    obtain ⟨hcode0, _, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ := scrubDir_after_nomatch_ok_rk
                      CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hp' hklr'
                      (same_paths_of_session_update_rk CryptoVerification.SignalSession.realPEParams
                        ks.aliceAddr ks.bobAddr st st' hp' hpid' (Or.inr hss') hsig' hot' hkot' hklr_m')
                      hin hbun_eq hmo₁ hodeq
                    have hdeq_pair : CryptoVerification.SignalSession.DirReadEquiv d₀
                        (CryptoVerification.SignalSession.filesOf
                          (Symbolic.Proofs.Keygen.PqPartyInvN.encodeDirForAddrs
                            CryptoVerification.SignalSession.realPEParams
                            (DY.Libsignal.Composed.Refinement.Cli.addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            (DY.Libsignal.Composed.Refinement.Cli.peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                            st')) := by
                      simpa only [hp', hmy_eq, hpr_eq, hcb] using hdeq_d₀
                    have hB_d₀ := hmkB d₀ hdeq_pair (hcb ▸ hpub_d₀)
                    have hrecB : t.records ks ks.bob =
                        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) g_s) := by
                      simpa [hsess] using Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
                    have hnm_kg : DY.Libsignal.Composed.Refinement.Keygen.PreKeyNoMatchKg ks t c :=
                      ⟨hcb, ⟨peer, hcmd⟩, hnw_tag, _, hrecB,
                        hstdin ▸ not_eligible_of_not_pqFieldsMatch_rk hwf_st hsess hq hpre hnomatch⟩
                    have hbo_t : (t.after ks c code out files).bobOff = true := by
                      unfold DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after
                      simp [hcode0, hnm_kg]
                    have hsp_eq : CryptoVerification.SignalSession.sessionFile
                        (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty ks.aliceAddr ks.bobAddr st.party.other) =
                        DY.Libsignal.Composed.Refinement.Cli.sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := by
                      unfold DY.Libsignal.Composed.Refinement.Cli.sessionPathOfPair
                      rw [hpr_eq, hcb]
                    refine ⟨accepted', ?_, ⟨st', ?_⟩, fun q hqa hqb => by
                        simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩
                    · obtain ⟨stA, hA⟩ := hdir.1
                      refine ⟨stA, ?_⟩
                      have hA' : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                          CryptoVerification.SignalSession.realPEParams ks accepted' ks.alice stA (t.dirs ks.alice) :=
                        { party_eq := hA.party_eq, me_eq := hA.me_eq, peerId_eq := hA.peerId_eq,
                          signed_eq := hA.signed_eq, oneTime_len := hA.oneTime_len,
                          oneTime_entries := hA.oneTime_entries, kyberOneTime_len := hA.kyberOneTime_len,
                          kyberOneTime_entries := hA.kyberOneTime_entries,
                          kyberLastResort_inv := by
                            obtain ⟨seenA, h1, h2, _⟩ := hA.kyberLastResort_inv
                            exact ⟨seenA, h1, h2, fun h => absurd h hwf.1⟩,
                          session_reach := hA.session_reach, dir_read_equiv := hA.dir_read_equiv,
                          public_matches := hA.public_matches }
                      simpa [DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb, hwf.1] using hA'
                    · unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
                      rw [hbo_t]
                      simp only [↓reduceIte, DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.after, hcb]
                      exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by rwa [hsp_eq])⟩
      · have hnw : c.stdin.head? ≠ some CryptoVerification.E2E.wireWhisper := by
          rwa [DY.Libsignal.Composed.Refinement.Cli.ParD3.wireWhisper_eq_wireWhisperTag]
        have hnp : c.stdin.head? ≠ some CryptoVerification.E2E.wirePrekey := by
          intro hh; cases hcs : c.stdin with
          | nil => simp [hcs] at hh
          | cons b tl =>
            simp only [hcs, List.head?_cons, Option.some.injEq] at hh
            exact hpk ⟨tl, hh ▸ hcs⟩
        have htwin := htwin_of c.stdin rfl
        have hodeq := hpost.recvOther ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin rc i code out files
          hwf_st hlen_lt hnw hnp htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
        by_cases hcap : c.stdin.length > CryptoVerification.SignalSession.stdinCapBytes
        · simp only [hcap, ↓reduceIte] at hodeq
          obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
            hparty hdir hbo hdeq_r hpub_r⟩
        · simp only [hcap, ↓reduceIte] at hodeq
          obtain ⟨hcode, hdeq_r, hpub_r⟩ := scrubDir_after_reject_rk
            CryptoVerification.SignalSession.realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
          exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_after_reject hwf (by omega)
            hparty hdir hbo hdeq_r hpub_r⟩

private theorem reachable_pqDirInvFor {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf)
    {interp : ExternInterpretation}
    (hextC : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetupWF ks)
    (kb : KeygenBoot (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) ks)
    {t : DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg}
    (hreach : DY.Libsignal.Composed.Refinement.Keygen.CliReachableKeygen
      (DY.Libsignal.Composed.Refinement.Keygen.elfRelKg elf) ks kb.rawDirB
      (DY.Libsignal.Composed.Refinement.Keygen.CliTurnKg.init kb.initDirs) t) :
    ∃ accepted, Symbolic.Proofs.Keygen.SlotEnv.PqDirInvFor interp
      CryptoVerification.SignalSession.realPEParams ks t accepted := by
  induction hreach with
  | init =>
    exact ⟨[], (Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_of_boot
      (keygenRunMatchesModel_of_extendedCorrect hext) interp hextC hmatch ks hwf kb).1⟩
  | clear p _ ih =>
    obtain ⟨accepted, hdir⟩ := ih
    exact ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.pqDirInvFor_clear hwf p hdir⟩
  | step _ hval hin hrel ih =>
    obtain ⟨accepted, hdir⟩ := ih
    exact pqDirInvFor_step_rk hext hwf kb hdir hval hin hrel

private theorem cliElfProgressKeygen_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : LibsignalBinary.Proofs.Cli.Spec.CliExtendedElfCorrect elf) :
    DY.Libsignal.Composed.Refinement.Keygen.CliElfProgressKeygen elf :=
  ⟨cliElfProgressKeygen_boot hext, fun _ hextC hmatch _ hwf kb _ hreach _ _ hval hin =>
    let ⟨_, hdir⟩ := reachable_pqDirInvFor hext hextC hmatch hwf kb hreach
    progress_of_pqDirInvFor hext hwf kb hdir hval hin⟩

/-! ## Top-Level Assembly Theorems (`S07`) -/

/-- Admissibility of the real ELF primitives under `ExternContractsHoldKeygen` and
`RealPrimsMatchKg`. -/
theorem real_prims_admissible_kg_proof : RealPrimsAdmissibleKg := by
  obtain ⟨interp, hExt, hMatch⟩ := real_prims_admissible_witness
  exact ⟨interp, hExt, hMatch⟩

/-- Parametric Wave-3 directory-opaque trace refinement and progress: lifts
`CliExtendedBinaryCorrect bytes` (with `keygen` and `DirReadEquiv` from `C19`) to
`CompRefinesCliKeygenBinary bytes` with closed `realOpaqueSem`. -/
theorem comp_refines_cli_keygen_of_extendedCorrect {bytes : List (BitVec 8)}
    (hext : CliExtendedBinaryCorrect bytes) :
    CompRefinesCliKeygenBinary bytes := by
  obtain ⟨elf, hparse, hextElf⟩ := hext
  have hmod := keygenRunMatchesModel_of_extendedCorrect hextElf
  have hpost := postBootCliCorrectFor_of_extendedCorrect hextElf
  refine ⟨real_prims_admissible_kg_proof, elf, hparse,
    cliElfProgressKeygen_of_extendedCorrect hextElf, ?_⟩
  intro interp hextC hmatch ks hwf kb
  dsimp only
  intro evs htr hinv
  have hslots : Symbolic.Proofs.Keygen.MilestoneN0.CliKeygenSlotContracts interp ks kb :=
    { init := fun hstep hvc hcmd hin hrun =>
        Symbolic.Proofs.Keygen.SlotInit.stepInvKg_alice_init
          hwf hextC hmatch hmod hpost hstep hvc hcmd hin hrun
      send := fun hstep hvc hcmd hin hrun =>
        Symbolic.Proofs.Keygen.SlotSend.send_step_explained
          hextC hmatch hwf hpost hstep hvc hcmd hin hrun
      recvWhisper := fun hstep hvc hcmd hstdin hin hrun =>
        Symbolic.Proofs.Keygen.SlotRecvWTop.recv_whisper_step_explained
          hextC hmatch hwf hpost hstep hvc hcmd hstdin hin hrun
      recvPrekeyProm := fun hstep hvc hbob hcmd hstdin hin hrun hB hsess hq hmatch_q =>
        Symbolic.Proofs.Keygen.SlotRecvProm.recv_prekey_prom_step_explained
          hextC hmatch hpost hwf hstep hvc hbob hcmd hstdin hin hrun hB hsess hq hmatch_q
      recvPrekeyNoMatch := fun hstep hvc hbob hcmd hnw hnomatch hin hrun =>
        Symbolic.Proofs.Keygen.SlotRecvNo.recv_prekey_no_step_explained
          hextC hmatch hpost hwf hstep hvc hbob hcmd hnw hnomatch hin hrun }
  exact Symbolic.Proofs.Keygen.MilestoneN0.comp_refines_cli_keygen_of_slots
    hmod interp hextC hmatch ks hwf kb hslots evs htr hinv

/-- Parametric refinement-preservation transfer for directory-opaque `keygen` runs: derives
`SignalSessionSecure bytes` from `AllModelSecurityQueriesHold` and
`CompRefinesCliKeygenBinary bytes`. -/
theorem signal_session_secure_keygen_of_refines {bytes : List (BitVec 8)}
    (hmodel : AllModelSecurityQueriesHold)
    (href : CompRefinesCliKeygenBinary bytes) :
    SignalSessionSecure bytes := by
  obtain ⟨hadm, elf, hparse, hprog, hrefFor⟩ := href
  exact ⟨hadm, elf, hparse, hprog, comp_refinement_preservation_cli_keygen _ hmodel hrefFor⟩

end Symbolic.Proofs.Keygen.RefinementKeygen
