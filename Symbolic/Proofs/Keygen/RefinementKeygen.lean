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
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.StepWP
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
   `SignalSessionSecureKeygen bytes`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.RefinementKeygen

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams RecordExtras encodeRecordUnderExtras initiateState initiateTapeLen
  pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen DirReadEquiv Inputs Outcome
  OutcomeDirReadEquiv PqParty PqSessionMatches bundleDir cliRun coinsFile filesOf fsView
  isPublicPath keygenTapeLen markKyberUsed maxPlaintextBytes pqKeygenInputsFor pqInitModel
  preKeysNamedBy publicBundleOf realPEParams removeOpk sessionFile stdinCapBytes stdioPaths
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields parsePreKey vec32)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair peerOfPair preKeyOfBody?
  sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  parsePreKeyWire_wirePrekey_cons pqFieldsMatch_iff_pqSessionMatches preKeyOfBody?_some_inv
  wireWhisper_eq_wireWhisperTag
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliElfProgressKeygen CliReachableKeygen CliTurnKg CompRefinesCliKeygenBinary
  ExternContractsHoldKeygen InputsForKg KeygenBoot KeygenInputsFor KeygenSetup KeygenSetupWF
  PreKeyNoMatchKg RealPrimsAdmissibleKg RealPrimsMatchKg StdinBoundedKg ValidCallKeygen elfRelKg
  keygenCoinsLen
)
open DY.Libsignal.Composed.Security (AllModelSecurityQueriesHold SignalSessionSecure)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  OutcomeMatchesModelExceptPathFor addrOfParty encodeDirFor pqInitInputsFor pqInitModelFor
  pqInputsFor pqKeygenExpectedOutcomeFor pqRecvInputsFor pqRecvMatchingPmModelFor pqRecvPrekeyModelFor
  pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor pqxdhExpectedOutcomeFor
  pqxdhSessionDecryptModelFor pqxdhSessionParamsFor recvPrekeyStateFor
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (bundleFilesFlat_publicBundle)
open LibsignalBinary.Proofs.Cli.MainBridge3 (publicBundleOf_withinCap_and_parse)
open LibsignalBinary.Proofs.Cli.Spec (
  CliExtendedBinaryCorrect CliExtendedElfCorrect IsFsTwin SessMatchesPm
  cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw cliRun_eq_of_inputsEquivRaw pkToE?
  pqSessionOf
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (FilesVisibleRaw InputsEquivRaw LoadableFile)
open Symbolic.Proofs.DyWP.FsBootEnv (
  isFsTwin_pqInputsFor_of_inputsForKg not_eligible_of_not_pqFieldsMatch
  not_preKeyNoMatchKg_of_records_none partyInvFor_update_session peerId_eq_of_trusts
  regularFileList_bundleFromPublic regularFileList_of_bundleFilesFlat same_paths_of_session_update
  scrubDir_after_nomatch_ok scrubDir_after_ok
)
open Symbolic.Proofs.DyWP.StepWP (
  caller_ctx_of_pqDirInvFor markKyberUsed_removeOpk_partyInvFor partyInvFor_alice_accepted_mono
  pqDirInvFor_after_reject_odeq pqDirInvFor_update_party reachablePqxdhSessionFor_of_recv
  reachablePqxdhSessionFor_of_send
)
open Symbolic.Proofs.Keygen.BootBridge (KeygenRunMatchesModel keygenBoot_bundleFromPublic_eq)
open Symbolic.Proofs.Keygen.PqPartyInvN (coinsOfParty encodeDirForAddrs)
open Symbolic.Proofs.Keygen.Preservation (comp_refinement_preservation_cli_keygen)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor PostBootCliCorrectFor PqBobInvFor PqDirInvFor dir_sessionPathOfPair_of_partyInvFor
  pqDirInvFor_clear pqDirInvFor_of_boot pqRecvMatchingFieldsModelFor records_of_partyInvFor
)
open Symbolic.Proofs.Refinement.Composed.Cli (pksmParse_parsePreKey_cases)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers (
  defaultExtras exited_of_outcomeOrExcusedAbort_self pqFieldsMatch_iff_sessMatchesPm
  preKeyOfBody?_eq_pksmParse_bind_pkToE? progress_of_outcomeOrExcusedAbort_self
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness (real_prims_admissible_witness)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList filesOf_eq_none_of_forall_ne keyToBytes32_bytesToKey32
)

/-! ## Bridge 1 & Bridge 2: `KeygenRunMatchesModel`, Boot Progress, and `PostBootCliCorrectFor` -/

private theorem head?_ne_of_not_cons {α : Type} {xs : List α} {a : α}
    (h : ¬ ∃ tl, xs = a :: tl) : xs.head? ≠ some a := by
  intro hh; cases xs with
  | nil => simp at hh
  | cons _ tl => simp only [List.head?_cons, Option.some.injEq] at hh; exact h ⟨tl, hh ▸ rfl⟩

private theorem keygen_inputsEquivRaw_of_keygenInputsFor
    (addr : Address) {n : Nat} (hn : n ≤ 100)
    (coins : HwBytes) (hlen : coins.length = keygenTapeLen n)
    {i : Inputs} (hin : KeygenInputsFor addr n coins i) :
    let inp := pqKeygenInputsFor addr n ⟨coins, hlen⟩
    InputsEquivRaw i inp ∧ FilesVisibleRaw i.files ∧ FilesVisibleRaw inp.files ∧
    (∀ f ∈ i.files, LoadableFile f) ∧ (∀ f ∈ inp.files, LoadableFile f) := by
  dsimp only
  refine ⟨⟨hin.1, hin.2.1, hin.2.2.1, fun p => ?_⟩, fun f hf => ⟨(hin.2.2.2.2 f hf).1, (hin.2.2.2.2 f hf).2.1⟩,
    fun f hf => by simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf; dsimp only; exact ⟨by decide, by decide⟩,
    fun f hf => ⟨⟨(hin.2.2.2.2 f hf).2.2.1, (hin.2.2.2.2 f hf).2.2.2.1⟩, (hin.2.2.2.2 f hf).2.2.2.2⟩,
    fun f hf => by
      simp only [pqKeygenInputsFor, List.mem_singleton] at hf; subst hf
      refine ⟨⟨by show Arm64.hasLeadingSlash coinsFile = false; decide,
               by show Arm64.hasDotDot coinsFile = false; decide⟩, ?_⟩
      show coins.length ≤ Arm64.MAX_LFS_FILESIZE
      unfold Arm64.MAX_LFS_FILESIZE; rw [hlen]; unfold keygenTapeLen; omega⟩
  by_cases hstd : p ∈ stdioPaths
  · simp [filesOf, fsView, List.mem_map_of_mem hstd]
  · exact hin.2.2.2.1 p hstd

private theorem keygenRunMatchesModel_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : KeygenRunMatchesModel (elfRelKg elf) := by
  intro P addr n coins i rawDir haddr hn hlen hin hrel
  obtain ⟨heq, h1, h2, h3, h4⟩ := keygen_inputsEquivRaw_of_keygenInputsFor addr hn coins hlen hin
  have hrun_inp := (cliRun_eq_of_inputsEquivRaw elf heq h1 h2 h3 h4).symm.trans hrel
  rcases hext.keygenFor P addr n haddr hn ⟨coins, hlen⟩ with ⟨o, ho_run, ho_eq⟩ | ⟨hnone, _⟩
  · have hEq := (Option.some.inj (hrun_inp.symm.trans ho_run)).trans ho_eq
    unfold pqKeygenExpectedOutcomeFor at hEq; dsimp only at hEq ⊢; injection hEq
  · cases hrun_inp.symm.trans hnone

private theorem cliElfProgressKeygen_boot {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) :
    ∀ (me : Address) (n : Nat) (coins : HwBytes) (i : Inputs),
      ValidCliAddress me → n ≤ 100 → coins.length = keygenCoinsLen n → KeygenInputsFor me n coins i →
      (∃ d, cliRun elf i = some (.exited 0 [] d)) ∨ CliReachesSampleNttStuckKeygen elf i := by
  intro me n coins i haddr hn hlen hin
  obtain ⟨heq, h1, h2, h3, h4⟩ := keygen_inputsEquivRaw_of_keygenInputsFor me hn coins hlen hin
  rcases hext.keygenFor .A me n haddr hn ⟨coins, hlen⟩ with ⟨o, ho_run, ho_eq⟩ | ⟨_, hstuck⟩
  · left; rw [cliRun_eq_of_inputsEquivRaw elf heq h1 h2 h3 h4, ho_run, ho_eq]
    unfold pqKeygenExpectedOutcomeFor; exact ⟨_, rfl⟩
  · exact Or.inr ((cliReachesSampleNttStuckKeygen_iff_of_inputsEquivRaw elf heq h1 h2 h3 h4).mpr hstuck)

private theorem vec32_drop1_of_take33_eq_rk {b : HwBytes} {v : List.Vector (BitVec 8) 32}
    (h : b.take 33 = 5#8 :: v.toList) : vec32 (b.drop 1) = v := by
  rcases v with ⟨l, hl_v⟩; cases b with
  | nil => cases h
  | cons _ rest =>
    have hrest : rest.take 32 = l := (List.cons.inj h).2
    have hlen : 32 ≤ rest.length := by have hl := congrArg List.length hrest; rw [List.length_take, hl_v] at hl; omega
    have heq : (rest ++ List.replicate 32 0#8).take 32 = l := by rw [List.take_append_of_le_length hlen, hrest]
    dsimp only [List.drop_succ_cons, List.drop_zero, vec32]; exact Subtype.ext heq

private theorem pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor
    (W : PEParams) (aA aB : Address) (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
    {body : HwBytes} {q : PreKeyFields} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hq : parsePreKey body = some q) (hpm : pksmParse body = some pm) :
    pqRecvMatchingFieldsModelFor W aA aB st x g q rc = pqRecvMatchingPmModelFor W aA aB st x g pm rc := by
  rcases pksmParse_parsePreKey_cases body with ⟨hnone, _⟩ | ⟨pm', q', hpm', hq', ha⟩
  · rw [hpm] at hnone; cases hnone
  · cases hpm.symm.trans hpm'; cases hq.symm.trans hq'
    have hik : (⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ : IdentityKey) = pm.identityKey := by
      rcases pm with ⟨_, _, _, _, _, _, ⟨⟨ikBytes⟩⟩, _, _⟩
      exact congrArg (fun v => (⟨⟨v⟩⟩ : IdentityKey)) (vec32_drop1_of_take33_eq_rk ha.identityKey_take33_eq)
    unfold pqRecvMatchingFieldsModelFor pqRecvMatchingPmModelFor; rw [hik, ha.inner_eq]; rfl

private theorem postBootCliCorrectFor_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : PostBootCliCorrectFor (elfRelKg elf) := by
  refine
    { init := fun aA aB hpair X st b t i code out files hwf hsess hval hargv hstdin hfs hrel =>
        let hflat := bundleFilesFlat_publicBundle b
        let ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
        exited_of_outcomeOrExcusedAbort_self hrel
          (hext.extendedFor.initFilesFor X hpair st _ b t i hwf hsess hflat hcap hparse ⟨hval, hargv, hstdin, hfs⟩)
      send := fun aA aB hpair st m coins i code out files hwf hm hval hargv hstdin hfs hrel =>
        exited_of_outcomeOrExcusedAbort_self hrel (hext.extendedFor.sendFor hpair st hwf m coins i hm ⟨hval, hargv, hstdin, hfs⟩)
      recvWhisper := fun aA aB hpair st body rc i code out files hwf hbody hval hargv hstdin hfs hrel =>
        exited_of_outcomeOrExcusedAbort_self hrel (hext.extendedFor.recvWhisperFor hpair st hwf body rc i hbody ⟨hval, hargv, hstdin, hfs⟩)
      recvOther := fun aA aB hpair st c rc i code out files hwf hc hnw hnp hval hargv hstdin hfs hrel =>
        exited_of_outcomeOrExcusedAbort_self hrel (hext.extendedFor.recvOtherFor hpair st hwf c rc i hc hnw hnp ⟨hval, hargv, hstdin, hfs⟩)
      recvOverStdinCap := fun aA aB hpair st body rc i code out files hwf hlen hover hval hargv hstdin hfs hrel =>
        exited_of_outcomeOrExcusedAbort_self hrel (hext.extendedFor.recvOverStdinCapFor hpair st hwf body rc i (by omega) hover ⟨hval, hargv, hstdin, hfs⟩)
      recvPrekeyReject := fun aA aB hpair st body rc i code out files hwf hbody hle hpnone hval hargv hstdin hfs hrel => ?_
      recvPrekeyUntyped := fun aA aB hpair st body q rc i code out files hwf hbody hle hq hpre hnomatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyMatching := fun aA aB hpair st x g body q rc i code out files hwf hsess hbody hle hq hmatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyParsed := fun aA aB hpair X st body m rc i code out files hwf hbody hle hpre hmlt hmatch hval hargv hstdin hfs hrel => ?_
      recvPrekeyParsedNoMatch := fun aA aB hpair X st x g body m rc i code out files hwf hsess hbody hle hpre hmlt hnomatch hval hargv hstdin hfs hrel => ?_ }
  · have hpm_none : pksmParse body = none := by
      rcases pksmParse_parsePreKey_cases body with ⟨h1, _⟩ | ⟨_, _, _, hq, _⟩
      · exact h1
      · rw [hpnone] at hq; cases hq
    have hres := exited_of_outcomeOrExcusedAbort_self hrel
      (hext.extendedFor.pksmParseNoneFor hpair st hwf body rc i hbody hpm_none ⟨hval, hargv, hstdin, hfs⟩)
    rwa [ite_eq_right (by omega)] at hres
  · rcases pksmParse_parsePreKey_cases body with ⟨_, hqnone⟩ | ⟨pm, q', hpm, hq', _⟩
    · rw [hq] at hqnone; cases hqnone
    · cases Option.some.inj (hq.symm.trans hq')
      have hpk_none : pkToE? pm = none := by
        have h := preKeyOfBody?_eq_pksmParse_bind_pkToE? body; rw [hpre, hpm] at h; exact h.symm
      have hres := exited_of_outcomeOrExcusedAbort_self hrel
        (hext.extendedFor.untypedRejectFor hpair st hwf body pm rc i hbody hpm hpk_none
          (fun x g hs hsm => hnomatch x g hs ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mpr hsm))
          ⟨hval, hargv, hstdin, hfs⟩)
      rwa [ite_eq_right (by omega)] at hres
  · rcases pksmParse_parsePreKey_cases body with ⟨_, hqnone⟩ | ⟨pm, q', hpm, hq', _⟩
    · rw [hq] at hqnone; cases hqnone
    · cases Option.some.inj (hq.symm.trans hq')
      have hres := exited_of_outcomeOrExcusedAbort_self hrel
        (hext.extendedFor.matchingPathBFor hpair st x g body pm rc i hwf hsess hbody hpm
          ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp hmatch) ⟨hval, hargv, hstdin, hfs⟩)
      rw [pqRecvMatchingFieldsModelFor_eq_pqRecvMatchingPmModelFor _ _ _ _ _ _ _ hq hpm]
      rwa [ite_eq_right (by omega)] at hres
  · have hbind := preKeyOfBody?_eq_pksmParse_bind_pkToE? body; rw [hpre] at hbind
    cases hpm : pksmParse body with
    | none => rw [hpm] at hbind; cases hbind
    | some pm =>
      rw [hpm] at hbind
      have hres := exited_of_outcomeOrExcusedAbort_self hrel
        (hext.extendedFor.validMatchFor X hpair st hwf body pm m rc i hbody hpm hbind.symm hmlt hmatch ⟨hval, hargv, hstdin, hfs⟩)
      rwa [ite_eq_right (by omega)] at hres
  · have hbind := preKeyOfBody?_eq_pksmParse_bind_pkToE? body; rw [hpre] at hbind
    cases hpm : pksmParse body with
    | none => rw [hpm] at hbind; cases hbind
    | some pm =>
      rw [hpm] at hbind
      obtain ⟨o₁, hcond, hodeq⟩ := exited_of_outcomeOrExcusedAbort_self hrel
        (hext.extendedFor.validOverFor X hpair st hwf x g hsess body pm m rc i hbody hpm hbind.symm hmlt hnomatch
          ⟨hval, hargv, hstdin, hfs⟩)
      rw [ite_eq_right (by omega)] at hcond; exact ⟨o₁, hcond.1, hcond.2, hodeq⟩

/-! ## Bridge 3: `progress_of_pqDirInvFor` and `pqDirInvFor_step_rk` via `DyWP.{FsBootEnv,StepWP}` -/

private theorem isFsTwin_noExtra_rk {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg} {i : Inputs}
    {st : PqParty} {cmd : CryptoVerification.SignalSession.Cmd} {stdin coins : HwBytes}
    {k_lr : CryptoVerification.SignalSession.PqKyberKey}
    {seen_lr : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen_lr)])
    (hdeq_d : DirReadEquiv (t.dirs c.party)
      (filesOf (encodeDirForAddrs realPEParams (addrOfParty ks.aliceAddr ks.bobAddr st.party)
        (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)))
    (hin : InputsForKg c (t.dirs c.party) i)
    (hcmd_eq : c.cmd = cmd) (hnot_init : ∀ p d, c.cmd = .init p d → False)
    (hstdin : c.stdin = stdin) (hcoins : c.coins = coins) (hbun : c.bundle = []) :
    IsFsTwin (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd [] coins stdin) i :=
  isFsTwin_pqInputsFor_of_inputsForKg (refExtra := []) realPEParams ks.aliceAddr ks.bobAddr
    hpeer_valid hklr hdeq_d hin hcmd_eq (fun p d hc => False.elim (hnot_init p d hc))
    hstdin hcoins (fun _ h => by cases h) (fun _ h _ _ => by cases h)
    (hbun ▸ fun _ h => by cases h) (by rw [hbun])
    (fun _ => filesOf_eq_none_of_forall_ne (fun _ h => by cases h) (fun _ h _ => by cases h))

private theorem pqDirInvFor_session_update_rk {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {t : CliTurnKg} {accepted : List HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} {i : Inputs} {code : Nat} {out out' : HwBytes} {files : DirectorySnapshot}
    {st : PqParty} {k : IdentityKey} {x : RecordExtras} {g' : GhostState HwBytes}
    {cmd : CryptoVerification.SignalSession.Cmd}
    {refExtra : List (String × HwBytes)} {refCoins refStdin : HwBytes}
    {k_lr : CryptoVerification.SignalSession.PqKyberKey}
    {seen_lr : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hbo : t.bobOff = true → c.party ≠ ks.bob) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hP : PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party))
    (hmy_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
    (hpr_eq : addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)
    (hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen_lr)])
    (ht : st.trusts k = true)
    (hreach : (∃ g₀, LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr st.me x g₀ ∧
        g₀.party = g'.party ∧ g₀.session = g'.session) ∧ g'.party = st.party)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hreg_ref : RegularFileList refExtra)
    (hhead_ref : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_bun : RegularFileList c.bundle)
    (hhead_bun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra refCoins refStdin).files)
      (filesOf i.files)
      (.exited 0 out' (filesOf ((pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra refCoins refStdin).files ++
        encodeDirFor realPEParams ks.aliceAddr ks.bobAddr { st with peerId := some k, session := some (x, g') })))
      (.exited code out files))
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c) :
    ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  have hpid_eq : st.peerId = some k := by rw [peerId_eq_of_trusts hP.peerId_eq ht]; exact hP.peerId_eq
  have hst'_eq : ({ st with peerId := some k, session := some (x, g') } : PqParty) = { st with session := some (x, g') } := by
    cases st; dsimp only at hpid_eq ⊢; rw [hpid_eq]
  rw [hst'_eq] at hodeq
  obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok (st' := { st with session := some (x, g') })
    realPEParams ks.aliceAddr ks.bobAddr hpeer_valid rfl hklr
    (same_paths_of_session_update realPEParams ks.aliceAddr ks.bobAddr st _ rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
    hin hreg_ref hhead_ref hreg_bun hhead_bun hodeq
  have hP' := partyInvFor_update_session hP ht hreach (by rw [hst'_eq]; simpa only [hmy_eq, hpr_eq] using hdeq_ok) hpub_ok
  exact ⟨accepted, pqDirInvFor_update_party hwf hdir hbo hparty (by unfold CliTurnKg.after; simp [hnot_nm]) hP' (fun _ => rfl)⟩

private theorem progress_of_pqDirInvFor {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) (kb : KeygenBoot (elfRelKg elf) ks)
    {t : CliTurnKg} {accepted : List HwBytes} (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} {i : Inputs} (hval : ValidCallKeygen ks kb.rawDirB t c)
    (hin : InputsForKg c (t.dirs c.party) i) :
    cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i := by
  obtain ⟨hcoins_len, hsb, hbnd, hbo, hguard⟩ := hval
  cases hcmd : c.cmd with
  | keygen _ _ => rw [hcmd] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hca, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbun_eq⟩ := hguard
    obtain ⟨st, hP, _, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
      caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo (Or.inl hca)
    have hsess_none : st.session = none := by
      have hr := records_of_partyInvFor hwf hP; rw [hca, hrec_none] at hr; cases hs : st.session with | none => rfl | some _ => rw [hs] at hr; cases hr
    obtain ⟨b, hb_eq⟩ := keygenBoot_bundleFromPublic_eq (keygenRunMatchesModel_of_extendedCorrect hext) ks hwf kb kpkChoice opkChoice hchoice
    have hflat := bundleFilesFlat_publicBundle b
    obtain ⟨hcap, hparse⟩ := publicBundleOf_withinCap_and_parse b
    obtain ⟨hreg_pb, hpref_pb, hbk_pb⟩ := regularFileList_of_bundleFilesFlat hflat
    have hreg_cbun := (regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice).1
    let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg
      (cmd := .init (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) bundleDir)
      realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hdir_eq, hpr_eq, hca])
      (fun _ _ hc => by rw [hcmd] at hc; injection hc with _ hd; exact hd.symm.trans hdir_eq)
      hstdin_eq rfl hreg_pb hpref_pb (hbun_eq ▸ hreg_cbun) (hbun_eq ▸ hb_eq) hbk_pb
    exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.initFilesFor defaultExtras hwf.2.1 st _ b tape i hwf_st hsess_none hflat hcap hparse htwin)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by unfold StdinBoundedKg at hsb; rw [hcmd] at hsb; exact hsb
    rw [hcmd] at hcoins_len hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, _, _⟩ := hguard
    obtain ⟨st, _, _, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ := caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    have htwin := isFsTwin_noExtra_rk (cmd := .send (addrOfParty ks.aliceAddr ks.bobAddr st.party.other)) hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hpr_eq]) (fun _ _ hc => by rw [hcmd] at hc; cases hc) rfl rfl hbun_eq
    exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.sendFor hwf.2.1 st hwf_st c.stdin ⟨c.coins, hcoins_len⟩ i hsb' htwin)
  | recv peer =>
    have hcoins32 : c.coins.length = 32 := by rw [hcmd] at hcoins_len; exact hcoins_len
    rw [hcmd] at hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, _⟩ := hguard
    obtain ⟨st, _, _, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ := caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have htwin_of : ∀ s : HwBytes, c.stdin = s → IsFsTwin (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st s rc) i := fun s hs =>
      isFsTwin_noExtra_rk hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hpr_eq]) (fun _ _ hc => by rw [hcmd] at hc; cases hc)
        hs (keyToBytes32_bytesToKey32 hcoins32).symm hbun_eq
    unfold StdinBoundedKg at hsb; rw [hcmd] at hsb
    by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.recvWhisperFor hwf.2.1 st hwf_st body rc i (hsb.1 body hstdin)
        (htwin_of _ (by rwa [wireWhisper_eq_wireWhisperTag])))
    · have hnw_tag := head?_ne_of_not_cons hw
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have htwin := htwin_of _ hstdin
        rcases pksmParse_parsePreKey_cases body with ⟨hpnone, _⟩ | ⟨pm, q, hpm, hq, _⟩
        · exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.pksmParseNoneFor hwf.2.1 st hwf_st body rc i hbody_lt hpnone htwin)
        · by_cases hsm_ex : ∃ x g, st.session = some (x, g) ∧ SessMatchesPm (pqSessionOf x g) pm
          · obtain ⟨x, g, hsess, hsm⟩ := hsm_ex
            exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.matchingPathBFor hwf.2.1 st x g body pm rc i hwf_st hsess hbody_lt hpm hsm htwin)
          · have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm := fun x g hs hsm => hsm_ex ⟨x, g, hs, hsm⟩
            cases hm_pk : pkToE? pm with
            | none => exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.untypedRejectFor hwf.2.1 st hwf_st body pm rc i hbody_lt hpm hm_pk hnsm htwin)
            | some m =>
              have hpre : preKeyOfBody? body = some m := by rw [preKeyOfBody?_eq_pksmParse_bind_pkToE?, hpm]; exact hm_pk
              obtain ⟨q₁, hq₁, _, hminner, _, _, _, _, _, _, _⟩ := preKeyOfBody?_some_inv hpre
              cases Option.some.inj (hq.symm.trans hq₁)
              have hmlt : m.inner.length + 2048 < 2 ^ 32 := hminner ▸ hsb.2.2.1 q (hstdin ▸ (by rw [parsePreKeyWire_wirePrekey_cons]; exact hq))
              cases hsess : st.session with
              | none => exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.validMatchFor defaultExtras hwf.2.1 st hwf_st body pm m rc i hbody_lt hpm hm_pk hmlt (fun _ _ hs => by rw [hsess] at hs; cases hs) htwin)
              | some xg =>
                rcases xg with ⟨x, g⟩
                have hnomatch : ¬ PqSessionMatches x g m := fun hsm => hnsm x g hsess ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp ((pqFieldsMatch_iff_pqSessionMatches x g hq hpre).mpr hsm))
                exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.validOverFor defaultExtras hwf.2.1 st hwf_st x g hsess body pm m rc i hbody_lt hpm hm_pk hmlt hnomatch htwin)
      · exact progress_of_outcomeOrExcusedAbort_self (hext.extendedFor.recvOtherFor hwf.2.1 st hwf_st c.stdin rc i hlen_lt
          (by rwa [wireWhisper_eq_wireWhisperTag]) (head?_ne_of_not_cons hpk) (htwin_of c.stdin rfl))

private theorem pqDirInvFor_step_rk {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) (kb : KeygenBoot (elfRelKg elf) ks)
    {t : CliTurnKg} {accepted : List HwBytes} (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hval : ValidCallKeygen ks kb.rawDirB t c) (hin : InputsForKg c (t.dirs c.party) i)
    (hrel : elfRelKg elf i (some (.exited code out files))) :
    ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  have hpost := postBootCliCorrectFor_of_extendedCorrect hext
  obtain ⟨hcoins_len, hsb, hbnd, hbo, hguard⟩ := hval
  have hreg_nil : RegularFileList [] := fun _ h => by cases h
  have hhead_nil : ∀ f ∈ ([] : List (String × HwBytes)), (Arm64.normalizePath f.1).head? = some bundleDir := fun _ h => by cases h
  cases hcmd : c.cmd with
  | keygen _ _ => rw [hcmd] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hcmd] at hcoins_len hguard
    obtain ⟨hca, hpeer_eq, hdir_eq, hstdin_eq, hrec_none, kpkChoice, opkChoice, hchoice, hbun_eq⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ :=
      caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo (Or.inl hca)
    have hsess_none : st.session = none := by
      have hr := records_of_partyInvFor hwf hP; rw [hca, hrec_none] at hr; cases hs : st.session with | none => rfl | some _ => rw [hs] at hr; cases hr
    obtain ⟨b, hb_eq⟩ := keygenBoot_bundleFromPublic_eq (keygenRunMatchesModel_of_extendedCorrect hext) ks hwf kb kpkChoice opkChoice hchoice
    have hflat := bundleFilesFlat_publicBundle b
    obtain ⟨hreg_pb, hpref_pb, hbk_pb⟩ := regularFileList_of_bundleFilesFlat hflat
    have hhead_pb : ∀ f ∈ (publicBundleOf b).files bundleDir, (Arm64.normalizePath f.1).head? = some bundleDir := fun f hf => by
      obtain ⟨⟨_, hnp⟩, _⟩ := hflat f hf; rw [hnp]; rfl
    have hreg_cbun := (regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice).1
    have hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir := fun f hf => by
      rw [hbun_eq] at hf; obtain ⟨_, hnp⟩ := (regularFileList_bundleFromPublic kb.rawDirB kpkChoice opkChoice).2.1 f hf; rw [hnp]; rfl
    let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins_len⟩
    have htwin := isFsTwin_pqInputsFor_of_inputsForKg
      (cmd := .init (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) bundleDir)
      realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hdir_eq, hpr_eq, hca])
      (fun _ _ hc => by rw [hcmd] at hc; injection hc with _ hd; exact hd.symm.trans hdir_eq)
      hstdin_eq rfl hreg_pb hpref_pb (hbun_eq ▸ hreg_cbun) (hbun_eq ▸ hb_eq) hbk_pb
    have hodeq := hpost.init ks.aliceAddr ks.bobAddr hwf.2.1 defaultExtras st b tape i code out files hwf_st hsess_none htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
    rcases hmod : pqInitModelFor defaultExtras realPEParams st b tape with _ | _ | ⟨st', out'⟩
    · rw [hmod] at hodeq; exact False.elim hodeq
    · rw [hmod] at hodeq
      exact pqDirInvFor_after_reject_odeq hwf hdir hbo (Or.inl hca) hpeer_valid hklr hdeq_d hin hreg_pb hhead_pb (hbun_eq ▸ hreg_cbun) hhead_cbun (by omega) hodeq
    · rw [hmod] at hodeq; unfold pqInitModelFor pqInitModel at hmod
      cases ht : st.trusts ⟨⟨b.idPub⟩⟩
      · simp [ht] at hmod
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
        cases hinit : initiateState defaultExtras realPEParams st.party st.me b tape with
        | none => rw [hinit] at hmod; cases hmod
        | some xg =>
          rcases xg with ⟨x, g_s⟩; rw [hinit] at hmod; rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
          dsimp only [pqxdhExpectedOutcomeFor, pqInitInputsFor] at hodeq
          have hg_party : g_s.party = st.party := by
            unfold initiateState at hinit; split at hinit
            · cases hinit
            · dsimp only at hinit; split at hinit
              · cases hinit
              · simp only [Option.some.injEq, Prod.mk.injEq] at hinit; rw [← hinit.2]
          exact pqDirInvFor_session_update_rk hwf hdir hbo (Or.inl hca) hP hmy_eq hpr_eq hpeer_valid hklr
            ht ⟨⟨g_s, .initiate _ _ _ _ _ _ _ hinit, rfl, rfl⟩, hg_party⟩
            hin hreg_pb hhead_pb (hbun_eq ▸ hreg_cbun) hhead_cbun hodeq
            (fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by unfold StdinBoundedKg at hsb; rw [hcmd] at hsb; exact hsb
    rw [hcmd] at hcoins_len hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, _, _⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ := caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    let coinsVec : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins_len⟩
    have htwin := isFsTwin_noExtra_rk (cmd := .send (addrOfParty ks.aliceAddr ks.bobAddr st.party.other)) hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hpr_eq]) (fun _ _ hc => by rw [hcmd] at hc; cases hc) rfl rfl hbun_eq
    have hodeq := hpost.send ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin coinsVec i code out files hwf_st hsb' htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
    have hrej := fun {c₁ : Nat} (hc₁ : c₁ ≠ 0)
        (h : OutcomeDirReadEquiv (filesOf (pqSendInputsFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files)
          (filesOf i.files) (.exited c₁ [] (filesOf (pqSendInputsFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec).files))
          (.exited code out files)) =>
      pqDirInvFor_after_reject_odeq hwf hdir hbo hparty hpeer_valid hklr hdeq_d hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hc₁ h
    by_cases hcap : c.stdin.length > stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
    · simp only [hcap, ↓reduceIte] at hodeq
      by_cases hmax : c.stdin.length > maxPlaintextBytes
      · simp only [hmax, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
      · simp only [hmax, ↓reduceIte] at hodeq
        rcases hmod : pqSendModelFor realPEParams ks.aliceAddr ks.bobAddr st c.stdin coinsVec.toList with _ | _ | ⟨st', wire⟩
        · rw [hmod] at hodeq; exact False.elim hodeq
        · rw [hmod] at hodeq; exact hrej (by omega) hodeq
        · rw [hmod] at hodeq; unfold pqSendModelFor at hmod
          cases hsess : st.session with
          | none => rw [hsess] at hmod; cases hmod
          | some xg =>
            rcases xg with ⟨x, g_s⟩; rw [hsess] at hmod; dsimp only at hmod
            cases hsp : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
                ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).sendAddrs g_s.party) c.stdin coinsVec.toList g_s.session with
            | mk res s' =>
              cases res with
              | error e => cases e <;> (rw [hsp] at hmod; cases hmod)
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
                    dsimp only [pqxdhExpectedOutcomeFor, pqSendInputsFor] at hodeq
                    have hreach_send := reachablePqxdhSessionFor_of_send hwf_st hsess hsp
                    exact pqDirInvFor_session_update_rk (g' := { g_s with session := s' }) hwf hdir hbo hparty hP hmy_eq hpr_eq
                      hpeer_valid hklr ht hreach_send
                      hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                      (fun h => by obtain ⟨_, ⟨_, hr⟩, _⟩ := h; rw [hcmd] at hr; cases hr)
  | recv peer =>
    have hcoins32 : c.coins.length = 32 := by rw [hcmd] at hcoins_len; exact hcoins_len
    rw [hcmd] at hguard; obtain ⟨hparty, hpeer_eq, hbun_eq, hrecv_guard⟩ := hguard
    obtain ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid, hwf_st, ⟨_, _, hklr⟩, hdeq_d⟩ := caller_ctx_of_pqDirInvFor hwf hdir hbnd hbo hparty
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have htwin_of : ∀ s : HwBytes, c.stdin = s → IsFsTwin (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st s rc) i := fun s hs =>
      isFsTwin_noExtra_rk hpeer_valid hklr hdeq_d hin (by rw [hcmd, hpeer_eq, hpr_eq]) (fun _ _ hc => by rw [hcmd] at hc; cases hc)
        hs (keyToBytes32_bytesToKey32 hcoins32).symm hbun_eq
    have hrej := fun {s : HwBytes} {c₁ : Nat} (hc₁ : c₁ ≠ 0)
        (h : OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st s rc).files)
          (filesOf i.files) (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr st s rc).files))
          (.exited code out files)) =>
      pqDirInvFor_after_reject_odeq hwf hdir hbo hparty hpeer_valid hklr hdeq_d hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hc₁ h
    unfold StdinBoundedKg at hsb; rw [hcmd] at hsb
    by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      have htwin := htwin_of (wireWhisper :: body) (by rwa [wireWhisper_eq_wireWhisperTag])
      have hodeq := hpost.recvWhisper ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files hwf_st (hsb.1 body hstdin) htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
      by_cases hcap : (wireWhisper :: body).length > stdinCapBytes
      · simp only [hcap, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
      · simp only [hcap, ↓reduceIte] at hodeq
        rcases hmod : pqRecvWhisperModelFor realPEParams ks.aliceAddr ks.bobAddr st body rc with _ | _ | ⟨st', pt⟩
        · rw [hmod] at hodeq; exact False.elim hodeq
        · rw [hmod] at hodeq; exact hrej (by omega) hodeq
        · rw [hmod] at hodeq; unfold pqRecvWhisperModelFor at hmod
          cases hsess : st.session with
          | none => rw [hsess] at hmod; cases hmod
          | some xg =>
            rcases xg with ⟨x, g_s⟩; rw [hsess] at hmod; dsimp only at hmod
            cases htry : SignalMessage.tryFrom protoSignalCodec body with
            | error _ => rw [htry] at hmod; cases hmod
            | ok msg =>
              rw [htry] at hmod; dsimp only at hmod; unfold pqxdhSessionDecryptModelFor at hmod
              cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
                  ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party) msg .whisper rc g_s.session with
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
                      dsimp only [pqxdhExpectedOutcomeFor, pqRecvInputsFor] at hodeq
                      have hreach_recv := reachablePqxdhSessionFor_of_recv hwf_st hsess htry hdec
                      exact pqDirInvFor_session_update_rk (g' := { g_s with session := s' }) hwf hdir hbo hparty hP hmy_eq hpr_eq
                        hpeer_valid hklr ht hreach_recv
                        hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq (fun h => h.2.2.1 (by rw [hstdin]; rfl))
    · have hnw_tag := head?_ne_of_not_cons hw
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      have hcb : c.party = ks.bob := hrecv_guard.elim (fun ⟨_, body', hwh, _⟩ => absurd ⟨body', hwh⟩ hw) (fun ⟨hb, _⟩ => hb)
      have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hcb (hbo h)
      have hB : PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob) := hcb ▸ hP
      by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have htwin := htwin_of _ hstdin
        by_cases hover : (wirePrekey :: body).length > stdinCapBytes
        · exact hrej (by omega) (hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files hwf_st (hstdin ▸ hlen_lt) hover htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel)
        · have hle_cap : (wirePrekey :: body).length ≤ stdinCapBytes := by omega
          cases hq : parsePreKey body with
          | none => exact hrej (by omega) (hpost.recvPrekeyReject ks.aliceAddr ks.bobAddr hwf.2.1 st body rc i code out files hwf_st hbody_lt hle_cap hq htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel)
          | some q =>
            by_cases hfm_ex : ∃ x g, st.session = some (x, g) ∧ PqFieldsMatch x g q
            · obtain ⟨x, g_s, hsess, hfm⟩ := hfm_ex
              have hodeq := hpost.recvPrekeyMatching ks.aliceAddr ks.bobAddr hwf.2.1 st x g_s body q rc i code out files hwf_st hsess hbody_lt hle_cap hq hfm htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
              unfold pqRecvMatchingFieldsModelFor at hodeq
              by_cases htrust : st.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true
              · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
                by_cases hrem : g_s.session.remoteIdentity = some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
                · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte] at hodeq
                  cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
                      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party) q.inner .preKey rc g_s.session with
                  | mk res s' =>
                    rw [hdec] at hodeq
                    cases res with
                    | error e => cases e with | panic => exact False.elim hodeq | _ => exact hrej (by omega) hodeq
                    | ok pt =>
                      obtain ⟨hcode0, hout_pt, hB'⟩ := Symbolic.Proofs.Keygen.SlotRecvProm.partyInvFor_of_promote_accept
                        hwf hB hsess (hcb ▸ hbnd) hbun_eq hcoins32 (hcb ▸ hin) hq htrust hdec hodeq
                      subst hcode0; subst hout_pt
                      have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
                        simpa [hsess] using records_of_partyInvFor hwf hB
                      have hdir_sess := dir_sessionPathOfPair_of_partyInvFor hwf hB; rw [hsess] at hdir_sess
                      have hnot_nm := (Symbolic.Proofs.Keygen.SlotRecvProm.not_preKeyNoMatchKg_of_pqFieldsMatch hstdin hq hrecB rfl ((hcb ▸ hbnd) _ _ hdir_sess) hfm).2
                      exact ⟨accepted, (Symbolic.Proofs.Keygen.SlotRecvProm.pqDirInvFor_of_promote_accept hwf hdir hcb hboF hnot_nm hB').1⟩
                · simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
              · simp only [Bool.eq_false_iff.mpr htrust, Bool.not_false, ↓reduceIte] at hodeq; exact hrej (by omega) hodeq
            · have hnofm : ∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q := fun x g hs hfm => hfm_ex ⟨x, g, hs, hfm⟩
              cases hpre : preKeyOfBody? body with
              | none => exact hrej (by omega) (hpost.recvPrekeyUntyped ks.aliceAddr ks.bobAddr hwf.2.1 st body q rc i code out files hwf_st hbody_lt hle_cap hq hpre hnofm htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel)
              | some m =>
                obtain ⟨q₁, hq₁, _, hminner, _, _, _, _, _, _, _⟩ := preKeyOfBody?_some_inv hpre
                cases Option.some.inj (hq.symm.trans hq₁)
                have hmlt : m.inner.length + 2048 < 2 ^ 32 := hminner ▸ hsb.2.2.1 q (hstdin ▸ (by rw [parsePreKeyWire_wirePrekey_cons]; exact hq))
                have hfresh_extract : ∀ (st' : PqParty) (pt : HwBytes),
                    pqRecvPrekeyModelFor defaultExtras realPEParams ks.aliceAddr ks.bobAddr { st with session := none } m rc = some (some (st', pt)) →
                    st'.party = st.party ∧ (∃ k' seen', st'.kyberLastResort = [(1#32, k', seen')]) ∧
                    (∀ f ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st,
                      ∃ g ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
                    ∃ accepted', ∀ d' : DirectorySnapshot,
                      DirReadEquiv d' (filesOf (encodeDirForAddrs realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
                      (∀ path, isPublicPath path = true → d' path = t.dirs ks.bob path) →
                      PartyInvFor interp realPEParams ks accepted' ks.bob st' d' := by
                  intro st' pt hmod; unfold pqRecvPrekeyModelFor at hmod
                  cases htry : SignalMessage.tryFrom protoSignalCodec m.inner with
                  | error _ => rw [htry] at hmod; cases hmod
                  | ok _ =>
                    rw [htry] at hmod; dsimp only at hmod
                    cases ht : ({ st with session := none } : PqParty).trusts ⟨⟨m.idPub⟩⟩
                    · simp [ht] at hmod
                    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
                      cases hpk_n : preKeysNamedBy { st with session := none } m with
                      | none => rw [hpk_n] at hmod; cases hmod
                      | some k_resp =>
                        rw [hpk_n] at hmod; dsimp only at hmod
                        cases hrp : recvPrekeyStateFor defaultExtras realPEParams ks.aliceAddr ks.bobAddr st.party st.me k_resp m rc with
                        | none => rw [hrp] at hmod; cases hmod
                        | some res_rp =>
                          cases res_rp with
                          | none => rw [hrp] at hmod; cases hmod
                          | some xgp =>
                            rcases xgp with ⟨x', g', pt'⟩; rw [hrp] at hmod; dsimp only at hmod
                            cases hmk : markKyberUsed { st with session := none } m with
                            | none => rw [hmk] at hmod; cases hmod
                            | some st1 =>
                              rw [hmk] at hmod; dsimp only at hmod; rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
                              have hspk1 : m.spkId = 1#32 := by
                                unfold preKeysNamedBy at hpk_n; have hsigB := hB.signed_eq
                                simp only [coinsOfParty, hwf.1.symm, ↓reduceIte] at hsigB
                                dsimp only at hpk_n; rw [hsigB] at hpk_n; simp only [List.lookup] at hpk_n
                                cases hbeq : (m.spkId == 1#32)
                                · rw [hbeq] at hpk_n; cases hpk_n
                                · exact beq_iff_eq.mp hbeq
                              have hg'_party : g'.party = st.party := by
                                unfold recvPrekeyStateFor at hrp; split at hrp
                                · cases hrp
                                · split at hrp
                                  · cases hrp
                                  · split at hrp
                                    · cases hrp
                                    · dsimp only at hrp; split at hrp
                                      · simp only [Option.some.injEq, Prod.mk.injEq] at hrp; rw [← hrp.2.1]
                                      · cases hrp
                                      · cases hrp
                              have hmk_st : ∃ st1_0, markKyberUsed st m = some st1_0 ∧
                                  { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } =
                                  { removeOpk st1_0 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } := by
                                unfold markKyberUsed at hmk ⊢; dsimp only at hmk ⊢
                                rcases hlu : List.lookup m.kpkId st.kyberOneTime with _ | (_ | _)
                                · (simp only [hlu] at hmk ⊢; cases hlu2 : List.lookup m.kpkId st.kyberLastResort with
                                    | none => rw [hlu2] at hmk; cases hmk
                                    | some _ => rw [hlu2] at hmk; dsimp only at hmk ⊢; split_ifs at hmk ⊢; simp only [Option.some.injEq] at hmk; subst hmk; exact ⟨_, rfl, by unfold removeOpk; cases m.opkId <;> rfl⟩)
                                · (simp only [hlu] at hmk ⊢; cases hlu2 : List.lookup m.kpkId st.kyberLastResort with
                                    | none => rw [hlu2] at hmk; cases hmk
                                    | some _ => rw [hlu2] at hmk; dsimp only at hmk ⊢; split_ifs at hmk ⊢; simp only [Option.some.injEq] at hmk; subst hmk; exact ⟨_, rfl, by unfold removeOpk; cases m.opkId <;> rfl⟩)
                                · rw [hlu] at hmk; simp only [Option.some.injEq] at hmk; subst hmk; exact ⟨_, rfl, by unfold removeOpk; cases m.opkId <;> rfl⟩
                              obtain ⟨st1_0, hmk0, hst_eq⟩ := hmk_st
                              have hprops := markKyberUsed_removeOpk_partyInvFor hwf hB hspk1 ht hmk0 (.recvPrekey _ _ _ _ _ _ _ _ _ hrp) hg'_party
                              rw [hst_eq]; exact ⟨hprops.1, ⟨_, hprops.2.1⟩, hprops.2.2.2.1, _, hprops.2.2.2.2.2.2⟩
                cases hsess : st.session with
                | none =>
                  have hodeq := hpost.recvPrekeyParsed ks.aliceAddr ks.bobAddr hwf.2.1 defaultExtras st body m rc i code out files hwf_st hbody_lt hle_cap hpre hmlt (fun _ _ hs => by rw [hsess] at hs; cases hs) htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
                  have hst_none_eq : ({ st with session := none } : PqParty) = st := by cases st; dsimp only at hsess ⊢; rw [hsess]
                  rcases hmod : pqRecvPrekeyModelFor defaultExtras realPEParams ks.aliceAddr ks.bobAddr st m rc with _ | _ | ⟨st', pt⟩
                  · rw [hmod] at hodeq; exact False.elim hodeq
                  · rw [hmod] at hodeq; exact hrej (by omega) hodeq
                  · rw [hmod] at hodeq; dsimp only [pqxdhExpectedOutcomeFor, pqRecvInputsFor] at hodeq
                    obtain ⟨hp', ⟨_, _, hklr'⟩, hpaths', accepted', hmkB⟩ := hfresh_extract st' pt (by rwa [hst_none_eq])
                    obtain ⟨_, _, hdeq_ok, hpub_ok⟩ := scrubDir_after_ok realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hp' hklr' hpaths' hin hreg_nil hhead_nil (hbun_eq ▸ hreg_nil) (hbun_eq ▸ hhead_nil) hodeq
                    have hB' := hmkB _ (by simpa only [hp', hmy_eq, hpr_eq, hcb] using hdeq_ok) (hcb ▸ hpub_ok)
                    have hrec_none : t.records ks ks.bob = none := by have hr := records_of_partyInvFor hwf hB; rwa [hsess] at hr
                    exact ⟨accepted', pqDirInvFor_update_party hwf hdir hbo hparty (by unfold CliTurnKg.after; simp [not_preKeyNoMatchKg_of_records_none hrec_none]) (hcb.symm ▸ hB') (fun hca => absurd (hca.symm.trans hcb) hwf.1)⟩
                | some xg =>
                  rcases xg with ⟨x, g_s⟩
                  have hnomatch : ¬ PqSessionMatches x g_s m := fun hsm => hnofm x g_s hsess ((pqFieldsMatch_iff_pqSessionMatches x g_s hq hpre).mpr hsm)
                  obtain ⟨o₁, hmo₁, _, hodeq⟩ := hpost.recvPrekeyParsedNoMatch ks.aliceAddr ks.bobAddr hwf.2.1 defaultExtras st x g_s body m rc i code out files hwf_st hsess hbody_lt hle_cap hpre hmlt hnomatch htwin.1 htwin.2.1 htwin.2.2.1 htwin.2.2.2 hrel
                  rcases hmod : pqRecvPrekeyModelFor defaultExtras realPEParams ks.aliceAddr ks.bobAddr { st with session := none } m rc with _ | _ | ⟨st', pt⟩
                  · unfold OutcomeMatchesModelExceptPathFor at hmo₁; rw [hmod] at hmo₁; rw [hmo₁] at hodeq; exact False.elim hodeq
                  · unfold OutcomeMatchesModelExceptPathFor at hmo₁; rw [hmod] at hmo₁; rw [hmo₁] at hodeq; exact hrej (by omega) hodeq
                  · unfold OutcomeMatchesModelExceptPathFor at hmo₁; rw [hmod] at hmo₁
                    obtain ⟨hp', ⟨_, _, hklr'⟩, hpaths', accepted', hmkB⟩ := hfresh_extract st' pt hmod
                    obtain ⟨hcode0, _, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ := scrubDir_after_nomatch_ok realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hp' hklr' hpaths' hin hbun_eq hmo₁ hodeq
                    have hB_d₀ := hmkB d₀ (by simpa only [hp', hmy_eq, hpr_eq, hcb] using hdeq_d₀) (hcb ▸ hpub_d₀)
                    have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by simpa [hsess] using records_of_partyInvFor hwf hB
                    have hnm_kg : PreKeyNoMatchKg ks t c := ⟨hcb, ⟨peer, hcmd⟩, hnw_tag, _, hrecB, hstdin ▸ not_eligible_of_not_pqFieldsMatch hwf_st hsess hq hpre hnomatch⟩
                    have hbo_t : (t.after ks c code out files).bobOff = true := by unfold CliTurnKg.after; simp [hcode0, hnm_kg]
                    have hsp_eq : sessionFile (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) = sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := by
                      unfold sessionPathOfPair; rw [hpr_eq, hcb]
                    refine ⟨accepted', ?_, ⟨st', ?_⟩, fun q hqa hqb => by simpa [CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩
                    · obtain ⟨stA, hA⟩ := hdir.1
                      exact ⟨stA, by simpa [CliTurnKg.after, hcb, hwf.1] using partyInvFor_alice_accepted_mono hwf hA⟩
                    · unfold PqBobInvFor; rw [hbo_t]; simp only [↓reduceIte, CliTurnKg.after, hcb]
                      exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by rwa [hsp_eq])⟩
      · have hodeq := hpost.recvOther ks.aliceAddr ks.bobAddr hwf.2.1 st c.stdin rc i code out files hwf_st hlen_lt
          (by rwa [wireWhisper_eq_wireWhisperTag]) (head?_ne_of_not_cons hpk) (htwin_of c.stdin rfl).1 (htwin_of c.stdin rfl).2.1 (htwin_of c.stdin rfl).2.2.1 (htwin_of c.stdin rfl).2.2.2 hrel
        split_ifs at hodeq <;> exact hrej (by omega) hodeq

private theorem reachable_pqDirInvFor {elf : Arm64.Process.ElfImage} (hext : CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} (hextC : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) (kb : KeygenBoot (elfRelKg elf) ks)
    {t : CliTurnKg} (hreach : CliReachableKeygen (elfRelKg elf) ks kb.rawDirB (CliTurnKg.init kb.initDirs) t) :
    ∃ accepted, PqDirInvFor interp realPEParams ks t accepted := by
  induction hreach with
  | init => exact ⟨[], (pqDirInvFor_of_boot (keygenRunMatchesModel_of_extendedCorrect hext) interp hextC hmatch ks hwf kb).1⟩
  | clear p _ ih => obtain ⟨accepted, hdir⟩ := ih; exact ⟨accepted, pqDirInvFor_clear hwf p hdir⟩
  | step _ hval hin hrel ih => obtain ⟨accepted, hdir⟩ := ih; exact pqDirInvFor_step_rk hext hwf kb hdir hval hin hrel

private theorem cliElfProgressKeygen_of_extendedCorrect {elf : Arm64.Process.ElfImage}
    (hext : CliExtendedElfCorrect elf) : CliElfProgressKeygen elf :=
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
  refine ⟨real_prims_admissible_kg_proof, elf, hparse, cliElfProgressKeygen_of_extendedCorrect hextElf, ?_⟩
  intro interp hextC hmatch ks hwf kb; dsimp only; intro evs htr hinv
  have hslots : Symbolic.Proofs.Keygen.MilestoneN0.CliKeygenSlotContracts interp ks kb :=
    { init := fun hstep hvc hcmd hin hrun => Symbolic.Proofs.Keygen.SlotInit.stepInvKg_alice_init hwf hextC hmatch hmod hpost hstep hvc hcmd hin hrun
      send := fun hstep hvc hcmd hin hrun => Symbolic.Proofs.Keygen.SlotSend.send_step_explained hextC hmatch hwf hpost hstep hvc hcmd hin hrun
      recvWhisper := fun hstep hvc hcmd hstdin hin hrun => Symbolic.Proofs.Keygen.SlotRecvWTop.recv_whisper_step_explained hextC hmatch hwf hpost hstep hvc hcmd hstdin hin hrun
      recvPrekeyProm := fun hstep hvc hbob hcmd hstdin hin hrun hB hsess hq hmatch_q => Symbolic.Proofs.Keygen.SlotRecvProm.recv_prekey_prom_step_explained hextC hmatch hpost hwf hstep hvc hbob hcmd hstdin hin hrun hB hsess hq hmatch_q
      recvPrekeyNoMatch := fun hstep hvc hbob hcmd hnw hnomatch hin hrun => Symbolic.Proofs.Keygen.SlotRecvNo.recv_prekey_no_step_explained hextC hmatch hpost hwf hstep hvc hbob hcmd hnw hnomatch hin hrun }
  exact Symbolic.Proofs.Keygen.MilestoneN0.comp_refines_cli_keygen_of_slots hmod interp hextC hmatch ks hwf kb hslots evs htr hinv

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
