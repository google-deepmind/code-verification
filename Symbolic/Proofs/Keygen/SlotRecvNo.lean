/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.SignalSession.CliProcess
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Keygen.RecvPrekeyN
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CHistStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvFreshLinkSincePure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedFreshPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyNoNewPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewContract
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewDecrypt
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewInv
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewParams
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewWire
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBinPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptBobHistPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecCanonPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelInvPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecRelT1PureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieNormPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.RoleSnapshots
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

/-!
# Shared Direct-`ExplainsKeygen` Bob Non-Whisper Pre-Key `recv` Slot (`SlotRecvNo`)

Proves the Slot 5 non-whisper Bob pre-key `recv` preservation wrapper
(`recv_prekey_no_step_explained`) over `SlotEnv` + `RecvPrekeyN` for arbitrary
`0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`:

1. Address-parametric `DirReadEquiv` / `FsReadEquiv` / `OutcomeDirReadEquiv` / `scrubDir`
   bridges between `encodeDirFor`, `encodeDirForAddrs`, `pqRecvInputsFor`, and `InputsForKg`,
   plus `PreKeyNoMatchKg` extraction from `¬ PqFieldsMatch`.
2. Post-accept record invariants (`COoo`, `BobRecordKyberNoneKg`, `SteadyRecordCanonKg`,
   archived no-match `RecordRec` coupling) via `syntheticSetupKg`.
3. Trace-level `BobStartOk` preservation of all `StepInvAtKg` components (`RoleSnapshotsKg`,
   `TRNsBoundKg`, `BobRecordBaseKeyInSessionKg`, `CHistKg`, `TrRecordStateInvKg`, `PreKeyTrackKg`).
4. Full Slot-5 assembly (`recv_prekey_no_step_explained`) covering `recvOther`,
   `recvOverStdinCap`, `recvPrekeyReject`, `recvPrekeyUntyped`, `recvPrekeyParsed`, and
   `recvPrekeyParsedNoMatch`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvNo

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Arm64.Process (ProcessInputs initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState IdentityKey SessionState SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives djbKey
  encodeRecordUnderExtras pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.E2E.Record (lenField)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqKyberKey
  PqParty PqSessionMatches addressFile baseKeysBytes baseKeysFile bundleDir cliProcessInputs
  coinsFile filesOf identityFile identityKeyPairFile isBaseKeysPath isPublicPath kyberRecordBytes
  lastResortKyberPreKeyFile observe oneTimeKyberPreKeyFile oneTimePreKeyFile partyDirs realPEParams
  registrationIdFile sessionFile signedPreKeyFile stdioPaths stdinCapBytes
)
open DY (ExecTrace Participant Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step ecKey gamma parsePreKey parsePreKeyWire
  randTerm sessionBaseKeys
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair noMatchRecordBytes peerOfPair
  preKeyOfBody? sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  pqFieldsMatch_iff_pqSessionMatches preKeyOfBody?_some_inv
)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliCallKg CliEventKg CliTurnKg ExplainsKeygen FilesVisibleKg InputsForKg KeygenBoot
  KeygenSetup KeygenSetupWF PreKeyNoMatchKg ValidCallKeygen realOpaqueSem runEventOfKg
  samePath scrubDir
)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Rust (EligibleForSessionPromotion RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState isCurrentSnapshot)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor
  ValidAddressPair addrOfParty encodeDirFor pqInputsFor pqRecvInputsFor pqRecvPrekeyModelFor
  pqxdhExpectedOutcomeFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  dirReadEquiv_refl dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs
  encodeDirForAddrs_norm_nodup isPublicPath_false_of_head_ne normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne validCliAddress_of_peerOfPair
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList baseKeysFile_norm_ne_lr cliTextBytes_eq_signalTextBytes
  encodeRecordX_eq_encodeRecord_pqSession filesOf_append_of_regular
  filesOf_eq_none_of_forall_ne filesOf_eq_optFold filesOf_eq_some_of_mem_nodup
  head_norm_dir_nat_suf mem_of_filesOf_eq_some normalizePath_dir_nat_suf pqSession
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt regularFile_root regularFile_two
  sessionToRecordRecPending topFileDirs
)
open Symbolic.Swarm.CREF.TR (normPending normPendingS recordBytes_injective)

/-! ## 1. Address-Parametric `DirReadEquiv`, `FsReadEquiv`, `OutcomeDirReadEquiv`, and `scrubDir` Bridges -/

private def dirsFold_rn (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) a

private def filesFold_rn (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private theorem dirsFold_rn_cons (d : String) (ds : List String) (a : Arm64.FsState) :
    dirsFold_rn (d :: ds) a =
      dirsFold_rn ds ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a) := rfl

private theorem filesFold_rn_cons (p : String) (bs : HwBytes) (fs : List (String × HwBytes))
    (a : Arm64.FsState) :
    filesFold_rn ((p, bs) :: fs) a =
      filesFold_rn fs ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))) := rfl

private theorem initFsState_cliProcessInputs_files_rn (inp : Inputs) (p : String) :
    (initFsState (cliProcessInputs inp)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold_rn inp.files (dirsFold_rn inp.dirs {})).entries (Arm64.normalizePath p) := rfl

private theorem dropLast_map_rn {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (by simp : y :: rest ≠ [])]
    rw [List.dropLast_cons_of_ne_nil (by simp : (f y :: List.map f rest) ≠ [])]
    exact congrArg (f x :: ·) (dropLast_map_rn f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_props_rn : ∀ (np q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes np).dropLast → q ≠ [] ∧ q <+: np ∧ q.length < np.length
  | [], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | [_], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | s :: t :: rest, q, h => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes at h
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_rn] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q', hq', rfl⟩
    · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
    · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_rn (t :: rest) q' hq'
      rcases hpre with ⟨suf, hsuf⟩
      exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp only [List.length_cons] at hlt ⊢; omega⟩

private theorem mem_nonEmptyPrefixes_dropLast_of_prefix_rn : ∀ (np q : Arm64.FsPath),
    q ≠ [] → q <+: np → q.length < np.length →
    q ∈ (Arm64.FsPath.nonEmptyPrefixes np).dropLast
  | [], _, _, _, hlt => by simp at hlt
  | [_], q, hq, _, hlt => by
    rcases q with _ | ⟨_, _⟩
    · exact absurd rfl hq
    · simp at hlt
  | s :: t :: rest, q, hq, hpre, hlt => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_rn]
    simp only [List.mem_cons, List.mem_map]
    rcases q with _ | ⟨x, xs⟩
    · exact absurd rfl hq
    · rcases hpre with ⟨suf, hsuf⟩
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, hsuf'⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        refine Or.inr ⟨y :: ys, mem_nonEmptyPrefixes_dropLast_of_prefix_rn (t :: rest) (y :: ys)
          (by simp) ⟨suf, hsuf'⟩ (by simp at hlt ⊢; omega), rfl⟩

private theorem setEntry_dir_foldl_eq_rn (prefs : List Arm64.FsPath) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries q =
      if q ∈ prefs then some .dir else a.entries q := by
  induction prefs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases hxs : q ∈ xs
    · simp [hxs]
    · by_cases hqx : q = x
      · subst hqx; simp [hxs, Arm64.FsState.setEntry]
      · simp [hxs, hqx, Arm64.FsState.setEntry]

private theorem filesFold_rn_step_entries (p : String) (bs : HwBytes) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))).entries q =
      if q = Arm64.normalizePath p then some (.file bs)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast then some .dir
      else a.entries q := by
  unfold Arm64.FsState.setFile
  by_cases hq : q = Arm64.normalizePath p
  · subst hq; simp [Arm64.FsState.setEntry]
  · have hne : (q == Arm64.normalizePath p) = false := beq_false_of_ne hq
    simp only [hq, ↓reduceIte, Arm64.FsState.setEntry, hne, Bool.false_eq_true]
    exact setEntry_dir_foldl_eq_rn _ a q

private theorem empty_fs_entries_ne_nil_rn (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = none
  have : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr hq
  simp [this]

private theorem filesFold_rn_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold_rn files a).entries q =
        match (filesFold_rn files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil =>
    intro a; simp only [filesFold_rn, List.foldl_nil, empty_fs_entries_ne_nil_rn q hq]
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    intro a
    rw [filesFold_rn_cons, filesFold_rn_cons]
    have ih1 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs)))
    have ih0 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ({} : Arm64.FsState)).setFile p (some (.file bs)))
    rw [ih1, ih0]
    cases (filesFold_rn rest {}).entries q with
    | some e => rfl
    | none =>
      rw [filesFold_rn_step_entries, filesFold_rn_step_entries, empty_fs_entries_ne_nil_rn q hq]
      split_ifs <;> rfl

private theorem filesFold_rn_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_rn files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir →
      (filesFold_rn l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l
    induction l with
    | nil => intro a ha h; exact absurd h ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha h
      rw [filesFold_rn_cons] at h
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      by_cases hstep : step.entries q = some .dir
      · rw [filesFold_rn_step_entries] at hstep
        split_ifs at hstep with h1 h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props_rn (Arm64.normalizePath p) q h2
          exact ⟨(p, bs), List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih step hstep h
        exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil_rn q hq]; simp) hdir

private theorem filesFold_rn_maximal_is_file (files : List (String × HwBytes))
    {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold_rn files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold_rn l a).entries q = some (.file bs) := by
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
      rw [filesFold_rn_cons]
      have hnp : q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast :=
        hno (p, bs) (List.mem_cons_self ..)
      have hno_rest : ∀ g ∈ rest,
          q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
        fun g hg => hno g (List.mem_cons_of_mem _ hg)
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      have hstep_e : step.entries q =
          if q = Arm64.normalizePath p then some (.file bs) else a.entries q := by
        rw [filesFold_rn_step_entries]; simp [hnp]
      by_cases hqp : q = Arm64.normalizePath p
      · exact ih step (Or.inl ⟨bs, by rw [hstep_e]; simp [hqp]⟩) hno_rest
      · apply ih step _ hno_rest
        rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hstep_e]; simp [hqp, hbs0]⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact absurd hfq.symm hqp
          · exact Or.inr ⟨f, hf', hfq⟩
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_filesOf_below_of_entries_dir_rn {files : List (String × HwBytes)}
    (hvis : FilesVisibleKg files) {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_rn files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      filesOf files p' = some bs := by
  obtain ⟨f0, hf0, hpre0, hlt0⟩ := filesFold_rn_dir_exists_strict_ext files hq hdir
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
    obtain ⟨_, hpg, hltg⟩ := nonEmptyPrefixes_dropLast_props_rn (Arm64.normalizePath g.1) _ hdrop
    have hle := hfm_max g hg (List.IsPrefix.trans hfm_pre hpg)
    omega
  obtain ⟨bs, hbs⟩ := filesFold_rn_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne : (Arm64.normalizePath fm.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr hfm_vis.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (match (filesFold_rn files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

private theorem dirsFold_partyDirs_entries_rn (q : Arm64.FsPath) :
    (dirsFold_rn partyDirs {}).entries q =
      if q = [] ∨ q ∈ partyDirs.map Arm64.normalizePath then some .dir else none := by
  have hp : ∀ d ∈ partyDirs,
      ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
        pref ∈ partyDirs.map Arm64.normalizePath := by decide
  have hmem_self : ∀ d ∈ partyDirs,
      Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) := by decide
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold_rn ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds
    induction ds with
    | nil => intro a; simp [dirsFold_rn]
    | cons d ds ih =>
      intro a
      rw [dirsFold_rn_cons, ih, setEntry_dir_foldl_eq_rn]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)
        · simp [h1, h0]
        · simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ partyDirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ partyDirs.map Arm64.normalizePath := by
    constructor
    · rintro ⟨d, hd, hq'⟩; exact hp d hd q hq'
    · intro hq'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'
      exact ⟨d, hd, hmem_self d hd⟩
  by_cases hm : q ∈ partyDirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · have hnm : ¬ ∃ d ∈ partyDirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) :=
      fun h => hm (hiff.mp h)
    simp only [hnm, hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = if q = [] then some .dir else none
    cases q <;> rfl

private theorem topFileDirs_ne_bundle_in_partyDirs_rn {d : String}
    (hd : d ∈ topFileDirs) (hnb : d ≠ "bundle") :
    [d] ∈ partyDirs.map Arm64.normalizePath := by
  simp only [topFileDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd rfl hnb

private theorem filesFold_rn_ref_entries_not_dir_outside_partyDirs {files : List (String × HwBytes)}
    (hreg : RegularFileList files)
    (hnob : ∀ f ∈ files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    {q : Arm64.FsPath} (hq : q ≠ []) (hnd : q ∉ partyDirs.map Arm64.normalizePath) :
    (filesFold_rn files {}).entries q ≠ some .dir := by
  intro hdir
  obtain ⟨f, hf, hpre, hlt⟩ := filesFold_rn_dir_exists_strict_ext files hq hdir
  have hdl := mem_nonEmptyPrefixes_dropLast_of_prefix_rn (Arm64.normalizePath f.1) q hq hpre hlt
  obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hdl
  have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hdl (by rw [heq])
  exact hnd (topFileDirs_ne_bundle_in_partyDirs_rn hd hnb)

private theorem isBaseKeysPath_normalize_eq_rn {p : String} (h : isBaseKeysPath p) :
    ∃ id : BitVec 32, Arm64.normalizePath p =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  rcases h with ⟨id, heq⟩
  refine ⟨id, heq.trans ?_⟩
  unfold baseKeysFile
  exact normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
    (by decide) (by decide) (by decide) (by decide)

private theorem filesOf_eq_fileOfEntry_filesFold_rn (files : List (String × HwBytes)) (p : String)
    (hstd : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    filesOf files p =
      match (filesFold_rn files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs | _ => none := by
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hemp : (Arm64.normalizePath p).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesFold_rn_not_file_of_forall_ne (files : List (String × HwBytes))
    (q : Arm64.FsPath) (hne : ∀ f ∈ files, Arm64.normalizePath f.1 ≠ q) (bs0 : HwBytes) :
    (filesFold_rn files {}).entries q ≠ some (.file bs0) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      a.entries q ≠ some (.file bs0) →
      (filesFold_rn l a).entries q ≠ some (.file bs0) := by
    intro l
    induction l with
    | nil => intro a _ ha; exact ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a hl ha
      rw [filesFold_rn_cons]
      apply ih _ (fun f hf => hl f (List.mem_cons_of_mem _ hf))
      rw [filesFold_rn_step_entries]
      have hqp : q ≠ Arm64.normalizePath p := Ne.symm (hl (p, bs) (List.mem_cons_self ..))
      simp only [hqp, ↓reduceIte]
      split_ifs <;> [simp; exact ha]
  apply hgen files {} hne
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

private theorem fsReadEquiv_of_dirReadEquiv_partyDirs_rn {ref i : Inputs}
    (href_dirs : ref.dirs = partyDirs) (hi_dirs : i.dirs = partyDirs)
    (hreg : RegularFileList ref.files)
    (hnob : ∀ f ∈ ref.files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    (hvis : FilesVisibleKg i.files)
    (hdeq : DirReadEquiv (filesOf ref.files) (filesOf i.files)) :
    FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) := by
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ partyDirs.map Arm64.normalizePath →
      q.head? ≠ some "public" →
      (filesFold_rn i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir_rn hvis hq hdir
    have hnpub' : isPublicPath p' = false := by
      unfold isPublicPath
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨suf, hsuf⟩
        rw [← hsuf]
        have hq0 : q0 ≠ "public" := fun h => hnpub (by simp [h])
        simp [hq0]
    have hnbk' : ¬ isBaseKeysPath p' := by
      intro hbk
      obtain ⟨id, hnp⟩ := isBaseKeysPath_normalize_eq_rn hbk
      rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases qs with _ | ⟨q1, qs'⟩
        · rcases hpre' with ⟨suf, hsuf⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          have hq0 : q0 = "last-resort-kyber-pre-keys" := hsuf.1
          subst hq0; exact hnd (by decide)
        · simp at hlt'
    have hfo_ref : filesOf ref.files p' = some bs' := by
      rw [hdeq.1 p' hnpub' hnbk']; exact hfo_i
    obtain ⟨f, hf, hfp, _⟩ := mem_of_filesOf_eq_some hreg hfo_ref
    have hq_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [hfp]
      exact mem_nonEmptyPrefixes_dropLast_of_prefix_rn (Arm64.normalizePath p') q hq hpre' hlt'
    obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hq_dl
    have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hq_dl (by rw [heq])
    exact hnd (topFileDirs_ne_bundle_in_partyDirs_rn hd hnb)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files_rn, initFsState_cliProcessInputs_files_rn,
        href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [filesFold_rn_entries_vs_empty ref.files (Arm64.normalizePath p) hne,
          filesFold_rn_entries_vs_empty i.files (Arm64.normalizePath p) hne]
      have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
        unfold isPublicPath at hnpub
        cases hnp : Arm64.normalizePath p with
        | nil => simp
        | cons x xs =>
          rw [hnp] at hnpub
          simp only [List.head?_cons]
          intro hx; injection hx with hx'; subst hx'; simp at hnpub
      by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
      · have hnotdir_party : Arm64.normalizePath p ∉ partyDirs.map Arm64.normalizePath := by
          intro hpd
          have : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q ∉ partyDirs.map Arm64.normalizePath := by
            decide
          exact this _ hstd hpd
        have hnone_ref : (filesFold_rn ref.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_rn ref.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (filesFold_rn_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnotdir_party)
            | file bs =>
              exact absurd h (filesFold_rn_not_file_of_forall_ne ref.files _
                (fun f hf he => (hreg f hf).2.1 (he ▸ hstd)) bs)
        have hnone_i : (filesFold_rn i.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_rn i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (hno_extra_dir_i _ hne hnotdir_party hnpub_hd)
            | file bs =>
              exact absurd h (filesFold_rn_not_file_of_forall_ne i.files _
                (fun f hf he => (hvis f hf).2.1 (he ▸ hstd)) bs)
        rw [hnone_ref, hnone_i]
      · have hfo_eq : filesOf ref.files p = filesOf i.files p := hdeq.1 p hnpub hnbk
        rw [filesOf_eq_fileOfEntry_filesFold_rn ref.files p hstd hne,
            filesOf_eq_fileOfEntry_filesFold_rn i.files p hstd hne] at hfo_eq
        cases href_e : (filesFold_rn ref.files {}).entries (Arm64.normalizePath p) with
        | some e1 =>
          cases e1 with
          | file bs1 =>
            rw [href_e] at hfo_eq
            cases hi_e : (filesFold_rn i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hi_e] at hfo_eq; cases hfo_eq
            | some e2 =>
              cases e2 with
              | dir => rw [hi_e] at hfo_eq; cases hfo_eq
              | file bs2 => rw [hi_e] at hfo_eq; injection hfo_eq with hbs; subst hbs; rfl
          | dir =>
            rw [href_e] at hfo_eq
            have hpd : Arm64.normalizePath p ∈ partyDirs.map Arm64.normalizePath := by
              by_contra hnd
              exact filesFold_rn_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd href_e
            cases hi_e : (filesFold_rn i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [dirsFold_partyDirs_entries_rn]; simp [hpd]
            | some e2 =>
              cases e2 with
              | dir => rfl
              | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
        | none =>
          rw [href_e] at hfo_eq
          cases hi_e : (filesFold_rn i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e2 =>
            cases e2 with
            | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
            | dir =>
              have hpd : Arm64.normalizePath p ∈ partyDirs.map Arm64.normalizePath := by
                by_contra hnd; exact hno_extra_dir_i _ hne hnd hnpub_hd hi_e
              rw [dirsFold_partyDirs_entries_rn]; simp [hpd]
  · intro id
    have hbk_norm : Arm64.normalizePath (baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      unfold baseKeysFile
      exact normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys")
        id.toNat (by decide) (by decide) (by decide) (by decide)
    have hne : Arm64.normalizePath (baseKeysFile id) ≠ [] := by rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (baseKeysFile id) ∉ partyDirs.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ partyDirs.map Arm64.normalizePath,
          q.length = 1 ∨ q.head? = some "public" := by decide
      rcases this _ hm with h1 | h2 <;> simp at *
    have hnpub_hd : (Arm64.normalizePath (baseKeysFile id)).head? ≠ some "public" := by
      rw [hbk_norm]; simp
    have hstd : Arm64.normalizePath (baseKeysFile id) ∉ stdioPaths.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
      have h1 := this _ hm; simp at h1
    rw [initFsState_cliProcessInputs_files_rn, initFsState_cliProcessInputs_files_rn,
        href_dirs, hi_dirs]
    have hemp : (Arm64.normalizePath (baseKeysFile id)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hne
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_rn_entries_vs_empty ref.files _ hne,
        filesFold_rn_entries_vs_empty i.files _ hne,
        dirsFold_partyDirs_entries_rn]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold_rn ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold_rn i.files _ hstd hne] at hget
    cases href_e : (filesFold_rn ref.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
    | none =>
      rw [href_e] at hget
      cases hi_e : (filesFold_rn i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
      | none => exact Or.inl rfl
      | some e2 =>
        cases e2 with
        | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
        | file bs2 =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inl rfl, Or.inr (by rw [← hget])⟩
    | some e1 =>
      cases e1 with
      | dir => exact absurd href_e (filesFold_rn_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd)
      | file bs1 =>
        rw [href_e] at hget
        cases hi_e : (filesFold_rn i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
        | none =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inr (by rw [hget]), Or.inl rfl⟩
        | some e2 =>
          cases e2 with
          | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
          | file bs2 =>
            rw [hi_e] at hget; dsimp only [Option.getD] at hget
            exact Or.inl (by rw [hget])

private theorem regularFileList_encodeDirFor_and_no_bundle_rn (W : PEParams) (aA aB : Address)
    (st : PqParty) (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) :
    RegularFileList (encodeDirFor W aA aB st) ∧
    ∀ f ∈ encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  have hcheck : ∀ f ∈ encodeDirFor W aA aB st,
      (Arm64.normalizePath f.1 ≠ [] ∧
       Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
       (∀ d ∈ topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
       ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
         ∃ d ∈ topFileDirs, pref = [d]) ∧
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
    intro f hf
    unfold encodeDirFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · exact ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), by dsimp only; decide⟩
    · exact ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), by dsimp only; decide⟩
    · exact ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), by dsimp only; decide⟩
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some k =>
        simp only [hp, List.mem_singleton] at h; subst h
        have hnp := normalizePath_identityFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
    · cases hs : st.session with
      | none => simp [hs] at h
      | some xg =>
        simp only [hs, List.mem_singleton] at h; subst h
        have hnp := normalizePath_sessionFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
        simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
        simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
      · have hnp : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        dsimp only at hpr; rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; rw [hpr]; decide
  exact ⟨fun f hf => (hcheck f hf).1, fun f hf => (hcheck f hf).2⟩

private theorem regularFileList_coins_and_no_bundle_rn (coins : HwBytes) :
    RegularFileList [(coinsFile, coins)] ∧
    ∀ f ∈ [(coinsFile, coins)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide), fun f hf => ?_⟩
  rw [List.mem_singleton.mp hf]; dsimp only; decide

private theorem regularFileList_encodeDirForAddrs_rn (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _
      (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some k =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some xg =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
        (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        have hnp : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)

private def encodeDirPrefixFor_rn (W : PEParams) (aA aB : Address) (st : PqParty) :
    List (String × List (BitVec 8)) :=
  let myAddr := addrOfParty aA aB st.party
  let peerAddr := addrOfParty aA aB st.party.other
  [(addressFile, CryptoVerification.SignalSession.textBytes myAddr.text),
   (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (CryptoVerification.E2E.keyPairOf W.C st.me.idPriv).publicKey.bytes,
        st.me.idPriv.toList⟩),
   (registrationIdFile, CryptoVerification.SignalSession.le32 st.me.regId)] ++
  (match st.peerId with
   | some k => [(identityFile peerAddr.name, k.serialize)]
   | none => []) ++
  (match st.session with
   | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
   | none => []) ++
  st.signed.map (fun (i, k) =>
    (signedPreKeyFile i, CryptoVerification.SignalSession.signedRecordBytes W.C i k)) ++
  st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with
      | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes W.C i sk | none => [])) ++
  st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => []))

private theorem encodeDirFor_eq_prefix_single_lr_rn (W : PEParams) (aA aB : Address) (st : PqParty)
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    encodeDirFor W aA aB st =
      encodeDirPrefixFor_rn W aA aB st ++
        [(lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 k),
         (baseKeysFile 1#32, baseKeysBytes seen)] := by
  unfold encodeDirFor encodeDirPrefixFor_rn
  dsimp only
  rw [hklr]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]
  rfl

private theorem encodeDirForAddrs_eq_prefix_single_lr_rn (W : PEParams) (aA aB : Address)
    (st : PqParty) {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st =
      encodeDirPrefixFor_rn W aA aB st ++
        ((lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 k) ::
          if seen.isEmpty then [] else [(baseKeysFile 1#32, baseKeysBytes seen)]) := by
  unfold encodeDirForAddrs encodeDirPrefixFor_rn
  dsimp only
  rw [hklr, cliTextBytes_eq_signalTextBytes]; simp only [List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]; rfl

private theorem optFold_prefix_baseKeys_none_rn (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (idx : BitVec 32) :
    (encodeDirPrefixFor_rn W aA aB st).foldl
      (fun acc f =>
        if Arm64.normalizePath (baseKeysFile idx) == Arm64.normalizePath f.1
        then some f.2 else acc) (none : Option (List (BitVec 8))) = none := by
  have hbk_hd : (Arm64.normalizePath (baseKeysFile idx)).head? =
      some "last-resort-kyber-pre-keys" := by
    simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
      ".base-keys" idx.toNat (by decide) (by decide) (by decide) (by decide)
  have hall : ∀ f ∈ encodeDirPrefixFor_rn W aA aB st,
      (Arm64.normalizePath (baseKeysFile idx) == Arm64.normalizePath f.1) = false := by
    intro f hf
    apply beq_false_of_ne; intro heq
    have hhd := congrArg List.head? heq
    rw [hbk_hd] at hhd
    unfold encodeDirPrefixFor_rn at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | ⟨⟨j, _⟩, _, rfl⟩ | ⟨⟨j, _⟩, _, rfl⟩ | ⟨⟨j, _⟩, _, rfl⟩
    · dsimp only at hhd; exact absurd hhd (by decide)
    · dsimp only at hhd; exact absurd hhd (by decide)
    · dsimp only at hhd; exact absurd hhd (by decide)
    · cases hp : st.peerId <;> simp [hp] at h; subst h
      dsimp only at hhd; rw [normalizePath_identityFile_of_valid hpeer] at hhd
      simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
    · cases hs : st.session <;> simp [hs] at h; subst h
      dsimp only at hhd; rw [normalizePath_sessionFile_of_valid hpeer] at hhd
      simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
    · dsimp only at hhd
      have h' : (Arm64.normalizePath (signedPreKeyFile j)).head? = some "signed-pre-keys" := by
        simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" j.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [h'] at hhd; exact absurd hhd (by decide)
    · dsimp only at hhd
      have h' : (Arm64.normalizePath (oneTimePreKeyFile j)).head? = some "one-time-pre-keys" := by
        simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" j.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [h'] at hhd; exact absurd hhd (by decide)
    · dsimp only at hhd
      have h' : (Arm64.normalizePath (oneTimeKyberPreKeyFile j)).head? =
          some "one-time-kyber-pre-keys" := by
        simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
          j.toNat (by decide) (by decide) (by decide) (by decide)
      rw [h'] at hhd; exact absurd hhd (by decide)
  have hfold_none : ∀ (xs : List (String × List (BitVec 8))),
      (∀ f ∈ xs, (Arm64.normalizePath (baseKeysFile idx) == Arm64.normalizePath f.1) = false) →
      xs.foldl (fun acc f =>
        if Arm64.normalizePath (baseKeysFile idx) == Arm64.normalizePath f.1
        then some f.2 else acc) (none : Option (List (BitVec 8))) = none := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hxs
      simp only [List.foldl_cons, hxs x (List.mem_cons_self ..)]
      exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  exact hfold_none _ hall

private theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_rn (W : PEParams)
    (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv (filesOf (encodeDirFor W aA aB st))
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)) := by
  have hreg1 := (regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer).1
  have hreg2 := regularFileList_encodeDirForAddrs_rn W (addrOfParty aA aB st.party) hpeer st
  constructor
  · intro p _ hnbk
    rw [filesOf_eq_optFold hreg1, filesOf_eq_optFold hreg2,
        encodeDirFor_eq_prefix_single_lr_rn W aA aB st hklr,
        encodeDirForAddrs_eq_prefix_single_lr_rn W aA aB st hklr,
        List.foldl_append, List.foldl_append]
    have hne : (Arm64.normalizePath p == Arm64.normalizePath (baseKeysFile 1#32)) = false :=
      beq_false_of_ne fun h => hnbk ⟨1#32, h⟩
    cases hs : seen.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, hne, Bool.false_eq_true]
  · intro idx
    rw [filesOf_eq_optFold hreg1, filesOf_eq_optFold hreg2,
        encodeDirFor_eq_prefix_single_lr_rn W aA aB st hklr,
        encodeDirForAddrs_eq_prefix_single_lr_rn W aA aB st hklr,
        List.foldl_append, List.foldl_append,
        optFold_prefix_baseKeys_none_rn W aA aB st hpeer idx]
    have hlr_ne : (Arm64.normalizePath (baseKeysFile idx) ==
        Arm64.normalizePath (lastResortKyberPreKeyFile 1#32)) = false :=
      beq_false_of_ne fun h => baseKeysFile_norm_ne_lr 1#32 idx h.symm
    cases hseen : seen with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.foldl_cons, List.foldl_nil, hlr_ne,
        Bool.false_eq_true]
      split_ifs <;> rfl
    | cons a tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]

private theorem filesOf_encodeDirFor_coins_none_rn (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) {p : String}
    (hp : samePath p coinsFile = true) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer).1
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hnp : Arm64.normalizePath p = ["coins"] := (beq_iff_eq.mp hp).trans (by decide)
  rw [hnp] at heq
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
      ⟨⟨i, _⟩, _, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · cases hp' : st.peerId <;> simp [hp'] at h; subst h
    dsimp only at heq; rw [normalizePath_identityFile_of_valid hpeer] at heq
    have hhd := congrArg List.head? heq
    simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
  · cases hs' : st.session <;> simp [hs'] at h; subst h
    dsimp only at heq; rw [normalizePath_sessionFile_of_valid hpeer] at heq
    have hhd := congrArg List.head? heq
    simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
  · have hhd := congrArg List.head? heq
    have h1 : (Arm64.normalizePath (signedPreKeyFile i)).head? = some "signed-pre-keys" := by
      simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · have hhd := congrArg List.head? heq
    have h1 : (Arm64.normalizePath (oneTimePreKeyFile i)).head? = some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · have hhd := congrArg List.head? heq
    have h1 : (Arm64.normalizePath (oneTimeKyberPreKeyFile i)).head? =
        some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
        i.toNat (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hhd := congrArg List.head? heq
      have h1 : (Arm64.normalizePath (lastResortKyberPreKeyFile i)).head? =
          some "last-resort-kyber-pre-keys" := by
        simpa [lastResortKyberPreKeyFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
          "" i.toNat (by decide) (by decide) (by decide) (by decide)
      dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
    · have hhd := congrArg List.head? heq
      have h1 : (Arm64.normalizePath (baseKeysFile i)).head? =
          some "last-resort-kyber-pre-keys" := by
        simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
          ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide)
      dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)

private theorem filesOf_encodeDirFor_bundle_none_rn (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) {p : String}
    (hp : (Arm64.normalizePath p).head? = some bundleDir) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer).1
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hhd := congrArg List.head? heq
  rw [hp] at hhd
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ |
      ⟨⟨i, _⟩, _, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · cases hp' : st.peerId <;> simp [hp'] at h; subst h
    dsimp only at hhd; rw [normalizePath_identityFile_of_valid hpeer] at hhd
    simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
  · cases hs' : st.session <;> simp [hs'] at h; subst h
    dsimp only at hhd; rw [normalizePath_sessionFile_of_valid hpeer] at hhd
    simp only [List.head?_cons] at hhd; exact absurd hhd (by decide)
  · have h1 : (Arm64.normalizePath (signedPreKeyFile i)).head? = some "signed-pre-keys" := by
      simpa [signedPreKeyFile] using head_norm_dir_nat_suf "signed-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · have h1 : (Arm64.normalizePath (oneTimePreKeyFile i)).head? = some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" i.toNat
        (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · have h1 : (Arm64.normalizePath (oneTimeKyberPreKeyFile i)).head? =
        some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
        i.toNat (by decide) (by decide) (by decide) (by decide)
    dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have h1 : (Arm64.normalizePath (lastResortKyberPreKeyFile i)).head? =
          some "last-resort-kyber-pre-keys" := by
        simpa [lastResortKyberPreKeyFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
          "" i.toNat (by decide) (by decide) (by decide) (by decide)
      dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)
    · have h1 : (Arm64.normalizePath (baseKeysFile i)).head? =
          some "last-resort-kyber-pre-keys" := by
        simpa [baseKeysFile] using head_norm_dir_nat_suf "last-resort-kyber-pre-keys"
          ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide)
      dsimp only at hhd; rw [h1] at hhd; exact absurd hhd (by decide)

private theorem filesOf_coins_eq_none_of_not_samePath_rn {coins : HwBytes} {p : String}
    (h : samePath p coinsFile = false) :
    filesOf [(coinsFile, coins)] p = none := by
  apply filesOf_eq_none_of_forall_ne (regularFileList_coins_and_no_bundle_rn coins).1
  intro f hf heq
  rw [List.mem_singleton.mp hf] at heq
  exact absurd (beq_iff_eq.mpr heq) (by simpa [samePath] using h)

private theorem fsReadEquiv_pqRecvInputsFor_of_inputsForKg_rn (W : PEParams) (aA aB : Address)
    {st : PqParty} {d : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hdirs : i.dirs = partyDirs)
    (hbundle : c.bundle = []) (hcoins : keyToBytes32 rc = c.coins) :
    let ref := pqRecvInputsFor W aA aB st stdin rc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) := by
  intro ref
  have href_dirs : ref.dirs = partyDirs := by simp [ref, pqRecvInputsFor, pqInputsFor]
  have href_files : ref.files = encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [ref, pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, hnob_ed⟩ := regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer
  obtain ⟨hreg_c, hnob_c⟩ := regularFileList_coins_and_no_bundle_rn c.coins
  have hreg_ref : RegularFileList ref.files := by rw [href_files]; exact hreg_ed.append hreg_c
  have hnob_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
    rw [href_files]
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hnob_ed f h1
    · exact hnob_c f h2
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_rn W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  have hcext : c.extra = [(coinsFile, c.coins)] := by simp [CliCallKg.extra, hbundle]
  have hdeq_files : DirReadEquiv (filesOf ref.files) (filesOf i.files) := by
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ stdioPaths
      · have hstd_m : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath :=
          List.mem_map_of_mem hstd
        simp [filesOf, CryptoVerification.SignalSession.fsView, hstd_m]
      · rw [href_files, filesOf_append_of_regular hreg_ed hreg_c p, hin.2.2.2.1 p hstd, hcext,
            hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : baseKeysFile id ∉ stdioPaths := by
        intro hm
        have hnp : Arm64.normalizePath (baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
        have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm)
        rw [hnp] at this; simp at this
      have hns : samePath (baseKeysFile id) coinsFile = false := by
        unfold samePath
        have hnp : Arm64.normalizePath (baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
        rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
      rw [href_files, filesOf_append_of_regular hreg_ed hreg_c (baseKeysFile id),
          hin.2.2.2.1 (baseKeysFile id) hstd, hcext,
          filesOf_coins_eq_none_of_not_samePath_rn hns, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files,
    fsReadEquiv_of_dirReadEquiv_partyDirs_rn href_dirs hdirs hreg_ref hnob_ref hin.2.2.2.2 hdeq_files⟩

private theorem scrubDir_public_eq_rn {c : CliCallKg} {d files : DirectorySnapshot} {i : Inputs}
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hpub_out : ∀ path, isPublicPath path = true → files path = filesOf i.files path) :
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  intro path hpub
  have hhd : (Arm64.normalizePath path).head? = some "public" := by
    unfold isPublicPath at hpub
    split at hpub
    · rename_i heq; rw [heq]; rfl
    · cases hpub
  have hsc : samePath path coinsFile = false := by
    unfold samePath
    rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
    cases h : Arm64.normalizePath path with
    | nil => rw [h] at hhd; cases hhd
    | cons x xs => rw [h] at hhd; injection hhd with hx; subst hx; rfl
  have hsb : ((Arm64.normalizePath path).head? == some bundleDir) = false := by rw [hhd]; rfl
  have hstd : path ∉ stdioPaths := by
    intro hm
    have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.head? ≠ some "public" := by decide
    exact h1 _ (List.mem_map_of_mem hm) hhd
  unfold scrubDir
  simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hpub_out path hpub, hin.2.2.2.1 path hstd]
  have hcext : c.extra = [(coinsFile, c.coins)] := by simp [CliCallKg.extra, hbundle]
  rw [hcext, filesOf_coins_eq_none_of_not_samePath_rn hsc, Option.none_or]

private theorem scrubDir_after_recv_reject_rn (W : PEParams) (aA aB : Address)
    {st : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited c₁ [] (filesOf (pqRecvInputsFor W aA aB st stdin rc).files))
      (.exited code out files)) :
    code = c₁ ∧ out = [] ∧
    DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have href_files : (pqRecvInputsFor W aA aB st stdin rc).files =
      encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, _⟩ := regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer
  obtain ⟨hreg_c, _⟩ := regularFileList_coins_and_no_bundle_rn c.coins
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_rn W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  refine ⟨hcode.symm, hout.symm, ?_, scrubDir_public_eq_rn hin hbundle (fun p hp => (hpub_out p hp).2)⟩
  constructor
  · intro p hnpub hnbk
    unfold scrubDir
    by_cases hsc : samePath p coinsFile = true
    · simp only [hsc, Bool.true_or, ↓reduceIte]
      rw [← hdeq_ed.1 p hnpub hnbk, filesOf_encodeDirFor_coins_none_rn W aA aB st hpeer hsc]
    · by_cases hsb : (Arm64.normalizePath p).head? == some bundleDir
      · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
        rw [← hdeq_ed.1 p hnpub hnbk,
            filesOf_encodeDirFor_bundle_none_rn W aA aB st hpeer (beq_iff_eq.mp hsb)]
      · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_out.1 p hnpub hnbk, href_files, filesOf_append_of_regular hreg_ed hreg_c p,
            filesOf_coins_eq_none_of_not_samePath_rn (Bool.eq_false_iff.mpr hsc), Option.none_or,
            hdeq_ed.1 p hnpub hnbk]
  · intro id
    have hnp : Arm64.normalizePath (baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      simpa [baseKeysFile] using normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
    have hsc : samePath (baseKeysFile id) coinsFile = false := by
      unfold samePath; rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
    have hsb : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
      rw [hnp]; rfl
    unfold scrubDir
    simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hdeq_out.2 id, href_files, filesOf_append_of_regular hreg_ed hreg_c (baseKeysFile id),
        filesOf_coins_eq_none_of_not_samePath_rn hsc, Option.none_or, hdeq_ed.2 id]

private theorem filesOf_eq_none_of_same_paths_rn {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : RegularFileList l₁) (hreg₂ : RegularFileList l₂)
    (hpaths : ∀ f ∈ l₁, ∃ g ∈ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnone : filesOf l₂ p = none) :
    filesOf l₁ p = none := by
  cases h : filesOf l₁ p with
  | none => rfl
  | some bs =>
    obtain ⟨f, hf, hfp, _⟩ := mem_of_filesOf_eq_some hreg₁ h
    obtain ⟨g, hg, hfg⟩ := hpaths f hf
    rw [filesOf_eq_optFold hreg₂] at hnone
    have hsome : ∀ (xs : List (String × HwBytes)) (init : Option HwBytes),
        g ∈ xs → Arm64.normalizePath p = Arm64.normalizePath g.1 →
        (xs.foldl (fun acc x =>
          if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) init).isSome =
            true := by
      intro xs
      induction xs with
      | nil => intro _ hm; cases hm
      | cons x xs ih =>
        intro init hm hpg
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp only [beq_iff_eq.mpr hpg, ↓reduceIte]
          clear ih hpg
          suffices ∀ (ys : List (String × HwBytes)) (a : Option HwBytes),
              a.isSome = true →
              (ys.foldl (fun acc y =>
                if Arm64.normalizePath p == Arm64.normalizePath y.1 then some y.2 else acc) a).isSome =
                  true from this xs (some g.2) rfl
          intro ys
          induction ys with
          | nil => intro a ha; exact ha
          | cons y ys ihy =>
            intro a ha; simp only [List.foldl_cons]
            split_ifs
            · exact ihy _ rfl
            · exact ihy _ ha
        · exact ih _ hm' hpg
    have hts := hsome l₂ none hg (hfp.symm.trans hfg)
    rw [hnone] at hts
    cases hts

private theorem encodeDirFor_paths_subset_rn (W : PEParams) (aA aB : Address) {st st' : PqParty}
    (hparty : st'.party = st.party)
    (hpeerId : st'.peerId.isSome = true)
    (hsess : st.session = none ∨ st'.session.isSome = true)
    (hsig : st.signed.map Prod.fst = st'.signed.map Prod.fst)
    (hot : st.oneTime.map Prod.fst = st'.oneTime.map Prod.fst)
    (hkot : st.kyberOneTime.map Prod.fst = st'.kyberOneTime.map Prod.fst)
    (hklr : st.kyberLastResort.map Prod.fst = st'.kyberLastResort.map Prod.fst) :
    ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1 := by
  intro f hf
  unfold encodeDirFor at hf ⊢
  simp only [hparty]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | ⟨⟨i, _⟩, hi, rfl⟩ | ⟨⟨i, _⟩, hi, rfl⟩ |
      ⟨⟨i, _⟩, hi, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, hi, rfl⟩, hl⟩
  · exact ⟨(addressFile, CryptoVerification.SignalSession.textBytes (addrOfParty aA aB st.party).text),
      by simp, rfl⟩
  · exact ⟨(identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (CryptoVerification.E2E.keyPairOf W.C st'.me.idPriv).publicKey.bytes,
        st'.me.idPriv.toList⟩), by simp, rfl⟩
  · exact ⟨(registrationIdFile, CryptoVerification.SignalSession.le32 st'.me.regId), by simp, rfl⟩
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ =>
      simp only [hp, List.mem_singleton] at h; subst h
      cases hp' : st'.peerId with
      | none => rw [hp'] at hpeerId; cases hpeerId
      | some k' =>
        refine ⟨(identityFile (addrOfParty aA aB st.party.other).name, k'.serialize), ?_, rfl⟩
        simp
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      have hs' : st'.session.isSome = true := hsess.resolve_left (by simp [hs])
      cases hs'' : st'.session with
      | none => rw [hs''] at hs'; cases hs'
      | some xg' =>
        rcases xg' with ⟨x', g'⟩
        refine ⟨(sessionFile (addrOfParty aA aB st.party.other),
            encodeRecordUnderExtras (fun _ => x') g'), ?_, rfl⟩
        simp
  · have hmem : i ∈ st'.signed.map Prod.fst := hsig ▸ List.mem_map_of_mem (f := Prod.fst) hi
    rcases List.mem_map.mp hmem with ⟨⟨j, k'⟩, hj, hji⟩
    dsimp only at hji; subst hji
    refine ⟨(signedPreKeyFile j, CryptoVerification.SignalSession.signedRecordBytes W.C j k'), ?_, rfl⟩
    simp only [List.mem_append, List.mem_map, or_assoc]
    right; right; right; left; exact ⟨(j, k'), hj, rfl⟩
  · have hmem : i ∈ st'.oneTime.map Prod.fst := hot ▸ List.mem_map_of_mem (f := Prod.fst) hi
    rcases List.mem_map.mp hmem with ⟨⟨j, k'⟩, hj, hji⟩
    dsimp only at hji; subst hji
    refine ⟨(oneTimePreKeyFile j, match k' with
      | some sk => CryptoVerification.SignalSession.oneTimeRecordBytes W.C j sk | none => []), ?_, rfl⟩
    simp only [List.mem_append, List.mem_map, or_assoc]
    right; right; right; right; left; exact ⟨(j, k'), hj, by cases k' <;> rfl⟩
  · have hmem : i ∈ st'.kyberOneTime.map Prod.fst := hkot ▸ List.mem_map_of_mem (f := Prod.fst) hi
    rcases List.mem_map.mp hmem with ⟨⟨j, k'⟩, hj, hji⟩
    dsimp only at hji; subst hji
    refine ⟨(oneTimeKyberPreKeyFile j, match k' with
      | some kk => kyberRecordBytes j kk | none => []), ?_, rfl⟩
    simp only [List.mem_append, List.mem_map, or_assoc]
    right; right; right; right; right; left; exact ⟨(j, k'), hj, by cases k' <;> rfl⟩
  · have hmem : i ∈ st'.kyberLastResort.map Prod.fst := hklr ▸ List.mem_map_of_mem (f := Prod.fst) hi
    rcases List.mem_map.mp hmem with ⟨⟨j, k', seen'⟩, hj, hji⟩
    dsimp only at hji; subst hji
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · refine ⟨(lastResortKyberPreKeyFile j, kyberRecordBytes j k'), ?_, rfl⟩
      simp only [List.mem_append, List.mem_flatten, List.mem_map, or_assoc]
      right; right; right; right; right; right
      exact ⟨[(lastResortKyberPreKeyFile j, kyberRecordBytes j k'),
              (baseKeysFile j, baseKeysBytes seen')], ⟨(j, k', seen'), hj, rfl⟩, by simp⟩
    · refine ⟨(baseKeysFile j, baseKeysBytes seen'), ?_, rfl⟩
      simp only [List.mem_append, List.mem_flatten, List.mem_map, or_assoc]
      right; right; right; right; right; right
      exact ⟨[(lastResortKyberPreKeyFile j, kyberRecordBytes j k'),
              (baseKeysFile j, baseKeysBytes seen')], ⟨(j, k', seen'), hj, rfl⟩, by simp⟩

private theorem filesOf_ref_append_encodeDirFor_eq_rn (W : PEParams) (aA aB : Address)
    {st st' : PqParty} {coins : HwBytes}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hparty : st'.party = st.party)
    (hpaths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnc : samePath p coinsFile = false) :
    filesOf ((encodeDirFor W aA aB st ++ [(coinsFile, coins)]) ++ encodeDirFor W aA aB st') p =
      filesOf (encodeDirFor W aA aB st') p := by
  have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := by rw [hparty]; exact hpeer
  have hreg_ed := (regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st hpeer).1
  have hreg_ed' := (regularFileList_encodeDirFor_and_no_bundle_rn W aA aB st' hpeer').1
  have hreg_c := (regularFileList_coins_and_no_bundle_rn coins).1
  rw [filesOf_append_of_regular (hreg_ed.append hreg_c) hreg_ed' p,
      filesOf_append_of_regular hreg_ed hreg_c p,
      filesOf_coins_eq_none_of_not_samePath_rn hnc, Option.none_or]
  cases h : filesOf (encodeDirFor W aA aB st') p with
  | some bs => rfl
  | none =>
    rw [Option.none_or]
    exact filesOf_eq_none_of_same_paths_rn hreg_ed hreg_ed' hpaths h

private theorem scrubDir_after_recv_accept_rn (W : PEParams) (aA aB : Address)
    {st st' : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin out₁ out : HwBytes} {rc : BitVec 256} {code : Nat}
    {k : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hparty : st'.party = st.party)
    (hklr' : st'.kyberLastResort = [(1#32, k, seen')])
    (hpaths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited 0 out₁ (filesOf ((pqRecvInputsFor W aA aB st stdin rc).files ++
        encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = out₁ ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := by rw [hparty]; exact hpeer
  have href_files : (pqRecvInputsFor W aA aB st stdin rc).files =
      encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [pqRecvInputsFor, pqInputsFor, hcoins]
  have hdeq_st' := dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_rn W aA aB st' hpeer' hklr'
  refine ⟨hcode.symm, hout.symm, dirReadEquiv_trans ?_ hdeq_st',
    scrubDir_public_eq_rn hin hbundle (fun p hp => (hpub_out p hp).2)⟩
  constructor
  · intro p hnpub hnbk
    unfold scrubDir
    by_cases hsc : samePath p coinsFile = true
    · simp only [hsc, Bool.true_or, ↓reduceIte]
      exact (filesOf_encodeDirFor_coins_none_rn W aA aB st' hpeer' hsc).symm
    · by_cases hsb : (Arm64.normalizePath p).head? == some bundleDir
      · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
        exact (filesOf_encodeDirFor_bundle_none_rn W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
      · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_out.1 p hnpub hnbk, href_files]
        exact filesOf_ref_append_encodeDirFor_eq_rn W aA aB hpeer hparty hpaths
          (Bool.eq_false_iff.mpr hsc)
  · intro id
    have hnp : Arm64.normalizePath (baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      simpa [baseKeysFile] using normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
    have hsc : samePath (baseKeysFile id) coinsFile = false := by
      unfold samePath; rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
    have hsb : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
      rw [hnp]; rfl
    unfold scrubDir
    simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hdeq_out.2 id, href_files,
        filesOf_ref_append_encodeDirFor_eq_rn W aA aB hpeer hparty hpaths hsc]

private theorem scrubDir_after_recv_accept_nomatch_rn (W : PEParams) (aA aB : Address)
    {X : UnreachedPqxdhPrimitives} {st st' : PqParty} {x x' : RecordExtras}
    {g_s g' : GhostState HwBytes} {m : PreKeyMessageFields}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin out₁ out : HwBytes} {rc : BitVec 256} {code : Nat} {o₁ : Outcome}
    {k : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hparty : st'.party = st.party)
    (hsess' : st'.session = some (x', g'))
    (hklr' : st'.kyberLastResort = [(1#32, k, seen')])
    (hnd' : (st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup)
    (hpaths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ g ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    (hmodel : pqRecvPrekeyModelFor X W aA aB { st with session := none } m rc =
      some (some (st', out₁)))
    (hagree : OutcomeMatchesModelExceptPathFor W aA aB
      (pqRecvInputsFor W aA aB st stdin rc) (sessionFile (addrOfParty aA aB st.party.other))
      (pqRecvPrekeyModelFor X W aA aB { st with session := none } m rc) o₁)
    (hnm_file : NoMatchSessionFilePureFor X W aA aB st x g_s m rc o₁)
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      o₁ (.exited code out files)) :
    let sessPath := sessionFile (addrOfParty aA aB st.party.other)
    code = 0 ∧ out = out₁ ∧
    scrubDir files sessPath = some (noMatchRecordBytes x g_s x' g') ∧
    ∃ d₀ : DirectorySnapshot,
      (∀ q, samePath q sessPath = false → scrubDir files q = d₀ q) ∧
      DirReadEquiv d₀
        (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
          (addrOfParty aA aB st'.party.other) st')) ∧
      ∀ path, isPublicPath path = true → d₀ path = d path := by
  intro sessPath
  have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := by rw [hparty]; exact hpeer
  have hsh_sess : (Arm64.normalizePath sessPath).head? = some "sessions" := by
    change (Arm64.normalizePath (sessionFile (addrOfParty aA aB st.party.other))).head? = _
    rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hsc_sess : samePath sessPath coinsFile = false := by
    unfold samePath; rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
    have := hsh_sess
    cases h : Arm64.normalizePath sessPath with
    | nil => rw [h] at this; cases this
    | cons a as => rw [h] at this; injection this with ha; subst ha; rfl
  have hsb_sess : ((Arm64.normalizePath sessPath).head? == some bundleDir) = false := by
    rw [hsh_sess]; rfl
  unfold OutcomeMatchesModelExceptPathFor at hagree
  rw [hmodel] at hagree
  dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hagree
  cases ho₁ : o₁ with
  | aborted => rw [ho₁] at hagree; cases hagree
  | exited c₁ o₁_out fs₁ =>
    rw [ho₁] at hagree hodeq
    obtain ⟨hc₁, ho₁_eq, hfs_except⟩ := hagree
    obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
    have hfs_sess : fs₁ sessPath = some (noMatchRecordBytes x g_s x' g') :=
      hnm_file st' out₁ x' g' hmodel hsess' c₁ o₁_out fs₁ ho₁
    have hscrub_sess : scrubDir files sessPath = some (noMatchRecordBytes x g_s x' g') := by
      unfold scrubDir
      simp only [hsc_sess, hsb_sess, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.1 sessPath (isPublicPath_false_of_head_ne hsh_sess (by decide))
            (not_isBaseKeysPath_of_head_ne hsh_sess (by decide)), hfs_sess]
    have href_files : (pqRecvInputsFor W aA aB st stdin rc).files =
        encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
      simp [pqRecvInputsFor, pqInputsFor, hcoins]
    have hdeq_st' := dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr_rn W aA aB st' hpeer' hklr'
    have hreg_addrs := regularFileList_encodeDirForAddrs_rn W (addrOfParty aA aB st'.party) hpeer' st'
    have hnd_addrs := encodeDirForAddrs_norm_nodup W (addrOfParty aA aB st'.party) hpeer' st'
      hnd'.1 hnd'.2.1 hnd'.2.2.1 hnd'.2.2.2
    let d₀ : DirectorySnapshot := fun q =>
      if samePath q sessPath then some (encodeRecordUnderExtras (fun _ => x') g')
      else scrubDir files q
    refine ⟨hcode.symm.trans hc₁, hout.symm.trans ho₁_eq, hscrub_sess, d₀,
      fun q hq => by simp [d₀, hq], ?_, ?_⟩
    · constructor
      · intro p hnpub hnbk
        by_cases hsp : samePath p sessPath = true
        · simp only [d₀, hsp, ↓reduceIte]
          have hmem : (sessionFile (addrOfParty aA aB st'.party.other),
              encodeRecordUnderExtras (fun _ => x') g') ∈
              encodeDirForAddrs W (addrOfParty aA aB st'.party)
                (addrOfParty aA aB st'.party.other) st' := by
            unfold encodeDirForAddrs; simp [hsess']
          have heq_np : Arm64.normalizePath p =
              Arm64.normalizePath (sessionFile (addrOfParty aA aB st'.party.other)) := by
            rw [hparty]; exact beq_iff_eq.mp hsp
          exact (filesOf_eq_some_of_mem_nodup hreg_addrs hnd_addrs hmem heq_np).symm
        · have hsp_f : samePath p sessPath = false := Bool.eq_false_iff.mpr hsp
          have hne_np : Arm64.normalizePath p ≠ Arm64.normalizePath sessPath :=
            fun h => hsp (beq_iff_eq.mpr h)
          simp only [d₀, hsp_f, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_st'.1 p hnpub hnbk]
          unfold scrubDir
          by_cases hsc : samePath p coinsFile = true
          · simp only [hsc, Bool.true_or, ↓reduceIte]
            exact (filesOf_encodeDirFor_coins_none_rn W aA aB st' hpeer' hsc).symm
          · by_cases hsb : (Arm64.normalizePath p).head? == some bundleDir
            · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
              exact (filesOf_encodeDirFor_bundle_none_rn W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
            · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              rw [← hdeq_out.1 p hnpub hnbk, hfs_except p hne_np, href_files]
              exact filesOf_ref_append_encodeDirFor_eq_rn W aA aB hpeer hparty hpaths
                (Bool.eq_false_iff.mpr hsc)
      · intro id
        have hnp : Arm64.normalizePath (baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
        have hne_sess : Arm64.normalizePath (baseKeysFile id) ≠ Arm64.normalizePath sessPath := by
          intro h
          have h1 := congrArg List.head? h
          rw [hnp, hsh_sess] at h1; simp only [List.head?_cons] at h1; exact absurd h1 (by decide)
        have hsp_f : samePath (baseKeysFile id) sessPath = false := beq_false_of_ne hne_sess
        have hsc : samePath (baseKeysFile id) coinsFile = false := by
          unfold samePath; rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
        have hsb : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
          rw [hnp]; rfl
        simp only [d₀, hsp_f, Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_st'.2 id]
        unfold scrubDir
        simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hdeq_out.2 id, hfs_except (baseKeysFile id) hne_sess, href_files,
            filesOf_ref_append_encodeDirFor_eq_rn W aA aB hpeer hparty hpaths hsc]
    · intro path hpub
      have hhd : (Arm64.normalizePath path).head? = some "public" := by
        unfold isPublicPath at hpub
        split at hpub
        · rename_i heq; rw [heq]; rfl
        · cases hpub
      have hsp_f : samePath path sessPath = false := by
        apply beq_false_of_ne; intro heq
        have h1 := congrArg List.head? heq
        rw [hhd, hsh_sess] at h1; exact absurd h1 (by decide)
      simp only [d₀, hsp_f, Bool.false_eq_true, ↓reduceIte]
      exact scrubDir_public_eq_rn hin hbundle (fun p hp => (hpub_out p hp).2) path hpub

private theorem pqFieldsMatch_of_promoteMatch_v4_for {x : RecordExtras} {g_s : GhostState HwBytes}
    {body : HwBytes} {q : PreKeyFields}
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 63)
    (hsver : g_s.session.sessionVersion = 4#32)
    (hq : parsePreKey body = some q) (hv4 : q.version = 4)
    (hprom : EligibleForSessionPromotion (encodeRecordUnderExtras (fun _ => x) g_s)
      (wirePrekeyTag :: body)) :
    PqFieldsMatch x g_s q := by
  obtain ⟨rr, p, hrb, _, hp, habk⟩ := hprom
  have hp' : parsePreKeyWire (wirePrekeyTag :: body) = parsePreKey body := by
    unfold parsePreKeyWire; simp
  rw [hp'] at hp
  cases Option.some.inj (hp.symm.trans hq)
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g_s)⟩).length < 2 ^ 63 := by
    rwa [← henc]
  have hrb_sx : encodeRecordUnderExtras (fun _ => x) g_s =
      recordBytes (sessionToRecordRecPending (pqSession x g_s)) :=
    henc.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g_s) hlt63).symm
  have hnorm := recordBytes_injective (hrb.symm.trans hrb_sx)
  have habk_sx : rr.current.aliceBaseKey = x.aliceBaseKey := by
    simpa [normPending, normPendingS, sessionToRecordRecPending, pqSession,
      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] using
      congrArg (fun r => r.current.aliceBaseKey) hnorm
  exact ⟨habk_sx.symm.trans habk, by rw [hsver, hv4]; rfl⟩

private theorem preKeyNoMatchKg_of_not_pqFieldsMatch {ks : KeygenSetup} {t : CliTurnKg}
    {c : CliCallKg} {peer : Address} {x : RecordExtras} {g_s : GhostState HwBytes}
    {body : HwBytes} {q : PreKeyFields} {m : PreKeyMessageFields}
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q) (hm : preKeyOfBody? body = some m)
    (hrec : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s))
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 63)
    (hsver : g_s.session.sessionVersion = 4#32)
    (hnf : ¬ PqFieldsMatch x g_s q) :
    ¬ PqSessionMatches x g_s m ∧ PreKeyNoMatchKg ks t c := by
  obtain ⟨q', hq', hv4, _⟩ := preKeyOfBody?_some_inv hm
  cases Option.some.inj (hq.symm.trans hq')
  have hnm : ¬ PqSessionMatches x g_s m := fun hsm =>
    hnf ((pqFieldsMatch_iff_pqSessionMatches x g_s hq hm).mpr hsm)
  refine ⟨hnm, hbob, ⟨peer, hcmd⟩, ?_, encodeRecordUnderExtras (fun _ => x) g_s, hrec, ?_⟩
  · rw [hstdin]; simp only [List.head?_cons]; decide
  · rw [hstdin]
    intro helig
    exact hnf (pqFieldsMatch_of_promoteMatch_v4_for hrec_lt hsver hq hv4 helig)

private theorem not_preKeyNoMatchKg_of_records_none {ks : KeygenSetup} {t : CliTurnKg}
    {c : CliCallKg} (hrec : t.records ks ks.bob = none) :
    ¬ PreKeyNoMatchKg ks t c := by
  rintro ⟨_, _, _, rec, hrec', _⟩
  rw [hrec] at hrec'; cases hrec'

/-! ## 2. Post-Accept Record Invariants and Synthetic `ProtocolSetup` Coupling -/

private theorem toByteVec_toList_of_len_rn {n : Nat} {b : HwBytes} (h : b.length = n) :
    (CryptoGames.MLKEM.toByteVec n b).toList = b := by
  apply List.ext_getElem
  · rw [List.Vector.toList_length, h]
  · intro i _ hi₂
    simp only [CryptoGames.MLKEM.toByteVec, List.Vector.toList, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
      Option.getD_some]

private theorem toByteVec_eq_bytesToVec_of_len_rn {n : Nat} {b : HwBytes} (h : b.length = n) :
    CryptoGames.MLKEM.toByteVec n b = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec n b := by
  apply List.Vector.eq
  rw [toByteVec_toList_of_len_rn h]
  unfold Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec
  change b = (b ++ List.replicate n 0#8).take n
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

private theorem kyber1024KeyPair_snd_len_rn (seed : HwBytes) :
    (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [CryptoGames.MLKEM.kyber1024KeyPair]
  exact List.Vector.toList_length _

/-- Synthetic single-key `ProtocolSetup` carrying Bob's chosen `(kseed, opkSec?)` so existing
`RecvPrekeyNewTie` / `AcceptD` / `AcceptBinPure` byte-level KDF, SPQR-salt, and record lemmas
apply verbatim for arbitrary `0 ≤ nB ≤ 100`. -/
private noncomputable def syntheticSetupKg_rn (ks : KeygenSetup) (kseed : HwBytes)
    (opkSec? : Option HwBytes) : DY.Libsignal.Composed.Refinement.ProtocolSetup where
  alice := ks.alice
  bob := ks.bob
  withOpk := opkSec?.isSome
  regIdA := DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsA
  regIdB := DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB
  spkId := 1#32
  kpkId := 1#32
  opkId := 1#32
  kyberSecB := DY.Libsignal.Composed.Refinement.kyberKey
    (CryptoGames.MLKEM.kyber1024KeyPair kseed).2
  fresh := fun ts n =>
    if ts = 0 ∧ n = 32 then DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA
    else if ts = 5 ∧ n = 32 then DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB
    else if ts = 10 ∧ n = 32 then DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB
    else if ts = 16 ∧ n = 64 then kseed
    else if ts = 22 ∧ n = 32 then opkSec?.getD (List.replicate 32 0#8)
    else List.replicate n 0#8
  opaqueBytes := fun _ => []

private theorem syntheticSetupKg_rn_secretBytes (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kseed : HwBytes) (opkSec? : Option HwBytes) :
    let r := syntheticSetupKg_rn ks kseed opkSec?
    DY.Libsignal.Composed.Refinement.secretBytes r 0 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA ∧
    DY.Libsignal.Composed.Refinement.secretBytes r 1 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB ∧
    DY.Libsignal.Composed.Refinement.secretBytes r 2 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB ∧
    (∀ sk, opkSec? = some sk → DY.Libsignal.Composed.Refinement.secretBytes r 6 = sk) := by
  have hs := Symbolic.Swarm.CREF.TR.secretBytes_eq (syntheticSetupKg_rn ks kseed opkSec?) hwf.1
  refine ⟨?_, ?_, ?_, fun sk hsk => ?_⟩
  · rw [hs.1]; rfl
  · rw [hs.2.1]; rfl
  · rw [hs.2.2.1]; rfl
  · have hw : (syntheticSetupKg_rn ks kseed opkSec?).withOpk = true := by
      simp [syntheticSetupKg_rn, hsk]
    rw [hs.2.2.2.2 hw]; simp [syntheticSetupKg_rn, hsk]

private theorem clamp_length_rn (bs : HwBytes) :
    (DY.Libsignal.Composed.Refinement.clamp bs).length = bs.length := by
  unfold DY.Libsignal.Composed.Refinement.clamp
  split <;> simp

private theorem slice_length_of_le_rn (bs : HwBytes) (off n : Nat) (h : off + n ≤ bs.length) :
    (DY.Libsignal.Composed.Refinement.slice bs off n).length = n := by
  unfold DY.Libsignal.Composed.Refinement.slice
  simp only [List.length_take, List.length_drop]; omega

private theorem keygenIkSec_length_rn {coins : HwBytes} {n : Nat}
    (h : coins.length = DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen n) :
    (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec coins).length = 32 := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec
  rw [clamp_length_rn]
  exact slice_length_of_le_rn coins 0 32
    (by simp [DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen] at h; omega)

private theorem keygenSpkSec_length_rn {coins : HwBytes} {n : Nat}
    (h : coins.length = DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen n) :
    (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec coins).length = 32 := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec
  rw [clamp_length_rn]
  exact slice_length_of_le_rn coins 36 32
    (by simp [DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen] at h; omega)

private theorem keygenOpkSec_length_rn {coins : HwBytes} {n k : Nat}
    (h : coins.length = DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen n) (hk : k < n) :
    (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec coins k).length = 32 := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec
  rw [clamp_length_rn]
  exact slice_length_of_le_rn coins (452 + 352 * k) 32
    (by simp [DY.Libsignal.Composed.Refinement.Keygen.keygenCoinsLen] at h; omega)

private theorem syntheticSetupKg_rn_kyberDecapsBytes (interp : ExternInterpretation)
    (ks : KeygenSetup) (kseed : HwBytes) (opkSec? : Option HwBytes) (ct : HwBytes) :
    DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp
        (syntheticSetupKg_rn ks kseed opkSec?) ct =
      interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol
        [(CryptoGames.MLKEM.kyber1024KeyPair kseed).2, ct] := rfl

private theorem rpkKg_acceptKeys_baseKey_ok_rn
    {interp : ExternInterpretation} {P : PEParams} {X : UnreachedPqxdhPrimitives}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    (hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp P)
    (hExt : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp)
    (hsk1_len : (DY.Libsignal.Composed.Refinement.secretBytes r 1).length = 32)
    {me : CryptoVerification.E2E.LocalIdentity}
    {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {p : PreKeyFields}
    (hid : me.idPriv = Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32
      (DY.Libsignal.Composed.Refinement.secretBytes r 1))
    (hbk_take : p.baseKey.take 33 = djbKey m.baseKey)
    (hacc : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X P)
      (CryptoVerification.E2E.acceptInput P me k m) = some dk) :
    ((p.baseKey.take 33).drop 1).length = 32 ∧
      DY.X25519.leValue (((p.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519 ∧
      DY.X25519.isLowOrderKey (((p.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      DY.Libsignal.PQXDH.Refinement.X25519TorsionFree ((p.baseKey.take 33).drop 1) := by
  obtain ⟨hcanon, hdh2_ne⟩ := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_acceptKeys_some_guards hacc
  rw [hbk_take]
  change m.baseKey.toList.length = 32 ∧
    DY.X25519.leValue (m.baseKey.toList.map BitVec.toNat) < DY.X25519.p25519 ∧
    DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat) = false ∧
    DY.Libsignal.PQXDH.Refinement.X25519TorsionFree m.baseKey.toList
  have hbk_len : m.baseKey.toList.length = 32 := List.Vector.toList_length _
  obtain ⟨hlt, htf⟩ := Symbolic.Swarm.CREF.Cli.Slots.isCanonical_modelPrims_inv hAgree X m.baseKey hcanon
  have hdh2 : CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X P).x25519
      (CryptoVerification.E2E.acceptInput P me k m).ikBSk
      (CryptoVerification.E2E.acceptInput P me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp
        (DY.Libsignal.Composed.Refinement.secretBytes r 1) m.baseKey.toList := by
    change CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X P).x25519
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf P.C me.idPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hid, Symbolic.Swarm.CREF.Cli.Slots.x25519_modelPrims_keyPairOf_bytesToVec hAgree X hsk1_len m.baseKey]
  have hclamp_len : (DY.Libsignal.Composed.Refinement.clamp
      (DY.Libsignal.Composed.Refinement.secretBytes r 1)).length = 32 := by
    simp [DY.Libsignal.Composed.Refinement.clamp, hsk1_len]
  have hlow : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat) = false := by
    cases hl : DY.X25519.isLowOrderKey (m.baseKey.toList.map BitVec.toNat)
    · rfl
    · exfalso
      have hz := (hExt.1.x25519_agreement_zero_iff_low_order
        (DY.Libsignal.Composed.Refinement.clamp
          (DY.Libsignal.Composed.Refinement.secretBytes r 1))
        m.baseKey.toList hclamp_len hbk_len).mpr hl
      have hdh2_zero : CryptoVerification.E2E.ofU8
          ((CryptoVerification.E2E.modelPrims X P).x25519
            (CryptoVerification.E2E.acceptInput P me k m).ikBSk
            (CryptoVerification.E2E.acceptInput P me k m).hdr.ekAPk) =
          List.replicate 32 0#8 := by
        rw [hdh2]; simpa [Symbolic.Swarm.CREF.TR.dhAgreeBytes] using hz
      have hdh2_u8 : (CryptoVerification.E2E.modelPrims X P).x25519
          (CryptoVerification.E2E.acceptInput P me k m).ikBSk
          (CryptoVerification.E2E.acceptInput P me k m).hdr.ekAPk =
          List.replicate 32 0 := by
        have h := congrArg CryptoVerification.E2E.toU8 hdh2_zero
        rw [Symbolic.Swarm.CREF.Cli.Slots.toU8_ofU8_id] at h
        simpa [CryptoVerification.E2E.toU8] using h
      exact hdh2_ne hdh2_u8
  exact ⟨hbk_len, hlt, hlow, htf⟩

private theorem ofU8_vecU8_rn {n : Nat} (v : List.Vector (BitVec 8) n) :
    CryptoVerification.E2E.ofU8 (CryptoVerification.E2E.vecU8 v) = v.toList := by
  have h : UInt8.toBitVec ∘ UInt8.ofBitVec = id := funext fun _ => rfl
  simp [CryptoVerification.E2E.ofU8, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, h]

private theorem u8Vec_vecU8_rn {n : Nat} (v : List.Vector (BitVec 8) n) :
    CryptoVerification.E2E.u8Vec n (CryptoVerification.E2E.vecU8 v) = v := by
  apply List.Vector.eq
  unfold CryptoVerification.E2E.u8Vec
  rw [ofU8_vecU8_rn]
  unfold CryptoVerification.E2E.fitVec
  change (v.toList ++ List.replicate n 0#8).take n = v.toList
  rw [List.take_append_of_le_length (Nat.le_of_eq v.toList_length.symm),
      List.take_of_length_le (Nat.le_of_eq v.toList_length)]

private theorem kemDecaps_modelPrims_synth_rn
    {interp : ExternInterpretation} {P : PEParams}
    (hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp P)
    {ks : KeygenSetup} {kseed : HwBytes} {opkSec? : Option HwBytes}
    (X : UnreachedPqxdhPrimitives) (ct : List.Vector (BitVec 8) 1568) :
    ((CryptoVerification.E2E.modelPrims X P).kemDecaps
      (CryptoVerification.E2E.vecU8
        (CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair kseed).2))
      (CryptoVerification.E2E.vecU8 ct)).map CryptoVerification.E2E.ofU8 =
      some ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp
        (syntheticSetupKg_rn ks kseed opkSec?) ct.toList).getD []) := by
  let skVec := CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair kseed).2
  have hctLen : ((CryptoVerification.E2E.vecU8 ct).length == SignalPqxdh.kyberCtLen) = true := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, SignalPqxdh.kyberCtLen]
  change (if (CryptoVerification.E2E.vecU8 ct).length == SignalPqxdh.kyberCtLen then
    some (CryptoVerification.E2E.vecU8 (P.Q.decaps
      (CryptoVerification.E2E.u8Vec 3168 (CryptoVerification.E2E.vecU8 skVec))
      (CryptoVerification.E2E.u8Vec SignalPqxdh.kyberCtLen (CryptoVerification.E2E.vecU8 ct))))
    else none).map CryptoVerification.E2E.ofU8 = _
  simp only [hctLen, ↓reduceIte]
  change (some (CryptoVerification.E2E.vecU8 (P.Q.decaps
    (CryptoVerification.E2E.u8Vec 3168 (CryptoVerification.E2E.vecU8 skVec))
    (CryptoVerification.E2E.u8Vec 1568 (CryptoVerification.E2E.vecU8 ct))))).map
      CryptoVerification.E2E.ofU8 = _
  rw [u8Vec_vecU8_rn, u8Vec_vecU8_rn, Option.map_some, ofU8_vecU8_rn]
  have hsk_list : skVec.toList = (CryptoGames.MLKEM.kyber1024KeyPair kseed).2 :=
    toByteVec_toList_of_len_rn (kyber1024KeyPair_snd_len_rn kseed)
  have hdec := hAgree.2.2.2.2.2.2 skVec ct
  rw [hsk_list] at hdec
  rw [syntheticSetupKg_rn_kyberDecapsBytes, hdec]; rfl

private theorem drCaps_and_extLen_pqSession_of_reachPqFor_rn
    {W : PEParams} {aA aB : Address} {me : CryptoVerification.E2E.LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hrpq : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB me x g)
    (hppk : g.session.pendingPreKey = false) :
    Symbolic.Swarm.TRREF.GrowthRecord.DRCaps (pqSession x g) ∧
    Symbolic.Swarm.TRREF.GrowthRecord.extLen (pqSession x g) ≤ 93 := by
  obtain ⟨_, hseeds, hrcLe, _, _, hrep, _, _, _, habk, _⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPq_invFor hrpq
  refine ⟨⟨hrcLe, fun c hc => ⟨hrep.1 c hc, hseeds c hc⟩⟩, ?_⟩
  unfold Symbolic.Swarm.TRREF.GrowthRecord.extLen
  have hp1 := Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey_of_false x g hppk
  have hp2 : (pqSession x g).pendingKyberPreKey = none := by simp [hppk]
  have hu10 := Symbolic.Swarm.TRREF.GrowthRecord.uint32Field_length_le' 10
    (pqSession x g).remoteRegistrationId
  have hu11 := Symbolic.Swarm.TRREF.GrowthRecord.uint32Field_length_le' 11
    (pqSession x g).localRegistrationId
  have hb13 := Symbolic.Swarm.TRREF.GrowthRecord.bytesField_length_le' 13
    (pqSession x g).aliceBaseKey
  have habk' : (pqSession x g).aliceBaseKey.length = 33 := by
    rw [Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; exact habk
  rw [habk'] at hb13
  rw [hp1, hp2]
  simp only [Option.map_none, CryptoVerification.E2E.Record.msgField, List.length_nil]
  omega

private theorem encodeRecordX_lt_2_31_of_pqRatchetState_le_for_rn
    {W : PEParams} {aA aB : Address} {me : CryptoVerification.E2E.LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hrpq : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB me x g)
    (hppk : g.session.pendingPreKey = false)
    (hpq : g.session.pqRatchetState.length ≤ 2 ^ 20) :
    (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 := by
  obtain ⟨hcaps, hext⟩ := drCaps_and_extLen_pqSession_of_reachPqFor_rn hrpq hppk
  have h1 := Symbolic.Swarm.TRREF.GrowthRecord.encodeRecord_le_of_caps (pqSession x g) hcaps
  have hD : Symbolic.Swarm.TRREF.GrowthRecord.DRMAX = 600000 := rfl
  rw [encodeRecordX_eq_encodeRecord_pqSession]
  rw [hD, Symbolic.Swarm.CREF.Cli.pqSession_state] at h1
  omega

private theorem spqrInitOf_b2a_ooo_and_len_le_rn (interp : ExternInterpretation) {k : HwBytes}
    (hk : k.length = 32) :
    Symbolic.Swarm.CREF.SpqrOooBounded
      (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp k [1#8]) ∧
    (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp k [1#8]).length ≤ 1208 := by
  refine ⟨(Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_spqrInitOf_b2a interp k (by omega)).1, ?_⟩
  rw [Symbolic.Swarm.CREF.Grow.spqrInitOf_b2a_eq_is1StateRaw]
  have h1 := CryptoVerification.SpqrV1.Top.StateSize.SymP3.encodeState_length_le_rawPqState
    (Symbolic.Swarm.CREF.is1StateRaw (DY.Libsignal.Refinement.sha256CompressFunction interp) .b2a k)
  have h2 := Symbolic.Swarm.CREF.is1StateRaw_rawPqState_le
    (DY.Libsignal.Refinement.sha256CompressFunction interp) .b2a k
  change (CryptoVerification.LibsignalSpqrV1.PqRatchetState.encodeRaw _).length ≤ _ at h1
  omega

private def minSessionParty_rn (stB : PqParty) (x : RecordExtras) (g : GhostState HwBytes) : PqParty :=
  { party := stB.party, me := stB.me, peerId := none, session := some (x, g),
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

private theorem reachPqWithAddrs_of_reachPqFor_rn {W : PEParams} {aA aB : Address}
    {me : CryptoVerification.E2E.LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (hr : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.ReachablePqxdhSessionWithAddrs
      W (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA)
      me x g := by
  induction hr with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

private theorem wfPqFor_minSessionParty_rn
    {W : PEParams} {aA aB : Address} {stB : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    (hwfB : PqxdhPartyInSpecDomainFor W aA aB stB)
    (hrpq : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB stB.me x g)
    (hparty : g.party = stB.party)
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31) :
    PqxdhPartyInSpecDomainFor W aA aB (minSessionParty_rn stB x g) := by
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x' g' hs
    simp only [minSessionParty_rn, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨⟨g, hrpq, rfl, rfl⟩, hparty, hrec_lt⟩
  · intro f hf
    change f ∈ [(addressFile, CryptoVerification.SignalSession.textBytes (addrOfParty aA aB stB.party).text),
      (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
        ⟨djbKey (CryptoVerification.E2E.keyPairOf W.C stB.me.idPriv).publicKey.bytes, stB.me.idPriv.toList⟩),
      (registrationIdFile, CryptoVerification.SignalSession.le32 stB.me.regId),
      (sessionFile (addrOfParty aA aB stB.party.other), encodeRecordUnderExtras (fun _ => x) g)] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact hwfB.2.1 _ (by unfold encodeDirFor; simp)
    · exact ⟨hrec_lt, fun _ =>
        LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
          (reachPqWithAddrs_of_reachPqFor_rn hrpq)⟩

/-- Local copy of `SlotEnv.SteadyRecordCanonKg` (`PureTRRecordCanon` without `ProtocolSetup` arg). -/
private def SteadyRecordCanon_rn (bs : HwBytes) : Prop :=
  ∃ sess : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q bs sess ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some sess⟩ ∧
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome ∧
    bs.length < 2 ^ 62 ∧
    sess.pendingPreKey = none ∧
    bs.length < 2 ^ 32 - 2 ^ 20 ∧
    Symbolic.Swarm.CREF.SpqrOooBounded sess.state.pqRatchetState

/-- Full post-accept record bundle for a fresh Bob pre-key `recv` at arbitrary `0 ≤ nB ≤ 100`
and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`, via `syntheticSetupKg_rn` + `interpOfParams`. -/
private theorem bob_accept_record_bundle_for_rn
    {interp : ExternInterpretation} {X : UnreachedPqxdhPrimitives}
    (hcontracts : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {m : PreKeyMessageFields}
    {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    {x' : RecordExtras} {g' : GhostState HwBytes} {coins pt : HwBytes}
    {kseed : HwBytes} {opkSec? : Option HwBytes}
    (hwfB : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB)
    (hpartyB : stB.party = .B)
    (hme : stB.me = ⟨CryptoGames.MLKEM.toByteVec 32
      (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB),
      DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB⟩)
    (hid_pub : m.idPub.toList = DY.Libsignal.Composed.Refinement.pubBytes interp
      (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA))
    (hspk_priv : k.spkPriv = CryptoGames.MLKEM.toByteVec 32
      (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB))
    (hk_kpkSec : k.kpkSec = CryptoGames.MLKEM.toByteVec 3168
      (CryptoGames.MLKEM.kyber1024KeyPair kseed).2)
    (hopk : (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32
          (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)))
    (hcoins : coins.length = 32)
    (hdec : LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor X realPEParams
      ks.aliceAddr ks.bobAddr .B stB.me k m (CryptoGames.HKDF.bytesToKey32 coins) =
        some (some (x', g', pt))) :
    let interp' := Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams
    let r := syntheticSetupKg_rn ks kseed opkSec?
    let b_new := encodeRecordUnderExtras (fun _ => x') g'
    ∃ (inner : SignalMessage) (dk : SignalPqxdh.DRKey) (st' : SessionState HwBytes),
      let pf := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner
      let smN : DY.Libsignal.HwEvents.StateAndMessage :=
        ⟨b_new, CryptoVerification.E2E.preKeyStoreEventsBytes m ++ pt⟩
      SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner =
        .ok inner ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X realPEParams)
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
          ks.aliceAddr ks.bobAddr).expectedAddrs .B)
        inner .preKey (CryptoGames.HKDF.bytesToKey32 coins)
        (CryptoGames.LibsignalSession.initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
          ⟨⟨m.idPub⟩⟩ (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv)
          (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
          (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
          (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))) =
        (.ok pt, st') ∧
      x' = CryptoVerification.E2E.responderRecordExtras stB.me m ∧
      g' = ⟨.B, st', 1, [1]⟩ ∧
      LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor realPEParams
        ks.aliceAddr ks.bobAddr stB.me x' g' ∧
      b_new.length < 2 ^ 31 ∧
      Symbolic.Swarm.CREF.CliPure.RpkAcceptBin pf smN ∧
      Symbolic.Swarm.CREF.CliPure.AcceptD.AcceptTieD interp' r pf coins pt smN ∧
      Symbolic.Swarm.CREF.SpqrOooBounded (Symbolic.Swarm.CREF.pqStateOf b_new) ∧
      (∀ rr : RecordRec, b_new = recordBytes rr →
        rr.current.aliceBaseKey = djbKey m.baseKey ∧ rr.current.pendingKyberPreKey = none) ∧
      (b_new.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanon_rn b_new) ∧
      pf.inner.senderRatchetKey.bytes.toList.length = 32 ∧
      DY.X25519.isLowOrderKey (pf.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false := by
  intro interp' r b_new
  obtain ⟨inner, dk, st', htf, hspk_k, hkpk_k, hacc, hdec_rec, hx', hg', hrpq⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.recvPrekeyStateFor_some_some_inv hdec
  let pf := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner
  let smN : DY.Libsignal.HwEvents.StateAndMessage :=
    ⟨b_new, CryptoVerification.E2E.preKeyStoreEventsBytes m ++ pt⟩
  have hAgree : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp realPEParams := hmatch
  have hAgree' : DY.Libsignal.Composed.Refinement.Cli.ModelAgree interp' realPEParams :=
    (Symbolic.Swarm.CREF.Cli.modelAgree_interpOfParams interp realPEParams).mpr hAgree
  have hExt : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp := hcontracts
  have hExt' : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp' :=
    Symbolic.Swarm.CREF.Cli.externContractsHoldCli_interpOfParams realPEParams hExt
  have hBridge' := Symbolic.Swarm.CREF.Cli.Slots.rpkModelHookBridge_interpOfParams hAgree
  have hmlkem' : Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp' = realPEParams.Q.K :=
    Symbolic.Swarm.CREF.Cli.mlkemOf_interpOfParams interp realPEParams
  have hhmac' : Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp' =
      Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha realPEParams.C.F :=
    Symbolic.Swarm.CREF.Cli.hmacFnOf_interpOfParams interp realPEParams
  have hsec := syntheticSetupKg_rn_secretBytes ks hwf kseed opkSec?
  have hikA_len : (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA).length = 32 :=
    keygenIkSec_length_rn hwf.2.2.2.2.1
  have hikB_len : (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB).length = 32 :=
    keygenIkSec_length_rn hwf.2.2.2.2.2
  have hspk_len : (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB).length = 32 :=
    keygenSpkSec_length_rn hwf.2.2.2.2.2
  have hsk1_len : (DY.Libsignal.Composed.Refinement.secretBytes r 1).length = 32 := by
    rw [hsec.2.1]; exact hikB_len
  have hsk2_len : (DY.Libsignal.Composed.Refinement.secretBytes r 2).length = 32 := by
    rw [hsec.2.2.1]; exact hspk_len
  have hme_btv : stB.me.idPriv =
      Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32
        (DY.Libsignal.Composed.Refinement.secretBytes r 1) := by
    rw [hme, hsec.2.1]; exact toByteVec_eq_bytesToVec_of_len_rn hikB_len
  have hspk_btv : k.spkPriv =
      Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32
        (DY.Libsignal.Composed.Refinement.secretBytes r 2) := by
    rw [hspk_priv, hsec.2.2.1]; exact toByteVec_eq_bytesToVec_of_len_rn hspk_len
  have hbase_take : pf.baseKey.take 33 = djbKey m.baseKey :=
    Symbolic.Swarm.CREF.Cli.Slots.preKeyFieldsOf_baseKey_take_33 m inner
  have hbase := rpkKg_acceptKeys_baseKey_ok_rn hAgree' hExt' hsk1_len hme_btv hbase_take hacc
  have hek_pf : Symbolic.Swarm.CREF.TR.ekBytes pf = m.baseKey.toList :=
    Symbolic.Swarm.CREF.Cli.Slots.ekBytes_preKeyFieldsOf m inner
  have hdh1 : CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).spkBSk
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.ikAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 2)
        (DY.Libsignal.Composed.Refinement.pubBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 0)) := by
    change CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.idPub)) = _
    rw [hspk_btv,
      Symbolic.Swarm.CREF.Cli.Slots.x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hsk2_len m.idPub,
      hid_pub, hsec.1, Symbolic.Swarm.CREF.Cli.pubBytes_interpOfParams]
  have hdh2 : CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).ikBSk
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes pf) := by
    change CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hme_btv,
      Symbolic.Swarm.CREF.Cli.Slots.x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hsk1_len m.baseKey,
      hek_pf]
  have hdh3 : CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).spkBSk
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.ekAPk) =
      Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes pf) := by
    change CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
      (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv).privateKey.bytes)
      (CryptoVerification.E2E.vecU8 m.baseKey)) = _
    rw [hspk_btv,
      Symbolic.Swarm.CREF.Cli.Slots.x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hsk2_len m.baseKey,
      hek_pf]
  have hopk_dh : (pf.preKeyId = none ∧
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.opkId? = none ∧
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).opkBSk? = none) ∨
      (∃ id1 id2 opkSk, pf.preKeyId = some id1 ∧
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.opkId? = some id2 ∧
        (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).opkBSk? = some opkSk ∧
        CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
          opkSk (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.ekAPk) =
          Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
            (DY.Libsignal.Composed.Refinement.secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes pf)) := by
    rcases hopk with ⟨hm0, hk0, _⟩ | ⟨oidx, hoidx, hm1, hk1, hs1⟩
    · left
      refine ⟨hm0, by simp [CryptoVerification.E2E.acceptInput, hm0],
        by simp [CryptoVerification.E2E.acceptInput, hk0]⟩
    · right
      have hopk_len : (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx).length = 32 :=
        keygenOpkSec_length_rn hwf.2.2.2.2.2 hoidx
      have hsk6 : DY.Libsignal.Composed.Refinement.secretBytes r 6 =
          DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx :=
        hsec.2.2.2 _ hs1
      refine ⟨BitVec.ofNat 32 (oidx + 1), CryptoVerification.E2E.u32 (BitVec.ofNat 32 (oidx + 1)),
        CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf realPEParams.C
          (CryptoGames.MLKEM.toByteVec 32
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx))).privateKey.bytes,
        hm1, by simp [CryptoVerification.E2E.acceptInput, hm1],
        by simp [CryptoVerification.E2E.acceptInput, hk1, hm1], ?_⟩
      change CryptoVerification.E2E.ofU8 ((CryptoVerification.E2E.modelPrims X realPEParams).x25519
        (CryptoVerification.E2E.vecU8 (CryptoVerification.E2E.keyPairOf realPEParams.C
          (CryptoGames.MLKEM.toByteVec 32
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx))).privateKey.bytes)
        (CryptoVerification.E2E.vecU8 m.baseKey)) = _
      rw [toByteVec_eq_bytesToVec_of_len_rn hopk_len,
        Symbolic.Swarm.CREF.Cli.Slots.x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hopk_len m.baseKey,
        hek_pf, hsk6]
  have hkem : ((CryptoVerification.E2E.modelPrims X realPEParams).kemDecaps
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).pqspkBSk
      (CryptoVerification.E2E.acceptInput realPEParams stB.me k m).hdr.kemCt).map
        CryptoVerification.E2E.ofU8 =
      some ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD []) := by
    change ((CryptoVerification.E2E.modelPrims X realPEParams).kemDecaps
      (CryptoVerification.E2E.vecU8 k.kpkSec) (CryptoVerification.E2E.vecU8 m.kyberCt)).map
        CryptoVerification.E2E.ofU8 = _
    rw [hk_kpkSec]
    exact kemDecaps_modelPrims_synth_rn hAgree' X m.kyberCt
  have hkdf := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_acceptKeys_eq_pqxdhKdfBytes hAgree'
    hdh1 hdh2 hdh3 hopk_dh hkem hacc
  obtain ⟨hrk_eq, hck_eq, hpqr_eq, _, _, hpqr_len⟩ := hkdf
  have hpq_init := Symbolic.Swarm.CREF.Cli.Slots.spqrPq_init_b2a_eq_spqrInitOf hAgree' hmlkem' hhmac'
    hpqr_len
  conv at hpq_init => lhs; rw [← hpqr_eq]
  have hct : pf.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey m.kyberCt.toList) := rfl
  have hct_len : m.kyberCt.toList.length = 1568 := List.Vector.toList_length _
  have hmsg := Symbolic.Swarm.CREF.Cli.Slots.signalMessage_tryFrom_ok_serialized_and_len htf
  have htheir : (⟨⟨m.idPub⟩⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i =>
        (DY.Libsignal.Composed.Refinement.pubBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 0)).getD i.val 0#8)⟩⟩ := by
    congr 1; congr 1
    apply Symbolic.Swarm.CREF.Cli.Slots.vector_eq_ofFn_getD_of_toList_eq
    rw [hid_pub, hsec.1, Symbolic.Swarm.CREF.Cli.pubBytes_interpOfParams]
  have hour : (⟨(CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i =>
        (DY.Libsignal.Composed.Refinement.pubBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 1)).getD i.val 0#8)⟩⟩ := by
    apply congrArg IdentityKey.mk
    cases hpk : (CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).publicKey with
    | mk bytes =>
      apply congrArg CryptoGames.LibsignalSession.PublicKey.mk
      apply Symbolic.Swarm.CREF.Cli.Slots.vector_eq_ofFn_getD_of_toList_eq
      have hpub := Symbolic.Swarm.CREF.Cli.pubBytes_eq_keyPairOf_of_modelAgree hAgree' stB.me.idPriv
      rw [hpk] at hpub
      rw [← hpub, hme, hsec.2.1, toByteVec_toList_of_len_rn hikB_len]
  have hspk_priv_ofFn :
      (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv).privateKey.bytes =
        List.Vector.ofFn (fun i =>
          (DY.Libsignal.Composed.Refinement.clamp
            (DY.Libsignal.Composed.Refinement.secretBytes r 2)).getD i.val 0#8) := by
    rw [hspk_btv]
    exact Symbolic.Swarm.CREF.Cli.Slots.keyPairOf_bytesToVec_privateKey_eq_ofFn realPEParams.C hsk2_len
  let st0 : SessionState HwBytes :=
    CryptoGames.LibsignalSession.initializeRecipientSession (pqxdhSpqrSession realPEParams)
      ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
      ⟨⟨m.idPub⟩⟩ (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv)
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
  obtain ⟨_, _, _, _, _, _, hpq_st0⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.initializeRecipientSession_fields (pqxdhSpqrSession realPEParams)
      ⟨(CryptoVerification.E2E.keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
      ⟨⟨m.idPub⟩⟩ (CryptoVerification.E2E.keyPairOf realPEParams.C k.spkPriv)
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
      (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
  obtain ⟨hinv0, hsc0⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.acceptSt0ModelInvs_of_initializeRecipientSession
      (pqxdhSpqrSession realPEParams)
      (rk0 := CryptoVerification.E2E.ofU8 dk.rootKey)
      (ck0 := CryptoVerification.E2E.ofU8 dk.chainKey)
      (pqr0 := CryptoVerification.E2E.ofU8 dk.pqrKey)
      hct hct_len hbase hmsg htheir hour hspk_priv_ofFn ⟨hrk_eq, hck_eq, hpq_init⟩
  obtain ⟨_, hdecW, hdec_empty⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.tryDecryptFromRecord_ok_to_emptyAsNone hExt' hBridge' hdec_rec
  obtain ⟨hppk, hcl', _, _, _, _, _, _, _, _, _, _⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.bobSaltSeed_keys_of_st0Invs hExt' hsk2_len hinv0 hdecW
  obtain ⟨hooo_init, hlen_init⟩ := spqrInitOf_b2a_ooo_and_len_le_rn interp' hpqr_len
  have hooo0 : Symbolic.Swarm.CREF.SpqrOooBounded st0.pqRatchetState := by
    change st0.pqRatchetState = _ at hpq_st0
    rw [hpq_st0, hpq_init]; exact hooo_init
  have hlen0_lt : st0.pqRatchetState.length ≤ 1208 := by
    change st0.pqRatchetState = _ at hpq_st0
    rw [hpq_st0, hpq_init]; exact hlen_init
  have hspqr_rfl : Symbolic.Swarm.CREF.Cli.pureSpqrOf interp' =
      Symbolic.Swarm.CREF.CliPure.pureSpqrOf interp' := rfl
  have hdecW_pure : CryptoGames.LibsignalSession.Mut.exec
      (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.CliPure.pureSpqrOf interp')
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
          ks.aliceAddr ks.bobAddr).expectedAddrs .B)
        pf.inner .preKey (CryptoGames.HKDF.bytesToKey32 coins)) st0 = (.ok pt, st') := hdecW
  have hpq_grow := (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf
    _ _ interp' _ _ _ _ _ _ _ hdecW_pure hooo0 (by omega)).2
  have hpq_st'_le : g'.session.pqRatchetState.length ≤ 2 ^ 20 := by rw [hg']; dsimp only; omega
  have hppk_g' : g'.session.pendingPreKey = false := by rw [hg']; exact hppk
  have hrec_lt31 : b_new.length < 2 ^ 31 :=
    encodeRecordX_lt_2_31_of_pqRatchetState_le_for_rn hrpq hppk_g' hpq_st'_le
  have hg'_party : g'.party = stB.party := by rw [hg', hpartyB]
  have hwf_min := wfPqFor_minSessionParty_rn hwfB hrpq hg'_party hrec_lt31
  obtain ⟨hscopeP, hbin, _, henc_eq, _⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.rpkNew_record_facts_of_wfPqFor hwf_min rfl hppk_g'
  have hpq_eq : pqSession x' g' =
      Symbolic.Swarm.CREF.CliPure.bobNewSession st' (pf.baseKey.take 33) m.regId r.regIdB := by
    have h1 := Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey_of_false x' g' hppk_g'
    have h2 := Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey_of_false x' g' hppk_g'
    unfold Symbolic.Swarm.CREF.CliPure.bobNewSession
    cases hpq : pqSession x' g'
    rw [hpq] at h1 h2; dsimp only at h1 h2; subst h1 h2
    have hstate : (pqSession x' g').state = st' := by rw [hg']; rfl
    have habk : (pqSession x' g').aliceBaseKey = pf.baseKey.take 33 := by
      rw [Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey, hx', hbase_take]; rfl
    have hrreg : (pqSession x' g').remoteRegistrationId = m.regId := by rw [hx']; rfl
    have hlreg : (pqSession x' g').localRegistrationId = r.regIdB := by rw [hx', hme]; rfl
    rw [hpq] at hstate habk hrreg hlreg; dsimp only at hstate habk hrreg hlreg
    subst hstate habk hrreg hlreg; rfl
  rw [hpq_eq] at hscopeP hbin henc_eq
  have hrecTie : Symbolic.Swarm.CREF.CliPure.AcceptRecTie r pf (pf.baseKey.take 33) st' smN :=
    ⟨rfl, m.regId, hscopeP, hbin, henc_eq⟩
  have hBin : Symbolic.Swarm.CREF.CliPure.RpkAcceptBin pf smN :=
    ⟨⟨st', m.regId, r.regIdB, hscopeP, hbin, hcl', henc_eq⟩,
      Symbolic.Swarm.CREF.Cli.Slots.eventsBytes_append_getElem?_zero m pt,
      by change ((CryptoVerification.E2E.preKeyStoreEventsBytes m ++ pt).drop 9).take 33 = pf.baseKey.take 33
         rw [Symbolic.Swarm.CREF.Cli.Slots.eventsBytes_append_slice_9_33, hbase_take]⟩
  have hdec_empty' : CryptoGames.LibsignalSession.Mut.exec
      (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone
          (DY.Libsignal.Refinement.sha256CompressFunction interp')
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp')
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp'))
        ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor realPEParams
          ks.aliceAddr ks.bobAddr).expectedAddrs .B)
        pf.inner .preKey (Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf coins)) st0 =
      (.ok pt, st') := by
    rw [Symbolic.Swarm.CREF.Cli.Slots.coinsOf_eq_bytesToKey32 hcoins]
    exact hdec_empty
  have hTie : Symbolic.Swarm.CREF.CliPure.AcceptD.AcceptTieD interp' r pf coins pt smN :=
    ⟨st0, st', _, hrecTie, hinv0, hsc0, hdec_empty'⟩
  have hooo_st' : Symbolic.Swarm.CREF.SpqrOooBounded st'.pqRatchetState :=
    Symbolic.Swarm.CREF.CliPure.AcceptD.spqrOoo_of_acceptDecrypt hExt'.1 hinv0 hdec_empty'
  have hbytes := Symbolic.Swarm.CREF.CliPure.rpkT1_recordBytes_of_binSessionInv hbin henc_eq
  have hooo_b : Symbolic.Swarm.CREF.SpqrOooBounded (Symbolic.Swarm.CREF.pqStateOf b_new) := by
    dsimp only [b_new]
    rw [hbytes, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
    exact hooo_st'
  have halice_len : (pf.baseKey.take 33).length = 33 := by
    rw [hbase_take]; simp [djbKey]
  have hrr_props : ∀ rr : RecordRec, b_new = recordBytes rr →
      rr.current.aliceBaseKey = djbKey m.baseKey ∧ rr.current.pendingKyberPreKey = none := by
    intro rr hrr
    obtain ⟨rr₀, hrb₀, _, hcur₀, _, hkyb₀⟩ :=
      Symbolic.Swarm.CREF.CliPure.recvPrekey_accept_record hscopeP hbin halice_len hcl' henc_eq
    have hnorm := recordBytes_injective (hrr.symm.trans hrb₀)
    have hcur := congrArg RecordRec.current hnorm
    have hbk : rr.current.aliceBaseKey = djbKey m.baseKey := by
      have h1 : rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
        simpa [normPending, normPendingS] using congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcur
      rw [h1, hcur₀]; exact hbase_take
    have hkyb : rr.current.pendingKyberPreKey = none := by
      have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcur
      simp only [normPending, normPendingS] at h1
      rw [hkyb₀] at h1
      cases hk : rr.current.pendingKyberPreKey with
      | none => rfl
      | some _ => rw [hk] at h1; simp at h1
    exact ⟨hbk, hkyb⟩
  have hcanon : b_new.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanon_rn b_new := by
    intro hlt
    have hcl0 : ∀ sc, st0.senderChain = some sc →
        CryptoGames.Ratchet.clampScalar sc.ratchetKey.privateKey.bytes =
          sc.ratchetKey.privateKey.bytes := by
      intro sc hsc
      rw [hsc0 sc hsc]
      exact Symbolic.Swarm.CREF.CliPure.e5l_clamp_fix _ hsk2_len
    obtain ⟨hcl'', hrem_eq⟩ := Symbolic.Swarm.CREF.CliPure.e5_senderClamp_of_decrypt hcl0 hdec_empty'
    obtain ⟨_, _, _, _, _, _, _, hrem0, _, _, _, _⟩ := hinv0
    have hc := Symbolic.Swarm.CREF.CliPure.recvPrekey_accept_canon r ks.bob hscopeP hbin
      (hrem_eq.trans hrem0) halice_len hcl'' hooo_st' (henc_eq ▸ hlt)
    rw [← henc_eq] at hc
    exact hc
  obtain ⟨hrk_len, hrk_low⟩ :=
    Symbolic.Swarm.CREF.CliPure.rpkBH_senderRatchetKey_len_notLow hExt'.1 hTie
  exact ⟨inner, dk, st', htf, hspk_k, hkpk_k, hacc, hdec_rec, hx', hg', hrpq, hrec_lt31,
    hBin, hTie, hooo_b, hrr_props, hcanon, hrk_len, hrk_low⟩

/-- Lifts post-accept record invariants (`SpqrOooBounded`, `aliceBaseKey`, `pendingKyberPreKey = none`,
and archived `RecordRec` splitting) from `b_new = encodeRecordUnderExtras (fun _ => x') g'` to the
archived no-match record `noMatchRecordBytes x_old g_old x' g'`. -/
private theorem archived_nomatch_record_facts_rn
    {x_old x' : RecordExtras} {g_old g' : GhostState HwBytes} {bk : HwBytes}
    (hlen_old : (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31)
    (hlen_new : (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 31)
    (hooo_new : Symbolic.Swarm.CREF.SpqrOooBounded
      (Symbolic.Swarm.CREF.pqStateOf (encodeRecordUnderExtras (fun _ => x') g')))
    (hrr_new : ∀ rr : RecordRec, encodeRecordUnderExtras (fun _ => x') g' = recordBytes rr →
      rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none) :
    let b_arch := noMatchRecordBytes x_old g_old x' g'
    Symbolic.Swarm.CREF.SpqrOooBounded (Symbolic.Swarm.CREF.pqStateOf b_arch) ∧
    (∀ rr : RecordRec, b_arch = recordBytes rr →
      rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none) ∧
    ∃ rr_arch : RecordRec, b_arch = recordBytes rr_arch ∧ rr_arch.previous ≠ [] ∧
      recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' := by
  intro b_arch
  have hlt63 : (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 63 := by omega
  have henc' := encodeRecordX_eq_encodeRecord_pqSession x' g'
  have hlt63_enc : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x' g')⟩).length < 2 ^ 63 := by
    rwa [← henc']
  have hrb' : encodeRecordUnderExtras (fun _ => x') g' =
      recordBytes (sessionToRecordRecPending (pqSession x' g')) :=
    henc'.trans (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x' g') hlt63_enc).symm
  let rr_arch : RecordRec :=
    { sessionToRecordRecPending (pqSession x' g') with
      previous := [CryptoVerification.E2E.encStateUnderExtras x_old
        { g_old.session with pendingPreKey := false }] }
  have harch_eq : b_arch = recordBytes rr_arch :=
    DY.Libsignal.Composed.Refinement.Cli.ParD3.noMatchRecordBytes_eq_recordBytes hlen_old hlt63
  have hstrip : recordBytes { rr_arch with previous := [] } =
      encodeRecordUnderExtras (fun _ => x') g' := hrb'.symm
  have hooo_arch : Symbolic.Swarm.CREF.SpqrOooBounded (Symbolic.Swarm.CREF.pqStateOf b_arch) := by
    rw [harch_eq, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
    rw [hrb', Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at hooo_new
    exact hooo_new
  have hrr_arch : ∀ rr : RecordRec, b_arch = recordBytes rr →
      rr.current.aliceBaseKey = bk ∧ rr.current.pendingKyberPreKey = none := by
    intro rr hrr
    have hnorm := recordBytes_injective (hrr.symm.trans harch_eq)
    have hcur := congrArg RecordRec.current hnorm
    have h0 := hrr_new (sessionToRecordRecPending (pqSession x' g')) hrb'
    have hbk : rr.current.aliceBaseKey = bk := by
      have h1 : rr.current.aliceBaseKey = (sessionToRecordRecPending (pqSession x' g')).current.aliceBaseKey := by
        simpa [normPending, normPendingS, rr_arch] using congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcur
      exact h1.trans h0.1
    have hkyb : rr.current.pendingKyberPreKey = none := by
      have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcur
      simp only [normPending, normPendingS, rr_arch] at h1
      rw [h0.2] at h1
      cases hk : rr.current.pendingKyberPreKey with
      | none => rfl
      | some _ => rw [hk] at h1; simp at h1
    exact ⟨hbk, hkyb⟩
  exact ⟨hooo_arch, hrr_arch, rr_arch, harch_eq, by simp [rr_arch], hstrip⟩

/-! ## 3. Trace-Level `BobStartOk` Preservation (`0 ≤ nA, nB ≤ 100`) -/

private theorem stateRel_interpOfParams_iff_rn (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st : TRState) (rec : RecordRec) :
    Symbolic.Swarm.CREF.TR.StateRel (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams)
      S g st rec ↔
    Symbolic.Swarm.CREF.TR.StateRel interp S g st rec := by
  have hpub : ∀ xs,
      Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams
        DY.Libsignal.Refinement.x25519PublicKeySymbol xs =
      interp DY.Libsignal.Refinement.x25519PublicKeySymbol xs := fun xs =>
    Symbolic.Swarm.CREF.Cli.interpOfParams_other interp realPEParams
      DY.Libsignal.Refinement.x25519PublicKeySymbol xs (by
        unfold Symbolic.Swarm.CREF.Cli.isSpqrOrHmacSymbol; decide)
  have hgam : gamma (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams) S g =
      gamma interp S g :=
    congrFun (congrFun (Symbolic.Swarm.CREF.Cli.gamma_interpOfParams interp realPEParams) S) g
  have hsess : Symbolic.Swarm.CREF.TR.sessionOf
      (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams)
      (gamma (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams) S g) st =
      Symbolic.Swarm.CREF.TR.sessionOf interp (gamma interp S g) st := by
    unfold Symbolic.Swarm.CREF.TR.sessionOf
    simp only [hgam, hpub]
  unfold Symbolic.Swarm.CREF.TR.StateRel
  rw [hsess]

private theorem trKeyShape_interpOfParams_iff_rn (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st : TRState) :
    Symbolic.Swarm.CREF.TR.TRKeyShape (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams)
      S g st ↔
    Symbolic.Swarm.CREF.TR.TRKeyShape interp S g st := by
  have hgam := congrFun (congrFun (Symbolic.Swarm.CREF.Cli.gamma_interpOfParams interp realPEParams) S) g
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by simpa [hgam] using h1, by simpa [hgam] using h2,
      by simpa [hgam] using h3, by simpa [hgam] using h4⟩

private theorem stepIn_next_rn (c : DY.ReachabilityConfig)
    [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (DY.Libsignal.Composed.Refinement.stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (i.pf_step x).symm

private theorem step_next_eq_rn {c : DY.ReachabilityConfig}
    [i : DY.ReachabilityConfig.HasStep c reachability]
    (s : Step) (x : c.Input) (h : s.toInput = DY.Libsignal.Composed.Refinement.stepIn c x)
    (tr : ExecTrace) :
    s.next tr = ((c.step x).2.run tr).2.val := by
  unfold Step.next
  rw [h]
  exact stepIn_next_rn c x tr

private theorem traceful_bind_pure_snd_rn {α β : Type} (m : Traceful α) (b : β) (tr : ExecTrace) :
    ((m >>= fun _ => (pure b : Traceful β)).run tr).2.val = (m.run tr).2.val := by
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd]
  cases h : (m.run tr).1 with
  | none => rfl
  | some _ => rw [DY.Traceful.run_pure]

private theorem step_bobStart_next_eq_move_rn (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA : Nat)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      (DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pqIdx spqrMsgIdx 0).next tr := by
  rw [step_next_eq_rn (c := DY.Libsignal.Composed.bobStart.reachability) _ (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) rfl]
  unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
  rw [traceful_bind_pure_snd_rn]
  rfl

private theorem exposures_kind_leak_rn {tr tr' : ExecTrace} {v : DY.Libsignal.Composed.Refinement.VisEntry}
    (hv : v ∈ DY.Libsignal.Composed.Refinement.exposures tr tr') : v.kind = .leak := by
  unfold DY.Libsignal.Composed.Refinement.exposures at hv
  rcases List.mem_append.mp hv with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h1
    unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
    dsimp only at hj
    cases he : tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent j with
    | none => rw [he] at hj; cases hj
    | some ev => rw [he] at hj; cases ev <;> simp at hj <;> (subst hj; rfl)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h2
    unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
    dsimp only at hj
    cases he : tr'.getEventAt TREvent j with
    | none => rw [he] at hj; cases hj
    | some ev => rw [he] at hj; cases ev <;> simp at hj <;> (subst hj; rfl)

private theorem step_bobStart_ok_rn {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ev : DY.Libsignal.HwEvents.RunEvent}
    {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {peer : Address} {out : HwBytes}
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g tr
      (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev vis initIds bobBk) :
    Nonempty (Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) := by
  obtain ⟨_, _, _, _, hok, _, hvis, inp, drs, outs, hvis_split, _, _, houts, _, _⟩ := hrm
  unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts
  rw [hexit, hcmd] at houts
  obtain ⟨v_acc, rfl, hv_kind, _⟩ := houts
  have hv_mem : v_acc ∈ vis := by
    rw [hvis_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [hvis] at hv_mem
  unfold DY.Libsignal.Composed.Refinement.stepView at hv_mem
  simp only [hok, ↓reduceIte] at hv_mem
  rcases List.mem_append.mp hv_mem with hbob | hexp
  · unfold DY.Libsignal.Composed.Refinement.bobVis at hbob
    rcases List.mem_cons.mp hbob with heq | hrest
    · rw [heq] at hv_kind; cases hv_kind
    · rcases List.mem_append.mp hrest with hrng | hacc
      · obtain ⟨r, _, hr⟩ := List.mem_map.mp hrng
        rw [← hr] at hv_kind; cases hv_kind
      · cases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
            ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) with
        | none => rw [hpt] at hacc; simp at hacc
        | some pt =>
          rw [step_bobStart_next_eq_move_rn] at hpt
          exact Symbolic.Swarm.CREF.rpkT_bobStart_inv hpt
  · have hlk := exposures_kind_leak_rn hexp
    rw [hlk] at hv_kind; cases hv_kind

private theorem bobStart_vis_extract_rn {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {ev : DY.Libsignal.HwEvents.RunEvent}
    {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {peer : Address} {out : HwBytes}
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hrm : DY.Libsignal.Composed.Refinement.Keygen.RunMatchesKeygen interp kemKeyGen ks S g tr
      (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev vis initIds bobBk)
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m ∧
    DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g ev.input
      ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) ∧
    (⟨w.ek, w.ct, w.raw⟩ : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg) ∈
      DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr ev.input ∧
    (ev.coins.length = 32 →
      (∀ v ∈ vis, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (g.σ ts n).length = n) →
      g.σ tr.length 32 = ev.coins ∧ gamma interp S g (randTerm tr.length 32) = ev.coins) ∧
    DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg interp ks S g tr bobBk
      (.bobStart b a kh regA mh pqIdx spqrMsgIdx) ev.input := by
  have hnext : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr =
      Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m := by
    rw [step_bobStart_next_eq_move_rn, w.next_eq 0]
  obtain ⟨_, _, _, _, hok, _, hvis, inp, drs, outs, hvis_split, hinp_match, hdrs, houts, hread, hpath⟩ := hrm
  have hexp_nil : DY.Libsignal.Composed.Refinement.exposures tr
      ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) = [] := by
    rw [step_bobStart_next_eq_move_rn]
    exact Symbolic.Swarm.CREF.exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩)
  have hrec : DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
    simp only [DY.Libsignal.Composed.Refinement.received, List.filterMap_cons, List.filterMap_nil,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hek,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hct,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hmsg]
  have hopk_pk : DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr = w.opk.map DY.DiffieHellman.dhPk :=
    Symbolic.Swarm.CREF.bobOpkPk_eq tr b kh w.opk w.hopk
  have hnewR : DY.Libsignal.Composed.Refinement.newRandoms tr
      ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) = [(randTerm tr.length 32, 32)] := by
    rw [hnext]
    exact Symbolic.Swarm.CREF.CliPure.rpkT1_newRandoms_bobStartTr tr b a w.out w.msg w.c' w.spqr'
      w.key w.seed w.pqSalt w.m
  have hvis_eq : vis =
      ⟨.recv, [w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ ::
      (DY.Libsignal.Composed.Refinement.rngEntry (randTerm tr.length 32) ::
        ((DY.Libsignal.Composed.Refinement.receivedPlaintext tr
          ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr)).map fun m =>
          (⟨.accept, [m], .single, DY.Libsignal.Composed.Refinement.eventIdx
            DY.Libsignal.Composed.Refinement.isBobDone tr
            ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr)⟩ :
            DY.Libsignal.Composed.Refinement.VisEntry)).toList) := by
    rw [hvis]
    unfold DY.Libsignal.Composed.Refinement.stepView
    simp only [hok, ↓reduceIte, hexp_nil, List.append_nil]
    unfold DY.Libsignal.Composed.Refinement.bobVis
    rw [hrec, hopk_pk, hnewR]
    simp
  rw [hvis_eq] at hvis_split
  injection hvis_split with hinp_eq htail_eq
  subst hinp_eq
  have hopk_match : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g
      ev.input ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) := by
    exact hinp_match.2
  have hrep : (⟨w.ek, w.ct, w.raw⟩ : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg) ∈
      DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp ks S g tr ev.input := by
    exact hread
  refine ⟨hnext, hopk_match, hrep, ?_, hpath⟩
  intro hcoins_len hwf_rng
  unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts
  rw [hexit, hcmd] at houts
  obtain ⟨v_acc, rfl, hv_acc_kind, _⟩ := houts
  cases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
      ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) with
  | none =>
    rw [hpt] at htail_eq
    simp only [Option.map_none, Option.toList_none] at htail_eq
    cases drs with
    | nil =>
      simp only [List.nil_append] at htail_eq
      injection htail_eq with hv_eq
      rw [← hv_eq] at hv_acc_kind
      cases hv_acc_kind
    | cons d0 ds =>
      simp only [List.cons_append] at htail_eq
      injection htail_eq with _ hnil
      exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | some pt =>
    rw [hpt] at htail_eq
    simp only [Option.map_some, Option.toList_some] at htail_eq
    have hdrs_eq : drs = [DY.Libsignal.Composed.Refinement.rngEntry (randTerm tr.length 32)] := by
      cases drs with
      | nil =>
        simp only [List.nil_append] at htail_eq
        injection htail_eq with hv_eq
        rw [← hv_eq] at hv_acc_kind
        cases hv_acc_kind
      | cons d0 ds =>
        simp only [List.cons_append] at htail_eq
        injection htail_eq with hd0 hds
        cases ds with
        | nil => exact congrArg (· :: []) hd0.symm
        | cons d1 ds' =>
          simp only [List.cons_append] at hds
          injection hds with _ hnil
          exact absurd hnil.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    subst hdrs_eq
    obtain ⟨pieces, _, hpref, hF⟩ := hdrs
    cases pieces with
    | nil => cases hF
    | cons p0 ps =>
      cases hF with
      | cons hmatch_p hF_nil =>
        cases hF_nil
        have hp0_eq : gamma interp S g (randTerm tr.length 32) = p0 := by
          have h1 := hmatch_p.2
          simp only [DY.Libsignal.Composed.Refinement.rngEntry, List.map_cons, List.map_nil,
            List.cons.injEq, and_true] at h1
          exact h1
        have hσ_eq : g.σ tr.length 32 = p0 := by
          unfold randTerm at hp0_eq
          rwa [Symbolic.Swarm.CREF.TR.gamma_rand] at hp0_eq
        have hlen_p0 : p0.length = 32 := by
          rw [← hσ_eq]
          have hmem_rng : DY.Libsignal.Composed.Refinement.rngEntry (randTerm tr.length 32) ∈ vis := by
            rw [hvis_eq]; simp
          exact hwf_rng _ hmem_rng rfl tr.length 32 (by decide) (List.mem_singleton_self _)
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hpref
        have hp0_coins : p0 = ev.coins := hpref.eq_of_length (hlen_p0.trans hcoins_len.symm)
        exact ⟨hσ_eq.trans hp0_coins, hp0_eq.trans hp0_coins⟩

private abbrev PqStEntryRn :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
private abbrev PqEvEntryRn := DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent

/-- Provenance invariant on `runTraceN ks ss`: Bob's only `.identity` key is `randTerm 5 32`,
Bob's only `.signedPrekey` key is `randTerm 10 32`, and Alice's only registered identity key is
`dhPk (randTerm 0 32)`. -/
private def BobKeyProvKg (a b : Participant) (tr : ExecTrace) : Prop :=
  (∀ i sk, (tr.at? i : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .identity, sk }) → sk = randTerm 5 32) ∧
  (∀ i sk, (tr.at? i : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .signedPrekey, sk }) → sk = randTerm 10 32) ∧
  (∀ i ik vk hon, (tr.at? i : Option PqEvEntryRn) =
      some (Symbolic.Swarm.CREF.TR.EvE (.IdentityRegistered a ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32))

private theorem bobKeyProvKg_append_rn {E : Type} [DY.ExecTraceTypes.Has E]
    {a b : Participant} {tr : ExecTrace} {x : E}
    (h : BobKeyProvKg a b tr)
    (h1 : ∀ sk, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .identity, sk }) → sk = randTerm 5 32)
    (h2 : ∀ sk, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) =
      some (Symbolic.Swarm.CREF.TR.StE b { kind := .signedPrekey, sk }) → sk = randTerm 10 32)
    (h3 : ∀ ik vk hon, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) =
      some (Symbolic.Swarm.CREF.TR.EvE (.IdentityRegistered a ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32)) :
    BobKeyProvKg a b (tr.append x) := by
  refine ⟨fun i sk hi => ?_, fun i sk hi => ?_, fun i ik vk hon hi => ?_⟩
  · rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.1 i sk hi'
    · exact h1 sk hp
  · rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.2.1 i sk hi'
    · exact h2 sk hp
  · rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hi with ⟨_, hi'⟩ | ⟨_, hp⟩
    · exact h.2.2 i ik vk hon hi'
    · exact h3 ik vk hon hp

private theorem bobKeyProvKg_append_other_rn {E : Type} [DY.ExecTraceTypes.Has E]
    {a b : Participant} {tr : ExecTrace} {x : E}
    (hst : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqStEntryRn) = none)
    (hev : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) = none)
    (h : BobKeyProvKg a b tr) : BobKeyProvKg a b (tr.append x) :=
  bobKeyProvKg_append_rn h (fun _ hp => by rw [hst] at hp; cases hp)
    (fun _ hp => by rw [hst] at hp; cases hp) (fun _ _ _ hp => by rw [hev] at hp; cases hp)

private theorem preserves_bobKeyProv_genRand_rn (a b : Participant) (n : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b) (DY.Random.genRand n) := fun _ h => by
  simp only [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_sendMessage_rn (a b : Participant) (m : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b) (DY.Network.sendMessage m) := fun _ h => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_storeTR_rn (a b p : Participant) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logTR_rn (a b : Participant) (ev : TREvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logC_rn (a b : Participant)
    (ev : DY.Libsignal.Composed.ComposedEvent) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_other_rn rfl rfl h

private theorem preserves_bobKeyProv_logPQ_rn (a b : Participant)
    (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ ik vk hon, ev ≠ .IdentityRegistered a ik vk hon) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.ProtocolEvent.logEvent ev) := fun _ h => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact bobKeyProvKg_append_rn h (fun _ hp => by cases hp) (fun _ hp => by cases hp)
    (fun ik vk hon hp => by
      rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with heq
      exact False.elim (hnot ik vk hon heq))

private theorem preserves_bobKeyProv_storePQ_rn (a b p : Participant)
    (st : DY.Libsignal.PQXDH.PQXDHState)
    (hnot1 : p = b → st.kind ≠ .identity)
    (hnot2 : p = b → st.kind ≠ .signedPrekey) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.PersistentLocalState.storeLocalState p st) := fun _ h => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  refine bobKeyProvKg_append_rn h (fun sk hp => ?_) (fun sk hp => ?_) (fun _ _ _ hp => by cases hp)
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    injection hp with h1; injection h1 with h2
    have hpb : p = b := congrArg DY.PersistentLocalState.LocalState.participant h2
    have hst : st = { kind := .identity, sk } := congrArg DY.PersistentLocalState.LocalState.state h2
    exact False.elim (hnot1 hpb (by rw [hst]))
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    injection hp with h1; injection h1 with h2
    have hpb : p = b := congrArg DY.PersistentLocalState.LocalState.participant h2
    have hst : st = { kind := .signedPrekey, sk } := congrArg DY.PersistentLocalState.LocalState.state h2
    exact False.elim (hnot2 hpb (by rw [hst]))

private theorem preserves_bobKeyProv_getKey_rn (a b p : Participant) (i : Nat)
    (k : DY.Libsignal.PQXDH.KeyKind) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.getKey p i k) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq p i) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_lookupIdentity_rn (a b p : Participant) (i : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.lookupIdentity p i) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry i) fun e => ?_
  cases e.ev with
  | IdentityRegistered _ _ _ _ =>
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP _) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure

private theorem preserves_bobKeyProv_logSkippedKeys_rn (a b : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32),
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _ => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | k + 1, _, _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_logTR_rn a b _) fun _ =>
      preserves_bobKeyProv_logSkippedKeys_rn a b s pk rIdx src k _ _

private theorem preserves_bobKeyProv_logMessageKeyAndStore_rn (a b p : Participant)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) (role : DY.Libsignal.TripleRatchet.KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx childIdx : Nat) (st : TRState) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore p s role seed pqSalt n rIdx childIdx st) :=
  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_logTR_rn a b _) fun _ =>
    preserves_bobKeyProv_storeTR_rn a b p st

private theorem preserves_bobKeyProv_ensureReceiverChain_rn (a b : Participant)
    (st : TRState) (pk : DY.Bytes) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
  cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
  | some _ => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  | none =>
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState pk with
    | none => exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure
    | some p =>
      rcases p with ⟨rk1, c⟩
      dsimp only
      exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_bobKeyProv_genRand_rn a b 32) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genOneTimePrekey_rn (a b p : Participant) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.genOneTimePrekey p) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 32) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_bobKeyProv_logPQ_rn a b _ fun _ _ _ h => by cases h) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
        (preserves_bobKeyProv_storePQ_rn a b p _ (fun _ h => by cases h) (fun _ h => by cases h)) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genPQPrekey_rn (a b p : Participant) (hId : Nat) :
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.genPQPrekey p hId) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_getKey_rn a b p hId .identity) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 64) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn a b 64) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
          (preserves_bobKeyProv_logPQ_rn a b _ fun _ _ _ h => by cases h) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (preserves_bobKeyProv_storePQ_rn a b p _ (fun _ h => by cases h) (fun _ h => by cases h)) fun _ =>
            Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
              Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn a b _) fun _ =>
                Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _

private theorem preserves_bobKeyProv_genPrekeyPairs_rn (a b p : Participant) (hId : Nat) :
    ∀ n, Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n)
  | 0 => Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()
  | n + 1 =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPrekeyPairs_rn a b p hId n) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genOneTimePrekey_rn a b p) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genPQPrekey_rn a b p hId) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure ()

private theorem bobKeyProvKg_setupTraceN_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob) :
    BobKeyProvKg ks.alice ks.bob (DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks) := by
  have hnil : BobKeyProvKg ks.alice ks.bob DY.Trace.nil :=
    ⟨fun i _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi,
     fun i _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi,
     fun i _ _ _ hi => by simp [DY.Trace.at?, DY.Trace.length_eq_1] at hi⟩
  have htr1 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr1 ks.alice) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr1
    refine bobKeyProvKg_append_rn ?_ (fun _ hp => ?_) (fun _ hp => ?_) (fun _ _ _ hp => by cases hp)
    · refine bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl ?_)
      refine bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl hnil)
        (fun _ hp => by cases hp) (fun _ hp => by cases hp) (fun ik vk hon hp => ?_)
      rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2; injection h2 with _ hik _ _; exact hik.symm
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      exact absurd (congrArg DY.PersistentLocalState.LocalState.participant h2) hne
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      exact absurd (congrArg DY.PersistentLocalState.LocalState.participant h2) hne
  have htr2 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr2 ks.alice ks.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr2
    refine bobKeyProvKg_append_rn ?_ (fun sk hp => ?_) (fun _ hp => ?_) (fun _ _ _ hp => by cases hp)
    · refine bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl ?_)
      refine bobKeyProvKg_append_rn (bobKeyProvKg_append_other_rn rfl rfl htr1)
        (fun _ hp => by cases hp) (fun _ hp => by cases hp) (fun _ _ _ hp => ?_)
      rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2; injection h2 with hba _ _ _
      exact absurd hba.symm hne
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      have hst := congrArg DY.PersistentLocalState.LocalState.state h2
      injection hst with _ hsk; exact hsk.symm
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      have hst := congrArg DY.PersistentLocalState.LocalState.state h2; cases hst
  have htr3 : BobKeyProvKg ks.alice ks.bob (Symbolic.Swarm.CREF.TR.setupTr3 ks.alice ks.bob) := by
    unfold Symbolic.Swarm.CREF.TR.setupTr3
    refine bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl ?_)
    refine bobKeyProvKg_append_rn ?_ (fun _ hp => ?_) (fun sk hp => ?_) (fun _ _ _ hp => by cases hp)
    · exact bobKeyProvKg_append_rn
        (bobKeyProvKg_append_other_rn rfl rfl (bobKeyProvKg_append_other_rn rfl rfl htr2))
        (fun _ hp => by cases hp) (fun _ hp => by cases hp)
        (fun _ _ _ hp => by rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp; cases hp)
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      have hst := congrArg DY.PersistentLocalState.LocalState.state h2; cases hst
    · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
      injection hp with h1; injection h1 with h2
      have hst := congrArg DY.PersistentLocalState.LocalState.state h2
      injection hst with _ hsk; exact hsk.symm
  have hspkA : ∀ hA, Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg ks.alice ks.bob)
      (DY.Libsignal.PQXDH.genSignedPrekey ks.alice hA) := fun hA => by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_bobKeyProv_getKey_rn ks.alice ks.bob ks.alice hA .identity) fun _ =>
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn ks.alice ks.bob 32) fun _ =>
        Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_genRand_rn ks.alice ks.bob 64) fun _ =>
          Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
            (preserves_bobKeyProv_logPQ_rn ks.alice ks.bob _ fun _ _ _ h => by cases h) fun _ =>
            Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
              (preserves_bobKeyProv_storePQ_rn ks.alice ks.bob ks.alice _
                (fun h => absurd h hne) (fun h => absurd h hne)) fun _ =>
              Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn ks.alice ks.bob _) fun _ =>
                Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (preserves_bobKeyProv_sendMessage_rn ks.alice ks.bob _) fun _ =>
                  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure _
  have h1 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_a ks.alice
  have h2 := Symbolic.Swarm.CREF.TR.runs_registerIdentity_b hne
  have h3 := Symbolic.Swarm.CREF.TR.runs_genSignedPrekey ks.alice ks.bob
  unfold DY.Libsignal.Composed.Refinement.Keygen.setupTraceN
    DY.Libsignal.Composed.Refinement.Keygen.setupActN
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h1.1, h1.2]
  dsimp only
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h2.1, h2.2]
  dsimp only
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, h3.1, h3.2]
  dsimp only
  exact (Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
    (preserves_bobKeyProv_genPQPrekey_rn ks.alice ks.bob ks.bob 9) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_bobKeyProv_genPrekeyPairs_rn ks.alice ks.bob ks.bob 9 ks.nB) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind (hspkA 4) fun _ =>
    Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
      (preserves_bobKeyProv_genPQPrekey_rn ks.alice ks.bob ks.alice 4) fun _ =>
    preserves_bobKeyProv_genPrekeyPairs_rn ks.alice ks.bob ks.alice 4 ks.nA) _ htr3

local macro "bobkp_tac" : tactic => `(tactic| repeat (first
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.bind
  | with_reducible apply preserves_bobKeyProv_genRand_rn
  | with_reducible apply preserves_bobKeyProv_sendMessage_rn
  | with_reducible apply preserves_bobKeyProv_storeTR_rn
  | with_reducible apply preserves_bobKeyProv_ensureReceiverChain_rn
  | with_reducible apply preserves_bobKeyProv_logSkippedKeys_rn
  | with_reducible apply preserves_bobKeyProv_logMessageKeyAndStore_rn
  | (apply preserves_bobKeyProv_logPQ_rn; intro _ _ _ h; cases h)
  | with_reducible apply preserves_bobKeyProv_logC_rn
  | with_reducible apply preserves_bobKeyProv_logTR_rn
  | with_reducible apply preserves_bobKeyProv_getKey_rn
  | with_reducible apply preserves_bobKeyProv_lookupIdentity_rn
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_tr
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getLocalState_pq
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.verifyMacAndDecrypt
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardP
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.pure
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.failure
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.traceLength
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.guardTrace
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.requireTracePredicate
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.getEntry
  | with_reducible apply Symbolic.Swarm.COMPOSED.CompTrace.Preserves.monadLiftErr
  | split | with_reducible intro))

private theorem bobKeyProvKg_step_rn {a b : Participant} {tr : ExecTrace} {s : Step}
    (hns : s.cls ≠ .setup)
    (hnc : ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx)
    (h : BobKeyProvKg a b tr) : BobKeyProvKg a b (s.next tr) := by
  cases s with
  | network msg =>
    rw [step_next_eq_rn (c := DY.Network.reachability) _ msg rfl]
    exact preserves_bobKeyProv_sendMessage_rn a b msg tr h
  | registerIdentity _ => exact False.elim (hns rfl)
  | genSignedPrekey _ _ => exact False.elim (hns rfl)
  | genPQPrekey _ _ => exact False.elim (hns rfl)
  | genOneTimePrekey _ => exact False.elim (hns rfl)
  | registerCorruptIdentity p skIdx => exact False.elim (hnc p skIdx rfl)
  | aliceStart a' b' idS regB bh =>
    rw [step_next_eq_rn (c := DY.Libsignal.Composed.aliceStart.reachability) _ (a', b', idS, regB, bh) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.Composed.aliceStart a' b' idS regB bh)) tr h
    unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake; bobkp_tac
  | bobStart b' a' kh regA mh pqIdx spqrMsgIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.Composed.bobStart.reachability) _ (b', a', kh, regA, mh, pqIdx, spqrMsgIdx) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.Composed.bobStart b' a' kh regA mh pqIdx spqrMsgIdx)) tr h
    unfold DY.Libsignal.Composed.bobStart DY.Libsignal.PQXDH.bobHandshake
      DY.Libsignal.TripleRatchet.decryptInMemory
      DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
      DY.Libsignal.TripleRatchet.PendingDecrypt.commit
    bobkp_tac
  | messageEncrypt me stH coinsLen pqIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageEncrypt.reachability) _ (me, stH, coinsLen, pqIdx) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx)) tr h
    unfold DY.Libsignal.TripleRatchet.messageEncrypt; bobkp_tac
  | messageEncryptAbort me stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability) _ (me, stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.messageEncryptAbort me stH)) tr h
    unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; bobkp_tac
  | messageDecrypt me stH msgIdx pqIdx spqrMsgIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageDecrypt.reachability) _ (me, stH, msgIdx, pqIdx, spqrMsgIdx) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.messageDecrypt me stH msgIdx pqIdx spqrMsgIdx)) tr h
    unfold DY.Libsignal.TripleRatchet.messageDecrypt
      DY.Libsignal.TripleRatchet.decryptInMemory
      DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
      DY.Libsignal.TripleRatchet.PendingDecrypt.commit
    bobkp_tac
  | messageDecryptSkipped me stH msgIdx skIdx pqIdx spqrMsgIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability) _ (me, stH, msgIdx, skIdx, pqIdx, spqrMsgIdx) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgIdx skIdx pqIdx spqrMsgIdx)) tr h
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped; bobkp_tac
  | exposeKey me stH k =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeKey.reachability) _ (me, stH, k) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.exposeKey me stH k)) tr h
    unfold DY.Libsignal.TripleRatchet.exposeKey; bobkp_tac
  | exposeSpqr me stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeSpqr.reachability) _ (me, stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.exposeSpqr me stH)) tr h
    unfold DY.Libsignal.TripleRatchet.exposeSpqr; bobkp_tac
  | exposeSkipped skIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.TripleRatchet.exposeSkipped.reachability) _ skIdx rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.TripleRatchet.exposeSkipped skIdx)) tr h
    unfold DY.Libsignal.TripleRatchet.exposeSkipped; bobkp_tac
  | compromiseIK p stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseIK.reachability) _ (p, stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.compromiseIK p stH)) tr h
    unfold DY.Libsignal.PQXDH.compromiseIK; bobkp_tac
  | compromiseSPK b' stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseSPK.reachability) _ (b', stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.compromiseSPK b' stH)) tr h
    unfold DY.Libsignal.PQXDH.compromiseSPK; bobkp_tac
  | compromisePQSPK b' stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromisePQSPK.reachability) _ (b', stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.compromisePQSPK b' stH)) tr h
    unfold DY.Libsignal.PQXDH.compromisePQSPK; bobkp_tac
  | compromiseOPK b' stH =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.compromiseOPK.reachability) _ (b', stH) rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.compromiseOPK b' stH)) tr h
    unfold DY.Libsignal.PQXDH.compromiseOPK; bobkp_tac
  | breakDH =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.breakDH.reachability) _ () rfl]
    exact preserves_bobKeyProv_logPQ_rn a b .BrokenDH (fun _ _ _ h => by cases h) tr h
  | breakKEM =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.breakKEM.reachability) _ () rfl]
    exact preserves_bobKeyProv_logPQ_rn a b .BrokenKEM (fun _ _ _ h => by cases h) tr h
  | invertDH pkIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertDH.reachability) _ pkIdx rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.invertDH pkIdx)) tr h
    unfold DY.Libsignal.PQXDH.invertDH; bobkp_tac
  | invertKEM pkIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertKEM.reachability) _ pkIdx rfl]
    refine (?_ : Symbolic.Swarm.COMPOSED.CompTrace.Preserves (BobKeyProvKg a b)
      (DY.Libsignal.PQXDH.invertKEM pkIdx)) tr h
    unfold DY.Libsignal.PQXDH.invertKEM; bobkp_tac

private theorem bobKeyProvKg_runSteps_rn {a b : Participant} :
    ∀ (ss : List Step) {tr : ExecTrace},
      (∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx) →
      BobKeyProvKg a b tr →
      BobKeyProvKg a b (DY.Libsignal.Composed.Refinement.runSteps ss tr)
  | [], _, _, h => h
  | s :: ss, _, hss, h =>
    bobKeyProvKg_runSteps_rn ss (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs'))
      (bobKeyProvKg_step_rn (hss s (List.mem_cons_self ..)).1 (hss s (List.mem_cons_self ..)).2 h)

private theorem matchesEventsAtKeygen_no_setup_corrupt_rn {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List DY.Libsignal.Composed.Refinement.Keygen.CliEventKg}
    {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    (hm : DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen interp kemKeyGen ks S g
      initIds bobBk tr ss evs vis) :
    ∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx := by
  induction hm with
  | nil hinv =>
    intro s hs; have hc := hinv s hs
    exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hc⟩
  | run1 hpre hrm _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · have hc := hpre s h1; exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hc⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · have hc := hrm.1; exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hc⟩
      · exact ih s h3
  | run0 hpre _ _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · have hc := hpre s h1; exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hc⟩
    · exact ih s h2
  | env hpre hem _ ih =>
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · have hc := hpre s h1; exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hc⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rename_i ev_env _ _ _ _
        cases ev_env with
        | leak _ _ =>
          have hc := hem.1; have hl := hem.2.1
          exact ⟨by rw [hc]; decide, fun p skIdx h => by subst h; cases hl⟩
        | breakDH => rw [hem.1]; exact ⟨by decide, fun _ _ h => by cases h⟩
        | breakKEM => rw [hem.1]; exact ⟨by decide, fun _ _ h => by cases h⟩
        | invertDH _ _ =>
          obtain ⟨_, h, _⟩ := hem; subst h
          exact ⟨(fun hc => by cases hc), (fun _ _ h' => by cases h')⟩
        | invertKEM _ _ =>
          obtain ⟨_, h, _⟩ := hem; subst h
          exact ⟨(fun hc => by cases hc), (fun _ _ h' => by cases h')⟩
        | registerCorrupt _ _ => exact False.elim hem
      · exact ih s h3
  | clear _ ih => exact ih

private theorem getKey_of_at?_rn {tr : ExecTrace} {p : Participant} {i : Nat}
    {k : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes}
    (h : tr.at? i = some (Symbolic.Swarm.CREF.TR.StE p { kind := k, sk })) :
    ((DY.Libsignal.PQXDH.getKey p i k).run tr).1 = some sk := by
  unfold DY.Libsignal.PQXDH.getKey
  simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
    DY.getEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, h,
    Symbolic.Swarm.CREF.TR.StE, ↓reduceIte, _root_.guard, DY.Traceful.run_pure]

private theorem bobStartOk_key_prov_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {bobBk : Option HwBytes}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {b_in : HwBytes} {p : PreKeyFields}
    (hprov : BobKeyProvKg ks.alice ks.bob tr)
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hp : parsePreKeyWire b_in = some p)
    (hopk_match : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen interp ks S g
      b_in ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList))
    (hpath : DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg interp ks S g tr bobBk
      (.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx) b_in) :
    w.ikB = randTerm 5 32 ∧
    w.spk = randTerm 10 32 ∧
    w.ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32) ∧
    (∀ kid pqskTerm, p.kyberPreKeyId = some kid →
      DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks kid = some pqskTerm →
      w.pqsk = pqskTerm) ∧
    (p.preKeyId = none → w.opk = none) ∧
    (∀ id opkTerm, p.preKeyId = some id →
      DY.Libsignal.Composed.Refinement.Keygen.bobOpkTerm? ks id = some opkTerm →
      w.opk = some opkTerm) := by
  have hpf := hpath p hp
  refine ⟨hprov.1 kh.ik w.ikB w.hik, hprov.2.1 kh.spk w.spk w.hspk,
    hprov.2.2 regA w.ikAPk w.vkA w.honest w.hreg, ?_, ?_, ?_⟩
  · intro kid pqskTerm hkid hpqT
    have hgk := hpf.2.2.1 kid pqskTerm hkid hpqT
    rw [getKey_of_at?_rn w.hpq] at hgk
    exact Option.some.inj hgk
  · intro hnone
    cases hopk : w.opk with
    | none => rfl
    | some o =>
      rw [hopk] at hopk_match
      obtain ⟨_, p', id, hp', hid, _⟩ := hopk_match
      rw [hp] at hp'; cases Option.some.inj hp'
      rw [hnone] at hid; cases hid
  · intro id opkTerm hid hopkT
    obtain ⟨h, hkh, hgk⟩ := hpf.2.2.2 id opkTerm hid hopkT
    have hst := w.hopk
    unfold Symbolic.Swarm.CREF.StOpt at hst
    rw [hkh] at hst
    cases hopk : w.opk with
    | none => rw [hopk] at hst; exact False.elim hst
    | some o =>
      rw [hopk] at hst
      rw [getKey_of_at?_rn hst] at hgk
      exact congrArg some (Option.some.inj hgk)

private theorem mem_bobDoneLrBaseKeysKg_of_eventLoggedAt_rn {tr : ExecTrace}
    {b' a' : Participant} {ikB ikA spkSk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {doneIdx : Nat}
    (hev : tr.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) doneIdx)
    (hpq : pqpk = DY.PQKem.kemPk (randTerm 16 64)) :
    ek ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr := by
  have hlt : doneIdx < tr.length := DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hev
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
  refine List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt, ?_⟩
  simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  have hget : tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent doneIdx =
      some (.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) := by
    simp only [DY.Trace.getEventAt_eq_1, hev]
  simp only [hget, hpq, ↓reduceIte]

private theorem mem_bobDonePqPksKg_of_eventLoggedAt_rn {tr : ExecTrace}
    {b' a' : Participant} {ikB ikA spkSk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {doneIdx : Nat}
    (hev : tr.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) doneIdx) :
    pqpk ∈ DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr := by
  have hlt : doneIdx < tr.length := DY.Trace.EventLoggedAt_implies_i_le_length _ _ _ hev
  unfold DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
  refine List.mem_filterMap.mpr ⟨doneIdx, List.mem_range.mpr hlt, ?_⟩
  simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  have hget : tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent doneIdx =
      some (.BobDone b' a' ikB ikA spkSk pqpk opk ek ct keys) := by
    simp only [DY.Trace.getEventAt_eq_1, hev]
  rw [hget]

/-- Universal multi-key pre-start skipped-key freshness across all `1 + ks.nB` Kyber pre-keys
(`kpkId = 1` last-resort via `bobDoneLrBaseKeysKg`, and `kpkId ∈ 2..=ks.nB+1` one-time via
`bobDonePqPksKg`). -/
private theorem rpk_skipped_fresh_kg_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {p : PreKeyFields} {kid : BitVec 32}
    (hreach : tr.Reachable reachability)
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hfresh : DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg interp ks S g tr p)
    (hγ_ek : p.baseKey.take 33 = ecKey (gamma interp S g w.ek))
    (hkid : p.kyberPreKeyId = some kid)
    (hpq_eq : DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks kid = some w.pqsk) :
    ∀ j < w.msg.counter.toNat,
      DY.Libsignal.TripleRatchet.receiverKeyUsedB tr
        ((Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo ks.bob)
        (DY.Libsignal.TripleRatchet.kdfCk (DY.Libsignal.TripleRatchet.chainKeyAt
          (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false := by
  intro j _
  apply Symbolic.Swarm.CREF.CliPure.TR.receiverKeyUsedB_false_of_no_messageKey_tr
  intro pqSalt n rIdx pIdx i hev
  obtain ⟨_, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach).eventOK _ ⟨i, hev⟩
  obtain ⟨ikm_w, e_w, he_w_def, hikm_w_def, _, hroot_w⟩ :=
    Symbolic.Swarm.CREF.CliPure.rpkSF_bobRatchetedChain_root w
  have hck_eq : DY.Libsignal.TripleRatchet.chainKeyAt
      (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j =
      DY.Libsignal.TripleRatchet.chainKeyAt ck₀ n.toNat :=
    Symbolic.Swarm.COMPOSED.CompTermAlgebra.kdfCk_snd_inj hseed
  have hck₀_eq : ck₀ =
      (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.chainKeyAt_root_inj
      hroot_w.isChainRoot hroot.isChainRoot hck_eq).1.symm
  subst hck₀_eq
  have hikm_eq : ikm = ikm_w := (hroot.eq_iff hroot_w).2.1
  have hs_resp : ((Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo ks.bob).initiator = false := rfl
  obtain ⟨_, _, hrole⟩ := hs
  simp only [hs_resp, Bool.false_eq_true, ↓reduceIte] at hrole
  obtain ⟨b', a', t_spk, ikB', ikA', spkSk', pqsk', opk', ek', ct', dh4', e',
    _, _, hne_ik_spk, hevB, _, _, hikm', _⟩ := hrole
  obtain ⟨sB, sS, sQ, oB, eB, _, _, _, _, _, h_pqpk, _, _, hcan', hdecB, hkeysB, -⟩ :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hreach).bobDone
      _ _ _ _ _ _ _ _ _ _ doneIdx hevB
  have hikm_B_eq :
      ikm = DY.Libsignal.PQXDH.pqxdhIkm (DY.Libsignal.PQXDH.agree ikA' sS)
        (DY.Libsignal.PQXDH.agree ek' sB) (DY.Libsignal.PQXDH.agree ek' sS)
        (oB.map (DY.Libsignal.PQXDH.agree ek' ·)) eB :=
    Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhKdf_rk_inj
      (congrArg DY.Libsignal.PQXDH.HandshakeKeys.rk hkeysB)
  have h_eB_eq : eB = e_w := by
    have hI := Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj
      (hdecB ▸ Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_bobKemShare sQ ct')
      (he_w_def ▸ Symbolic.Swarm.COMPOSED.CompTermAlgebra.view_concat_bobKemShare w.pqsk w.ct)
      (hikm_B_eq.symm.trans (hikm_eq.trans hikm_w_def))
    exact hI.2.2.2.2
  have hpqpk_eq : DY.PQKem.kemPk pqsk' = DY.PQKem.kemPk w.pqsk := by
    rw [h_pqpk]
    rw [hdecB, he_w_def] at h_eB_eq
    rcases hd1 : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sQ ct') with _ | ss1 <;>
    rcases hd2 : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct) with _ | ss2 <;>
      rw [hd1, hd2] at h_eB_eq
    · simp only [Option.getD_none] at h_eB_eq
      exact congrArg DY.PQKem.kemPk (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_inj.mp h_eB_eq).1
    · simp only [Option.getD_none, Option.getD_some] at h_eB_eq
      obtain ⟨e2, _, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd2
      exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq)
    · simp only [Option.getD_none, Option.getD_some] at h_eB_eq
      obtain ⟨e1, _, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd1
      exact False.elim (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemRejKey_ne_kemEncap_snd _ _ _ _ h_eB_eq.symm)
    · simp only [Option.getD_some] at h_eB_eq
      obtain ⟨e1, _, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd1
      obtain ⟨e2, _, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hd2
      exact (Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemEncap_snd_inj h_eB_eq).1
  unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg at hfresh
  rw [hkid] at hfresh
  by_cases h1 : kid = 1#32
  · simp only [h1, ↓reduceIte] at hfresh
    have hw_lr : w.pqsk = randTerm 16 64 := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? at hpq_eq
      simp only [h1, ↓reduceIte, Option.some.injEq] at hpq_eq
      exact hpq_eq.symm
    have hikm_eq' :
        DY.Libsignal.PQXDH.pqxdhIkm
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ikA') spkSk')
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ek') ikB')
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key ek') spkSk') dh4' e' =
        DY.Libsignal.PQXDH.pqxdhIkm
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ikAPk) w.spk)
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ek) w.ikB)
          (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key w.ek) w.spk)
          (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) e_w := by
      simpa only [DY.Libsignal.PQXDH.agree] using hikm'.symm.trans (hikm_eq.trans hikm_w_def)
    have hparts := Symbolic.Swarm.COMPOSED.CompTermAlgebra.pqxdhIkm_inj_parts hikm_eq'
    have hdh2_eq := hparts.2.1
    have hdh3_eq := hparts.2.2.1
    have hspk_eq : spkSk' = w.spk := Classical.byContradiction fun hne_spk => by
      obtain ⟨hek₁, hek₂⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_of_sk_ne hne_spk hdh3_eq
      rw [hek₁, hek₂] at hdh2_eq
      rcases Symbolic.Swarm.COMPOSED.CompTermAlgebra.dh_eq_dh_dhPk_cases hdh2_eq with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hne_spk (Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj h1').symm
      · exact hne_ik_spk h2'
    subst hspk_eq
    have hx_eq : DY.X25519.normalizeX25519Key ek' = DY.X25519.normalizeX25519Key w.ek :=
      Symbolic.Swarm.COMPOSED.CompRatchet.dh_right_inj hdh3_eq
    have hek_eq : ek' = w.ek := by
      rw [← Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_of_isCanonicalKey hcan',
          ← Symbolic.Swarm.COMPOSED.CompTermAlgebra.x25519Key_of_isCanonicalKey w.hcan, hx_eq]
    subst hek_eq
    exact hfresh w.ek (mem_bobDoneLrBaseKeysKg_of_eventLoggedAt_rn hevB (hpqpk_eq.trans (congrArg _ hw_lr))) hγ_ek
  · simp only [h1, ↓reduceIte, hpq_eq] at hfresh
    exact hfresh (hpqpk_eq ▸ mem_bobDonePqPksKg_of_eventLoggedAt_rn hevB)

/-- Multi-key KEM shared-secret concretization under `GhostAndSemMatchKeygenSetup` and
`¬ KyberMismatchOnKeygen` (valid for all `1 + ks.nB` Bob Kyber pre-keys). -/
private theorem gamma_bobKemShare_kg_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    {x : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg}
    {kid : BitVec 32} {pqskTerm : DY.Bytes} {seed ct_wire : HwBytes}
    (hsetup : DY.Libsignal.Composed.Refinement.Keygen.GhostAndSemMatchKeygenSetup interp
      CryptoGames.MLKEM.kyber1024KeyPair ks S g)
    (hnkm : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks S g p x)
    (hkid : p.kyberPreKeyId = some kid)
    (hpqT : DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks kid = some pqskTerm)
    (hseed : DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed? ks.coinsB ks.nB kid = some seed)
    (hseed_mem : seed ∈ DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds ks)
    (hγ_pq : gamma interp S g pqskTerm = seed)
    (hct_p : p.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey ct_wire))
    (hct_len : ct_wire.length = 1568)
    (hct_x : gamma interp S g x.ct = ct_wire) :
    gamma interp S g ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskTerm x.ct)).getD
      (DY.PQKem.kemRejKey pqskTerm x.ct)) =
    (interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol
      [(CryptoGames.MLKEM.kyber1024KeyPair seed).2, ct_wire]).getD [] := by
  have hpk_gamma : gamma interp S g (DY.PQKem.kemPk pqskTerm) =
      (CryptoGames.MLKEM.kyber1024KeyPair seed).1 := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_kemPk_kg, hγ_pq]
    exact (hsetup.2 seed hseed_mem).1
  cases hdec : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskTerm x.ct) with
  | none =>
    dsimp only [Option.getD]
    rw [Symbolic.Proofs.Keygen.SemFix.gamma_kemRejKey_seed64, hγ_pq, hct_x]
    exact (hsetup.2 seed hseed_mem).2 ct_wire hct_len
  | some ss =>
    dsimp only [Option.getD]
    obtain ⟨eTerm, hct_eq, hss_eq⟩ :=
      Symbolic.Swarm.CREF.Stage1Kyber.errToOption_kemDecap_eq_some_iff.mp hdec
    have hct_gamma :
        (if (gamma interp S g eTerm).length = 32 then
          ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
            [(CryptoGames.MLKEM.kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).take 1568
         else []) = ct_wire := by
      rw [← hct_x, hct_eq, Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss =
        if (gamma interp S g eTerm).length = 32 then
          ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
            [(CryptoGames.MLKEM.kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).drop 1568
        else [] := by
      rw [hss_eq, Symbolic.Swarm.CREF.Stage1Kyber.gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_cases h32 : (gamma interp S g eTerm).length = 32
      · exact h32
      · simp only [h32, ↓reduceIte] at hct_gamma
        rw [← hct_gamma] at hct_len
        simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    cases henc : interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [(CryptoGames.MLKEM.kyber1024KeyPair seed).1, gamma interp S g eTerm] with
    | none =>
      rw [henc] at hct_gamma
      simp only [Option.getD_none, List.take_nil] at hct_gamma
      rw [← hct_gamma] at hct_len; simp at hct_len
    | some out =>
      rw [henc, Option.getD_some] at hct_gamma hss_gamma
      have hdec_eq : interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol
          [(CryptoGames.MLKEM.kyber1024KeyPair seed).2, ct_wire] = some (out.drop 1568) := by
        by_contra hne
        exact hnkm ⟨kid, pqskTerm, seed, eTerm, ct_wire, out.drop 1568, hkid, hpqT, hseed,
          hct_eq, he_len, hct_p, by rw [henc]; simp [hct_gamma], hne⟩
      rw [hdec_eq]
      dsimp only
      exact hss_gamma

private theorem stateRel_of_fields_kg_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st : TRState}
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {st0 : SessionState HwBytes} {sc : CryptoGames.LibsignalSession.SenderChain}
    (hs : s.state = st0)
    (hver : st0.sessionVersion = 4#32)
    (hpn : st.pn = 0)
    (hns : st.ns = 0)
    (hrecv : st.recv = [])
    (hpc : st0.previousCounter = 0)
    (hrc : st0.receiverChains = [])
    (hsc : st0.senderChain = some sc)
    (hck_idx : sc.chainKey.index = 0#32)
    (hloc : st0.localIdentity.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey ((gamma interp S g st.myIk).drop 1))
    (hrem : (st0.remoteIdentity.map IdentityKey.serialize).getD [] =
      Symbolic.Swarm.CREF.TR.serializedKey ((gamma interp S g st.peerIk).drop 1))
    (hrk : keyToBytes32 st0.rootKey = gamma interp S g st.rk)
    (hpub : sc.ratchetKey.publicKey.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol
        [DY.Libsignal.TripleRatchet.Refinement.clamp (gamma interp S g st.dhs)]).getD []))
    (hpriv : sc.ratchetKey.privateKey.bytes.toList =
      DY.Libsignal.TripleRatchet.Refinement.clamp (gamma interp S g st.dhs))
    (hck : keyToBytes32 sc.chainKey.key = gamma interp S g st.cks)
    (hpq : st0.pqRatchetState = gamma interp S g st.spqr) :
    Symbolic.Swarm.CREF.TR.StateRel interp S g st
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s) := by
  refine ⟨rfl, ?_⟩
  unfold Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
    Symbolic.Swarm.CREF.TR.eraseSkipped Symbolic.Swarm.CREF.TR.eraseUnmodelled
    Symbolic.Swarm.CREF.TR.sessionOf
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec
    Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
  rw [hs, hver, hpn, hns, hrecv, hpc, hrc, hsc, hloc, hrem, hrk, hpq]
  dsimp only [Option.map_some, List.map_nil]
  rw [hpub, hpriv, hck_idx, hck]
  rfl

/-- Multi-key, zero-`ProtocolSetupWF` initial `StateRel` on `bobInitSt` for `r = syntheticSetupKg_rn`. -/
private theorem rpkT1_rel0_kg_rn {interp' : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interp')
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kseed : HwBytes} {opkSec? : Option HwBytes}
    {S : OpaqueSymbolSemantics} (hInit : S.init = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp')
    {g : Ghost} {tr : ExecTrace} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    {p : PreKeyFields} {ct_wire : HwBytes}
    (hikB_eq : w.ikB = randTerm 5 32)
    (hspk_eq : w.spk = randTerm 10 32)
    (hikA_eq : w.ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32))
    (hγ_ikA : gamma interp' S g (randTerm 0 32) =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA)
    (hγ_ikB : gamma interp' S g (randTerm 5 32) =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
    (hγ_spk : gamma interp' S g (randTerm 10 32) =
      DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB)
    (hspk_len : (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB).length = 32)
    (hγ_ek : gamma interp' S g w.ek = Symbolic.Swarm.CREF.TR.ekBytes p)
    (hγ_opk : Option.map (gamma interp' S g) (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) =
      p.preKeyId.map (fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes (syntheticSetupKg_rn ks kseed opkSec?) 6)
        (Symbolic.Swarm.CREF.TR.ekBytes p)))
    (hγ_kem : gamma interp' S g
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
        (DY.PQKem.kemRejKey w.pqsk w.ct)) =
      (DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp'
        (syntheticSetupKg_rn ks kseed opkSec?) ct_wire).getD [])
    (hct_p : p.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey ct_wire))
    (s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)))
    (hinv : Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp'
      (syntheticSetupKg_rn ks kseed opkSec?) p s.state) :
    Symbolic.Swarm.CREF.TR.StateRel interp' S g
      (Symbolic.Swarm.CREF.bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
        (Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkSessionNorm
          (Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' (syntheticSetupKg_rn ks kseed opkSec?)) s)) := by
  let r := syntheticSetupKg_rn ks kseed opkSec?
  let sN := Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkSessionNorm
    (Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r) s
  have hinvN := Symbolic.Swarm.CREF.CliPure.rpkN_acceptSt0ModelInvs_norm
    (Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r) hinv
  obtain ⟨ct_wire', hst0_ver, hst0_rc, hct_eq, _, _, _, hik_eq, hloc_eq, hst0_rk,
    ⟨pubKp, hst0_sc⟩, hst0_pq⟩ := hinvN
  have hct_same : ct_wire' = ct_wire := by
    rw [hct_p] at hct_eq
    have h1 := Option.some.inj hct_eq
    unfold DY.Libsignal.Composed.Refinement.kyberKey at h1
    exact (List.cons.inj h1).2.symm
  subst hct_same
  have hsec := syntheticSetupKg_rn_secretBytes ks hwf kseed opkSec?
  have hsec0 : DY.Libsignal.Composed.Refinement.secretBytes r 0 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA := hsec.1
  have hsec1 : DY.Libsignal.Composed.Refinement.secretBytes r 1 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB := hsec.2.1
  have hsec2 : DY.Libsignal.Composed.Refinement.secretBytes r 2 =
      DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB := hsec.2.2.1
  have hkeys_eq : w.keys = DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
      (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32))
      (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
      (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·))
      ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
        (DY.PQKem.kemRejKey w.pqsk w.ct))) := by
    have hag := w.hagree
    unfold DY.Libsignal.PQXDH.bobAgreement at hag
    simp only [Pure.pure, Option.some.injEq] at hag
    rw [hikB_eq, hspk_eq, hikA_eq] at hag
    exact hag.symm
  have hγ_ikAPk : gamma interp' S g (DY.DiffieHellman.dhPk (randTerm 0 32)) =
      DY.Libsignal.Composed.Refinement.pubBytes interp'
        (DY.Libsignal.Composed.Refinement.secretBytes r 0) := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg, hγ_ikA, hsec0]
  have hikm_gamma :
      gamma interp' S g (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32))
        (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
        (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·))
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
          (DY.PQKem.kemRejKey w.pqsk w.ct))) =
      Symbolic.Swarm.CREF.TR.pqxdhIkmBytes
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 2)
          (DY.Libsignal.Composed.Refinement.pubBytes interp'
            (DY.Libsignal.Composed.Refinement.secretBytes r 0)))
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 1) (Symbolic.Swarm.CREF.TR.ekBytes p))
        (Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 2) (Symbolic.Swarm.CREF.TR.ekBytes p))
        (p.preKeyId.map (fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 6) (Symbolic.Swarm.CREF.TR.ekBytes p)))
        ((DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r ct_wire').getD []) := by
    rw [Symbolic.Swarm.CREF.TR.gamma_pqxdhIkm, hγ_opk,
      Symbolic.Swarm.CREF.TR.gamma_agree interp' hEq,
      Symbolic.Swarm.CREF.TR.gamma_agree interp' hEq,
      Symbolic.Swarm.CREF.TR.gamma_agree interp' hEq,
      hγ_ikAPk, hγ_ikB, hγ_spk, ← hsec1, ← hsec2, hγ_ek, hγ_kem]
    rfl
  obtain ⟨hrk_gamma, hck_gamma, hpqr_gamma⟩ := by
    have hk := Symbolic.Swarm.CREF.TR.gamma_pqxdhKdf interp' S g
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
        (DY.Libsignal.PQXDH.agree w.ek (randTerm 5 32))
        (DY.Libsignal.PQXDH.agree w.ek (randTerm 10 32))
        (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·))
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
          (DY.PQKem.kemRejKey w.pqsk w.ct)))
    rw [← hkeys_eq, hikm_gamma] at hk
    exact hk
  rw [← hck_gamma] at hst0_sc
  have hpub0_len : (DY.Libsignal.Composed.Refinement.pubBytes interp'
      (DY.Libsignal.Composed.Refinement.secretBytes r 0)).length = 32 :=
    hEq.x25519_public_key_length _
  have hpub1_len : (DY.Libsignal.Composed.Refinement.pubBytes interp'
      (DY.Libsignal.Composed.Refinement.secretBytes r 1)).length = 32 :=
    hEq.x25519_public_key_length _
  have hclamp2_len : (DY.Libsignal.TripleRatchet.Refinement.clamp
      (DY.Libsignal.Composed.Refinement.secretBytes r 2)).length = 32 := by
    unfold DY.Libsignal.TripleRatchet.Refinement.clamp; simp [hsec2, hspk_len]
  have hrk_len : (gamma interp' S g w.keys.rk).length = 32 := by
    rw [hrk_gamma]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hck_len : (gamma interp' S g w.keys.ck).length = 32 := by
    rw [hck_gamma]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hpub_ser : pubKp.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey ((interp' DY.Libsignal.Refinement.x25519PublicKeySymbol
        [DY.Libsignal.TripleRatchet.Refinement.clamp
          (gamma interp' S g w.out.spkSk)]).getD []) := by
    have hpk_eq : pubKp = Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r := by
      have hsc_def : sN.state.senderChain =
          s.state.senderChain.map (fun sc =>
            { sc with ratchetKey :=
                { sc.ratchetKey with publicKey := Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r } }) := rfl
      rw [hst0_sc] at hsc_def
      cases hs0 : s.state.senderChain with
      | none => rw [hs0] at hsc_def; cases hsc_def
      | some sc0 =>
        rw [hs0, Option.map_some] at hsc_def
        injection hsc_def with hsc_eq
        exact congrArg (fun sc => sc.ratchetKey.publicKey) hsc_eq
    rw [hpk_eq, Symbolic.Swarm.CREF.CliPure.rpkSpkPub_serialize hEq r]
    show _ = Symbolic.Swarm.CREF.TR.serializedKey ((interp' DY.Libsignal.Refinement.x25519PublicKeySymbol
      [DY.Libsignal.TripleRatchet.Refinement.clamp (gamma interp' S g w.spk)]).getD [])
    rw [hspk_eq, hγ_spk, hsec2]
  have hofFn_toList : ∀ (l : HwBytes), l.length = 32 →
      (List.Vector.ofFn (n := 32) (fun i => l.getD i.val 0#8)).toList = l := by
    intro l hl
    apply List.ext_getElem
    · simp [hl]
    · intro n _h1 h2
      simp only [List.Vector.toList_ofFn, List.getElem_ofFn]
      simp [List.getD_eq_getElem?_getD, h2]
  have hid_ser_ofFn : ∀ (b : HwBytes), (DY.Libsignal.Composed.Refinement.pubBytes interp' b).length = 32 →
      (IdentityKey.mk ⟨List.Vector.ofFn (fun i : Fin 32 =>
        (DY.Libsignal.Composed.Refinement.pubBytes interp' b).getD i.val 0#8)⟩).serialize =
      Symbolic.Swarm.CREF.TR.serializedKey
        ((ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp' b)).drop 1) := by
    intro b hb
    unfold IdentityKey.serialize CryptoGames.LibsignalSession.PublicKey.serialize
      Symbolic.Swarm.CREF.TR.serializedKey ecKey
    rw [hofFn_toList _ hb]
    rfl
  have hloc_ser : sN.state.localIdentity.serialize =
      Symbolic.Swarm.CREF.TR.serializedKey ((gamma interp' S g
        (Symbolic.Swarm.CREF.bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk
          w.msg.ratchetKey).myIk).drop 1) := by
    dsimp only [Symbolic.Swarm.CREF.bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out,
      Symbolic.Swarm.CREF.bobOut]
    rw [hloc_eq, hikB_eq, Symbolic.Swarm.CREF.TR.gamma_serializedIk,
      Symbolic.Proofs.Keygen.SlotEnv.gamma_dhPk_kg, hγ_ikB, ← hsec1]
    exact hid_ser_ofFn (DY.Libsignal.Composed.Refinement.secretBytes r 1) hpub1_len
  have hrem_ser : (sN.state.remoteIdentity.map IdentityKey.serialize).getD [] =
      Symbolic.Swarm.CREF.TR.serializedKey ((gamma interp' S g
        (Symbolic.Swarm.CREF.bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk
          w.msg.ratchetKey).peerIk).drop 1) := by
    dsimp only [Symbolic.Swarm.CREF.bobInitSt, Symbolic.Swarm.CREF.BobStartOk.out,
      Symbolic.Swarm.CREF.bobOut]
    rw [hik_eq, Option.map_some, Option.getD_some, hikA_eq,
      Symbolic.Swarm.CREF.TR.gamma_serializedIk, hγ_ikAPk]
    exact hid_ser_ofFn (DY.Libsignal.Composed.Refinement.secretBytes r 0) hpub0_len
  have hrk_ser : keyToBytes32 sN.state.rootKey = gamma interp' S g w.keys.rk := by
    rw [hst0_rk, ← hrk_gamma,
      Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ hrk_len]
  have hpriv_ser :
      (List.Vector.ofFn (n := 32) (fun i =>
        (DY.Libsignal.TripleRatchet.Refinement.clamp
          (DY.Libsignal.Composed.Refinement.secretBytes r 2)).getD i.val 0#8)).toList =
      DY.Libsignal.TripleRatchet.Refinement.clamp (gamma interp' S g w.out.spkSk) := by
    rw [hofFn_toList _ hclamp2_len]
    show DY.Libsignal.TripleRatchet.Refinement.clamp
        (DY.Libsignal.Composed.Refinement.secretBytes r 2) =
      DY.Libsignal.TripleRatchet.Refinement.clamp (gamma interp' S g w.spk)
    rw [hspk_eq, hγ_spk, hsec2]
  have hck_ser : keyToBytes32 (CryptoGames.HKDF.bytesToKey32 (gamma interp' S g w.keys.ck)) =
      gamma interp' S g w.keys.ck :=
    Proofs.libsignal.RngG.CliPure.DecCrypto.keyToBytes32_bytesToKey32_of_length_eq_32 _ hck_len
  have hpq_ser : sN.state.pqRatchetState =
      gamma interp' S g (DY.Spqr.spqrInit w.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) := by
    rw [hst0_pq, ← hpqr_gamma, Symbolic.Swarm.CREF.CliPure.gamma_spqrInit_aux,
      Symbolic.Swarm.CREF.CliPure.gamma_spqrParams_b2a_aux, hInit]
  exact stateRel_of_fields_kg_rn (s := sN) (st0 := sN.state) rfl hst0_ver rfl rfl rfl rfl
    hst0_rc hst0_sc rfl hloc_ser hrem_ser hrk_ser hpub_ser hpriv_ser hck_ser hpq_ser

/-- Trace-generic `RpkRecRel` for `bobStartTr` (replacing `rpkRR_skipped_T3_run` in
`AcceptRecRelT1PureA.rpkT1_core` with trace-generic `AcceptRecRelPure.rpkRR_skipped_T3`). -/
private theorem rpkT1_core_tr_rn {interp' : ExternInterpretation}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interp')
    {p : PreKeyFields} {d pt : HwBytes} {sm : DY.Libsignal.HwEvents.StateAndMessage}
    (hD : Symbolic.Swarm.CREF.CliPure.AcceptD.AcceptTieD interp' r p d pt sm)
    {tr : ExecTrace} {a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr r.bob a kh regA mh pqIdx spqrMsgIdx)
    (hreach : tr.Reachable reachability)
    (hrel0 : ∀ s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
      Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r p s.state →
      Symbolic.Swarm.CREF.TR.StateRel interp' S g
        (Symbolic.Swarm.CREF.bobInitSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk w.msg.ratchetKey)
        (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
          (Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkSessionNorm
            (Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r) s)))
    (hRkLen : (gamma interp' S g w.keys.rk).length = 32)
    (hDhsLen : (gamma interp' S g w.spk).length = 32)
    (hTheir : p.inner.senderRatchetKey =
      ⟨DY.Libsignal.TripleRatchet.Refinement.vec32 (gamma interp' S g w.msg.ratchetKey)⟩)
    (hPkLen : (gamma interp' S g w.msg.ratchetKey).length = 32)
    (hRng : g.σ tr.length 32 = d) (hdLen : d.length = 32)
    (hCtr : UInt32.ofBitVec p.inner.counter = w.msg.counter)
    (hSpqr : ∀ (st0 : SessionState HwBytes) (newPqr : HwBytes) (key : CryptoGames.HKDF.Salt),
      Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r p st0 →
      (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone
          (DY.Libsignal.Refinement.sha256CompressFunction interp')
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp')
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp')).recv
        st0.pqRatchetState p.inner.pqRatchet = Except.ok (newPqr, key) →
      gamma interp' S g w.spqr' = newPqr)
    (hfresh : ∀ j < w.msg.counter.toNat,
      DY.Libsignal.TripleRatchet.receiverKeyUsedB tr
        ((Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo r.bob)
        (DY.Libsignal.TripleRatchet.kdfCk (DY.Libsignal.TripleRatchet.chainKeyAt
          (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2
        (UInt32.ofNat j) 2 = false) :
    Symbolic.Swarm.CREF.RpkRecRel interp' S g
      (Symbolic.Swarm.CREF.bobStartTr tr r.bob a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      r.bob (Symbolic.Swarm.CREF.rpkR_finalSt w) sm.state := by
  obtain ⟨st0, st', _expected, ⟨_, f248, _hscope, hbin, hsm⟩, hinv, _hsk, hdec⟩ := hD
  have hrc0 : st0.receiverChains = [] := by
    obtain ⟨_, _, h, -⟩ := hinv; exact h
  obtain ⟨_remIk, tr_out, _hRem, hTr, hSt2⟩ :=
    Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv hdec
  obtain ⟨ck0, r1_0, r2, mkGen, newPqrState, pqrKey,
      hEnsure, hConsume, hspqr, hMac, _hDec, hTrOut⟩ :=
    Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv hTr
  have hst' : st' = { st0 with
      rootKey := r2.rootKey, previousCounter := r2.previousCounter,
      senderChain := r2.senderChain, receiverChains := r2.receiverChains,
      pqRatchetState := newPqrState, pendingPreKey := false } := by
    rw [hSt2, hTrOut]
  have ⟨ck, ck_adv, ck_next, r1, r_adv, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet⟩ :
      ∃ ck ck_adv ck_next r1 r_adv,
        (Proofs.libsignal.RngG.R3.ratchetStateOf st0).findReceiverChainKey
          p.inner.senderRatchetKey = .ok none ∧
        CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.RatchetState.dhRatchetStep
          (Proofs.libsignal.Hooks2.cryptoOf' interp')
          p.inner.senderRatchetKey
          (Symbolic.Swarm.CREF.CliPure.RpkCli.pureCoinsOf d))
          (Proofs.libsignal.RngG.R3.ratchetStateOf st0) = (.ok ck, r1) ∧
        ¬ (p.inner.counter < ck.index) ∧
        (p.inner.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps ∧
        CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.RatchetState.advanceChain
          (DY.Libsignal.Refinement.sha256CompressFunction interp')
          p.inner.senderRatchetKey p.inner.counter
          (p.inner.counter - ck.index).toNat ck) r1 = (.ok ck_adv, r_adv) ∧
        ck_adv.nextChainKey (DY.Libsignal.Refinement.sha256CompressFunction interp') =
          .ok ck_next ∧
        CryptoGames.LibsignalSession.Mut.exec (CryptoGames.LibsignalSession.RatchetState.setReceiverChainKey
          p.inner.senderRatchetKey ck_next) r_adv = (.ok (), r2) := by
    cases Proofs.libsignal.RngG.R3.decryptOkBranch_of_ensure_consume hEnsure hConsume hMac with
    | skipped ck' hFind _ _ _ =>
      obtain ⟨_, rc', _, hrc', _, _⟩ :=
        Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
      have hmem : rc' ∈ st0.receiverChains := List.mem_of_getElem? hrc'
      rw [hrc0] at hmem; cases hmem
    | existing ck' _ _ _ hFind _ _ _ _ _ _ _ =>
      obtain ⟨_, rc', _, hrc', _, _⟩ :=
        Proofs.libsignal.RngG.CliPure.R3.findReceiverChainKey_ok_some _ _ _ hFind
      have hmem : rc' ∈ st0.receiverChains := List.mem_of_getElem? hrc'
      rw [hrc0] at hmem; cases hmem
    | ratchet ck ck_adv ck_next r1 r_adv hFind hDh hNotLt hJump hAdv hNext hSet _ _ =>
      obtain ⟨_, _, _, _, _, _, _, hr1_eq⟩ := Proofs.libsignal.RngG.R3.dhRatchetStep_ok_inv hDh
      have hJump' : (p.inner.counter - ck.index).toNat ≤
          CryptoGames.LibsignalSession.maxForwardJumps := by
        have hmfj : r1.maxForwardJumps = CryptoGames.LibsignalSession.maxForwardJumps := by
          rw [hr1_eq]
        omega
      exact ⟨ck, ck_adv, ck_next, r1, r_adv, hFind, hDh, hNotLt, hJump', hAdv, hNext, hSet⟩
  let s0 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
    { state := st0, pendingPreKey := none, pendingKyberPreKey := none,
      aliceBaseKey := p.baseKey.take 33, remoteRegistrationId := f248,
      localRegistrationId := r.regIdB }
  have h := Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep
    interp' S g hEq (s := s0) (P := Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r)
    (hrel := hrel0 s0 hinv) (hRkLen := hRkLen) (hDhsLen := hDhsLen)
    (hCkLens := by intro c hc; simp [Symbolic.Swarm.CREF.bobInitSt] at hc)
    (hTheir := hTheir) (hPkLen := hPkLen) (hRng := hRng) (hRngLen := hdLen)
    (hspqr' := hSpqr st0 newPqrState pqrKey hinv hspqr)
    (hFindNone := hFind) (hStep := hDh) (hNotLt := hNotLt) (hJump := hJump)
    (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
  rw [Symbolic.Swarm.CREF.CliPure.rpkT1_trDh_bobInitSt] at h
  dsimp only at h
  obtain ⟨-, mks', seed, c', hcons, -, -, -, -, -, -, -, hRel, hRcMem, hMks'⟩ := h
  rw [hCtr] at hcons
  have hc2 : some (seed, c') = some (w.seed, w.c') := hcons.symm.trans w.hcons
  simp only [Option.some.injEq, Prod.mk.injEq] at hc2
  obtain ⟨rfl, rfl⟩ := hc2
  let s1 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
    Symbolic.Swarm.CREF.CliPure.bobNewSession st' (p.baseKey.take 33) f248 r.regIdB
  have hs1_eq : s1 = { s0 with
      state := { s0.state with
        rootKey := r2.rootKey, previousCounter := r2.previousCounter,
        senderChain := r2.senderChain, receiverChains := r2.receiverChains,
        pqRatchetState := newPqrState, pendingPreKey := false }
      pendingPreKey := none, pendingKyberPreKey := none } := by
    dsimp only [s1, Symbolic.Swarm.CREF.CliPure.bobNewSession, s0]
    rw [hst']
  have hbytes : sm.state = recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s1) :=
    Symbolic.Swarm.CREF.CliPure.rpkT1_recordBytes_of_binSessionInv hbin hsm
  have hRc1 : ∀ rc ∈ s1.state.receiverChains,
      rc = ⟨p.inner.senderRatchetKey, some ck_next, mks'⟩ := by
    intro rc hrc
    rw [hs1_eq] at hrc
    rcases hRcMem rc hrc with h | h
    · have h' : rc ∈ st0.receiverChains := h
      rw [hrc0] at h'; simp at h'
    · exact h
  have hidx : (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).index = 0 := rfl
  refine ⟨Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s1, hbytes, by rw [hs1_eq]; exact hRel, ?_, ?_⟩
  · intro c hc k hk
    change c ∈ s1.state.receiverChains.map Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec at hc
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hc
    obtain rfl := hRc1 rc hrc
    change k ∈ mks'.map (fun mk => (mk.counter, mk.seed)) at hk
    obtain ⟨mk, hmk, rfl⟩ := List.mem_map.1 hk
    obtain ⟨j, hj, -, hctr, -, hseed, -⟩ := hMks' mk hmk
    have hctr' : UInt32.ofBitVec mk.counter = UInt32.ofNat j := by
      rw [hctr, hidx]; simp
    have hj' : j < w.msg.counter.toNat := by
      rw [hCtr, hidx] at hj; simpa using hj
    obtain ⟨hlog, hsk, hrk⟩ :=
      Symbolic.Swarm.CREF.CliPure.rpkRR_skipped_T3 tr hreach r.bob a w.out w.msg w.c' w.spqr'
        w.key w.seed w.pqSalt w.m hj' (hfresh j hj')
    have hsi : (Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo r.bob =
        (Symbolic.Swarm.CREF.bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk
          w.msg.ratchetKey (randTerm tr.length 32)).sessionInfo r.bob := rfl
    refine ⟨w.msg.ratchetKey, 2,
      (Symbolic.Swarm.CREF.bobStartPreSkipTr tr r.bob a w.out w.msg w.key).length +
        w.msg.counter.toNat + 2,
      (Symbolic.Swarm.CREF.bobStartPreSkipTr tr r.bob a w.out w.msg w.key).length + j,
      (DY.Libsignal.TripleRatchet.kdfCk (DY.Libsignal.TripleRatchet.chainKeyAt
        (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).chainKey j)).2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi, hctr']; exact hlog
    · rw [hsk]; rfl
    · rw [hsi, hctr', hrk]; rfl
    · exact hseed.symm
    · show p.inner.senderRatchetKey.serialize = _
      rw [hTheir]
      unfold CryptoGames.LibsignalSession.PublicKey.serialize Symbolic.Swarm.CREF.TR.serializedKey
      congr 1
      exact Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _ hPkLen
    · dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt,
        Symbolic.Swarm.CREF.bobRatchetedChain,
        DY.Libsignal.TripleRatchet.setRecvChain, DY.Libsignal.TripleRatchet.findRecvChain, List.map]
      by_cases h : (w.msg.ratchetKey == w.c'.ratchetKey) = true
      · have heq : w.c'.ratchetKey = w.msg.ratchetKey := (beq_iff_eq.mp h).symm
        simp [heq]
      · simp [h]
  · exact Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.nodup_and_lt_of_dhRatchetStep_tr
      (s := s0) (s' := s1) hFind hDh hNotLt hAdv hNext hSet
      (congrArg (fun x => x.state.receiverChains) hs1_eq)
      (by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [s0, hrc0, Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
            Swarm.Phase0WholeFunctionBridge.sessionToSessionRec])

private theorem trKeyShape_rpkR_finalSt_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hdhs : (gamma interp S g (randTerm tr.length 32)).length = 32) :
    Symbolic.Swarm.CREF.TR.TRKeyShape interp S g (Symbolic.Swarm.CREF.rpkR_finalSt w) := by
  refine ⟨hdhs, ?_, ?_, ?_⟩
  · dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt]
    unfold DY.Libsignal.TripleRatchet.createChain DY.X25519.agree
      DY.Libsignal.TripleRatchet.kdfRk DY.Libsignal.TripleRatchet.hkdfBlock1
      DY.Libsignal.TripleRatchet.hkdfBlock2
    dsimp only; rw [Symbolic.Swarm.CREF.TR.gamma_hmac]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  · dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt]
    rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk]; rfl
  · dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt]
    rw [Symbolic.Swarm.CREF.TR.gamma_serializedIk]; rfl

private theorem rpkR_final_current_tr_rn {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    let tr' := Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
    ∃ stateIdx,
      ((DY.PersistentLocalState.getLocalState b stateIdx : Traceful TRState).run tr').1 =
        some (Symbolic.Swarm.CREF.rpkR_finalSt w) ∧
      isCurrentSnapshot tr' stateIdx = true := by
  intro tr'
  obtain ⟨tr₀, htr⟩ := Symbolic.Swarm.CREF.rpkR_bobStartTr_last w
  refine ⟨tr₀.length, ?_, ?_⟩
  · rw [show tr' = tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (Symbolic.Swarm.CREF.rpkR_finalSt w)) from htr]
    exact Symbolic.Swarm.CREF.TR.RecvDec.getLocalState_append_stEntry_at_length tr₀ b
      (Symbolic.Swarm.CREF.rpkR_finalSt w)
  · rw [show tr' = tr₀.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE b (Symbolic.Swarm.CREF.rpkR_finalSt w)) from htr]
    exact Symbolic.Swarm.CREF.TR.RecvDec.isCurrentSnapshot_append_stEntry_at_length tr₀ b
      (Symbolic.Swarm.CREF.rpkR_finalSt w)

private theorem bobStartTr_roleSnapshots_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob)
    {tr : ExecTrace} {a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob a kh regA mh pqIdx spqrMsgIdx)
    (hrole : Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks tr) :
    Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks
      (Symbolic.Swarm.CREF.bobStartTr tr ks.bob a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  intro p st i hat
  rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, hat0⟩ | ⟨_, rfl, rfl⟩
  · exact hrole p st i hat0
  · exact (decide_eq_false (Ne.symm hne)).symm

private theorem bobStartTr_nsBound_rn {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {sent : List HwBytes}
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hns : Symbolic.Proofs.Keygen.SlotEnv.TRNsBoundKg tr sent) :
    Symbolic.Proofs.Keygen.SlotEnv.TRNsBoundKg
      (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      sent := by
  intro p stateIdx st hget
  rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst] at hget
  rcases hat : ((Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed
      w.pqSalt w.m).at? stateIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; dsimp only at hget
    split_ifs at hget with hqp
    · injection hget with hst_eq; subst hqp hst_eq
      rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, hat0⟩ | ⟨_, _, rfl⟩
      · exact hns q stateIdx st' (by
          rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst, hat0]; simp)
      · exact Nat.zero_le _

private theorem bobStartTr_frame_rn {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    Symbolic.Swarm.CREF.CliPure.b2Frame b tr
      (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have h1 := Symbolic.Swarm.CREF.CliPure.b2_next_bobStart (m := DY.Libsignal.Composed.Refinement.Move.bobStart b a kh regA mh pqIdx spqrMsgIdx 0)
    (Symbolic.Swarm.CREF.CliPure.b2FrameFx b tr) rfl (Symbolic.Swarm.CREF.CliPure.b2Frame_refl b tr)
  rwa [w.next_eq 0] at h1

private theorem bobStartTr_recordEntryInv_other_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a p : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {bs : HwBytes} (hp : p ≠ b)
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hrec : Symbolic.Proofs.Keygen.SlotEnv.RecordEntryInvKg interp S g tr p bs) :
    Symbolic.Proofs.Keygen.SlotEnv.RecordEntryInvKg interp S g
      (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      p bs := by
  have hf := bobStartTr_frame_rn w
  obtain ⟨rec, st, stateIdx, hb, hget, hcur, hrel, hsk, hks, hnd⟩ := hrec
  refine ⟨rec, st, stateIdx, hb, Symbolic.Swarm.CREF.CliPure.b2Frame_getLocalState hf hget,
    Symbolic.Swarm.CREF.CliPure.b2Frame_isCurrentSnapshot hf hp hget hcur, hrel, ?_, hks, hnd⟩
  intro c hc k hk
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk c hc k hk
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, Symbolic.Swarm.CREF.CliPure.b2Frame_eventLoggedAt hf hlog,
    Symbolic.Swarm.CREF.CliPure.b2Frame_skippedKeyUsedB hf hsu,
    Symbolic.Swarm.CREF.CliPure.b2Frame_receiverKeyUsedB hf hp hru, hgam, hsrk, hfind⟩

private theorem bobStartTr_recordCanon_alice_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hne : ks.alice ≠ ks.bob) {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg} {bs : HwBytes}
    (hreach : tr.Reachable reachability)
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hcan : Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks S g tr initIds ks.alice bs) :
    Symbolic.Proofs.Keygen.SlotEnv.RecordCanonOrPendingKg interp ks S g
      (Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)
      initIds ks.alice bs := by
  let tr' := Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
  have hf := bobStartTr_frame_rn w
  have hv := Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach
  rcases hcan with ⟨hsteady, hnone⟩ | ⟨_, hpend⟩ | harch
  · left
    refine ⟨hsteady, fun st stateIdx hget hcur => ?_⟩
    rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst] at hget
    rcases hat : (tr'.at? stateIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with _ | ⟨⟨q, st'⟩⟩
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; dsimp only at hget
      split_ifs at hget with hqa
      · injection hget with hst_eq; subst hqa hst_eq
        rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hat with ⟨hlt, hat0⟩ | ⟨_, hab, _⟩
        · have hget0 : ((DY.PersistentLocalState.getLocalState ks.alice stateIdx : Traceful TRState).run tr).1 = some st' := by
            rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst, hat0]; simp
          have hcur0 : isCurrentSnapshot tr stateIdx = true := by
            simp only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur ⊢
            rw [hat0]; rw [hat] at hcur; dsimp only at hcur ⊢
            rw [List.all_eq_true] at hcur ⊢
            intro j hj
            rw [List.mem_range'_1] at hj
            have hj' : j ∈ List.range' (stateIdx + 1) (tr'.length - (stateIdx + 1)) := by
              rw [List.mem_range'_1]
              have hlen := DY.Trace.length_le tr tr' hf.1
              omega
            have hc := hcur j hj'
            rwa [Symbolic.Swarm.CREF.CliPure.b2_at?_lt hf.1 (by omega : j < tr.length)] at hc
          have hppk0 := hnone st' stateIdx hget0 hcur0
          have hnoHs : Symbolic.Proofs.Swarm.UA.PendingPreKey.NoNewHsFrom ks.alice tr.length tr' := by
            have hstep := Symbolic.Proofs.Swarm.UA.PendingPreKey.noNewHs_step (alice := ks.alice)
              (n₀ := tr.length) (tr := tr)
              (s := Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
              ⟨(fun _ _ _ _ h => by cases h),
               (fun _ _ _ _ _ _ h => by injection h with hba; exact hne hba.symm)⟩
              ⟨Nat.le_refl _, fun _ h1 h2 _ _ _ => by omega⟩
            have hnext : (Step.bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx).next tr = tr' := by
              rw [step_bobStart_next_eq_move_rn, w.next_eq 0]
            rwa [hnext] at hstep
          rw [Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat,
            Symbolic.Proofs.Swarm.UA.PendingPreKey.sessionHasDecrypted_of_le hf.1 (Nat.le_of_lt hlt),
            Symbolic.Proofs.Swarm.UA.PendingPreKey.ppkOf_eq_of_noHs hv hf.1 hnoHs rfl,
            ← Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_ppkOf hat0]
          exact hppk0
        · exact False.elim (hne hab)
  · right; left
    obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, hget, hcur, hinit, hpeer, hek, hct, hppk, rest⟩ := hpend
    exact ⟨rfl, sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
      h1, h2, h3, Symbolic.Swarm.CREF.CliPure.b2Frame_getLocalState hf hget,
      Symbolic.Swarm.CREF.CliPure.b2Frame_isCurrentSnapshot hf hne hget hcur,
      hinit, hpeer, Symbolic.Swarm.CREF.CliPure.b2Frame_getMessageSentAt hf hek,
      Symbolic.Swarm.CREF.CliPure.b2Frame_getMessageSentAt hf hct,
      Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_mono hv hf.1 hppk, rest⟩
  · right; right; exact harch

private theorem bobStartTr_pendingPreKey_bob_none_rn {ks : KeygenSetup} (hne : ks.alice ≠ ks.bob)
    {tr : ExecTrace} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : Symbolic.Swarm.CREF.BobStartOk tr ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx)
    (hreach' : (Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr'
      w.key w.seed w.pqSalt w.m).Reachable reachability)
    (hrole' : Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks
      (Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr'
        w.key w.seed w.pqSalt w.m)) :
    let tr' := Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr'
      w.key w.seed w.pqSalt w.m
    ∀ st stateIdx,
      ((DY.PersistentLocalState.getLocalState ks.bob stateIdx : Traceful TRState).run tr').1 = some st →
      isCurrentSnapshot tr' stateIdx = true →
      DY.Libsignal.Composed.Refinement.pendingPreKey tr' stateIdx = none := by
  intro tr' st stateIdx hget _
  rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst] at hget
  rcases hat : (tr'.at? stateIdx : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; dsimp only at hget
    split_ifs at hget with hqb
    · injection hget with hst_eq; subst hqb hst_eq
      have hinit : st'.initiator = false := by
        rw [hrole' ks.bob st' stateIdx hat]; exact decide_eq_false (Ne.symm hne)
      exact Symbolic.Proofs.Swarm.UA.PendingPreKey.pendingPreKey_eq_none_of_initiator_false
        (Symbolic.Proofs.Swarm.UA.PendingPreKey.handshakeSessionValid_reachable hreach') hat hinit

private theorem skippedKeySrcLt_of_noNewSk_rn {α : Type} {x : Traceful α}
    (hx : Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk x) {tr : ExecTrace}
    (h : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (x.run tr).2.val :=
  fun s pk n seed rIdx src i hev =>
    Nat.lt_of_lt_of_le (h s pk n seed rIdx src i (hx tr s pk n seed rIdx src i hev))
      (DY.Trace.length_le tr (x.run tr).2.val (x.run tr).2.property)

private theorem noNewSk_genPrekeyPairs_rn (p : Participant) (hId : Nat) :
    ∀ n, Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk
      (DY.Libsignal.Composed.Refinement.Keygen.genPrekeyPairs p hId n)
  | 0 => Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.pure ()
  | n + 1 =>
    Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind (noNewSk_genPrekeyPairs_rn p hId n) fun _ =>
      Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genOneTimePrekey p) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey p hId) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.pure ()

private theorem skippedKeySrcLt_setupTraceN_rn (ks : KeygenSetup) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt
      (DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks) := by
  unfold DY.Libsignal.Composed.Refinement.Keygen.setupTraceN
    DY.Libsignal.Composed.Refinement.Keygen.setupActN
  refine skippedKeySrcLt_of_noNewSk_rn ?_ fun _ _ _ _ _ _ i hev => by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hev
    have hlt := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hev
    rw [DY.Trace.length_eq_1] at hlt; omega
  exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
    (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity ks.alice) fun hA =>
    Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
      (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity ks.bob) fun hB =>
      Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey ks.bob hB) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey ks.bob hB) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (noNewSk_genPrekeyPairs_rn ks.bob hB ks.nB) fun _ =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
              (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey ks.alice hA) fun _ =>
              Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
                (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey ks.alice hA) fun _ =>
                noNewSk_genPrekeyPairs_rn ks.alice hA ks.nA

private theorem skippedKeySrcLt_step_next_rn (s : Step) {tr : ExecTrace}
    (h : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (s.next tr) := by
  have hmv : ∀ (c : DY.ReachabilityConfig) [DY.ReachabilityConfig.HasStep c reachability]
      (x : c.Input) (m : DY.Libsignal.Composed.Refinement.Move),
      s.toInput = DY.Libsignal.Composed.Refinement.stepIn c x →
      ((c.step x).2.run tr).2.val = m.next tr →
      Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt (s.next tr) := by
    intro c _ x m hto hact
    rw [step_next_eq_rn (c := c) s x hto, hact]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next m h
  cases s with
  | network msg =>
    exact hmv DY.Network.reachability msg (.attackerSend msg) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn])
  | registerIdentity p =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.registerIdentity.reachability) (.registerIdentity p) p rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.registerIdentity p) h
  | registerCorruptIdentity p skIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.registerCorruptIdentity.reachability) (.registerCorruptIdentity p skIdx) (p, skIdx) rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (by
      change Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk
        (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx)
      unfold DY.Libsignal.PQXDH.registerCorruptIdentity
      exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.requireTracePredicate _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun _ =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.logEventPQ _) fun _ =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.logEventPQ _) h
  | genSignedPrekey b i =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.genSignedPrekey.reachability) (.genSignedPrekey b i) (b, i) rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genSignedPrekey b i) h
  | genPQPrekey b i =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.genPQPrekey.reachability) (.genPQPrekey b i) (b, i) rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genPQPrekey b i) h
  | genOneTimePrekey b =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.genOneTimePrekey.reachability) (.genOneTimePrekey b) b rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.genOneTimePrekey b) h
  | aliceStart a b idS regB bh =>
    exact hmv DY.Libsignal.Composed.aliceStart.reachability (a, b, idS, regB, bh)
      (.aliceStart a b idS regB bh 0) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | bobStart b a kh regA mh pq spqr =>
    rw [step_bobStart_next_eq_move_rn]
    exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.skippedKeySrcLt_move_next _ h
  | messageEncrypt me stH cl pq =>
    exact hmv DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stH, cl, pq)
      (.encrypt me stH cl pq none) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | messageEncryptAbort me stH =>
    exact hmv DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stH)
      (.encryptAbort me stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | messageDecrypt me stH msgIdx pq spqr =>
    exact hmv DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stH, msgIdx, pq, spqr)
      (.decrypt me stH msgIdx pq spqr false) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | messageDecryptSkipped me stH msgIdx skIdx pq spqr =>
    exact hmv DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stH, msgIdx, skIdx, pq, spqr) (.decryptSkipped me stH msgIdx skIdx pq spqr false) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | exposeKey me stH k =>
    exact hmv DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stH, k)
      (.exposeKey me stH k) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | exposeSpqr me stH =>
    exact hmv DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stH)
      (.exposeSpqr me stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | exposeSkipped skIdx =>
    exact hmv DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx (.exposeSkipped skIdx) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | compromiseIK p stH =>
    exact hmv DY.Libsignal.PQXDH.compromiseIK.reachability (p, stH) (.compromiseIK p stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | compromiseSPK b stH =>
    exact hmv DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stH) (.compromiseSPK b stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | compromisePQSPK b stH =>
    exact hmv DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stH) (.compromisePQSPK b stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | compromiseOPK b stH =>
    exact hmv DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stH) (.compromiseOPK b stH) rfl
      (by unfold DY.Libsignal.Composed.Refinement.Move.next DY.Libsignal.Composed.Refinement.Move.act
          rw [traceful_bind_pure_snd_rn]; rfl)
  | breakDH =>
    exact hmv DY.Libsignal.PQXDH.breakDH.reachability () .brkDH rfl rfl
  | breakKEM =>
    exact hmv DY.Libsignal.PQXDH.breakKEM.reachability () .brkKEM rfl rfl
  | invertDH pkIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertDH.reachability) (.invertDH pkIdx) pkIdx rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (by
      change Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk (DY.Libsignal.PQXDH.invertDH pkIdx)
      unfold DY.Libsignal.PQXDH.invertDH
      refine Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.guardTrace _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun pk => ?_
      cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
      | none => exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.failure
      | some sk => exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.sendMessage sk) h
  | invertKEM pkIdx =>
    rw [step_next_eq_rn (c := DY.Libsignal.PQXDH.invertKEM.reachability) (.invertKEM pkIdx) pkIdx rfl]
    exact skippedKeySrcLt_of_noNewSk_rn (by
      change Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk (DY.Libsignal.PQXDH.invertKEM pkIdx)
      unfold DY.Libsignal.PQXDH.invertKEM
      exact Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
        (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.guardTrace _) fun _ =>
        Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
          (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.receiveMessage _) fun pk =>
          Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.bind
            (Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.monadLiftErr _) fun sk =>
            Symbolic.Swarm.CREF.CliPure.RpkCli.Skr.NoNewSk.sendMessage sk) h

private theorem skippedKeySrcLt_runSteps_rn :
    ∀ (ss : List Step) {tr : ExecTrace},
      Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr →
      Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt
        (DY.Libsignal.Composed.Refinement.runSteps ss tr)
  | [], _, h => h
  | s :: ss, _, h => skippedKeySrcLt_runSteps_rn ss (skippedKeySrcLt_step_next_rn s h)

private theorem skippedKeySrcLt_runTraceN_rn (ks : KeygenSetup) (ss : List Step) :
    Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt
      (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ss) :=
  skippedKeySrcLt_runSteps_rn ss (skippedKeySrcLt_setupTraceN_rn ks)

private theorem bobStartTr_availableStates_rn {ks : KeygenSetup} {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hle : DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks ≤ tr)
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    ∀ st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks
        (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m),
      st ∈ DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen ks tr ∨
      st = Symbolic.Swarm.CREF.rpkR_finalSt w := by
  intro st hst
  unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
    DY.Libsignal.Composed.Refinement.Keygen.storedStatesN at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, hi_mem, hi_map⟩ := List.mem_filterMap.mp hls
  unfold DY.ExecTrace.getLocalStateAt at hi_map
  rw [Option.map_eq_some_iff] at hi_map
  obtain ⟨⟨⟨p', st'⟩⟩, hat, rfl⟩ := hi_map
  rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hat with ⟨hlt, hat0⟩ | ⟨_, _, rfl⟩
  · left
    unfold DY.Libsignal.Composed.Refinement.Keygen.availableStatesKeygen
      DY.Libsignal.Composed.Refinement.Keygen.storedStatesN
    refine List.mem_map.mpr ⟨⟨p', st'⟩, List.mem_filterMap.mpr ⟨i, ?_, ?_⟩, rfl⟩
    · unfold DY.Libsignal.Composed.Refinement.newIndices at hi_mem ⊢
      rw [List.mem_range'_1] at hi_mem ⊢
      have hlen_le := DY.Trace.length_le _ _ hle
      omega
    · unfold DY.ExecTrace.getLocalStateAt; rw [hat0]; rfl
  · exact Or.inr rfl

private theorem bobStartTr_cHist_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hle : DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks ≤ tr)
    (hsrc : Symbolic.Swarm.CREF.CliPure.TR.SkippedKeySrcLt tr)
    (w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx)
    (hch : Symbolic.Proofs.Keygen.SlotEnv.CHistKg interp ks S g tr)
    (hlen : (gamma interp S g w.msg.ratchetKey).length = 32)
    (hlow : DY.X25519.isLowOrderKey ((gamma interp S g w.msg.ratchetKey).map BitVec.toNat) = false) :
    Symbolic.Proofs.Keygen.SlotEnv.CHistKg interp ks S g
      (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have hav := bobStartTr_availableStates_rn hle w
  have hrecv_st : ∀ c ∈ (Symbolic.Swarm.CREF.rpkR_finalSt w).recv,
      (gamma interp S g c.ratchetKey).length = 32 ∧
      DY.X25519.isLowOrderKey ((gamma interp S g c.ratchetKey).map BitVec.toNat) = false := by
    intro c hc
    have hrk : w.c'.ratchetKey = w.msg.ratchetKey :=
      Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey
        (Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk)
        w.c' w.msg.counter w.seed w.hcons
    dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt,
      DY.Libsignal.TripleRatchet.setRecvChain, Symbolic.Swarm.CREF.bobRatchetedChain, List.map] at hc
    simp only [hrk, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hc
    subst hc
    rw [hrk]
    exact ⟨hlen, hlow⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st hst c hc
    rcases hav st hst with h0 | rfl
    · exact hch.1 st h0 c hc
    · exact (hrecv_st c hc).1
  · intro st hst c hc
    rcases hav st hst with h0 | rfl
    · exact hch.2.1 st h0 c hc
    · exact (hrecv_st c hc).2
  · intro s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog hst₀ hrc c_m hc_m
    let c := Symbolic.Swarm.CREF.bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk
    let st_r := Symbolic.Swarm.CREF.bobRatchetedSt a w.out.ikB w.out.ikA w.out.keys w.out.spkSk
      w.msg.ratchetKey (randTerm tr.length 32)
    let tr_hs := Symbolic.Swarm.CREF.bobStartPreSkipTr tr b a w.out w.msg w.key
    let skipped := w.msg.counter.toNat - c.index.toNat
    let childIdx := tr_hs.length + skipped + 2
    let tr1 := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr (st_r.sessionInfo b)
      w.msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr_hs
    have hlog_tr1 : tr1.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
      rw [DY.Trace.EventLoggedAt_eq_1]
      have hlog' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog
      unfold Symbolic.Swarm.CREF.bobStartTr at hlog'
      dsimp only at hlog'
      rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2] at hlog'
      rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry _ _ rfl] at hlog'
      rcases Nat.lt_or_ge i' (tr1.length + 1) with hlt1 | hge1
      · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt _ _
          (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hlog'
        rcases Nat.lt_or_ge i' tr1.length with hlt0 | hge0
        · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt _ _ hlt0] at hlog'
          exact hlog'
        · have heq0 : i' = tr1.length := by omega
          subst heq0; rw [DY.Trace.at?_append] at hlog'; nomatch hlog'
      · rcases Nat.eq_or_lt_of_le hge1 with heq1 | hgt1
        · have hlen_rcv : tr1.length + 1 =
              (tr1.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE
                (.Received b st_r.peer w.msg.ratchetKey w.msg.counter w.m))).length := by
            simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
          rw [← heq1, hlen_rcv, DY.Trace.at?_append] at hlog'; nomatch hlog'
        · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le _ (by
            dsimp only [tr1, childIdx, skipped, tr_hs, st_r, c] at hgt1
            simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hlog'
          nomatch hlog'
    rcases Nat.lt_or_ge i' tr_hs.length with hi_lt | hi_ge
    · have hlog_hs : tr_hs.EventLoggedAt
          (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
        rw [DY.Trace.EventLoggedAt_eq_1]
        have hlog_tr1' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog_tr1
        rwa [Symbolic.Swarm.CREF.TR.RecvDec.at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi_lt]
          at hlog_tr1'
      have hlog0 := Symbolic.Swarm.CREF.CliPure.rpkBH_eventLoggedAt_skippedKeyStored_preSkip
        tr b a w.out w.msg w.key s' pk' n' seed' rIdx' src' i' hlog_hs
      have hsrc_lt : src' < tr.length := hsrc s' pk' n' seed' rIdx' src' i' hlog0
      rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨_, hst_tr⟩ | ⟨hsrc_eq, _, _⟩
      · exact hch.2.2.1 s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog0 hst_tr hrc c_m hc_m
      · have hle_hs := Symbolic.Swarm.CREF.bksS_length_preSkip tr b a w.out w.msg w.key
        omega
    · have hlog_tr1' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog_tr1
      have hi_lt1 : i' < tr1.length := Symbolic.Proofs.Keygen.SlotEnv.lt_length_of_at?_some hlog_tr1'
      have htr1_len : tr1.length = tr_hs.length + skipped :=
        Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_length _ _ _ _ _ _ _ _
      have hj_lt : i' - tr_hs.length < skipped := by omega
      have hi_eq : i' = tr_hs.length + (i' - tr_hs.length) := by omega
      have hat_add := Symbolic.Swarm.CREF.TR.RecvDec.at?_trEntry_logSkippedKeysTr_add
        (st_r.sessionInfo b) w.msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr_hs hj_lt
      rw [hi_eq, hat_add] at hlog_tr1'
      injection hlog_tr1' with hE; injection hE with hE'
      injection hE' with _ hpk_eq _ _ _ hsrc_eq
      subst hpk_eq hsrc_eq
      rcases Symbolic.Swarm.CREF.rpkBH_trStateStoredAt_bobStartTr w hst₀ with ⟨hsrc_lt, _⟩ | ⟨_, _, rfl⟩
      · have hle_hs := Symbolic.Swarm.CREF.bksS_length_preSkip tr b a w.out w.msg w.key
        dsimp only [childIdx, tr_hs] at hsrc_lt; omega
      · have hrk : w.c'.ratchetKey = w.msg.ratchetKey :=
          Symbolic.Swarm.CREF.CliPure.TR.RecRecvRkOkStart.consumeMessageKey_ratchetKey c w.c'
            w.msg.counter w.seed w.hcons
        have hfind : DY.Libsignal.TripleRatchet.findRecvChain
            (Symbolic.Swarm.CREF.rpkR_finalSt w).recv w.msg.ratchetKey = some w.c' := by
          dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt,
            DY.Libsignal.TripleRatchet.setRecvChain, DY.Libsignal.TripleRatchet.findRecvChain,
            List.map, Symbolic.Swarm.CREF.bobRatchetedChain]
          simp [hrk]
        have hrc_false : DY.Libsignal.TripleRatchet.recvChainFor
            (Symbolic.Swarm.CREF.rpkR_finalSt w).toDRState w.msg.ratchetKey = some (w.c', false) :=
          Symbolic.Swarm.CREF.CliPure.TR.recvChainFor_eq_some_false_of_findRecvChain_some hfind
        rw [hrc_false] at hrc; nomatch hrc
  · intro st hst
    rcases hav st hst with h0 | rfl
    · exact hch.2.2.2 st h0
    · dsimp only [Symbolic.Swarm.CREF.rpkR_finalSt, Symbolic.Swarm.CREF.bobRatchetedSt,
        DY.Libsignal.TripleRatchet.setRecvChain, Symbolic.Swarm.CREF.bobRatchetedChain, List.map]
      simp

private theorem bobDone_append_non_pq_rn {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) = none) :
    DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg (tr.append x) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr ∧
    DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg (tr.append x) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr := by
  have hlen : (tr.append x).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hget : ∀ i, (tr.append x).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
      tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i := by
    intro i
    simp only [DY.Trace.getEventAt_eq_1]
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry tr x hnone i]
  have hlast : (tr.append x).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none := by
    rw [hget]; simp only [DY.Trace.getEventAt_eq_1]
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr (Nat.le_refl _)]
  constructor
  · unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hlast]
    simp only [List.append_nil]
    exact List.filterMap_congr fun i _ => by rw [hget i]
  · unfold DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hlast]
    simp only [List.append_nil]
    exact List.filterMap_congr fun i _ => by rw [hget i]

private theorem bobDone_append_pq_rn (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent) :
    DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr ++
        (match ev with
         | .BobDone _ _ _ _ _ pqpk _ ek _ _ =>
           if pqpk = DY.PQKem.kemPk (randTerm 16 64) then [ek] else []
         | _ => []) ∧
    DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)) =
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr ++
        (match ev with
         | .BobDone _ _ _ _ _ pqpk _ _ _ _ => [pqpk]
         | _ => []) := by
  have hlen : (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hget_lt : ∀ i < tr.length,
      (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)).getEventAt DY.Libsignal.PQXDH.PQXDHEvent i =
        tr.getEventAt DY.Libsignal.PQXDH.PQXDHEvent i := by
    intro i hi
    simp only [DY.Trace.getEventAt_eq_1]
    rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr _ hi]
  have hget_self : (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)).getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length =
      some ev := by
    simp only [DY.Trace.getEventAt_eq_1]
    rw [DY.Trace.at?_append]
  constructor
  · unfold DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hget_self]
    congr 1
    · exact List.filterMap_congr fun i hi => by rw [hget_lt i (List.mem_range.mp hi)]
    · cases ev <;> simp
      split_ifs <;> rfl
  · unfold DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hget_self]
    congr 1
    · exact List.filterMap_congr fun i hi => by rw [hget_lt i (List.mem_range.mp hi)]
    · cases ev <;> simp

private theorem bobDone_logSkippedKeysTr_rn (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
          (Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr s pk rIdx src ck n k tr) =
        DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr ∧
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
          (Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr s pk rIdx src ck n k tr) =
        DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | k + 1, ck, n, tr => by
    unfold Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
    have hstep := bobDone_append_non_pq_rn tr
      (Symbolic.Swarm.COMPOSED.CompTrace.TREvE
        (.SkippedKeyStored s pk n (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx src)) rfl
    have ih := bobDone_logSkippedKeysTr_rn s pk rIdx src k
      (DY.Libsignal.TripleRatchet.kdfCk ck).1 (n + 1)
      (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TREvE
        (.SkippedKeyStored s pk n (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx src)))
    exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

private theorem opkUsedB_append_non_pq_rn {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace)
    (x : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option PqEvEntryRn) = none)
    (p : Participant) (opk : DY.Bytes) :
    DY.Libsignal.PQXDH.opkUsedB (tr.append x) p opk = DY.Libsignal.PQXDH.opkUsedB tr p opk :=
  Symbolic.Swarm.CREF.bsr_opkUsedB_append_nonEvent hnone

private theorem opkUsedB_append_pq_rn (tr : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (p : Participant) (opk : DY.Bytes) :
    DY.Libsignal.PQXDH.opkUsedB (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)) p opk =
      (DY.Libsignal.PQXDH.opkUsedB tr p opk ||
        match ev with
        | .OPKUsed q opk' => decide (q = p ∧ opk' = opk)
        | _ => false) := by
  unfold DY.Libsignal.PQXDH.opkUsedB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
    DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
  have hlen : (tr.append (Symbolic.Swarm.CREF.TR.EvE ev)).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  congr 1
  · rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rwa [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr _ (List.mem_range.mp hi)] at h
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rwa [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr _ (List.mem_range.mp hi)]
  · rw [DY.Trace.at?_append]
    cases ev <;> rfl

private theorem opkUsedB_logSkippedKeysTr_rn (s : DY.Libsignal.TripleRatchet.SessionInfo)
    (pk : DY.Bytes) (rIdx src : Nat) (p : Participant) (opk : DY.Bytes) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      DY.Libsignal.PQXDH.opkUsedB
          (Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr s pk rIdx src ck n k tr) p opk =
        DY.Libsignal.PQXDH.opkUsedB tr p opk
  | 0, _, _, _ => rfl
  | k + 1, ck, n, tr => by
    unfold Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
    rw [opkUsedB_logSkippedKeysTr_rn s pk rIdx src p opk k _ _,
      opkUsedB_append_non_pq_rn tr _ rfl]

/-- Exact evolution of `bobDoneLrBaseKeysKg`, `bobDonePqPksKg`, and `opkUsedB` across
`bobStartTr` (for arbitrary `1 + ks.nB` Kyber pre-keys and `ks.nB` OPKs). -/
private theorem bobStartTr_bobDone_and_opkUsed_rn (tr : ExecTrace) (b a : Participant)
    (o : DY.Libsignal.PQXDH.BobHandshakeOut) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (c' : DY.Libsignal.TripleRatchet.RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    let tr' := Symbolic.Swarm.CREF.bobStartTr tr b a o msg c' spqr' key seed pqSalt m
    DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr' =
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr ++
        (if o.pqpk = DY.PQKem.kemPk (randTerm 16 64) then [o.ek] else []) ∧
    DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr' =
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr ++ [o.pqpk] ∧
    ∀ p opk, DY.Libsignal.PQXDH.opkUsedB tr' p opk =
      (DY.Libsignal.PQXDH.opkUsedB tr p opk ||
        match o.opk with
        | some opkPk => decide (b = p ∧ opkPk = opk)
        | none => false) := by
  intro tr'
  have hpre_bd :
      DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg
          (Symbolic.Swarm.CREF.bobStartPreSkipTr tr b a o msg key) =
        DY.Libsignal.Composed.Refinement.Keygen.bobDoneLrBaseKeysKg tr ++
          (if o.pqpk = DY.PQKem.kemPk (randTerm 16 64) then [o.ek] else []) ∧
      DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg
          (Symbolic.Swarm.CREF.bobStartPreSkipTr tr b a o msg key) =
        DY.Libsignal.Composed.Refinement.Keygen.bobDonePqPksKg tr ++ [o.pqpk] := by
    unfold Symbolic.Swarm.CREF.bobStartPreSkipTr
    dsimp only
    constructor
    · rw [(bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_append_non_pq_rn _ _ rfl).1,
        (bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_append_pq_rn _ _).1]
      cases o.opk with
      | none =>
        dsimp only
        rw [(bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_append_non_pq_rn _ _ rfl).1]
      | some opkPk =>
        dsimp only
        rw [(bobDone_append_pq_rn _ _).1, List.append_nil,
          (bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_append_non_pq_rn _ _ rfl).1]
    · rw [(bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_append_non_pq_rn _ _ rfl).2,
        (bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_append_pq_rn _ _).2]
      cases o.opk with
      | none =>
        dsimp only
        rw [(bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_append_non_pq_rn _ _ rfl).2]
      | some opkPk =>
        dsimp only
        rw [(bobDone_append_pq_rn _ _).2, List.append_nil,
          (bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_append_non_pq_rn _ _ rfl).2]
  have hpre_opk : ∀ p opk,
      DY.Libsignal.PQXDH.opkUsedB (Symbolic.Swarm.CREF.bobStartPreSkipTr tr b a o msg key) p opk =
        (DY.Libsignal.PQXDH.opkUsedB tr p opk ||
          match o.opk with
          | some opkPk => decide (b = p ∧ opkPk = opk)
          | none => false) := by
    intro p opk
    unfold Symbolic.Swarm.CREF.bobStartPreSkipTr; dsimp only
    rw [opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_append_non_pq_rn _ _ rfl,
      opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_append_pq_rn]
    simp only [Bool.or_false]
    cases o.opk with
    | none =>
      dsimp only
      rw [opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_append_non_pq_rn _ _ rfl, Bool.or_false]
    | some opkPk =>
      dsimp only
      rw [opkUsedB_append_pq_rn, opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_append_non_pq_rn _ _ rfl]
  refine ⟨?_, ?_, fun p opk => ?_⟩
  · dsimp only [tr']; unfold Symbolic.Swarm.CREF.bobStartTr; dsimp only
    rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2]
    rw [(bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_append_non_pq_rn _ _ rfl).1,
      (bobDone_append_non_pq_rn _ _ rfl).1, (bobDone_logSkippedKeysTr_rn ..).1, hpre_bd.1]
  · dsimp only [tr']; unfold Symbolic.Swarm.CREF.bobStartTr; dsimp only
    rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2]
    rw [(bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_append_non_pq_rn _ _ rfl).2,
      (bobDone_append_non_pq_rn _ _ rfl).2, (bobDone_logSkippedKeysTr_rn ..).2, hpre_bd.2]
  · dsimp only [tr']; unfold Symbolic.Swarm.CREF.bobStartTr; dsimp only
    rw [(Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run _ _ _ _ _ _ _ _).2]
    rw [opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_append_non_pq_rn _ _ rfl,
      opkUsedB_append_non_pq_rn _ _ rfl, opkUsedB_logSkippedKeysTr_rn, hpre_opk]

/-! ## 4. Slot 5 Assembly (`recv_prekey_no_step_explained`) -/

private theorem validCliAddress_text_len_le_fileCapBytes_rn {a : Address}
    (ha : ValidCliAddress a) :
    (CryptoVerification.SignalSession.textBytes a.text).length ≤
      CryptoVerification.SignalSession.fileCapBytes := by
  have ha' : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress a := ⟨ha.1, ha.2.1, ha.2.2⟩
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha']
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha').2
  unfold CryptoVerification.SignalSession.fileCapBytes
  omega

private theorem encodeDirForAddrs_nonBaseKeys_length_le_fileCapBytes_rn {W : PEParams}
    {aA aB myAddr peerAddr : Address} {st : PqParty}
    (hmy : ValidCliAddress myAddr)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧
        g₀.session = g.session) :
    ∀ f ∈ encodeDirForAddrs W myAddr peerAddr st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes := by
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W myAddr peerAddr (validCliAddress_text_len_le_fileCapBytes_rn hmy)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st
      (fun x g hs => by
        obtain ⟨g₀, hR₀, hs₀⟩ := hsess x g hs
        exact ⟨g₀, reachPqWithAddrs_of_reachPqFor_rn hR₀, hs₀⟩)
  intro f hf hnbk
  have hmem : f ∈ LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
      W myAddr peerAddr st := by
    unfold encodeDirForAddrs at hf
    unfold LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | h1 | h1 | h1 | h1 | h1 | h1
    · left; simp [cliTextBytes_eq_signalTextBytes]
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; exact h1
    · right; right; right; right; left; exact h1
    · right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; right; right
      rcases h1 with ⟨l, ⟨⟨i, k, seen⟩, hklr, rfl⟩, hfl⟩
      rcases List.mem_cons.mp hfl with rfl | htail
      · exact ⟨_, ⟨(i, k, seen), hklr, rfl⟩, List.mem_cons_self ..⟩
      · split at htail
        · cases htail
        · rw [List.mem_singleton] at htail
          exact False.elim (hnbk i (congrArg Prod.fst htail))
  exact hcap f hmem hnbk

private theorem wfPqFor_of_partyInvFor_bounded_rn {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot}
    (h : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp P ks accepted p st d)
    (hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg d) :
    PqxdhPartyInSpecDomainFor P ks.aliceAddr ks.bobAddr st := by
  have hmy : ValidCliAddress (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) := by
    unfold addrOfPair
    by_cases hpa : p = ks.alice
    · simp only [hpa, ↓reduceIte]; exact hwf.2.1.1
    · simp only [hpa, ↓reduceIte]; exact hwf.2.1.2.1
  exact Symbolic.Proofs.Keygen.SlotEnv.wfPqFor_of_partyInvFor hwf h hbnd <|
    encodeDirForAddrs_nonBaseKeys_length_le_fileCapBytes_rn hmy fun x g hs => by
      obtain ⟨⟨g₀, hR₀, -, hs₀⟩, -⟩ := h.session_reach x g hs
      exact ⟨g₀, hR₀, hs₀⟩

private theorem bobKeyStoreInvN_of_partyInvFor_rn {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB : PqParty} {d : DirectorySnapshot}
    (h : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB d) :
    Symbolic.Proofs.Keygen.RecvPrekeyN.BobKeyStoreInvN interp ks accepted stB where
  me_eq := by have h1 := h.me_eq; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  peerId_eq := by have h1 := h.peerId_eq; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf_bob hwf.1] at h1
  signed_eq := by have h1 := h.signed_eq; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  oneTime_len := by have h1 := h.oneTime_len; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  oneTime_entries := by have h1 := h.oneTime_entries; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  kyberOneTime_len := by have h1 := h.kyberOneTime_len; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  kyberOneTime_entries := by have h1 := h.kyberOneTime_entries; rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
  kyberLastResort_inv := by
    have h1 := h.kyberLastResort_inv
    rw [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
    rcases h1 with ⟨seen, hlr, hspk, hacc⟩
    exact ⟨seen, hlr, hspk, hacc rfl⟩

private theorem bobRecvStepInvN_of_stepInvKg_rn {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {stB : PqParty}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    (hboF : t.bobOff = false)
    (hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob)) :
    Symbolic.Proofs.Keygen.RecvPrekeyN.BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs where
  lr_baseKeys_in_accepted := fun g' ss' vis' hex' hnrc' ek hek =>
    ((hinv.clean g' ss' vis' hex' hnrc').pkTrack.lr_baseKeys_iff _).mpr ⟨ek, hek, rfl⟩
  ot_kyber_fresh_of_unused := fun g' ss' vis' hex' hnrc' kidx hkidx hsome =>
    (hinv.clean g' ss' vis' hex' hnrc').pkTrack.ot_kyber_fresh_of_unused stB
      (by simpa [Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor, hboF] using hB) kidx hkidx hsome
  opk_unused_of_present := fun g' ss' vis' hex' hnrc' oidx hoidx hsome =>
    (hinv.clean g' ss' vis' hex' hnrc').pkTrack.bob_opk_unused_of_present stB
      (by simpa [Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor, hboF] using hB) oidx hoidx hsome

private theorem not_activeBobBaseKeyMatchesKg_rn {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {kb : KeygenBoot Rel ks} {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {stB : PqParty}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    (hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg (t.dirs ks.bob))
    (hnomatch : ∀ (stB' : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
        (body : HwBytes) (q : PreKeyFields),
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB' (t.dirs ks.bob) →
      stB'.session = some (x, g_s) →
      c.stdin = wirePrekeyTag :: body →
      parsePreKey body = some q →
      ¬ PqFieldsMatch x g_s q) :
    ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
          (DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks evs) p := by
  intro p hp hact
  cases hst : c.stdin with
  | nil => rw [hst] at hp; cases hp
  | cons tag body =>
    rw [hst] at hp
    unfold parsePreKeyWire at hp
    dsimp only at hp
    split_ifs at hp with htag
    subst htag
    cases hsess : stB.session with
    | none =>
      have hrec := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
      rw [hsess] at hrec
      have hnone := hinv.bobActiveBk.1 hrec
      rw [hnone] at hact; cases hact.1
    | some xg =>
      rcases xg with ⟨x, g_s⟩
      have hrec := Symbolic.Proofs.Keygen.SlotEnv.records_of_partyInvFor hwf hB
      rw [hsess] at hrec
      have hdir_sess := Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
      rw [hsess] at hdir_sess
      have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 :=
        hbnd _ _ hdir_sess
      let sx := Symbolic.Swarm.CREF.Cli.pqSession x g_s
      let rr : RecordRec := Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending sx
      have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g_s
      have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
        rw [← henc]; omega
      have hrb : recordBytes rr = encodeRecordUnderExtras (fun _ => x) g_s := by
        rw [henc]
        exact Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
      have hact_eq := hinv.bobActiveBk.2 rr (by simpa only [Option.map_some, hrb] using hrec)
      have habk_rr : rr.current.aliceBaseKey = x.aliceBaseKey := rfl
      rw [habk_rr] at hact_eq
      have hbk_eq : x.aliceBaseKey = p.baseKey.take 33 := Option.some.inj (hact_eq.symm.trans hact.1)
      have hwfB := wfPqFor_of_partyInvFor_bounded_rn hwf hB hbnd
      have hsver : g_s.session.sessionVersion = 4#32 :=
        Symbolic.Swarm.CREF.Cli.pqSession_sessionVersion_of_wfPqFor hwfB hsess
      exact hnomatch stB x g_s body p hB hsess hst hp ⟨hbk_eq, by rw [hsver, hact.2]; rfl⟩

private theorem mem_of_lookup_eq_some_rn {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {val : α} (hlk : List.lookup id l = some val) : (id, val) ∈ l := by
  induction l with
  | nil => cases hlk
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at hlk
    cases h : id == k
    · simp only [h] at hlk; exact List.mem_cons_of_mem _ (ih hlk)
    · simp only [h, Option.some.injEq] at hlk; subst hlk; rw [beq_iff_eq.mp h]; exact List.mem_cons_self

private theorem expectedKyberKey_sec_rn (ik seed nonce : HwBytes) :
    (Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey ik seed nonce).sec =
      CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2 := by
  unfold Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
  cases CryptoGames.MLKEM.kyber1024KeyPair seed
  rfl

private theorem bob_accept_key_terms_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {stB st1 : PqParty}
    {m : PreKeyMessageFields} {k : CryptoVerification.E2E.ResponderPreKeySecrets}
    (hB : Symbolic.Proofs.Keygen.RecvPrekeyN.BobKeyStoreInvN interp ks accepted stB)
    (hk : CryptoVerification.SignalSession.preKeysNamedBy stB m = some k)
    (hmk : CryptoVerification.SignalSession.markKyberUsed stB m = some st1) :
    ∃ (kseed : HwBytes) (pqskTerm : DY.Bytes) (opkSec? : Option HwBytes) (opkTerm? : Option DY.Bytes),
      m.spkId = 1#32 ∧
      k.spkPriv = CryptoGames.MLKEM.toByteVec 32
        (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB) ∧
      DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks m.kpkId = some pqskTerm ∧
      DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
      kseed ∈ DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds ks ∧
      k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair kseed).2 ∧
      ((m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧
        kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB) ∨
       (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧
        pqskTerm = randTerm (26 + 10 * kidx) 64 ∧
        kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)) ∧
      ((m.opkId = none ∧ k.opk = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
       (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        DY.Libsignal.Composed.Refinement.Keygen.bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) =
          some (randTerm (22 + 10 * oidx) 32) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32
          (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32))) := by
  have hnB_lt : ks.nB ≤ 100 := hwf.2.2.2.1
  obtain ⟨seen₀, hklr, _, _⟩ := hB.kyberLastResort_inv
  unfold CryptoVerification.SignalSession.preKeysNamedBy at hk
  rw [hB.signed_eq] at hk
  simp only [List.lookup] at hk
  cases hsp : m.spkId == 1#32
  · simp [hsp] at hk
  · have hsp_eq : m.spkId = 1#32 := eq_of_beq hsp
    simp only [hsp] at hk
    have hky : ∃ kseed pqskTerm,
        DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks m.kpkId = some pqskTerm ∧
        DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
        kseed ∈ DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds ks ∧
        k.kpkSec = CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair kseed).2 ∧
        ((m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧
          kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB) ∨
         (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧
          pqskTerm = randTerm (26 + 10 * kidx) 64 ∧
          kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)) := by
      -- Extract from `hk`
      have hklk :
          (m.kpkId = 1#32 ∧ k.kpkSec = CryptoGames.MLKEM.toByteVec 3168
            (CryptoGames.MLKEM.kyber1024KeyPair
              (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)).2) ∨
          (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧
            k.kpkSec = CryptoGames.MLKEM.toByteVec 3168
              (CryptoGames.MLKEM.kyber1024KeyPair
                (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)).2) := by
        cases hlk : List.lookup m.kpkId stB.kyberOneTime with
        | some opt =>
          cases opt with
          | some ky =>
            rw [hlk] at hk
            have hmem : (m.kpkId, some ky) ∈ stB.kyberOneTime := mem_of_lookup_eq_some_rn hlk
            obtain ⟨kidx, hkidx_len, hkidx_eq⟩ := List.getElem_of_mem hmem
            have hkidx : kidx < ks.nB := hB.kyberOneTime_len ▸ hkidx_len
            have hget : stB.kyberOneTime[kidx]? = some (m.kpkId, some ky) := by
              rw [List.getElem?_eq_getElem hkidx_len, hkidx_eq]
            rcases hB.kyberOneTime_entries kidx hkidx with hsome | hnone
            · rw [hget] at hsome
              have hp := Prod.mk.inj (Option.some.inj hsome)
              have hkpk_id : m.kpkId = BitVec.ofNat 32 (kidx + 2) := hp.1
              have hky_eq : ky = Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                  (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                  (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)
                  (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce ks.coinsB kidx) :=
                Option.some.inj hp.2
              right
              refine ⟨kidx, hkidx, hkpk_id, ?_⟩
              have hksec : k.kpkSec = ky.sec := by
                cases hmop : m.opkId <;> rw [hmop] at hk
                · simp only [Option.map_some, Option.some.injEq] at hk; rw [← hk]
                · dsimp only at hk
                  cases hlo : List.lookup _ stB.oneTime with
                  | none => rw [hlo] at hk; cases hk
                  | some oo =>
                    cases oo with
                    | none => rw [hlo] at hk; cases hk
                    | some _ => rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk; rw [← hk]
              rw [hksec, hky_eq]
              exact expectedKyberKey_sec_rn _ _ _
            · rw [hget] at hnone; cases (Prod.mk.inj (Option.some.inj hnone)).2
          | none =>
            rw [hlk, hklr] at hk; simp only [List.lookup] at hk
            cases h1 : m.kpkId == 1#32
            · simp [h1] at hk
            · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
              simp only [h1, Option.map_some] at hk
              left; refine ⟨hk1, ?_⟩
              cases hmop : m.opkId <;> rw [hmop] at hk
              · simp only [Option.map_some, Option.some.injEq] at hk
                rw [← hk]; dsimp only; exact expectedKyberKey_sec_rn _ _ _
              · dsimp only at hk
                cases hlo : List.lookup _ stB.oneTime with
                | none => rw [hlo] at hk; cases hk
                | some oo =>
                  cases oo with
                  | none => rw [hlo] at hk; cases hk
                  | some _ =>
                    rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk
                    rw [← hk]; dsimp only; exact expectedKyberKey_sec_rn _ _ _
        | none =>
          rw [hlk, hklr] at hk; simp only [List.lookup] at hk
          cases h1 : m.kpkId == 1#32
          · simp [h1] at hk
          · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
            simp only [h1, Option.map_some] at hk
            left; refine ⟨hk1, ?_⟩
            cases hmop : m.opkId <;> rw [hmop] at hk
            · simp only [Option.map_some, Option.some.injEq] at hk
              rw [← hk]; dsimp only; exact expectedKyberKey_sec_rn _ _ _
            · dsimp only at hk
              cases hlo : List.lookup _ stB.oneTime with
              | none => rw [hlo] at hk; cases hk
              | some oo =>
                cases oo with
                | none => rw [hlo] at hk; cases hk
                | some _ =>
                  rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk
                  rw [← hk]; dsimp only; exact expectedKyberKey_sec_rn _ _ _
      rcases hklk with ⟨hk1, hksec⟩ | ⟨kidx, hkidx, hk_id, hksec⟩
      · refine ⟨DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB, randTerm 16 64,
          by simp [DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm?, hk1],
          by simp [DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed?, hk1],
          by unfold DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds
                    DY.Libsignal.Composed.Refinement.Keygen.partyKemSeeds
             exact List.mem_append_right _ List.mem_cons_self,
          hksec, Or.inl ⟨hk1, rfl, rfl⟩⟩
      · have htn : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 := by
          rw [BitVec.toNat_ofNat]; omega
        have hne1 : BitVec.ofNat 32 (kidx + 2) ≠ 1#32 := fun heq => by
          have := congrArg BitVec.toNat heq; rw [htn] at this; simp at this
        refine ⟨DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx,
          randTerm (26 + 10 * kidx) 64,
          by unfold DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm?
             rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
          by unfold DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed?
             rw [hk_id]; simp [hne1, htn, show 2 ≤ kidx + 2 by omega, show kidx + 2 ≤ ks.nB + 1 by omega],
          by unfold DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds
                    DY.Libsignal.Composed.Refinement.Keygen.partyKemSeeds
             exact List.mem_append_right _ (List.mem_cons_of_mem _
               (List.mem_map.mpr ⟨kidx, List.mem_range.mpr hkidx, rfl⟩)),
          hksec, Or.inr ⟨kidx, hkidx, hk_id, rfl, rfl⟩⟩
    obtain ⟨kseed, pqskTerm, hpqT, hseed_eq, hseed_mem, hksec, hky_cases⟩ := hky
    have hspk_priv : k.spkPriv = CryptoGames.MLKEM.toByteVec 32
        (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB) := by
      split at hk
      · cases hk
      · cases hmop : m.opkId <;> rw [hmop] at hk
        · simp only [Option.map_some, Option.some.injEq] at hk; rw [← hk]
        · dsimp only at hk
          cases hlo : List.lookup _ stB.oneTime with
          | none => rw [hlo] at hk; cases hk
          | some oo =>
            cases oo with
            | none => rw [hlo] at hk; cases hk
            | some _ => rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk; rw [← hk]
    have hopk_cases : ∃ opkSec? opkTerm?,
        (m.opkId = none ∧ k.opk = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
        (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
          DY.Libsignal.Composed.Refinement.Keygen.bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) =
            some (randTerm (22 + 10 * oidx) 32) ∧
          k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)) ∧
          opkSec? = some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx) ∧
          opkTerm? = some (randTerm (22 + 10 * oidx) 32)) := by
      split at hk
      · cases hk
      · cases hmop : m.opkId with
        | none =>
          rw [hmop] at hk; simp only [Option.map_some, Option.some.injEq] at hk
          exact ⟨none, none, Or.inl ⟨rfl, by rw [← hk], rfl, rfl⟩⟩
        | some j =>
          rw [hmop] at hk; dsimp only at hk
          cases hlo : List.lookup j stB.oneTime with
          | none => rw [hlo] at hk; cases hk
          | some oo =>
            cases oo with
            | none => rw [hlo] at hk; cases hk
            | some sk =>
              rw [hlo] at hk; simp only [Option.map_some, Option.some.injEq] at hk
              have hmem := mem_of_lookup_eq_some_rn hlo
              obtain ⟨oidx, hoidx_len, hoidx_eq⟩ := List.getElem_of_mem hmem
              have hoidx : oidx < ks.nB := hB.oneTime_len ▸ hoidx_len
              have hget : stB.oneTime[oidx]? = some (j, some sk) := by
                rw [List.getElem?_eq_getElem hoidx_len, hoidx_eq]
              rcases hB.oneTime_entries oidx hoidx with hsome | hnone
              · rw [hget] at hsome
                have hp := Prod.mk.inj (Option.some.inj hsome)
                have hj_eq : j = BitVec.ofNat 32 (oidx + 1) := hp.1
                have hsk_eq : sk = CryptoGames.MLKEM.toByteVec 32
                    (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx) :=
                  Option.some.inj hp.2
                have htn : (BitVec.ofNat 32 (oidx + 1)).toNat = oidx + 1 := by
                  rw [BitVec.toNat_ofNat]; omega
                refine ⟨some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx),
                  some (randTerm (22 + 10 * oidx) 32), Or.inr ⟨oidx, hoidx, congrArg some hj_eq, ?_, ?_, rfl, rfl⟩⟩
                · unfold DY.Libsignal.Composed.Refinement.Keygen.bobOpkTerm?
                  simp [htn, show 1 ≤ oidx + 1 by omega, show oidx + 1 ≤ ks.nB by omega]
                · rw [← hk, hj_eq, hsk_eq]
              · rw [hget] at hnone; cases (Prod.mk.inj (Option.some.inj hnone)).2
    obtain ⟨opkSec?, opkTerm?, hopk_res⟩ := hopk_cases
    let _ := hmk
    exact ⟨kseed, pqskTerm, opkSec?, opkTerm?, hsp_eq, hspk_priv, hpqT, hseed_eq, hseed_mem,
      hksec, hky_cases, hopk_res⟩

private theorem markKyberUsed_removeOpk_props_rn {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB st1 : PqParty} {m : PreKeyMessageFields}
    {x' : RecordExtras} {g' : GhostState HwBytes} {d d₀ : DirectorySnapshot}
    (hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB d)
    (hspk : m.spkId = 1#32)
    (htrust : stB.trusts ⟨⟨m.idPub⟩⟩ = true)
    (hmk : CryptoVerification.SignalSession.markKyberUsed stB m = some st1)
    (hreach' : LibsignalBinary.Proofs.Cli.AddressParamDefs.ReachablePqxdhSessionFor realPEParams
      ks.aliceAddr ks.bobAddr stB.me x' g')
    (hg'_party : g'.party = .B) :
    let st' : PqParty := { CryptoVerification.SignalSession.removeOpk st1 m with
      peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }
    let accepted' : List HwBytes := if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
    st'.party = stB.party ∧
    (∃ seen', st'.kyberLastResort = [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
      (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
      (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
      (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB), seen')]) ∧
    ((st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup) ∧
    (∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
        ks.aliceAddr ks.bobAddr stB,
      ∃ g ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
        ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
    (∀ kidx, kidx < ks.nB →
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId) ∧
    (∀ oidx, oidx < ks.nB →
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1))) ∧
    (DirReadEquiv d₀
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
      (∀ path, isPublicPath path = true → d₀ path = d path) →
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted' ks.bob st' d₀) := by
  intro st' accepted'
  have hcoinsB := Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1
  have hpeer_eq : some (⟨⟨m.idPub⟩⟩ : IdentityKey) = stB.peerId := by
    have hp := hB.peerId_eq
    unfold CryptoVerification.SignalSession.PqParty.trusts at htrust
    rw [hp] at htrust ⊢
    exact congrArg some (of_decide_eq_true htrust).symm
  obtain ⟨seen₀, hklr₀, hspk₀, hacc₀⟩ := by
    have h1 := hB.kyberLastResort_inv; rw [hcoinsB] at h1; exact h1
  have hkot_len₀ : stB.kyberOneTime.length = ks.nB := by
    have h1 := hB.kyberOneTime_len; rwa [hcoinsB] at h1
  have hkot_ent₀ : ∀ k < ks.nB,
      stB.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2),
        some (Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB k)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce ks.coinsB k))) ∨
      stB.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none) := by
    have h1 := hB.kyberOneTime_entries; rwa [hcoinsB] at h1
  have hot_len₀ : stB.oneTime.length = ks.nB := by
    have h1 := hB.oneTime_len; rwa [hcoinsB] at h1
  have hot_ent₀ : ∀ k < ks.nB,
      stB.oneTime[k]? = some (BitVec.ofNat 32 (k + 1),
        some (CryptoGames.MLKEM.toByteVec 32
          (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB k))) ∨
      stB.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none) := by
    have h1 := hB.oneTime_entries; rwa [hcoinsB] at h1
  -- Analyze `markKyberUsed stB m = some st1`
  have hst1_cases :
      (m.kpkId ≠ 1#32 ∧
        st1 = { stB with kyberOneTime := stB.kyberOneTime.map fun (i, k) =>
          if i = m.kpkId then (i, none) else (i, k) }) ∨
      (m.kpkId = 1#32 ∧
        st1 = { stB with kyberLastResort := [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB),
          seen₀ ++ [(1#32, m.baseKey)])] }) := by
    unfold CryptoVerification.SignalSession.markKyberUsed at hmk
    cases hlk : List.lookup m.kpkId stB.kyberOneTime with
    | some opt =>
      cases opt with
      | some ky =>
        rw [hlk] at hmk; simp only [Option.some.injEq] at hmk
        have hmem := mem_of_lookup_eq_some_rn hlk
        obtain ⟨kidx, hkidx_len, hkidx_eq⟩ := List.getElem_of_mem hmem
        have hkidx : kidx < ks.nB := hkot_len₀ ▸ hkidx_len
        have hget : stB.kyberOneTime[kidx]? = some (m.kpkId, some ky) := by
          rw [List.getElem?_eq_getElem hkidx_len, hkidx_eq]
        have hk_id : m.kpkId = BitVec.ofNat 32 (kidx + 2) := by
          rcases hkot_ent₀ kidx hkidx with hs | hn <;> rw [hget] at *
          · exact (Prod.mk.inj (Option.some.inj hs)).1
          · cases (Prod.mk.inj (Option.some.inj hn)).2
        have hne1 : m.kpkId ≠ 1#32 := by
          rw [hk_id]; intro heq
          have hnB : ks.nB ≤ 100 := hwf.2.2.2.1
          have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
        exact Or.inl ⟨hne1, hmk.symm⟩
      | none =>
        rw [hlk, hklr₀] at hmk; simp only [List.lookup] at hmk
        cases h1 : m.kpkId == 1#32
        · simp [h1] at hmk
        · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
          simp only [h1, hspk] at hmk
          split_ifs at hmk with hover
          injection hmk with hst1_eq
          refine Or.inr ⟨hk1, ?_⟩
          rw [← hst1_eq]; simp [hk1]
    | none =>
      rw [hlk, hklr₀] at hmk; simp only [List.lookup] at hmk
      cases h1 : m.kpkId == 1#32
      · simp [h1] at hmk
      · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
        simp only [h1, hspk] at hmk
        split_ifs at hmk with hover
        injection hmk with hst1_eq
        refine Or.inr ⟨hk1, ?_⟩
        rw [← hst1_eq]; simp [hk1]
  -- Basic field preservation through `markKyberUsed` + `removeOpk`
  have hst'_party : st'.party = stB.party := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases m.opkId <;> rfl
  have hst'_me : st'.me = stB.me := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases m.opkId <;> rfl
  have hst'_signed : st'.signed = stB.signed := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases m.opkId <;> rfl
  have hst'_ot : st'.oneTime = match m.opkId with
      | none => stB.oneTime
      | some j => stB.oneTime.map fun (i, k) => if i = j then (i, none) else (i, k) := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases m.opkId <;> rfl
  have hst'_kot : st'.kyberOneTime = if m.kpkId = 1#32 then stB.kyberOneTime
      else stB.kyberOneTime.map fun (i, k) => if i = m.kpkId then (i, none) else (i, k) := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨hne1, rfl⟩ | ⟨hk1, rfl⟩
    · simp only [hne1, ↓reduceIte]; cases m.opkId <;> rfl
    · simp only [hk1, ↓reduceIte]; cases m.opkId <;> rfl
  have hst'_klr : st'.kyberLastResort =
      if m.kpkId = 1#32 then
        [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
          (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
          (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB),
          seen₀ ++ [(1#32, m.baseKey)])]
      else stB.kyberLastResort := by
    dsimp only [st', CryptoVerification.SignalSession.removeOpk]
    rcases hst1_cases with ⟨hne1, rfl⟩ | ⟨hk1, rfl⟩
    · simp only [hne1, ↓reduceIte]; cases m.opkId <;> rfl
    · simp only [hk1, ↓reduceIte]; cases m.opkId <;> rfl
  -- Length / entries / nodup / paths
  have hst'_ot_fst : st'.oneTime.map Prod.fst = stB.oneTime.map Prod.fst := by
    rw [hst'_ot]; cases m.opkId with
    | none => rfl
    | some j =>
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨i, k⟩ _; dsimp only [Function.comp_apply]; split_ifs <;> rfl
  have hst'_kot_fst : st'.kyberOneTime.map Prod.fst = stB.kyberOneTime.map Prod.fst := by
    rw [hst'_kot]; split_ifs with h1
    · rfl
    · rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨i, k⟩ _; dsimp only [Function.comp_apply]; split_ifs <;> rfl
  have hseen' : ∃ seen', st'.kyberLastResort =
      [(1#32, Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
        (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
        (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB)
        (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberNonce ks.coinsB), seen')] ∧
      (∀ q ∈ seen', q.1 = 1#32) ∧
      (∀ bk, bk ∈ accepted' ↔ ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen') := by
    by_cases h1 : m.kpkId = 1#32
    · refine ⟨seen₀ ++ [(1#32, m.baseKey)], by simp [hst'_klr, h1], fun q hq => ?_, fun bk => ?_⟩
      · rcases List.mem_append.mp hq with hq0 | hq1
        · exact hspk₀ q hq0
        · rw [List.mem_singleton.mp hq1]
      · simp only [accepted', h1, ↓reduceIte, List.mem_append, List.mem_singleton]
        constructor
        · rintro (hm | rfl)
          · obtain ⟨v, rfl, hv⟩ := (hacc₀ rfl bk).mp hm
            exact ⟨v, rfl, Or.inl hv⟩
          · exact ⟨m.baseKey, rfl, Or.inr rfl⟩
        · rintro ⟨v, rfl, hv0 | hv1⟩
          · exact Or.inl ((hacc₀ rfl _).mpr ⟨v, rfl, hv0⟩)
          · injection hv1 with _ hveq; subst hveq; exact Or.inr rfl
    · refine ⟨seen₀, by simp only [hst'_klr, h1, ↓reduceIte, hklr₀], hspk₀, fun bk => ?_⟩
      simp only [accepted', h1, ↓reduceIte]
      exact hacc₀ rfl bk
  obtain ⟨seen', hklr', hspk', hacc'⟩ := hseen'
  have hnd0 := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hB
  have hnd' : (st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup :=
    ⟨hst'_signed ▸ hnd0.1, hst'_ot_fst ▸ hnd0.2.1, hst'_kot_fst ▸ hnd0.2.2.1,
      by rw [hklr']; simp⟩
  have hpaths : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
        ks.aliceAddr ks.bobAddr stB,
      ∃ g ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor realPEParams
        ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1 := by
    intro f hf
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf ⊢
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | hpeer_f | hsess_f | hsig_f | hot_f | hkot_f | hklr_f
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · refine ⟨(identityFile (addrOfParty ks.aliceAddr ks.bobAddr st'.party.other).name,
        (⟨⟨m.idPub⟩⟩ : IdentityKey).serialize), Or.inr (Or.inr (Or.inr (Or.inl (by simp [st'])))), ?_⟩
      cases hp : stB.peerId with
      | none => rw [hp] at hpeer_f; cases hpeer_f
      | some k =>
        rw [hp, List.mem_singleton] at hpeer_f; subst hpeer_f; simp [hst'_party]
    · refine ⟨(sessionFile (addrOfParty ks.aliceAddr ks.bobAddr st'.party.other),
        encodeRecordUnderExtras (fun _ => x') g'),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [st']))))), ?_⟩
      cases hss : stB.session with
      | none => rw [hss] at hsess_f; cases hsess_f
      | some p =>
        rw [hss, List.mem_singleton] at hsess_f; subst hsess_f; simp [hst'_party]
    · rw [← hst'_signed] at hsig_f
      exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsig_f))))), rfl⟩
    · rcases hot_f with ⟨⟨i, ko⟩, hmem, rfl⟩
      have hi_mem : i ∈ st'.oneTime.map Prod.fst := hst'_ot_fst ▸ List.mem_map.mpr ⟨(i, ko), hmem, rfl⟩
      obtain ⟨⟨i', ko'⟩, hmem', hi_eq⟩ := List.mem_map.mp hi_mem
      dsimp only at hi_eq; subst hi_eq
      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(i', ko'), hmem', rfl⟩)))))), rfl⟩
    · rcases hkot_f with ⟨⟨i, ko⟩, hmem, rfl⟩
      have hi_mem : i ∈ st'.kyberOneTime.map Prod.fst :=
        hst'_kot_fst ▸ List.mem_map.mpr ⟨(i, ko), hmem, rfl⟩
      obtain ⟨⟨i', ko'⟩, hmem', hi_eq⟩ := List.mem_map.mp hi_mem
      dsimp only at hi_eq; subst hi_eq
      exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(i', ko'), hmem', rfl⟩))))))), rfl⟩
    · rcases hklr_f with ⟨l, ⟨⟨i, ky, seen⟩, hmem, rfl⟩, hfl⟩
      rw [hklr₀, List.mem_singleton] at hmem
      injection hmem with hi_eq hrest; injection hrest with hky_eq hseen_eq
      subst hi_eq hseen_eq
      have hklr'_ky : st'.kyberLastResort = [(1#32, ky, seen')] := by rw [hklr', ← hky_eq]
      have hmem_lr' : (1#32, ky, seen') ∈ st'.kyberLastResort := by
        rw [hklr'_ky]; exact List.mem_singleton_self _
      let lr_entry : List (String × HwBytes) :=
        [(lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 ky),
         (baseKeysFile 1#32, baseKeysBytes seen')]
      have hlr_ex : ∃ x ∈ st'.kyberLastResort,
          [(lastResortKyberPreKeyFile x.1, kyberRecordBytes x.1 x.2.1),
           (baseKeysFile x.1, baseKeysBytes x.2.2)] = lr_entry :=
        ⟨(1#32, ky, seen'), hmem_lr', rfl⟩
      rcases List.mem_cons.mp hfl with rfl | htail
      · exact ⟨(lastResortKyberPreKeyFile 1#32, kyberRecordBytes 1#32 ky),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨lr_entry, hlr_ex, List.mem_cons_self⟩))))))), rfl⟩
      · rw [List.mem_singleton] at htail; subst htail
        exact ⟨(baseKeysFile 1#32, baseKeysBytes seen'),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨lr_entry, hlr_ex, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))))))), rfl⟩
  have hkot_pres : ∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId := by
    intro kidx hkidx ⟨ky, hget⟩
    have hnB : ks.nB ≤ 100 := hwf.2.2.2.1
    rw [hst'_kot] at hget
    by_cases h1 : m.kpkId = 1#32
    · simp only [h1, ↓reduceIte] at hget
      refine ⟨⟨ky, hget⟩, ?_⟩
      rw [h1]; intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    · simp only [h1, ↓reduceIte, List.getElem?_map] at hget
      rcases hkot_ent₀ kidx hkidx with hsome | hnone
      · rw [hsome, Option.map_some] at hget
        dsimp only at hget
        split_ifs at hget with heq
        · cases (Prod.mk.inj (Option.some.inj hget)).2
        · exact ⟨⟨_, hsome⟩, heq⟩
      · rw [hnone, Option.map_some] at hget
        dsimp only at hget; split_ifs at hget <;> cases (Prod.mk.inj (Option.some.inj hget)).2
  have hot_pres : ∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1)) := by
    intro oidx hoidx ⟨sk, hget⟩
    rw [hst'_ot] at hget
    cases hop : m.opkId with
    | none => rw [hop] at hget; exact ⟨⟨sk, hget⟩, by simp⟩
    | some j =>
      rw [hop, List.getElem?_map] at hget
      rcases hot_ent₀ oidx hoidx with hsome | hnone
      · rw [hsome, Option.map_some] at hget
        dsimp only at hget
        split_ifs at hget with heq
        · cases (Prod.mk.inj (Option.some.inj hget)).2
        · exact ⟨⟨_, hsome⟩, fun h => heq (Option.some.inj h).symm⟩
      · rw [hnone, Option.map_some] at hget
        dsimp only at hget; split_ifs at hget <;> cases (Prod.mk.inj (Option.some.inj hget)).2
  refine ⟨hst'_party, ⟨seen', hklr'⟩, hnd', hpaths, hkot_pres, hot_pres, fun hdeq_d0 hpub_d0 => ?_⟩
  have hpartyB : stB.party = .B := by
    have hp := hB.party_eq; unfold Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf at hp
    simpa [hwf.1.symm] using hp
  exact
    { party_eq := hst'_party.trans hB.party_eq
      me_eq := hst'_me.trans hB.me_eq
      peerId_eq := hpeer_eq.trans hB.peerId_eq
      signed_eq := hst'_signed.trans hB.signed_eq
      oneTime_len := by
        rw [hcoinsB, hst'_ot]; cases m.opkId <;> simp [hot_len₀]
      oneTime_entries := by
        rw [hcoinsB]; intro k hk; rw [hst'_ot]
        cases m.opkId with
        | none => exact hot_ent₀ k hk
        | some j =>
          rw [List.getElem?_map]
          rcases hot_ent₀ k hk with hsome | hnone
          · rw [hsome, Option.map_some]; dsimp only; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          · rw [hnone, Option.map_some]; dsimp only; split_ifs <;> exact Or.inr rfl
      kyberOneTime_len := by
        rw [hcoinsB, hst'_kot]; split_ifs <;> simp [hkot_len₀]
      kyberOneTime_entries := by
        rw [hcoinsB]; intro k hk; rw [hst'_kot]
        split_ifs with h1
        · exact hkot_ent₀ k hk
        · rw [List.getElem?_map]
          rcases hkot_ent₀ k hk with hsome | hnone
          · rw [hsome, Option.map_some]; dsimp only; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          · rw [hnone, Option.map_some]; dsimp only; split_ifs <;> exact Or.inr rfl
      kyberLastResort_inv := by
        rw [hcoinsB]
        exact ⟨seen', hklr', hspk', fun _ => hacc'⟩
      session_reach := fun x₀ g₀ hs₀ => by
        injection hs₀ with hpair; injection hpair with hx₀ hg₀; subst hx₀ hg₀
        exact ⟨⟨g', hst'_me ▸ hreach', rfl, rfl⟩, hg'_party.trans (hst'_party.trans hpartyB).symm⟩
      dir_read_equiv := hdeq_d0
      public_matches := by
        rcases hc : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks ks.bob with ⟨coins, n⟩
        have hpm := hB.public_matches; rw [hc] at hpm
        exact (Symbolic.Proofs.Keygen.PqPartyInvN.partyPublicMatches_of_agree_public hpub_d0).mpr hpm }

/-- Transfers Bob one-time Kyber and one-time X25519 slot presence between any two `PqBobInvFor`
witnesses (`stX` and `st'`) on the same directory snapshot `d` (covering both `bobOff = false`
and `bobOff = true`). -/
private theorem bob_key_presence_transfer_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {bo : Bool}
    {st' stX : PqParty} {d : DirectorySnapshot}
    (h' : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted bo st' d)
    (hX : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted bo stX d) :
    (∀ kidx < ks.nB,
      (∃ ky, stX.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      ∃ ky', st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky')) ∧
    (∀ oidx < ks.nB,
      (∃ sk, stX.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      ∃ sk', st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk')) := by
  have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
  have hsh_sess : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)).head? =
      some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hkot_iff : ∀ (stY : PqParty) (dY : DirectorySnapshot),
      Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted bo stY dY →
      ∀ kidx < ks.nB,
        (∃ ky, stY.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) ↔
        ((dY (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))).getD []).isEmpty = false := by
    intro stY dY hY kidx hkidx
    have haux : ∀ (dZ : DirectorySnapshot),
        Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stY dZ →
        ((∃ ky, stY.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) ↔
          ((dZ (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))).getD []).isEmpty = false) := by
      intro dZ hZ
      obtain ⟨hsig, hot, hkot, hklr⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hZ
      have hnd := encodeDirForAddrs_norm_nodup realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stY hsig hot hkot hklr
      have hreg := regularFileList_encodeDirForAddrs_rn realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stY
      have hkh : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))).head? =
          some "one-time-kyber-pre-keys" := by
        unfold oneTimeKyberPreKeyFile
        simpa using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
          (BitVec.ofNat 32 (kidx + 2)).toNat (by decide) (by decide) (by decide) (by decide)
      have hdeq := hZ.dir_read_equiv.1 _
        (isPublicPath_false_of_head_ne hkh (by decide))
        (not_isBaseKeysPath_of_head_ne hkh (by decide))
      have hkot_e := hZ.kyberOneTime_entries
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at hkot_e
      rcases hkot_e kidx hkidx with hks | hknone
      · have hmem : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)),
            kyberRecordBytes (BitVec.ofNat 32 (kidx + 2))
              (Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
                (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
                (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)
                (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce ks.coinsB kidx))) ∈
            encodeDirForAddrs realPEParams
              (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stY := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]; left; right
          exact ⟨_, List.mem_of_getElem? hks, rfl⟩
        have hval := filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
        have hnn := Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil
          (BitVec.ofNat 32 (kidx + 2))
          (Symbolic.Proofs.Keygen.PqPartyInvN.expectedKyberKey
            (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB)
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx)
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberNonce ks.coinsB kidx))
        rw [hdeq, hval]; exact ⟨fun _ => by simp [hnn], fun _ => ⟨_, hks⟩⟩
      · have hmem : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)), []) ∈
            encodeDirForAddrs realPEParams
              (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stY := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]; left; right
          exact ⟨_, List.mem_of_getElem? hknone, rfl⟩
        have hval := filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
        rw [hdeq, hval]
        exact ⟨(fun ⟨_, hky⟩ => by rw [hknone] at hky; cases hky), (fun hne => by simp at hne)⟩
    unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hY
    split at hY
    · obtain ⟨d₀, hY₀, hsame⟩ := hY
      have hne_sp : samePath
          (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))
          (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false := by
        apply beq_false_of_ne; intro heq
        have h1 := congrArg List.head? heq
        have hkh : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))).head? =
            some "one-time-kyber-pre-keys" := by
          unfold oneTimeKyberPreKeyFile
          simpa using head_norm_dir_nat_suf "one-time-kyber-pre-keys" ""
            (BitVec.ofNat 32 (kidx + 2)).toNat (by decide) (by decide) (by decide) (by decide)
        rw [hkh, hsh_sess] at h1; exact absurd h1 (by decide)
      rw [hsame _ hne_sp]
      exact haux d₀ hY₀
    · exact haux dY hY
  have hot_iff : ∀ (stY : PqParty) (dY : DirectorySnapshot),
      Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted bo stY dY →
      ∀ oidx < ks.nB,
        (∃ sk, stY.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) ↔
        ((dY (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))).getD []).isEmpty = false := by
    intro stY dY hY oidx hoidx
    have haux : ∀ (dZ : DirectorySnapshot),
        Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stY dZ →
        ((∃ sk, stY.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) ↔
          ((dZ (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))).getD []).isEmpty = false) := by
      intro dZ hZ
      obtain ⟨hsig, hot, hkot, hklr⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hZ
      have hnd := encodeDirForAddrs_norm_nodup realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stY hsig hot hkot hklr
      have hreg := regularFileList_encodeDirForAddrs_rn realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stY
      have hoh : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))).head? =
          some "one-time-pre-keys" := by
        unfold oneTimePreKeyFile
        simpa using head_norm_dir_nat_suf "one-time-pre-keys" ""
          (BitVec.ofNat 32 (oidx + 1)).toNat (by decide) (by decide) (by decide) (by decide)
      have hdeq := hZ.dir_read_equiv.1 _
        (isPublicPath_false_of_head_ne hoh (by decide))
        (not_isBaseKeysPath_of_head_ne hoh (by decide))
      have hot_e := hZ.oneTime_entries
      rw [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at hot_e
      rcases hot_e oidx hoidx with hs | hnone
      · have hmem : (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)),
            CryptoVerification.SignalSession.oneTimeRecordBytes realPEParams.C
              (BitVec.ofNat 32 (oidx + 1))
              (CryptoGames.MLKEM.toByteVec 32
                (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx))) ∈
            encodeDirForAddrs realPEParams
              (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stY := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]; left; left; right
          exact ⟨_, List.mem_of_getElem? hs, rfl⟩
        have hval := filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
        have hnn := Symbolic.Swarm.CREF.Cli.oneTimeRecordBytes_ne_nil realPEParams.C
          (BitVec.ofNat 32 (oidx + 1))
          (CryptoGames.MLKEM.toByteVec 32
            (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx))
        rw [hdeq, hval]; exact ⟨fun _ => by simp [hnn], fun _ => ⟨_, hs⟩⟩
      · have hmem : (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)), []) ∈
            encodeDirForAddrs realPEParams
              (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
              (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) stY := by
          unfold encodeDirForAddrs
          simp only [List.mem_append, List.mem_map]; left; left; right
          exact ⟨_, List.mem_of_getElem? hnone, rfl⟩
        have hval := filesOf_eq_some_of_mem_nodup hreg hnd hmem rfl
        rw [hdeq, hval]
        exact ⟨(fun ⟨_, hsk⟩ => by rw [hnone] at hsk; cases hsk), (fun hne => by simp at hne)⟩
    unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor at hY
    split at hY
    · obtain ⟨d₀, hY₀, hsame⟩ := hY
      have hne_sp : samePath
          (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))
          (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false := by
        apply beq_false_of_ne; intro heq
        have h1 := congrArg List.head? heq
        have hoh : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))).head? =
            some "one-time-pre-keys" := by
          unfold oneTimePreKeyFile
          simpa using head_norm_dir_nat_suf "one-time-pre-keys" ""
            (BitVec.ofNat 32 (oidx + 1)).toNat (by decide) (by decide) (by decide) (by decide)
        rw [hoh, hsh_sess] at h1; exact absurd h1 (by decide)
      rw [hsame _ hne_sp]
      exact haux d₀ hY₀
    · exact haux dY hY
  exact ⟨fun kidx hkidx h => (hkot_iff st' d h' kidx hkidx).mpr ((hkot_iff stX d hX kidx hkidx).mp h),
    fun oidx hoidx h => (hot_iff st' d h' oidx hoidx).mpr ((hot_iff stX d hX oidx hoidx).mp h)⟩

private theorem realOpaqueSem_spqr_interpOfParams_rn {interp : ExternInterpretation}
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp) :
    let interp' := Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams
    (realOpaqueSem interp).init = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp' ∧
    (realOpaqueSem interp).recvState = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf interp' := by
  intro interp'
  have hF : DY.Libsignal.Refinement.sha256CompressFunction interp' =
      CryptoVerification.SignalSession.realCrypto.F := by
    rw [Symbolic.Swarm.CREF.Cli.sha256CompressFunction_interpOfParams]
    exact hmatch.1.symm
  have hK : Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp' =
      CryptoVerification.SignalSession.realPqxdhPrims.K :=
    Symbolic.Swarm.CREF.Cli.mlkemOf_interpOfParams interp realPEParams
  have hH : Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp' =
      Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha CryptoVerification.SignalSession.realCrypto.F :=
    Symbolic.Swarm.CREF.Cli.hmacFnOf_interpOfParams interp realPEParams
  constructor
  · funext k p
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrInitKg
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB
    rw [hF, hK, hH, Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
    rfl
  · funext st msg
    unfold realOpaqueSem DY.Libsignal.Composed.Refinement.Keygen.realSpqrRecvStateKg
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateB
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvB Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq, hF, hK, hH,
      Symbolic.Swarm.SHARED.HookAuth.spqrDepsWithMac_hmacFnOfSha]
    dsimp only
    cases (CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
      (CryptoVerification.LibsignalSpqrV1.spqrDeps CryptoVerification.SignalSession.realCrypto.F
        CryptoVerification.SignalSession.realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith CryptoVerification.SignalSession.realCrypto.F)).recv
      st msg <;> rfl

private theorem matchesEventsAtKeygen_append_invisible_rn {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
      {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
      {evs : List CliEventKg} {vis : List DY.Libsignal.Composed.Refinement.VisEntry},
      DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen interp kemKeyGen ks S g
        initIds bobBk tr ss evs vis →
      DY.Libsignal.Composed.Refinement.Keygen.MatchesEventsAtKeygen interp kemKeyGen ks S g
        initIds bobBk tr (ss ++ pre) evs vis
  | _, _, _, _, _, _, .nil hinv =>
    .nil fun x hx => (List.mem_append.mp hx).elim (hinv x) (hpre x)
  | _, _, _, _, _, _, .run1 h1 hrm hrest => by
    rw [List.append_assoc, List.cons_append]
    exact .run1 h1 hrm (matchesEventsAtKeygen_append_invisible_rn hpre hrest)
  | _, _, _, _, _, _, .run0 h1 hrej hrest => by
    rw [List.append_assoc]
    exact .run0 h1 hrej (matchesEventsAtKeygen_append_invisible_rn hpre hrest)
  | _, _, _, _, _, _, .env h1 hem hrest => by
    rw [List.append_assoc, List.cons_append]
    exact .env h1 hem (matchesEventsAtKeygen_append_invisible_rn hpre hrest)
  | _, _, _, _, _, _, .clear hrest =>
    .clear (matchesEventsAtKeygen_append_invisible_rn hpre hrest)

private theorem runSteps_reachable_rn : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability →
    DY.Libsignal.Composed.Refinement.StepsWF ss tr →
    (DY.Libsignal.Composed.Refinement.runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable_rn ss (DY.Trace.Reachable.Step s.toInput hpre htr) hrest

private theorem reachable_prefix_of_modelRunWFN_rn {ks : KeygenSetup} {ss₁ ss₂ : List Step}
    (h : DY.Libsignal.Composed.Refinement.Keygen.ModelRunWFN ks (ss₁ ++ ss₂)) :
    (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ss₁).Reachable reachability :=
  runSteps_reachable_rn ss₁ h.2.1
    ((Symbolic.Proofs.Keygen.SlotEnv.stepsWF_append_iff ss₁ ss₂ _).mp h.2.2.1).1

private theorem recordEntryInvKg_with_previous_rn {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {p : Participant}
    {b_new b_arch : HwBytes} {prev : List HwBytes}
    (hb : b_arch = b_new ++ prev.flatMap (DY.Libsignal.Rust.msgField 2))
    (hrec : Symbolic.Proofs.Keygen.SlotEnv.RecordEntryInvKg interp S g tr p b_new) :
    Symbolic.Proofs.Keygen.SlotEnv.RecordEntryInvKg interp S g tr p b_arch := by
  obtain ⟨rec, st, stateIdx, hb_new, hget, hcur, hrel, hsk, hks, hnd⟩ := hrec
  have hprev_nil : rec.previous = [] := hrel.1
  have hb_arch_rr : ∃ rr : RecordRec, b_arch = recordBytes rr ∧
      rec = { current := rr.current, previous := [] } := by
    rcases hb_new with rfl | ⟨rr0, rfl, hrec_eq⟩
    · refine ⟨{ current := rec.current, previous := prev }, ?_, by cases rec; simp_all⟩
      rw [hb]; unfold recordBytes; simp [hprev_nil]
    · refine ⟨{ current := rr0.current, previous := rr0.previous ++ prev }, ?_, by simpa using hrec_eq⟩
      rw [hb]; unfold recordBytes; rw [List.flatMap_append, List.append_assoc]
  exact ⟨rec, st, stateIdx, Or.inr hb_arch_rr, hget, hcur, hrel, hsk, hks, hnd⟩

/-- Per-explanation `StepInvAtKg` preservation across an exit-0 non-promote Bob pre-key `recv`
(covering both fresh `stB.session = none` and archived no-match `stB.session = some (x_old, g_old)`). -/
private theorem stepInvAtKg_after_bob_accept_rn {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted accepted' : List HwBytes}
    {c : CliCallKg} {peer : Address} {out body : HwBytes} {files : DirectorySnapshot}
    {stB st' : PqParty} {m : PreKeyMessageFields} {q : PreKeyFields}
    {inner : SignalMessage} {x' : RecordExtras} {g' : GhostState HwBytes}
    {kseed : HwBytes} {pqskTerm : DY.Bytes}
    {opkSec? : Option HwBytes} {opkTerm? : Option DY.Bytes}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wirePrekeyTag :: body) (hcoins : c.coins.length = 32)
    (hq : parsePreKey body = some q) (hm : preKeyOfBody? body = some m)
    (htf : SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner = .ok inner)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
          (DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg ks evs) p)
    (hboF : t.bobOff = false)
    (hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hB' : Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks accepted'
      (t.after ks c 0 out files).bobOff st' ((t.after ks c 0 out files).dirs ks.bob))
    (hacc'_eq : accepted' = if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted)
    (hkot_pres : ∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId)
    (hot_pres : ∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1)))
    (hpqT : DY.Libsignal.Composed.Refinement.Keygen.bobPqskTerm? ks m.kpkId = some pqskTerm)
    (hseed_eq : DY.Libsignal.Composed.Refinement.Keygen.keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed)
    (hseed_mem : kseed ∈ DY.Libsignal.Composed.Refinement.Keygen.allKeygenKemSeeds ks)
    (hky_cases : (m.kpkId = 1#32 ∧ pqskTerm = randTerm 16 64 ∧
        kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed ks.coinsB) ∨
       (∃ kidx, kidx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (kidx + 2) ∧
        pqskTerm = randTerm (26 + 10 * kidx) 64 ∧
        kseed = DY.Libsignal.Composed.Refinement.Keygen.keygenOtKyberSeed ks.coinsB kidx))
    (hopk_cases : (m.opkId = none ∧ opkSec? = none ∧ opkTerm? = none) ∨
       (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        DY.Libsignal.Composed.Refinement.Keygen.bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) =
          some (randTerm (22 + 10 * oidx) 32) ∧
        opkSec? = some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx) ∧
        opkTerm? = some (randTerm (22 + 10 * oidx) 32)))
    (hTie : Symbolic.Swarm.CREF.CliPure.AcceptD.AcceptTieD
      (Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams)
      (syntheticSetupKg_rn ks kseed opkSec?)
      (Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner) c.coins out
      ⟨encodeRecordUnderExtras (fun _ => x') g', CryptoVerification.E2E.preKeyStoreEventsBytes m ++ out⟩)
    (hrk_len : (Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.length = 32)
    (hrk_low : DY.X25519.isLowOrderKey
      ((Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner).inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false)
    (hrecB_case :
      ((t.after ks c 0 out files).records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x') g') ∧
        ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
          Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))) ∨
      (∃ (x_old : RecordExtras) (g_old : GhostState HwBytes) (rr_arch : RecordRec),
        (t.after ks c 0 out files).records ks ks.bob = some (noMatchRecordBytes x_old g_old x' g') ∧
        noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch ∧
        rr_arch.previous ≠ [] ∧
        recordBytes { rr_arch with previous := [] } = encodeRecordUnderExtras (fun _ => x') g' ∧
        ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
          Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (encodeRecordUnderExtras (fun _ => x') g'))))
    (hrrB_bk : ∀ rr : RecordRec, (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
      rr.current.aliceBaseKey = djbKey m.baseKey)
    (hrec_other : ∀ p, p ≠ ks.bob → (t.after ks c 0 out files).records ks p = t.records ks p)
    {g : Ghost} {ss : List Step} {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    (hE : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      g ss vis (evs ++ [.run (runEventOfKg c (some (0, out)))]))
    (hnrc : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
      CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp) g ss
      (evs ++ [.run (runEventOfKg c (some (0, out)))])) :
    Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks (realOpaqueSem interp) g ss
      (t.after ks c 0 out files) (evs ++ [.run (runEventOfKg c (some (0, out)))]) accepted' := by
  let ev := runEventOfKg c (some (0, out))
  let t' := t.after ks c 0 out files
  let S := realOpaqueSem interp
  let interp' := Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams
  let r := syntheticSetupKg_rn ks kseed opkSec?
  let pf := Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf m inner
  let b_new := encodeRecordUnderExtras (fun _ => x') g'
  have hev_party : ev.party = ks.bob := hbob
  have hev_cmd : ev.cmd = .recv peer := hcmd
  have hev_exit : ev.exit = some (0, out) := rfl
  have hev_in : ev.input = wirePrekeyTag :: body := by
    simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hstdin]
  have hev_coins : ev.coins = c.coins := rfl
  have hparse_wire : parsePreKeyWire ev.input = some q := by
    rw [hev_in]; unfold parsePreKeyWire; simpa using hq
  have hparse_stdin : parsePreKeyWire c.stdin = some q := by
    rw [hstdin]; unfold parsePreKeyWire; simpa using hq
  obtain ⟨q', hq', hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct, hq_bk, hq_ik, hq_try⟩ :=
    preKeyOfBody?_some_inv hm
  cases Option.some.inj (hq.symm.trans hq')
  have hinner_eq : q.inner = inner := by
    rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
  have hsent_eq : t'.sent = t.sent := by simp [t', CliTurnKg.after, hcmd]
  have hinitIds_eq : Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg (evs ++ [.run ev]) =
      Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg evs := by
    rw [Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKg_snoc_run,
        Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg_of_exit0 _ hev_exit]
    simp [DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg, hev_cmd]
  -- Split `hE` / `hnrc` across the last `.run ev`
  obtain ⟨ss₁, pre, s, tail, vis₁, vis₂, hss_eq, hvis_eq, hE₁, hnrc₁, hpre, htail, hrm⟩ :=
    Symbolic.Proofs.Keygen.SlotEnv.matchesEventsKeygen_snoc_run1_split hev_exit hE hnrc
  have htr_pre_eq : DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks (ss₁ ++ pre) =
      DY.Libsignal.Composed.Refinement.runSteps pre
        (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ss₁) := by
    unfold DY.Libsignal.Composed.Refinement.Keygen.runTraceN
    rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
  have happ_pre := Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible
    pre (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ss₁) hpre
  have hi_pre : Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks S g (ss₁ ++ pre) t evs accepted := by
    have h0 := Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
      (ss := ss₁) (ss' := ss₁ ++ pre) (by rw [htr_pre_eq]; exact happ_pre) rfl
      (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
    exact h0
  -- Case split on `s`: only `.bobStart` survives `FitsCmdKg` + `PathFaithfulAtKg`
  have hfits := hrm.2.2.1
  rw [hev_cmd] at hfits
  cases hs_eq : s with
  | network _ | registerIdentity _ | registerCorruptIdentity _ _ | genSignedPrekey _ _
  | genPQPrekey _ _ | genOneTimePrekey _ | aliceStart _ _ _ _ _ | messageEncrypt _ _ _ _
  | messageEncryptAbort _ _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
  | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _ | compromiseOPK _ _
  | breakDH | breakKEM | invertDH _ | invertKEM _ =>
    rw [hs_eq] at hfits; exact False.elim hfits
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    rw [hs_eq] at hrm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩ := hrm
    exact False.elim (hnotActive q hparse_stdin (hpf q hparse_wire).1)
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    rw [hs_eq] at hrm
    have hb_eq : b = ks.bob := by
      have hp := hrm.2.1; rw [hev_party] at hp; exact Option.some.inj hp
    have ha_eq : a = ks.alice := hrm.2.2.2.1
    subst hb_eq ha_eq
    let tr := DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks (ss₁ ++ pre)
    have hreach : tr.Reachable reachability :=
      reachable_prefix_of_modelRunWFN_rn (ss₂ := s :: tail)
        (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    have hreach' : (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ((ss₁ ++ pre) ++ [s])).Reachable
        reachability :=
      reachable_prefix_of_modelRunWFN_rn (ss₂ := tail)
        (by simpa [hss_eq, List.append_assoc, hs_eq] using hE.2.2.2.1)
    obtain ⟨w⟩ := step_bobStart_ok_rn hev_cmd hev_exit hrm
    obtain ⟨hnext, hopk_match, hrep, hrng_fn, hpath⟩ :=
      bobStart_vis_extract_rn hev_cmd hev_exit hrm w
    let tr' := Symbolic.Swarm.CREF.bobStartTr tr ks.bob ks.alice w.out w.msg w.c' w.spqr'
      w.key w.seed w.pqSalt w.m
    have htr'_eq : DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ((ss₁ ++ pre) ++ [s]) = tr' := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.runTraceN
      rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append, hs_eq]
      exact hnext
    have hreach_tr' : tr'.Reachable reachability := htr'_eq ▸ hreach'
    -- Ghost RNG draw equals `c.coins`
    have hrng_eq : g.σ tr.length 32 = c.coins ∧
        gamma interp S g (randTerm tr.length 32) = c.coins :=
      hrng_fn hcoins fun v hv hrng ts n hn hmem =>
        hE.2.2.1.1 v (by rw [hvis_eq]; exact List.mem_append_right _ hv) hrng ts n hn hmem
    -- Key provenance for `w.ikB`, `w.spk`, `w.ikAPk`, `w.pqsk`, `w.opk`
    have hprov : BobKeyProvKg ks.alice ks.bob tr := by
      have hno := matchesEventsAtKeygen_no_setup_corrupt_rn
        (matchesEventsAtKeygen_append_invisible_rn hpre hE₁.2.2.2.2)
      exact bobKeyProvKg_runSteps_rn (ss₁ ++ pre) hno (bobKeyProvKg_setupTraceN_rn hwf.1)
    obtain ⟨hikB_eq, hspk_eq, hikA_eq, hpq_fn, hopk_none_fn, hopk_some_fn⟩ :=
      bobStartOk_key_prov_rn hprov w hparse_wire hopk_match hpath
    have hpqsk_eq : w.pqsk = pqskTerm := hpq_fn m.kpkId pqskTerm hq_kpk hpqT
    -- `¬ KyberMismatchOnKeygen` from `¬ ReadCollisionKeygen`
    have hnkm_q : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp
        CryptoGames.MLKEM.kyber1024KeyPair ks S g q ⟨w.ek, w.ct, w.raw⟩ := by
      intro hkm
      apply hnrc
      refine ⟨evs, ev, [], ss₁ ++ pre, tail, .bobStart ks.bob ks.alice kh regA mh pqIdx spqrMsgIdx,
        vis₁, out, rfl, by simpa [List.append_assoc, hs_eq] using hss_eq,
        ⟨peer, hev_cmd⟩, hev_exit,
        matchesEventsAtKeygen_append_invisible_rn hpre hE₁.2.2.2.2,
        ⟨q, w.ek, w.ct, w.raw, hparse_wire,
          Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hek,
          Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hct,
          Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hmsg, hkm⟩⟩
    have hnkm_pf : ¬ DY.Libsignal.Composed.Refinement.Keygen.KyberMismatchOnKeygen interp
        CryptoGames.MLKEM.kyber1024KeyPair ks S g pf ⟨w.ek, w.ct, w.raw⟩ := by
      rintro ⟨kid, pqT, sd, eT, ctW, ssW, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact hnkm_q ⟨kid, pqT, sd, eT, ctW, ssW, by rw [hq_kpk]; exact h1, h2, h3, h4, h5,
        by rw [hq_kct]; exact h6, h7, h8⟩
    -- Concretized setup randoms via `setupTraceN_full_layout`
    have hlay := Symbolic.Proofs.Keygen.SlotEnv.setupTraceN_full_layout ks hwf
    have hγ_ikA : gamma interp S g (randTerm 0 32) =
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA := by
      rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ 0 32 (by omega),
        Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE hlay.rnd_ikA]; rfl
    have hγ_ikB : gamma interp S g (randTerm 5 32) =
        DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB := by
      rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ 5 32 (by omega),
        Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE hlay.rnd_ikB]; rfl
    have hγ_spk : gamma interp S g (randTerm 10 32) =
        DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec ks.coinsB := by
      rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ 10 32 (by omega),
        Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE hlay.rnd_spkB]; rfl
    have hγ_pq : gamma interp S g pqskTerm = kseed := by
      rcases hky_cases with ⟨_, rfl, rfl⟩ | ⟨kidx, hkidx, _, rfl, rfl⟩
      · rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ 16 64 (by omega),
          Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE hlay.rnd_lrB]; rfl
      · rw [Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ (26 + 10 * kidx) 64 (by omega),
          Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE (hlay.bob_pairs kidx hkidx).2.2.2.1]
        unfold DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh
        dsimp only
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        congr 1; omega
    -- Extract `gamma` on `w.ek`, `w.ct`, `w.raw`, `w.msg` from `hrep`
    obtain ⟨_, _, _, hrecv_m, q₂, hq₂_w, hfaith₂⟩ := hrep
    obtain ⟨q₁, hq₁_w, hbk₁, hct₁, hmsg₁, _⟩ := hrecv_m
    rw [hparse_wire] at hq₁_w hq₂_w
    cases Option.some.inj hq₁_w; cases Option.some.inj hq₂_w
    have hγ_ek_ec : djbKey m.baseKey = ecKey (gamma interp S g w.ek) := hq_bk.symm.trans hbk₁
    have hγ_ek : gamma interp S g w.ek = Symbolic.Swarm.CREF.TR.ekBytes pf := by
      unfold djbKey ecKey at hγ_ek_ec
      rw [Symbolic.Swarm.CREF.Cli.Slots.ekBytes_preKeyFieldsOf]
      exact (List.cons.inj hγ_ek_ec).2.symm
    have hγ_ct : gamma interp S g w.ct = m.kyberCt.toList := by
      rw [hq_kct] at hct₁
      have h1 := Option.some.inj hct₁
      unfold DY.Libsignal.Composed.Refinement.kyberKey at h1
      exact (List.cons.inj h1).2.symm
    obtain ⟨msg', hparse', hwire_g, hmac_g, hspqr_mac, hct_g, hrk_g, hpqr_g, hcnt_g, hver_g⟩ := hfaith₂
    rw [w.hparse] at hparse'; cases Option.some.inj hparse'
    -- Reconcile `interp'` (`interpOfParams`) vs `interp`
    have hγ_eq : ∀ t, gamma interp' S g t = gamma interp S g t := fun t =>
      congrFun (congrFun (congrFun (Symbolic.Swarm.CREF.Cli.gamma_interpOfParams interp realPEParams) S) g) t
    have hExt' : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli interp' :=
      Symbolic.Swarm.CREF.Cli.externContractsHoldCli_interpOfParams realPEParams hcontracts
    obtain ⟨hInit', hRecvState'⟩ := realOpaqueSem_spqr_interpOfParams_rn hmatch
    have hγ_kem : gamma interp' S g
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap w.pqsk w.ct)).getD
          (DY.PQKem.kemRejKey w.pqsk w.ct)) =
        (DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList).getD [] := by
      rw [hγ_eq, hpqsk_eq]
      have hkm_g := gamma_bobKemShare_kg_rn hE.2.1 hnkm_pf rfl hpqT hseed_eq hseed_mem hγ_pq
        rfl (by simp) hγ_ct
      rw [hkm_g]
      have hkd_i' : DY.Libsignal.Composed.Refinement.kyberDecapsBytes interp' r m.kyberCt.toList =
          interp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol
            [(CryptoGames.MLKEM.kyber1024KeyPair kseed).2, m.kyberCt.toList] := by
        rw [syntheticSetupKg_rn_kyberDecapsBytes]
        exact Symbolic.Swarm.CREF.Cli.interpOfParams_other interp realPEParams
          DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol _ (by decide)
      rw [hkd_i']
    have hsec_r := syntheticSetupKg_rn_secretBytes ks hwf kseed opkSec?
    have hγ_opk : Option.map (gamma interp' S g) (w.opk.map (DY.Libsignal.PQXDH.agree w.ek ·)) =
        pf.preKeyId.map (fun _ => Symbolic.Swarm.CREF.TR.dhAgreeBytes interp'
          (DY.Libsignal.Composed.Refinement.secretBytes r 6)
          (Symbolic.Swarm.CREF.TR.ekBytes pf)) := by
      rcases hopk_cases with ⟨hop_none, rfl, rfl⟩ | ⟨oidx, hoidx, hop_some, hopT, rfl, rfl⟩
      · have hw_none : w.opk = none := hopk_none_fn (hq_opk.trans hop_none)
        simp [pf, Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf, hop_none, hw_none]
      · have hw_some : w.opk = some (randTerm (22 + 10 * oidx) 32) :=
          hopk_some_fn (BitVec.ofNat 32 (oidx + 1)) (randTerm (22 + 10 * oidx) 32)
            (hq_opk.trans hop_some) hopT
        have hγ_o : gamma interp' S g (randTerm (22 + 10 * oidx) 32) =
            DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx := by
          rw [hγ_eq, Symbolic.Proofs.Keygen.SlotEnv.gamma_randTerm_pos _ _ _ (22 + 10 * oidx) 32 (by omega),
            Symbolic.Proofs.Keygen.SlotEnv.ghost_sigma_of_setup_rnd hE (hlay.bob_pairs oidx hoidx).1]
          unfold DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh
          dsimp only
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr (by omega)]
          rw [ite_eq_left_iff.mpr (by omega)]
          congr 1; omega
        simp only [pf, Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf, hop_some, hw_some,
          Option.map_some, Option.some.injEq]
        rw [Symbolic.Swarm.CREF.TR.gamma_agree interp' hExt'.1, hγ_o, hγ_eq, hγ_ek,
          hsec_r.2.2.2 _ rfl]
        rfl
    -- Apply `rpkT1_rel0_kg_rn` + `rpk_skipped_fresh_kg_rn` + `rpkT1_core_tr_rn`
    have hrel0 : ∀ s0 : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)),
        Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r pf s0.state →
        Symbolic.Swarm.CREF.TR.StateRel interp' S g
          (Symbolic.Swarm.CREF.bobInitSt ks.alice w.out.ikB w.out.ikA w.out.keys w.out.spkSk
            w.msg.ratchetKey)
          (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec
            (Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkSessionNorm
              (Symbolic.Swarm.CREF.CliPure.rpkSpkPub interp' r) s0)) := fun s0 hs0 =>
      rpkT1_rel0_kg_rn hExt'.1 hwf hInit' w hikB_eq hspk_eq hikA_eq
        (hγ_eq _ |>.trans hγ_ikA) (hγ_eq _ |>.trans hγ_ikB) (hγ_eq _ |>.trans hγ_spk)
        (keygenSpkSec_length_rn hwf.2.2.2.2.2) (hγ_eq _ |>.trans hγ_ek)
        hγ_opk hγ_kem rfl s0 hs0
    have hfresh_sk := rpk_skipped_fresh_kg_rn hreach w (hpath q hparse_wire).2.1
      hbk₁ hq_kpk (hpqsk_eq ▸ hpqT)
    have hRkLen : (gamma interp' S g w.keys.rk).length = 32 :=
      Symbolic.Swarm.CREF.CliPure.rpkT1_rkLen w
    have hDhsLen : (gamma interp' S g w.spk).length = 32 := by
      rw [hγ_eq, hspk_eq, hγ_spk]; exact keygenSpkSec_length_rn hwf.2.2.2.2.2
    have hPk_eq : gamma interp' S g w.msg.ratchetKey = pf.inner.senderRatchetKey.bytes.toList := by
      rw [hγ_eq, hrk_g, hinner_eq]; rfl
    have hPkLen : (gamma interp' S g w.msg.ratchetKey).length = 32 := by
      rw [hPk_eq]; exact hrk_len
    have hPkLow : DY.X25519.isLowOrderKey ((gamma interp S g w.msg.ratchetKey).map BitVec.toNat) =
        false := by
      rw [← hγ_eq, hPk_eq]; exact hrk_low
    have hTheir : pf.inner.senderRatchetKey =
        ⟨DY.Libsignal.TripleRatchet.Refinement.vec32 (gamma interp' S g w.msg.ratchetKey)⟩ := by
      rw [hPk_eq]
      cases hsrk : pf.inner.senderRatchetKey with
      | mk v =>
        congr 1; apply Subtype.ext
        change v.toList = (v.toList ++ List.replicate 32 0#8).take 32
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hCtr : UInt32.ofBitVec pf.inner.counter = w.msg.counter := by
      rw [← UInt32.ofBitVec_toBitVec w.msg.counter]
      congr 1; apply BitVec.eq_of_toNat_eq
      change pf.inner.counter.toNat = w.msg.counter.toNat
      have : pf.inner.counter = q.inner.counter := by
        simp [pf, Symbolic.Swarm.CREF.Cli.Slots.rpkNew_preKeyFieldsOf, hinner_eq]
      rw [this]; exact hcnt_g.symm
    have hSpqr : ∀ (st0 : SessionState HwBytes) (newPqr : HwBytes) (key : CryptoGames.HKDF.Salt),
        Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r pf st0 →
        (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone
            (DY.Libsignal.Refinement.sha256CompressFunction interp')
            (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp')
            (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp')).recv
          st0.pqRatchetState pf.inner.pqRatchet = Except.ok (newPqr, key) →
        gamma interp' S g w.spqr' = newPqr := by
      intro st0 newPqr key hst0 hrecv
      let s_tmp : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8)) :=
        { state := st0, pendingPreKey := none, pendingKyberPreKey := none,
          aliceBaseKey := pf.baseKey.take 33, remoteRegistrationId := 0#32,
          localRegistrationId := r.regIdB }
      have hrel_tmp := hrel0 s_tmp hst0
      have hpq0 : st0.pqRatchetState =
          gamma interp' S g (DY.Spqr.spqrInit w.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A) := by
        have hsr := congrArg (fun x => x.pqRatchetState) hrel_tmp.2
        simpa [Symbolic.Swarm.CREF.TR.sessionOf, Symbolic.Swarm.CREF.bobInitSt,
          Symbolic.Swarm.CREF.BobStartOk.out, Symbolic.Swarm.CREF.bobOut,
          Symbolic.Swarm.CREF.TR.eraseSkipped, Symbolic.Swarm.CREF.TR.eraseUnmodelled,
          Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
          Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
          Symbolic.Swarm.CREF.CliPure.RpkDHa.rpkSessionNorm, s_tmp] using hsr
      have hpqr_pf : gamma interp' S g w.msg.pqRatchet = pf.inner.pqRatchet := by
        rw [hγ_eq, hpqr_g, hinner_eq]; rfl
      have hpf_msg : pf.message = q.message := hminner
      have hF_spqr : DY.Libsignal.Composed.Refinement.FaithfulInner interp' S g w.raw pf :=
        ⟨w.msg, w.hparse,
          (hγ_eq _).trans (by rw [hwire_g, hpf_msg]),
          (hγ_eq _).trans (by rw [hmac_g, hpf_msg]),
          hspqr_mac,
          (hγ_eq _).trans (by rw [hct_g, hinner_eq]; rfl),
          hPk_eq, hpqr_pf,
          hcnt_g.trans (by rw [hinner_eq]; rfl),
          hver_g.trans (by rw [hinner_eq]; rfl)⟩
      exact Symbolic.Swarm.CREF.CliPure.rpkT1_spqr_of_faithfulInner hRecvState' w hF_spqr
        st0 newPqr key hpq0 hrecv
    have hrec_rel' : Symbolic.Swarm.CREF.RpkRecRel interp' S g tr' ks.bob
        (Symbolic.Swarm.CREF.rpkR_finalSt w) b_new :=
      rpkT1_core_tr_rn hExt'.1 hTie w hreach hrel0 hRkLen hDhsLen hTheir hPkLen
        hrng_eq.1 hcoins hCtr hSpqr hfresh_sk
    obtain ⟨rec_new, hb_new_eq, hrel_new', hsk_new', hnd_new'⟩ := hrec_rel'
    have hrel_new : Symbolic.Swarm.CREF.TR.StateRel interp S g
        (Symbolic.Swarm.CREF.rpkR_finalSt w) rec_new :=
      (stateRel_interpOfParams_iff_rn interp S g _ _).mp hrel_new'
    have hsk_new : ∀ c ∈ rec_new.current.receiverChains, ∀ k ∈ c.messageKeys,
        ∃ (pk : DY.Bytes) (rIdx srcIdx skIdx : Nat) (seed : DY.Bytes),
          tr'.EventLoggedAt (TREvent.SkippedKeyStored
            ((Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo ks.bob) pk (UInt32.ofBitVec k.1)
            seed rIdx srcIdx) skIdx ∧
          (!DY.Libsignal.TripleRatchet.skippedKeyUsedB tr' skIdx) = true ∧
          (!DY.Libsignal.TripleRatchet.receiverKeyUsedB tr'
            ((Symbolic.Swarm.CREF.rpkR_finalSt w).sessionInfo ks.bob) seed (UInt32.ofBitVec k.1) rIdx) = true ∧
          gamma interp S g seed = k.2 ∧
          c.senderRatchetKey = Symbolic.Swarm.CREF.TR.serializedKey (gamma interp S g pk) ∧
          (DY.Libsignal.TripleRatchet.findRecvChain (Symbolic.Swarm.CREF.rpkR_finalSt w).toDRState.recv pk).isSome = true := by
      intro ch hch kv hkv
      obtain ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, h4, h5, h6⟩ := hsk_new' ch hch kv hkv
      exact ⟨pk, rIdx, srcIdx, skIdx, seed, h1, h2, h3, (hγ_eq _).symm.trans h4,
        by rw [← hγ_eq]; exact h5, h6⟩
    obtain ⟨bobIdx, hbob_get, hbob_cur⟩ := rpkR_final_current_tr_rn w
    have hks_new : Symbolic.Swarm.CREF.TR.TRKeyShape interp S g (Symbolic.Swarm.CREF.rpkR_finalSt w) :=
      trKeyShape_rpkR_finalSt_rn w (by rw [hrng_eq.2]; exact hcoins)
    have hrec_bob_new : Symbolic.Proofs.Keygen.SlotEnv.RecordEntryInvKg interp S g tr' ks.bob b_new :=
      ⟨rec_new, Symbolic.Swarm.CREF.rpkR_finalSt w, bobIdx, Or.inl hb_new_eq, hbob_get, hbob_cur,
        hrel_new, hsk_new, hks_new, hnd_new'⟩
    have hrole_tr' : Symbolic.Proofs.Keygen.SlotEnv.RoleSnapshotsKg ks tr' :=
      bobStartTr_roleSnapshots_rn hwf.1 w hi_pre.roles
    -- Assemble `StepInvAtKg` at `(ss₁ ++ pre) ++ [s]` (`tr'`)
    have hi_step : Symbolic.Proofs.Keygen.SlotEnv.StepInvAtKg interp ks S g
        ((ss₁ ++ pre) ++ [s]) t' (evs ++ [.run ev]) accepted' :=
      { recInv := fun p b hb => by
          rw [htr'_eq]
          by_cases hpb : p = ks.bob
          · subst hpb
            refine ⟨Or.inr rfl, ?_⟩
            rcases hrecB_case with ⟨hrec_eq, _⟩ | ⟨x_old, g_old, rr_arch, hrec_eq, harch_eq, _, hstrip, _⟩
            · rw [hrec_eq] at hb; injection hb with hbeq; subst hbeq; exact hrec_bob_new
            · rw [hrec_eq] at hb; injection hb with hbeq; subst hbeq
              have harch_app : noMatchRecordBytes x_old g_old x' g' =
                  b_new ++ rr_arch.previous.flatMap (DY.Libsignal.Rust.msgField 2) := by
                rw [harch_eq]; dsimp only [b_new]; rw [← hstrip]
                unfold recordBytes
                simp
              exact recordEntryInvKg_with_previous_rn harch_app hrec_bob_new
          · rw [hrec_other p hpb] at hb
            obtain ⟨hp_ab, hri⟩ := hi_pre.recInv p b hb
            exact ⟨hp_ab, bobStartTr_recordEntryInv_other_rn hpb w hri⟩
        recCanon := fun p b hb => by
          rw [htr'_eq, hinitIds_eq]
          by_cases hpb : p = ks.bob
          · subst hpb
            rcases hrecB_case with ⟨hrec_eq, hcan_new⟩ | ⟨x_old, g_old, rr_arch, hrec_eq, harch_eq, hprev_ne, hstrip, hcan_new⟩
            · rw [hrec_eq] at hb; injection hb with hbeq; subst hbeq
              exact Or.inl ⟨hcan_new, bobStartTr_pendingPreKey_bob_none_rn hwf.1 w hreach_tr' hrole_tr'⟩
            · rw [hrec_eq] at hb; injection hb with hbeq; subst hbeq
              exact Or.inr (Or.inr ⟨rr_arch, harch_eq, hprev_ne, by rw [hstrip]; exact hcan_new⟩)
          · rw [hrec_other p hpb] at hb
            have hpa : p = ks.alice := by
              rcases (hi_pre.recInv p b hb).1 with rfl | h2
              · rfl
              · exact False.elim (hpb h2)
            subst hpa
            exact bobStartTr_recordCanon_alice_rn hwf.1 hreach w (hi_pre.recCanon ks.alice b hb)
        pkTrack := by
          rw [htr'_eq]
          obtain ⟨hbd_lr, hbd_pq, hopk_tr'⟩ := bobStartTr_bobDone_and_opkUsed_rn tr ks.bob ks.alice
            w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m
          have hkp_inj : ∀ {x y : DY.Bytes}, DY.PQKem.kemPk x = DY.PQKem.kemPk y → x = y :=
            Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemPk_inj
          have hrt_inj : ∀ {t1 t2 s1 s2 : Nat}, randTerm t1 s1 = randTerm t2 s2 → t1 = t2 := by
            intro t1 t2 s1 s2 h
            have hv := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) h
            simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq,
              DY.Random.Random.mk.injEq] at hv
            exact hv.1
          have hdh_inj : ∀ {x y : DY.Bytes}, DY.DiffieHellman.dhPk x = DY.DiffieHellman.dhPk y → x = y :=
            Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj
          have hpqpk_out : w.out.pqpk = DY.PQKem.kemPk pqskTerm := by
            dsimp only [Symbolic.Swarm.CREF.BobStartOk.out, Symbolic.Swarm.CREF.bobOut]
            rw [hpqsk_eq]
          refine
            { lr_baseKeys_iff := fun bk => by
                rw [hacc'_eq, hbd_lr, hpqpk_out]
                rcases hky_cases with ⟨hk1, rfl, _⟩ | ⟨kidx, hkidx, hk_id, rfl, _⟩
                · simp only [hk1, ↓reduceIte, List.mem_append, List.mem_singleton]
                  constructor
                  · rintro (hm | rfl)
                    · obtain ⟨ek, hek, rfl⟩ := (hi_pre.pkTrack.lr_baseKeys_iff bk).mp hm
                      exact ⟨ek, Or.inl hek, rfl⟩
                    · exact ⟨w.ek, Or.inr rfl, hγ_ek_ec⟩
                  · rintro ⟨ek, hek, rfl⟩
                    rcases hek with h0 | rfl
                    · exact Or.inl ((hi_pre.pkTrack.lr_baseKeys_iff _).mpr ⟨ek, h0, rfl⟩)
                    · exact Or.inr hγ_ek_ec.symm
                · have hnB : ks.nB ≤ 100 := hwf.2.2.2.1
                  have hne1 : m.kpkId ≠ 1#32 := by
                    rw [hk_id]; intro heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
                  have hne_pk : DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ≠
                      DY.PQKem.kemPk (randTerm 16 64) := fun h => by
                    have := hrt_inj (hkp_inj h); omega
                  simp only [hne1, hne_pk, ↓reduceIte, List.append_nil]
                  exact hi_pre.pkTrack.lr_baseKeys_iff bk
              ot_kyber_fresh_of_unused := fun stX hX kidx hkidx hsome => by
                have hsome' := (bob_key_presence_transfer_rn hwf hB' hX).1 kidx hkidx hsome
                obtain ⟨hsome0, hne_kid⟩ := hkot_pres kidx hkidx hsome'
                have hnot0 := hi_pre.pkTrack.ot_kyber_fresh_of_unused stB
                  (by simpa [Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor, hboF] using hB) kidx hkidx hsome0
                rw [hbd_pq, hpqpk_out, List.mem_append, List.mem_singleton]
                rintro (h0 | h1)
                · exact hnot0 h0
                · rcases hky_cases with ⟨_, rfl, _⟩ | ⟨kidx', hkidx', hk_id, rfl, _⟩
                  · have hts := hrt_inj (hkp_inj h1); omega
                  · have hts := hrt_inj (hkp_inj h1)
                    have : kidx = kidx' := by omega
                    subst this; exact hne_kid hk_id.symm
              bob_opk_unused_of_present := fun stX hX oidx hoidx hsome => by
                have hsome' := (bob_key_presence_transfer_rn hwf hB' hX).2 oidx hoidx hsome
                obtain ⟨hsome0, hne_oid⟩ := hot_pres oidx hoidx hsome'
                have hnot0 := hi_pre.pkTrack.bob_opk_unused_of_present stB
                  (by simpa [Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor, hboF] using hB) oidx hoidx hsome0
                rw [hopk_tr', hnot0, Bool.false_or]
                dsimp only [Symbolic.Swarm.CREF.BobStartOk.out, Symbolic.Swarm.CREF.bobOut]
                rcases hopk_cases with ⟨hop_none, _, _⟩ | ⟨oidx', hoidx', hop_some, hopT, _, _⟩
                · rw [hopk_none_fn (hq_opk.trans hop_none)]; rfl
                · rw [hopk_some_fn (BitVec.ofNat 32 (oidx' + 1)) (randTerm (22 + 10 * oidx') 32)
                    (hq_opk.trans hop_some) hopT]
                  simp only [Option.map_some, decide_eq_false_iff_not, not_and]
                  intro _ heq
                  have hts := hrt_inj (hdh_inj heq)
                  have : oidx' = oidx := by omega
                  subst this; exact hne_oid hop_some
              alice_opk_unused := fun opk => by
                rw [hopk_tr', hi_pre.pkTrack.alice_opk_unused opk, Bool.false_or]
                cases w.out.opk with
                | none => rfl
                | some _ => simp [hwf.1.symm] }
        bobBaseKey := by
          rw [htr'_eq]
          intro rr hrr stateIdx st hget hcur
          have hbk_rr : rr.current.aliceBaseKey = ecKey (gamma interp S g w.ek) :=
            (hrrB_bk rr hrr).trans hγ_ek_ec
          rw [hbk_rr]
          exact Symbolic.Swarm.CREF.bksS_bobStartTr w
            (fun i st₀ hat => by rw [hrole_tr' ks.bob st₀ i hat]; exact decide_eq_false hwf.1.symm)
            stateIdx st hget hcur
        nsBound := by rw [htr'_eq, hsent_eq]; exact bobStartTr_nsBound_rn w hi_pre.nsBound
        chist := by
          rw [htr'_eq]
          exact bobStartTr_cHist_rn (Symbolic.Proofs.Keygen.SlotEnv.runSteps_le _ _)
            (skippedKeySrcLt_runTraceN_rn ks _) w hi_pre.chist
            (by rw [← hγ_eq]; exact hPkLen) hPkLow
        roles := by rw [htr'_eq]; exact hrole_tr' }
    -- Lift across invisible `tail`
    have happ_tail := Symbolic.Proofs.Keygen.SlotEnv.appendsOnlyEnv_of_all_invisible
      tail (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ((ss₁ ++ pre) ++ [s])) htail
    have hss_reassoc : ss = ((ss₁ ++ pre) ++ [s]) ++ tail := by
      simpa [List.append_assoc, hs_eq] using hss_eq
    have htr_tail_eq : DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks (((ss₁ ++ pre) ++ [s]) ++ tail) =
        DY.Libsignal.Composed.Refinement.runSteps tail
          (DY.Libsignal.Composed.Refinement.Keygen.runTraceN ks ((ss₁ ++ pre) ++ [s])) := by
      unfold DY.Libsignal.Composed.Refinement.Keygen.runTraceN
      rw [Symbolic.Proofs.Keygen.SlotEnv.runSteps_append]
    rw [hss_reassoc]
    exact Symbolic.Proofs.Keygen.SlotEnv.stepInvAtKg_of_appendsOnlyEnv
      (by rw [htr_tail_eq]; exact happ_tail)
      rfl hi_step

private theorem partyInvFor_alice_accepted_rn {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted accepted' : List HwBytes} {stA : PqParty}
    {d : DirectorySnapshot}
    (hA : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.alice stA d) :
    Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted' ks.alice stA d := by
  refine ⟨hA.party_eq, hA.me_eq, hA.peerId_eq, hA.signed_eq, hA.oneTime_len, hA.oneTime_entries,
    hA.kyberOneTime_len, hA.kyberOneTime_entries, ?_, hA.session_reach, hA.dir_read_equiv,
    hA.public_matches⟩
  rcases hco : Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty ks ks.alice with ⟨coins, n⟩
  have hklr := hA.kyberLastResort_inv
  rw [hco] at hklr
  obtain ⟨seen, h1, h2, _⟩ := hklr
  exact ⟨seen, h1, h2, fun heq => False.elim (hwf.1 heq)⟩

private theorem markKyberUsed_with_session_none_rn {st st1' : PqParty} {m : PreKeyMessageFields}
    (h : CryptoVerification.SignalSession.markKyberUsed { st with session := none } m = some st1') :
    ∃ st1, CryptoVerification.SignalSession.markKyberUsed st m = some st1 ∧
      st1' = { st1 with session := none } := by
  unfold CryptoVerification.SignalSession.markKyberUsed at h ⊢
  dsimp only at h ⊢
  cases hlk : List.lookup m.kpkId st.kyberOneTime with
  | some ko =>
    cases ko with
    | some ky =>
      simp only [hlk, Option.some.injEq] at h ⊢
      exact ⟨_, rfl, h.symm⟩
    | none =>
      simp only [hlk] at h ⊢
      cases hlr : List.lookup m.kpkId st.kyberLastResort with
      | none => simp [hlr] at h
      | some p =>
        simp only [hlr] at h ⊢
        by_cases hc : 37 * p.2.length > CryptoVerification.SignalSession.fileCapBytes ∨
            (m.spkId, m.baseKey) ∈ p.2
        · simp [hc] at h
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢
          exact ⟨_, rfl, h.symm⟩
  | none =>
    simp only [hlk] at h ⊢
    cases hlr : List.lookup m.kpkId st.kyberLastResort with
    | none => simp [hlr] at h
    | some p =>
      simp only [hlr] at h ⊢
      by_cases hc : 37 * p.2.length > CryptoVerification.SignalSession.fileCapBytes ∨
          (m.spkId, m.baseKey) ∈ p.2
      · simp [hc] at h
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h ⊢
        exact ⟨_, rfl, h.symm⟩

/-- Slot 5 (`CliKeygenSlotContracts.recvPrekeyNoMatch`): preserves `StepInvKg` across every
non-whisper Bob `recv` call whose pre-key message does not match Bob's existing session (all 4
non-whisper reject arms, fresh `stB.session = none` pre-key accept/reject, and archived no-match
`stB.session = some (x, g)` pre-key accept/reject), or exhibits `NextEventCollidesKeygen`. -/
theorem recv_prekey_no_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : DY.Libsignal.Composed.Refinement.Keygen.RealPrimsMatchKg interp)
    (hpost : Symbolic.Proofs.Keygen.SlotEnv.PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hinv : Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hbob : c.party = ks.bob)
    (hcmd : c.cmd = .recv peer)
    (hnw : c.stdin.head? ≠ some wireWhisperTag)
    (hnomatch : ∀ (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes)
        (body : HwBytes) (q : PreKeyFields),
      Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob stB
        (t.dirs ks.bob) →
      stB.session = some (x, g_s) →
      c.stdin = wirePrekeyTag :: body →
      parsePreKey body = some q →
      ¬ PqFieldsMatch x g_s q)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) :
    (∃ accepted', Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb
      (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
    ∃ g ss vis,
      ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        g ss vis evs ∧
      DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
        CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
        (runEventOfKg c (some (code, out))) := by
  have hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c := hvc.2.2.2.1
  have hboF : t.bobOff = false := by
    cases h : t.bobOff
    · rfl
    · exact False.elim (hbo h hbob)
  obtain ⟨stB, hB_bob⟩ := hinv.dirInv.2.1
  have hB : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp realPEParams ks accepted ks.bob
      stB (t.dirs ks.bob) := by
    simpa [Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor, hboF] using hB_bob
  have hpartyB : stB.party = .B := by
    rw [hB.party_eq, Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf_bob hwf.1]
  have hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg (t.dirs ks.bob) :=
    hbob ▸ hvc.2.2.1
  have hcoins : c.coins.length = 32 := by
    have h1 := hvc.1; rw [hcmd] at h1; exact h1
  have hvc_recv := hvc.2.2.2.2
  rw [hcmd] at hvc_recv
  have hpeer_eq : peer = ks.aliceAddr := by
    rw [hvc_recv.2.1, hbob]
    unfold peerOfPair; simp [hwf.1.symm]
  have hbundle : c.bundle = [] := hvc_recv.2.2.1
  have hvalid_pair : ValidAddressPair ks.aliceAddr ks.bobAddr := hwf.2.1
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) := by
    rw [hpartyB]; exact hvalid_pair.1
  have hwfB : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB :=
    wfPqFor_of_partyInvFor_bounded_rn hwf hB hbnd
  have hinB : InputsForKg c (t.dirs ks.bob) i := hbob ▸ hin
  have hin_valid : InputsFsValid i :=
    Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hinB
      (fun _ _ h => by rw [hcmd] at h; cases h)
  let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
  have hrc_eq : keyToBytes32 rc = c.coins :=
    Symbolic.Swarm.CREF.Cli.keyToBytes32_bytesToKey32 hcoins
  have hargv : i.argv = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).argv := by
    rw [hinB.1, hcmd, hpeer_eq]
    simp [pqRecvInputsFor, pqInputsFor, hpartyB, addrOfParty, Party.other,
      CryptoVerification.SignalSession.Cmd.argv]
  have hstdin_i : i.stdin =
      (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).stdin := hinB.2.2.1
  have hdirs_i : i.dirs = partyDirs := by
    rw [hinB.2.1, hcmd]; rfl
  obtain ⟨seen₀, hklr₀, _, _⟩ := by
    have h1 := hB.kyberLastResort_inv
    rw [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
    exact h1
  have hdeq_B : DirReadEquiv (t.dirs ks.bob)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party)
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) stB)) := by
    have h1 := hB.dir_read_equiv
    have ha : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
        addrOfParty ks.aliceAddr ks.bobAddr stB.party := by
      unfold addrOfPair; rw [hpartyB]; simp [hwf.1.symm, addrOfParty]
    have hp : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
        addrOfParty ks.aliceAddr ks.bobAddr stB.party.other := by
      unfold peerOfPair; rw [hpartyB]; simp [hwf.1.symm, addrOfParty, Party.other]
    rwa [ha, hp] at h1
  obtain ⟨_, hfs⟩ := fsReadEquiv_pqRecvInputsFor_of_inputsForKg_rn realPEParams
    ks.aliceAddr ks.bobAddr hpeer_valid hklr₀ hdeq_B hinB hdirs_i hbundle hrc_eq
  have hsb := hvc.2.1
  unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb
  rw [hcmd] at hsb
  have hstdin_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw
  have hreject_done : ∀ {c₁ : Nat}, c₁ ≠ 0 →
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files)
        (filesOf i.files)
        (.exited c₁ [] (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB c.stdin rc).files))
        (.exited code out files) →
      (∃ accepted', Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb
        (t.after ks c code out files)
        (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
      ∃ g ss vis,
        ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
          g ss vis evs ∧
        DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
          (runEventOfKg c (some (code, out))) := by
    intro c₁ hc₁ hodeq
    obtain ⟨hcode_eq, _, hdeq_out, hpub_out⟩ := scrubDir_after_recv_reject_rn realPEParams
      ks.aliceAddr ks.bobAddr hpeer_valid hklr₀ hdeq_B hinB hbundle hrc_eq hodeq
    exact Or.inl ⟨accepted, Symbolic.Proofs.Keygen.SlotEnv.stepInvKg_rejected_run hwf
      (hcode_eq ▸ hc₁) (Or.inr hbob) hbo (hbob.symm ▸ hdeq_out) (hbob.symm ▸ hpub_out) hinv⟩
  -- Arm 1: stdin does not start with `wirePrekey` (`wirePrekeyTag`)
  by_cases hnpk : c.stdin.head? ≠ some wirePrekey
  · have hodeq := hpost.recvOther ks.aliceAddr ks.bobAddr hvalid_pair stB c.stdin rc i code out files
      hwfB hstdin_lt hnw hnpk hin_valid hargv hstdin_i hfs hrun
    split_ifs at hodeq
    · exact hreject_done (by omega) hodeq
    · exact hreject_done (by omega) hodeq
  · push Not at hnpk
    cases hst_cons : c.stdin with
    | nil => rw [hst_cons] at hnpk; cases hnpk
    | cons hd body =>
      rw [hst_cons] at hnpk
      have hhd : hd = wirePrekeyTag := Option.some.inj hnpk
      subst hhd
      have hbody_lt : body.length < 2 ^ 32 := by
        rw [hst_cons] at hstdin_lt; simp at hstdin_lt; omega
      -- Arm 2: over stdin cap
      by_cases hcap : (wirePrekeyTag :: body).length > stdinCapBytes
      · have hodeq := hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hvalid_pair stB body rc i
          code out files hwfB (hst_cons ▸ hstdin_lt) hcap hin_valid (hst_cons ▸ hargv)
          (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
        exact hreject_done (by omega) (hst_cons.symm ▸ hodeq)
      · have hcap_le : (wirePrekey :: body).length ≤ stdinCapBytes := Nat.not_lt.mp hcap
        -- Arm 3: `parsePreKey body = none`
        cases hparse : parsePreKey body with
        | none =>
          have hodeq := hpost.recvPrekeyReject ks.aliceAddr ks.bobAddr hvalid_pair stB body rc i
            code out files hwfB hbody_lt hcap_le hparse hin_valid (hst_cons ▸ hargv)
            (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
          exact hreject_done (by omega) (hst_cons.symm ▸ hodeq)
        | some q =>
          -- Arm 4: `preKeyOfBody? body = none`
          cases hpm : preKeyOfBody? body with
          | none =>
            have hodeq := hpost.recvPrekeyUntyped ks.aliceAddr ks.bobAddr hvalid_pair stB body q rc i
              code out files hwfB hbody_lt hcap_le hparse hpm
              (fun x g hs => hnomatch stB x g body q hB hs hst_cons hparse)
              hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
            exact hreject_done (by omega) (hst_cons.symm ▸ hodeq)
          | some m =>
            -- Arm 5: typed pre-key message (`preKeyOfBody? body = some m`)
            let X := Symbolic.Swarm.CREF.Cli.Xof interp realPEParams
            obtain ⟨q', hq', hv4, hminner, hq_opk, hq_spk, hq_kpk, hq_kct, hq_bk, hq_ik, hq_try⟩ :=
              preKeyOfBody?_some_inv hpm
            cases Option.some.inj (hparse.symm.trans hq')
            have hparse_wire : parsePreKeyWire c.stdin = some q := by
              rw [hst_cons]; unfold parsePreKeyWire; simpa using hparse
            have hmlt : m.inner.length + 2048 < 2 ^ 32 := by
              rw [hminner]; exact hsb.2.2.1 q hparse_wire
            -- Unified dispatch on `pqRecvPrekeyModelFor X realPEParams ... { stB with session := none } m rc`
            have hmod_cases : ∀ (o₁ : Outcome)
                (hagree : OutcomeMatchesModelExceptPathFor realPEParams ks.aliceAddr ks.bobAddr
                  (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)
                  (sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other))
                  (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                    { stB with session := none } m rc) o₁)
                (hodeq : OutcomeDirReadEquiv
                  (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                    (wirePrekey :: body) rc).files)
                  (filesOf i.files) o₁ (.exited code out files))
                (hsess_case :
                  (stB.session = none ∧
                    o₁ = pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
                      (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                        (wirePrekey :: body) rc)
                      (pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                        { stB with session := none } m rc)) ∨
                  (∃ x_old g_old, stB.session = some (x_old, g_old) ∧
                    ¬ PqSessionMatches x_old g_old m ∧
                    PreKeyNoMatchKg ks t c ∧
                    (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31 ∧
                    NoMatchSessionFilePureFor X realPEParams ks.aliceAddr ks.bobAddr stB
                      x_old g_old m rc o₁)),
                (∃ accepted', Symbolic.Proofs.Keygen.SlotEnv.StepInvKg interp ks kb
                  (t.after ks c code out files)
                  (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted') ∨
                ∃ g ss vis,
                  ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
                    g ss vis evs ∧
                  DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
                    CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs
                    (runEventOfKg c (some (code, out))) := by
              intro o₁ hagree hodeq hsess_case
              cases hmod : pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                  { stB with session := none } m rc with
              | none =>
                unfold OutcomeMatchesModelExceptPathFor at hagree
                rw [hmod] at hagree
                dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hagree
                rw [hagree] at hodeq
                cases hodeq
              | some opt =>
                cases opt with
                | none =>
                  unfold OutcomeMatchesModelExceptPathFor at hagree
                  rw [hmod] at hagree
                  dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hagree
                  rw [hagree] at hodeq
                  exact hreject_done (by omega) (hst_cons.symm ▸ hodeq)
                | some res =>
                  rcases res with ⟨st_out, pt⟩
                  -- Unpack `pqRecvPrekeyModelFor ... = some (some (st_out, pt))`
                  have hmod_u := hmod
                  unfold pqRecvPrekeyModelFor at hmod_u
                  dsimp only at hmod_u
                  cases htf : SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
                      m.inner with
                  | error _ => rw [htf] at hmod_u; cases hmod_u
                  | ok inner =>
                    rw [htf] at hmod_u
                    have htr_none : ({ stB with session := none }).trusts ⟨⟨m.idPub⟩⟩ =
                        stB.trusts ⟨⟨m.idPub⟩⟩ := rfl
                    rw [htr_none] at hmod_u
                    cases htrust : stB.trusts ⟨⟨m.idPub⟩⟩ with
                    | false => simp [htrust] at hmod_u
                    | true =>
                      simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod_u
                      have hpk_none : CryptoVerification.SignalSession.preKeysNamedBy
                          { stB with session := none } m =
                          CryptoVerification.SignalSession.preKeysNamedBy stB m := rfl
                      rw [hpk_none] at hmod_u
                      cases hk : CryptoVerification.SignalSession.preKeysNamedBy stB m with
                      | none => simp [hk] at hmod_u
                      | some k =>
                        simp only [hk] at hmod_u
                        cases hdec : LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor
                            X realPEParams ks.aliceAddr ks.bobAddr stB.party stB.me k m rc with
                        | none => rw [hdec] at hmod_u; cases hmod_u
                        | some dec_opt =>
                          rw [hdec] at hmod_u
                          cases dec_opt with
                          | none => cases hmod_u
                          | some triple =>
                            rcases triple with ⟨x', g', pt'⟩
                            dsimp only at hmod_u
                            cases hmk0 : CryptoVerification.SignalSession.markKyberUsed
                                { stB with session := none } m with
                            | none => rw [hmk0] at hmod_u; cases hmod_u
                            | some st1_none =>
                              rw [hmk0] at hmod_u
                              injection hmod_u with h1; injection h1 with h2
                              injection h2 with hst_out_eq hpt_eq
                              subst pt'
                              obtain ⟨st1, hmk, hst1_eq⟩ := markKyberUsed_with_session_none_rn hmk0
                              have hst_out_canonical : st_out =
                                  { CryptoVerification.SignalSession.removeOpk st1 m with
                                    peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') } := by
                                rw [← hst_out_eq, hst1_eq]
                                unfold CryptoVerification.SignalSession.removeOpk
                                cases m.opkId <;> rfl
                              -- Key terms + post-accept record bundle + store updates
                              obtain ⟨kseed, pqskTerm, opkSec?, opkTerm?, hspk_id, hspk_priv, hpqT,
                                hseed_eq, hseed_mem, hksec, hky_cases, hopk_cases⟩ :=
                                bob_accept_key_terms_rn hwf
                                  (bobKeyStoreInvN_of_partyInvFor_rn hwf hB) hk hmk
                              have hmeB : stB.me = ⟨CryptoGames.MLKEM.toByteVec 32
                                  (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsB),
                                  DY.Libsignal.Composed.Refinement.Keygen.keygenRegId ks.coinsB⟩ := by
                                have h1 := hB.me_eq
                                rwa [Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1] at h1
                              have hid_pub : m.idPub.toList = DY.Libsignal.Composed.Refinement.pubBytes interp
                                  (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA) := by
                                have hp := hB.peerId_eq
                                unfold CryptoVerification.SignalSession.PqParty.trusts at htrust
                                rw [hp] at htrust
                                have hid_eq := of_decide_eq_true htrust
                                have hv : m.idPub = CryptoGames.MLKEM.toByteVec 32
                                    (DY.Libsignal.Composed.Refinement.pubBytes interp
                                      (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA)) := by
                                  have hpi : Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf ks ks.bob =
                                      DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA := by
                                    unfold Symbolic.Proofs.Keygen.PqPartyInvN.peerIkSecOf
                                    simp [hwf.1.symm]
                                  rw [hpi] at hid_eq
                                  exact (congrArg (fun id : IdentityKey => id.publicKey.bytes) hid_eq).symm
                                rw [hv]
                                have hplen : (DY.Libsignal.Composed.Refinement.pubBytes interp
                                    (DY.Libsignal.Composed.Refinement.Keygen.keygenIkSec ks.coinsA)).length = 32 :=
                                  Symbolic.Swarm.CREF.Cli.pubBytes_length_of_modelAgree
                                    (P := realPEParams) hmatch
                                    (keygenIkSec_length_rn hwf.2.2.2.2.1)
                                exact toByteVec_toList_of_len_rn hplen
                              have hopk_bun : (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
                                  (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
                                    k.opk = some (BitVec.ofNat 32 (oidx + 1), CryptoGames.MLKEM.toByteVec 32
                                      (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)) ∧
                                    opkSec? = some (DY.Libsignal.Composed.Refinement.Keygen.keygenOpkSec ks.coinsB oidx)) := by
                                rcases hopk_cases with ⟨h1, h2, h3, _⟩ | ⟨oidx, hoidx, h1, _, h2, h3, _⟩
                                · exact Or.inl ⟨h1, h2, h3⟩
                                · exact Or.inr ⟨oidx, hoidx, h1, h2, h3⟩
                              obtain ⟨inner', dk, st_dec, htf', hspk_k, hkpk_k, hacc_k, hdec_rec,
                                hx', hg', hrpq, hlen_bnew, _, hTie, hooo_new, hrr_new, hcan_new,
                                hrk_len, hrk_low⟩ :=
                                bob_accept_record_bundle_for_rn hcontracts hmatch hwf hwfB hpartyB hmeB
                                  hid_pub hspk_priv hksec hopk_bun hcoins (hpartyB ▸ hdec)
                              have hinner'_eq : inner' = inner := Except.ok.inj (htf'.symm.trans htf)
                              subst inner'
                              have hg'_party : g'.party = .B := by rw [hg']
                              have hq_inner_eq : q.inner = inner := by
                                rw [htf] at hq_try; exact (Except.ok.inj hq_try).symm
                              let accepted' : List HwBytes :=
                                if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
                              -- Compute `code = 0`, `out = pt`, `t'.bobOff`, `hB'`, `hrecB_case`, `hrrB_bk`, `hoooB`
                              have hprops_raw := fun (d₀ : DirectorySnapshot) =>
                                markKyberUsed_removeOpk_props_rn (d₀ := d₀) hwf hB hspk_id htrust hmk hrpq hg'_party
                              obtain ⟨hparty_st', ⟨seen', hklr_st'⟩, hnd_st', hpaths_st',
                                hkot_pres, hot_pres, _⟩ := hprops_raw (scrubDir files)
                              -- Split fresh vs archived no-match to extract `code = 0`, `out = pt`, `PqBobInvFor`, `records`
                              have hbranch_out :
                                  code = 0 ∧ out = pt ∧
                                  Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor interp realPEParams ks
                                    accepted' (t.after ks c 0 out files).bobOff st_out
                                    ((t.after ks c 0 out files).dirs ks.bob) ∧
                                  Symbolic.Swarm.CREF.SpqrOooBounded
                                    (Symbolic.Swarm.CREF.pqStateOf
                                      (((t.after ks c 0 out files).records ks ks.bob).getD [])) ∧
                                  (∃ bB, (t.after ks c 0 out files).records ks ks.bob = some bB) ∧
                                  (((t.after ks c 0 out files).records ks ks.bob =
                                      some (encodeRecordUnderExtras (fun _ => x') g') ∧
                                    ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
                                      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg
                                        (encodeRecordUnderExtras (fun _ => x') g'))) ∨
                                   (∃ (x_old : RecordExtras) (g_old : GhostState HwBytes) (rr_arch : RecordRec),
                                    (t.after ks c 0 out files).records ks ks.bob =
                                      some (noMatchRecordBytes x_old g_old x' g') ∧
                                    noMatchRecordBytes x_old g_old x' g' = recordBytes rr_arch ∧
                                    rr_arch.previous ≠ [] ∧
                                    recordBytes { rr_arch with previous := [] } =
                                      encodeRecordUnderExtras (fun _ => x') g' ∧
                                    ((encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 32 - 2 ^ 20 →
                                      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg
                                        (encodeRecordUnderExtras (fun _ => x') g')))) ∧
                                  (∀ rr : RecordRec,
                                    (t.after ks c 0 out files).records ks ks.bob = some (recordBytes rr) →
                                    rr.current.aliceBaseKey = djbKey m.baseKey ∧
                                    rr.current.pendingKyberPreKey = none) := by
                                rcases hsess_case with ⟨hsess_none, ho₁_eq⟩ |
                                    ⟨x_old, g_old, hsess_some, hnm_sess, hnm_kg, hlen_old, hnm_file⟩
                                · -- Fresh (`stB.session = none`)
                                  rw [ho₁_eq, hmod] at hodeq
                                  dsimp only [pqxdhExpectedOutcomeFor, Option.map, observe] at hodeq
                                  obtain ⟨hcode0, hout_pt, hdeq_acc, hpub_acc⟩ :=
                                    scrubDir_after_recv_accept_rn realPEParams ks.aliceAddr ks.bobAddr
                                      hpeer_valid (hst_out_canonical ▸ hparty_st')
                                      (hst_out_canonical ▸ hklr_st')
                                      (hst_out_canonical ▸ hpaths_st')
                                      hinB hbundle hrc_eq hodeq
                                  have hdir_acc : DirReadEquiv (scrubDir files)
                                      (filesOf (encodeDirForAddrs realPEParams
                                        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                                        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st_out)) := by
                                    have hpa : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
                                        addrOfParty ks.aliceAddr ks.bobAddr st_out.party := by
                                      unfold addrOfPair; rw [hst_out_canonical, hparty_st', hpartyB]
                                      simp [hwf.1.symm, addrOfParty]
                                    have hpp : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
                                        addrOfParty ks.aliceAddr ks.bobAddr st_out.party.other := by
                                      unfold peerOfPair; rw [hst_out_canonical, hparty_st', hpartyB]
                                      simp [hwf.1.symm, addrOfParty, Party.other]
                                    rwa [hpa, hpp]
                                  have hB_acc : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                                      realPEParams ks accepted' ks.bob st_out (scrubDir files) := by
                                    rw [hst_out_canonical]
                                    exact (hprops_raw (scrubDir files)).2.2.2.2.2.2
                                      (hst_out_canonical ▸ hdir_acc) hpub_acc
                                  have hrec_old_none : t.records ks ks.bob = none := by
                                    have h1 := Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
                                    rw [hsess_none] at h1
                                    unfold CliTurnKg.records; rw [h1]; rfl
                                  have hnot_nm := not_preKeyNoMatchKg_of_records_none (c := c) hrec_old_none
                                  have hbo'_f : (t.after ks c 0 out files).bobOff = false := by
                                    simp [CliTurnKg.after, hboF, hnot_nm]
                                  have hne_bnew : encodeRecordUnderExtras (fun _ => x') g' ≠ [] := by
                                    unfold encodeRecordUnderExtras CryptoVerification.E2E.msgField
                                      CryptoVerification.E2E.lenField
                                    intro h
                                    exact absurd
                                      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
                                      (by decide)
                                  have hrec_new_eq : (t.after ks c 0 out files).records ks ks.bob =
                                      some (encodeRecordUnderExtras (fun _ => x') g') := by
                                    have h1 := Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB_acc
                                    have hsess_out : st_out.session = some (x', g') := by
                                      rw [hst_out_canonical]
                                    rw [hsess_out] at h1
                                    unfold CliTurnKg.records
                                    simp only [CliTurnKg.after, hbob, ↓reduceIte, h1, Option.map_some,
                                      hne_bnew]
                                  refine ⟨hcode0, hout_pt, ?_, ?_, ⟨_, hrec_new_eq⟩,
                                    Or.inl ⟨hrec_new_eq, hcan_new⟩, ?_⟩
                                  · unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
                                    rw [hbo'_f]
                                    simpa [CliTurnKg.after, hbob] using hB_acc
                                  · rw [hrec_new_eq]; exact hooo_new
                                  · intro rr hrr
                                    rw [hrec_new_eq] at hrr
                                    exact hrr_new rr (Option.some.inj hrr)
                                · -- Archived no-match (`stB.session = some (x_old, g_old)`)
                                  have hsess_out : st_out.session = some (x', g') := by
                                    rw [hst_out_canonical]
                                  obtain ⟨hcode0, hout_pt, hscrub_sess, d₀, hsame_d₀, hdeq_d₀, hpub_d₀⟩ :=
                                    scrubDir_after_recv_accept_nomatch_rn realPEParams
                                      ks.aliceAddr ks.bobAddr hpeer_valid
                                      (hst_out_canonical ▸ hparty_st') hsess_out
                                      (hst_out_canonical ▸ hklr_st')
                                      (hst_out_canonical ▸ hnd_st')
                                      (hst_out_canonical ▸ hpaths_st')
                                      hmod hagree hnm_file hinB hbundle hrc_eq hodeq
                                  have hdir_d₀ : DirReadEquiv d₀
                                      (filesOf (encodeDirForAddrs realPEParams
                                        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
                                        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st_out)) := by
                                    have hpa : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
                                        addrOfParty ks.aliceAddr ks.bobAddr st_out.party := by
                                      unfold addrOfPair; rw [hst_out_canonical, hparty_st', hpartyB]
                                      simp [hwf.1.symm, addrOfParty]
                                    have hpp : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob =
                                        addrOfParty ks.aliceAddr ks.bobAddr st_out.party.other := by
                                      unfold peerOfPair; rw [hst_out_canonical, hparty_st', hpartyB]
                                      simp [hwf.1.symm, addrOfParty, Party.other]
                                    rwa [hpa, hpp]
                                  have hB_d₀ : Symbolic.Proofs.Keygen.SlotEnv.PartyInvFor interp
                                      realPEParams ks accepted' ks.bob st_out d₀ := by
                                    rw [hst_out_canonical]
                                    exact (hprops_raw d₀).2.2.2.2.2.2
                                      (hst_out_canonical ▸ hdir_d₀) hpub_d₀
                                  have hbo'_t : (t.after ks c 0 out files).bobOff = true := by
                                    simp [CliTurnKg.after, hnm_kg]
                                  have hsp_eq : sessionFile (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) =
                                      sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := by
                                    unfold sessionPathOfPair peerOfPair
                                    rw [hpartyB]; simp [hwf.1.symm, addrOfParty, Party.other]
                                  have hne_arch : noMatchRecordBytes x_old g_old x' g' ≠ [] :=
                                    DY.Libsignal.Composed.Refinement.Cli.ParD3.noMatchRecordBytes_ne_nil
                                      x_old g_old x' g'
                                  have hrec_arch_eq : (t.after ks c 0 out files).records ks ks.bob =
                                      some (noMatchRecordBytes x_old g_old x' g') := by
                                    unfold CliTurnKg.records
                                    simp only [CliTurnKg.after, hbob, ↓reduceIte, ← hsp_eq,
                                      hscrub_sess, hne_arch]
                                  obtain ⟨hooo_arch, hrr_arch, rr_arch, harch_eq, hprev_ne, hstrip⟩ :=
                                    archived_nomatch_record_facts_rn hlen_old hlen_bnew hooo_new hrr_new
                                  refine ⟨hcode0, hout_pt, ?_, ?_, ⟨_, hrec_arch_eq⟩,
                                    Or.inr ⟨x_old, g_old, rr_arch, hrec_arch_eq, harch_eq, hprev_ne,
                                      hstrip, hcan_new⟩, ?_⟩
                                  · unfold Symbolic.Proofs.Keygen.SlotEnv.PqBobInvFor
                                    rw [hbo'_t]; simp only [↓reduceIte, CliTurnKg.after, hbob]
                                    exact ⟨d₀, hB_d₀, fun q hq => hsame_d₀ q (by rwa [hsp_eq])⟩
                                  · rw [hrec_arch_eq]; exact hooo_arch
                                  · intro rr hrr
                                    rw [hrec_arch_eq] at hrr
                                    exact hrr_arch rr (Option.some.inj hrr)
                              obtain ⟨hcode0, hout_pt, hB', hoooB, ⟨bB, hrecB_some⟩, hrecB_case, hrrB⟩ :=
                                hbranch_out
                              subst hcode0
                              -- Build `BobPrekeyRecvContract` and call `RecvPrekeyN.recv_prekey_n_explained`
                              have hrecvContract : Symbolic.Proofs.Keygen.RecvPrekeyN.BobPrekeyRecvContract
                                  stB c 0 out :=
                                { exit_zero_model := fun _ =>
                                    ⟨body, q, m, k, dk, st1,
                                      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
                                        realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs .B,
                                      st_dec, X, hst_cons, hparse, hv4, hminner, hq_opk, hq_spk,
                                      hq_kpk, hq_kct, hq_bk, hq_ik, hq_inner_eq.symm ▸ htf, htrust,
                                      hk, hspk_k, hkpk_k, hacc_k,
                                      by rw [hq_inner_eq, hout_pt]; exact hdec_rec, hmk⟩ }
                              obtain ⟨g_w, ss_w, vis_w, hE_w, hnrc_w⟩ := hinv.witness
                              have hnotActive := not_activeBobBaseKeyMatchesKg_rn hwf hinv hB hbnd hnomatch
                              have hrec_n := Symbolic.Proofs.Keygen.RecvPrekeyN.recv_prekey_n_explained
                                interp hcontracts hmatch ks hwf kb accepted stB
                                (bobKeyStoreInvN_of_partyInvFor_rn hwf hB)
                                evs g_w ss_w vis_w hE_w hnrc_w
                                (bobRecvStepInvN_of_stepInvKg_rn hinv hboF hB)
                                c 0 out hbob ⟨peer, hcmd⟩ (fun _ => hcoins)
                                hnotActive hrecvContract
                              rcases hrec_n with hwit' | hcol
                              · -- Left branch: assemble `StepInvKg` at `accepted'`!
                                have hrec_other : ∀ p, p ≠ ks.bob →
                                    (t.after ks c 0 out files).records ks p = t.records ks p := by
                                  intro p hp
                                  simp [CliTurnKg.records, CliTurnKg.after, hbob, hp]
                                refine Or.inl ⟨accepted', ?_⟩
                                exact
                                  { dirInv := by
                                      refine ⟨?_, ⟨st_out, hB'⟩, ?_⟩
                                      · obtain ⟨stA, hA⟩ := hinv.dirInv.1
                                        refine ⟨stA, ?_⟩
                                        have hdirA : (t.after ks c 0 out files).dirs ks.alice =
                                            t.dirs ks.alice := by
                                          simp [CliTurnKg.after, hbob, hwf.1]
                                        rw [hdirA]
                                        exact partyInvFor_alice_accepted_rn hwf hA
                                      · intro p hpa hpb
                                        simp only [CliTurnKg.after, hbob, hpb, ↓reduceIte]
                                        exact hinv.dirInv.2.2 p hpa hpb
                                    oooAll := fun p rec hr => by
                                      by_cases hpb : p = ks.bob
                                      · subst hpb
                                        simpa [hr] using hoooB
                                      · rw [hrec_other p hpb] at hr
                                        exact hinv.oooAll p rec hr
                                    bobKyberNone := fun rr hrr => (hrrB rr hrr).2
                                    bobActiveBk := by
                                      have hact_new : DY.Libsignal.Composed.Refinement.Keygen.activeBobBaseKeyKg
                                          ks (evs ++ [.run (runEventOfKg c (some (0, out)))]) =
                                          some (djbKey m.baseKey) := by
                                        rw [Symbolic.Proofs.Keygen.SlotEnv.activeBobBaseKeyKg_snoc_run]
                                        unfold DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
                                        simp only [runEventOfKg,
                                          DY.Libsignal.Composed.Refinement.Keygen.runInputKg,
                                          hcmd, hbob, ↓reduceIte]
                                        rw [hparse_wire]; dsimp only; rw [hq_bk]
                                      rw [hact_new]
                                      refine ⟨(fun hnone => by rw [hrecB_some] at hnone; cases hnone),
                                        (fun rr hrr => congrArg some (hrrB rr hrr).1.symm)⟩
                                    sendsFit := Symbolic.Proofs.Keygen.SlotEnv.sendsFitKg_snoc_run_nonSend
                                      (fun peer' h => by
                                        simp only [runEventOfKg, hcmd] at h; cases h)
                                      hinv.sendsFit
                                    sentMatch := by
                                      rw [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg_append]
                                      have hsb1 : Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg
                                          [.run (runEventOfKg c (some (0, out)))] = [] := by
                                        simp [Symbolic.Proofs.Keygen.SlotEnv.sentBodiesKg,
                                          runEventOfKg, hcmd]
                                      rw [hsb1, List.append_nil]
                                      simpa [CliTurnKg.after, hcmd] using hinv.sentMatch
                                    witness := hwit'
                                    clean := fun g ss vis hE hnrc =>
                                      stepInvAtKg_after_bob_accept_rn hcontracts hmatch hwf hinv hbob
                                        hcmd hst_cons hcoins hparse hpm htf hnotActive hboF hB
                                        (hst_out_canonical ▸ hB') rfl hkot_pres hot_pres hpqT
                                        hseed_eq hseed_mem hky_cases
                                        (by
                                          rcases hopk_cases with ⟨h1, _, h3, h4⟩ | ⟨oidx, hoidx, h1, h4, _, h5, h6⟩
                                          · exact Or.inl ⟨h1, h3, h4⟩
                                          · exact Or.inr ⟨oidx, hoidx, h1, h4, h5, h6⟩)
                                        (hout_pt.symm ▸ hTie) hrk_len hrk_low hrecB_case
                                        (fun rr hrr => (hrrB rr hrr).1) hrec_other hE hnrc }
                              · exact Or.inr ⟨g_w, ss_w, vis_w, hE_w, hcol⟩
            -- Dispatch `stB.session = none` (`recvPrekeyParsed`) vs `some (x_old, g_old)` (`recvPrekeyParsedNoMatch`)
            cases hsessB : stB.session with
            | none =>
              have hstB_none : { stB with session := none } = stB := by
                rcases stB with ⟨_, _, _, s, _, _, _, _⟩
                dsimp only at hsessB; subst hsessB; rfl
              have hodeq := hpost.recvPrekeyParsed ks.aliceAddr ks.bobAddr hvalid_pair X stB body m rc
                i code out files hwfB hbody_lt hcap_le hpm hmlt
                (fun x g hs => by rw [hsessB] at hs; cases hs)
                hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
              have hmod_eq_stB : pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                  { stB with session := none } m rc =
                  pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr stB m rc :=
                congrArg (fun s => pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr s m rc)
                  hstB_none
              rw [← hmod_eq_stB] at hodeq
              refine hmod_cases _ ?_ hodeq (Or.inl ⟨hsessB, rfl⟩)
              unfold OutcomeMatchesModelExceptPathFor
              cases pqRecvPrekeyModelFor X realPEParams ks.aliceAddr ks.bobAddr
                  { stB with session := none } m rc with
              | none => rfl
              | some opt =>
                cases opt with
                | none => rfl
                | some res => exact ⟨rfl, rfl, fun _ _ => rfl⟩
            | some pair =>
              rcases pair with ⟨x_old, g_old⟩
              have hdir_old : t.dirs ks.bob (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) =
                  some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                have h1 := Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
                rw [hsessB] at h1
                simpa only [Option.map_some] using h1
              have hne_old : encodeRecordUnderExtras (fun _ => x_old) g_old ≠ [] := by
                unfold encodeRecordUnderExtras CryptoVerification.E2E.msgField
                  CryptoVerification.E2E.lenField
                intro h
                exact absurd
                  (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
                  (by decide)
              have hrec_old : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x_old) g_old) := by
                unfold CliTurnKg.records; simp only [hdir_old, hne_old, ↓reduceIte]
              have hlen_old : (encodeRecordUnderExtras (fun _ => x_old) g_old).length < 2 ^ 31 :=
                hbnd _ _ hdir_old
              have hsver_old : g_old.session.sessionVersion = 4#32 :=
                Symbolic.Swarm.CREF.Cli.pqSession_sessionVersion_of_wfPqFor hwfB hsessB
              have hnf : ¬ PqFieldsMatch x_old g_old q :=
                hnomatch stB x_old g_old body q hB hsessB hst_cons hparse
              obtain ⟨hnm_sess, hnm_kg⟩ := preKeyNoMatchKg_of_not_pqFieldsMatch hbob hcmd hst_cons
                hparse hpm hrec_old (by omega) hsver_old hnf
              obtain ⟨o₁, hagree, hnm_file, hodeq⟩ :=
                hpost.recvPrekeyParsedNoMatch ks.aliceAddr ks.bobAddr hvalid_pair X stB x_old g_old
                  body m rc i code out files hwfB hsessB hbody_lt hcap_le hpm hmlt hnm_sess
                  hin_valid (hst_cons ▸ hargv) (hst_cons ▸ hstdin_i) (hst_cons ▸ hfs) hrun
              exact hmod_cases o₁ hagree hodeq
                (Or.inr ⟨x_old, g_old, hsessB, hnm_sess, hnm_kg, hlen_old, hnm_file⟩)

end Symbolic.Proofs.Keygen.SlotRecvNo
