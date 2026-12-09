/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj

/-!
# Parametric Filesystem, Directory, `scrubDir`, and `PartyInvFor` Engine (`DyWP.FsBootEnv`)

Unifies the directory-opaque filesystem bridge shared across `SlotInit`, `SlotSend`, `SlotRecvNo`,
`SlotRecvProm`, `SlotRecvW`, and `RefinementKeygen`:
1. `@[dylean_slot_simps]` canonical path-normalization lemmas for all CLI store files.
2. `initFsState` entry characterization (`dirsFold`, `filesFold`, `fsReadEquiv_of_dirReadEquiv_dirs`).
3. `RegularFileList`, `dirReadEquiv_encodeDirFor_encodeDirForAddrs`, and `isFsTwin_pqInputsFor_of_inputsForKg`.
4. `scrubDir` preservation across reject, normal accept, and no-match pre-key accept (`scrubDir_after_*`).
5. `PartyInvFor` / `PqBobInvFor` projections (`wfPqFor_of_partyInvFor`, `partyInvFor_records_eq`,
   `partyInvFor_update_session`, `partyInvFor_of_pqInitModel`, `bobDir_of_step_same_keys`).
6. Pre-key promotion / `PreKeyNoMatchKg` classification helpers.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.FsBootEnv

open CryptoGames.LibsignalSession (GhostState IdentityKey)
open CryptoGames.MLKEM (toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  encodeRecordUnderExtras initiateTapeLen wirePrekey
)
open CryptoVerification.SignalSession (
  Address Cmd DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv
  PqKyberKey PqParty PqSessionMatches addressFile baseKeysBytes baseKeysFile bundleDir
  cliProcessInputs coinsFile fileCapBytes filesOf identityKeyPairFile isBaseKeysPath isPublicPath
  kyberRecordBytes lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile
  oneTimeRecordBytes partyDirs pqInitModel realPEParams registrationIdFile sessionFile
  signedPreKeyFile stdioPaths textBytes
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PreKeyFields ecKey parsePreKey parsePreKeyWire recordBytes vec32)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair peerOfPair preKeyOfBody?
  sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliTurnKg FilesBoundedKg FilesVisibleKg InputsForKg KeygenSetup
  KeygenSetupWF PreKeyNoMatchKg bundleFromPublic samePath scrubDir
)
open DY.Libsignal.Rust (EligibleForSessionPromotion)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty encodeDirFor pqInitModelFor
  pqInputsFor pqRecvInputsFor pqSendInputsFor
)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw IsFsTwin)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs encodeDirForAddrs_norm_nodup
  isPublicPath_false_of_head_ne normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne
  partyPublicMatches_of_agree_public partyTagOf validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (PartyInvFor PqBobInvFor)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList encodeRecordX_ne_nil filesOf_append_of_regular filesOf_eq_none_of_forall_ne
  filesOf_eq_optFold filesOf_eq_some_of_mem_nodup normalizePath_dir_nat_suf regularFile_root
  regularFile_two
)

/-! ## 1. Canonical Path Normalization Lemmas (`@[dylean_slot_simps]`) -/

@[dylean_slot_simps]
theorem norm_signedPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
  simpa [signedPreKeyFile] using normalizePath_dir_nat_suf
    (d := "signed-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)

@[dylean_slot_simps]
theorem norm_oneTimePreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
  simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf
    (d := "one-time-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)

@[dylean_slot_simps]
theorem norm_oneTimeKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
      ["one-time-kyber-pre-keys", toString i.toNat] := by
  simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
    (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
    (by decide) (by decide) (by decide) (by decide)

@[dylean_slot_simps]
theorem norm_lastResortKyberPreKeyFile (i : BitVec 32) :
    Arm64.normalizePath (lastResortKyberPreKeyFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat] := by
  simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
    (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
    (by decide) (by decide) (by decide) (by decide)

@[dylean_slot_simps]
theorem norm_baseKeysFile (i : BitVec 32) :
    Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
  simpa [baseKeysFile] using normalizePath_dir_nat_suf
    (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
    (by decide) (by decide) (by decide) (by decide)

theorem samePath_baseKeysFile_coinsFile (id : BitVec 32) :
    samePath (baseKeysFile id) coinsFile = false := by
  unfold samePath
  rw [norm_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl

theorem head_baseKeysFile_ne_bundleDir (id : BitVec 32) :
    ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
  rw [norm_baseKeysFile]; rfl

/-! ## 2. `initFsState` Entry Characterization & `fsReadEquiv_of_dirReadEquiv_dirs` -/

private def dirsFold (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) a

private def filesFold (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private theorem dirsFold_cons (d : String) (ds : List String) (a : Arm64.FsState) :
    dirsFold (d :: ds) a =
      dirsFold ds ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a) := rfl

private theorem filesFold_cons (p : String) (bs : HwBytes) (rest : List (String × HwBytes))
    (a : Arm64.FsState) :
    filesFold ((p, bs) :: rest) a =
      filesFold rest
        ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))) := rfl

private theorem initFsState_cliProcessInputs_files (i : Inputs) (p : String) :
    (Arm64.Process.initFsState (cliProcessInputs i)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold i.files (dirsFold i.dirs {})).entries (Arm64.normalizePath p) := rfl

private theorem dropLast_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (by simp : y :: rest ≠ [])]
    rw [List.dropLast_cons_of_ne_nil (by simp : (f y :: List.map f rest) ≠ [])]
    exact congrArg (f x :: ·) (dropLast_map f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_props : ∀ (p q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast → q ≠ [] ∧ q <+: p ∧ q.length < p.length
  | [], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | [_], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | s :: t :: rest, q, h => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes at h
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q', hq', rfl⟩
    · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
    · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props (t :: rest) q' hq'
      rcases hpre with ⟨suf, hsuf⟩
      exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp only [List.length_cons] at hlt ⊢; omega⟩

private theorem mem_nonEmptyPrefixes_dropLast_of_prefix : ∀ (p q : Arm64.FsPath),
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
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map]
    simp only [List.mem_cons, List.mem_map]
    rcases q with _ | ⟨x, xs⟩
    · exact absurd rfl hq
    · rcases hpre with ⟨suf, hsuf⟩
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, hsuf'⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        refine Or.inr ⟨y :: ys, mem_nonEmptyPrefixes_dropLast_of_prefix (t :: rest) (y :: ys)
          (by simp) ⟨suf, hsuf'⟩ (by simp at hlt ⊢; omega), rfl⟩

private theorem setEntry_dir_foldl_eq (ps : List Arm64.FsPath) (a : Arm64.FsState)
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

private theorem filesFold_step_entries (p : String) (bs : HwBytes) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))).entries q =
      if q = Arm64.normalizePath p then some (.file bs)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast then some .dir
      else a.entries q := by
  change (if q == Arm64.normalizePath p then some (.file bs)
    else (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = _
  rw [setEntry_dir_foldl_eq]
  by_cases hq : q = Arm64.normalizePath p <;> simp [hq]

private theorem empty_fs_entries_ne_nil (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = none
  simp [List.isEmpty_eq_false_iff.mpr hq]

private theorem filesFold_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold files a).entries q =
        match (filesFold files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil => intro a; simp only [filesFold, List.foldl_nil, empty_fs_entries_ne_nil q hq]
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩; intro a
    rw [filesFold_cons, filesFold_cons]
    have ih1 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs)))
    have ih0 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ({} : Arm64.FsState)).setFile p (some (.file bs)))
    rw [ih1, ih0]
    cases (filesFold rest {}).entries q with
    | some e => rfl
    | none =>
      rw [filesFold_step_entries, filesFold_step_entries, empty_fs_entries_ne_nil q hq]
      split_ifs <;> rfl

private theorem filesFold_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir → (filesFold l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l; induction l with
    | nil => intro a ha h; exact absurd h ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩; intro a ha h; rw [filesFold_cons] at h
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      by_cases hstep : step.entries q = some .dir
      · rw [filesFold_step_entries] at hstep
        split_ifs at hstep with h1 h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props (Arm64.normalizePath p) q h2
          exact ⟨(p, bs), List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih step hstep h
        exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil q hq]; simp) hdir

private theorem filesFold_maximal_is_file (files : List (String × HwBytes))
    {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold l a).entries q = some (.file bs) := by
    intro l; induction l with
    | nil =>
      intro a ha _
      rcases ha with h | ⟨_, hf, _⟩
      · exact h
      · cases hf
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩; intro a ha hno; rw [filesFold_cons]
      have hnp := hno (p, bs) (List.mem_cons_self ..)
      have hno_rest : ∀ g ∈ rest, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
        fun g hg => hno g (List.mem_cons_of_mem _ hg)
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      have hstep_e : step.entries q = if q = Arm64.normalizePath p then some (.file bs) else a.entries q := by
        rw [filesFold_step_entries]; simp [hnp]
      by_cases hqp : q = Arm64.normalizePath p
      · exact ih step (Or.inl ⟨bs, by rw [hstep_e]; simp [hqp]⟩) hno_rest
      · apply ih step _ hno_rest
        rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hstep_e]; simp [hqp, hbs0]⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact absurd hfq.symm hqp
          · exact Or.inr ⟨f, hf', hfq⟩
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_filesOf_below_of_entries_dir {files : List (String × HwBytes)}
    (hvis : FilesVisibleKg files) {q : Arm64.FsPath}
    (hq : q ≠ []) (hdir : (filesFold files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      filesOf files p' = some bs := by
  obtain ⟨f0, hf0, hpre0, hlt0⟩ := filesFold_dir_exists_strict_ext files hq hdir
  have hmax : ∀ (S : List (String × HwBytes)),
      (∃ f ∈ S, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length) →
      ∃ fm ∈ S, q <+: Arm64.normalizePath fm.1 ∧ q.length < (Arm64.normalizePath fm.1).length ∧
        ∀ g ∈ S, q <+: Arm64.normalizePath g.1 →
          (Arm64.normalizePath g.1).length ≤ (Arm64.normalizePath fm.1).length := by
    intro S; induction S with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons x xs ih =>
      intro hex
      by_cases hxs : ∃ f ∈ xs, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length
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
    obtain ⟨_, hpg, hltg⟩ := nonEmptyPrefixes_dropLast_props (Arm64.normalizePath g.1) _ hdrop
    have hle := hfm_max g hg (List.IsPrefix.trans hfm_pre hpg); omega
  obtain ⟨bs, hbs⟩ := filesFold_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  simp only [List.isEmpty_eq_false_iff.mpr hfm_vis.1, Bool.false_eq_true, ↓reduceIte]
  change (match (filesFold files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

private theorem dirsFold_entries {dirs : List String}
    (hp : ∀ d ∈ dirs, ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
      pref ∈ dirs.map Arm64.normalizePath)
    (hself : ∀ d ∈ dirs, Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d))
    (q : Arm64.FsPath) :
    (dirsFold dirs {}).entries q =
      if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none := by
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds; induction ds with
    | nil => intro a; simp [dirsFold]
    | cons d ds ih =>
      intro a; rw [dirsFold_cons, ih, setEntry_dir_foldl_eq]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) <;> simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ dirs.map Arm64.normalizePath := by
    constructor
    · rintro ⟨d, hd, hq'⟩; exact hp d hd q hq'
    · intro hq'; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'; exact ⟨d, hd, hself d hd⟩
  by_cases hm : q ∈ dirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · have hnm : ¬ ∃ d ∈ dirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) :=
      fun h => hm (hiff.mp h)
    simp only [hnm, hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) =
      if q = [] then some (Arm64.FsEntry.dir) else none
    cases q <;> rfl

private theorem filesOf_eq_fileOfEntry_filesFold (files : List (String × HwBytes)) (p : String)
    (hnstd : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    filesOf files p =
      match (filesFold files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs
      | _ => none := by
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hnstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem filesFold_not_file_of_forall_ne (l : List (String × HwBytes)) (q : Arm64.FsPath)
    (hne_l : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) :
    ∀ bs, (filesFold l {}).entries q ≠ some (.file bs) := by
  have hgen : ∀ l : List (String × HwBytes), (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      ∀ a : Arm64.FsState, (∀ bs0, a.entries q ≠ some (.file bs0)) →
        ∀ bs1, (filesFold l a).entries q ≠ some (.file bs1) := by
    intro l; induction l with
    | nil => intro _ a ha bs1; exact ha bs1
    | cons kv rest ih =>
      intro hne' a ha
      apply ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
      intro bs0; rw [filesFold_step_entries]
      have hne_kv : q ≠ Arm64.normalizePath kv.1 := (hne' kv (List.mem_cons_self ..)).symm
      simp only [hne_kv, ↓reduceIte]
      split_ifs
      · intro hc; cases hc
      · exact ha bs0
  refine hgen l hne_l {} fun bs0 => ?_
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

theorem fsReadEquiv_of_dirReadEquiv_dirs
    {dirs : List String} {ref i : Inputs}
    (hdirs_cases : dirs = partyDirs ∨ dirs = partyDirs ++ [bundleDir])
    (href_dirs : ref.dirs = dirs) (hi_dirs : i.dirs = dirs)
    (hreg : RegularFileList ref.files)
    (hpref_in : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ dirs.map Arm64.normalizePath)
    (hvis : FilesVisibleKg i.files)
    (hdeq : DirReadEquiv (filesOf ref.files) (filesOf i.files)) :
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) := by
  have hdirs_fold : ∀ q : Arm64.FsPath,
      (dirsFold dirs {}).entries q =
        if q = [] ∨ q ∈ dirs.map Arm64.normalizePath then some .dir else none := by
    rcases hdirs_cases with rfl | rfl <;> exact dirsFold_entries (by decide) (by decide)
  have hlr_in_dirs : ["last-resort-kyber-pre-keys"] ∈ dirs.map Arm64.normalizePath := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have hdirs_len_or_pub : ∀ q ∈ dirs.map Arm64.normalizePath,
      q.length = 1 ∨ q.head? = some "public" := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have hstd_not_dirs : ∀ q ∈ stdioPaths.map Arm64.normalizePath,
      q ∉ dirs.map Arm64.normalizePath := by
    rcases hdirs_cases with rfl | rfl <;> decide
  have href_not_dir : ∀ {q : Arm64.FsPath}, q ≠ [] → q ∉ dirs.map Arm64.normalizePath →
      (filesFold ref.files {}).entries q ≠ some .dir := by
    intro q hq hnd hdir
    obtain ⟨f, hf, hpre, hlt⟩ := filesFold_dir_exists_strict_ext ref.files hq hdir
    exact hnd (hpref_in f hf q (mem_nonEmptyPrefixes_dropLast_of_prefix _ q hq hpre hlt))
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ dirs.map Arm64.normalizePath → q.head? ≠ some "public" →
      (filesFold i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir hvis hq hdir
    have hnpub' : isPublicPath p' = false := by
      unfold isPublicPath
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨suf, hsuf⟩; rw [← hsuf]
        have hq0 : q0 ≠ "public" := fun h => hnpub (by simp [h])
        simp [hq0]
    have hnbk' : ¬ isBaseKeysPath p' := by
      rintro ⟨id, heq⟩
      have hnp : Arm64.normalizePath p' =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        rw [heq]; exact norm_baseKeysFile id
      rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases qs with _ | ⟨q1, qs'⟩
        · rcases hpre' with ⟨suf, hsuf⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          have hq0 : q0 = "last-resort-kyber-pre-keys" := hsuf.1
          subst hq0; exact hnd hlr_in_dirs
        · simp at hlt'
    have hfo_ref : filesOf ref.files p' = some bs' := by rw [hdeq.1 p' hnpub' hnbk']; exact hfo_i
    obtain ⟨f, hf, hfp, _⟩ := Symbolic.Swarm.CREF.Cli.mem_of_filesOf_eq_some hreg hfo_ref
    have hq_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [hfp]; exact mem_nonEmptyPrefixes_dropLast_of_prefix (Arm64.normalizePath p') q hq hpre' hlt'
    exact hnd (hpref_in f hf q hq_dl)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files, initFsState_cliProcessInputs_files, href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [filesFold_entries_vs_empty ref.files _ hne, filesFold_entries_vs_empty i.files _ hne]
      have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
        unfold isPublicPath at hnpub
        cases hnp : Arm64.normalizePath p with
        | nil => simp
        | cons x xs =>
          rw [hnp] at hnpub; simp only [List.head?_cons]
          intro hx; injection hx with hx'; subst hx'; simp at hnpub
      by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
      · have hnotdir := hstd_not_dirs _ hstd
        have hnone_ref : (filesFold ref.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold ref.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (href_not_dir hne hnotdir)
            | file bs =>
              exact absurd h (filesFold_not_file_of_forall_ne ref.files _
                (fun f hf he => (hreg f hf).2.1 (he ▸ hstd)) bs)
        have hnone_i : (filesFold i.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (hno_extra_dir_i _ hne hnotdir hnpub_hd)
            | file bs =>
              exact absurd h (filesFold_not_file_of_forall_ne i.files _
                (fun f hf he => (hvis f hf).2.1 (he ▸ hstd)) bs)
        rw [hnone_ref, hnone_i]
      · have hfo_eq : filesOf ref.files p = filesOf i.files p := hdeq.1 p hnpub hnbk
        rw [filesOf_eq_fileOfEntry_filesFold ref.files p hstd hne,
            filesOf_eq_fileOfEntry_filesFold i.files p hstd hne] at hfo_eq
        cases href_e : (filesFold ref.files {}).entries (Arm64.normalizePath p) with
        | some e1 =>
          cases e1 with
          | file bs1 =>
            rw [href_e] at hfo_eq
            cases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hi_e] at hfo_eq; cases hfo_eq
            | some e2 =>
              cases e2 with
              | dir => rw [hi_e] at hfo_eq; cases hfo_eq
              | file bs2 => rw [hi_e] at hfo_eq; injection hfo_eq with hbs; subst hbs; rfl
          | dir =>
            rw [href_e] at hfo_eq
            have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath := by
              by_contra hnd; exact href_not_dir hne hnd href_e
            cases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hdirs_fold]; simp [hpd]
            | some e2 =>
              cases e2 with
              | dir => rfl
              | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
        | none =>
          rw [href_e] at hfo_eq
          cases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e2 =>
            cases e2 with
            | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
            | dir =>
              have hpd : Arm64.normalizePath p ∈ dirs.map Arm64.normalizePath := by
                by_contra hnd; exact hno_extra_dir_i _ hne hnd hnpub_hd hi_e
              rw [hdirs_fold]; simp [hpd]
  · intro id
    have hbk_norm := norm_baseKeysFile id
    have hne : Arm64.normalizePath (baseKeysFile id) ≠ [] := by rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (baseKeysFile id) ∉ dirs.map Arm64.normalizePath := by
      intro hm; rcases hdirs_len_or_pub _ hm with h1 | h2 <;> (rw [hbk_norm] at *; simp at *)
    have hnpub_hd : (Arm64.normalizePath (baseKeysFile id)).head? ≠ some "public" := by
      rw [hbk_norm]; simp
    have hstd : Arm64.normalizePath (baseKeysFile id) ∉ stdioPaths.map Arm64.normalizePath := by
      rw [hbk_norm]; intro hm
      have : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
      have h1 := this _ hm; simp at h1
    rw [initFsState_cliProcessInputs_files, initFsState_cliProcessInputs_files, href_dirs, hi_dirs]
    simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_entries_vs_empty ref.files _ hne,
        filesFold_entries_vs_empty i.files _ hne, hdirs_fold]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold i.files _ hstd hne] at hget
    cases href_e : (filesFold ref.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
    | none =>
      rw [href_e] at hget
      cases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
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
        cases hi_e : (filesFold i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
        | none =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inr (by rw [hget]), Or.inl rfl⟩
        | some e2 =>
          cases e2 with
          | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
          | file bs2 =>
            rw [hi_e] at hget; dsimp only [Option.getD] at hget
            exact Or.inl (by rw [hget])

/-! ## 3. `RegularFileList`, `DirReadEquiv`, & `IsFsTwin` Bridges -/

theorem reachablePqxdhSessionWithAddrs_of_for
    {W : PEParams} {aA aB : Address} {me : CryptoVerification.E2E.LocalIdentity}
    {x : RecordExtras} {g : GhostState HwBytes}
    (h : ReachablePqxdhSessionFor W aA aB me x g) :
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

theorem textBytes_validCliAddress_le_fileCap {a : Address} (ha : ValidCliAddress a) :
    (textBytes a.text).length ≤ fileCapBytes := by
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha]
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha).2
  unfold fileCapBytes; omega

theorem addrOfParty_eq_addrOfPair {ks : KeygenSetup} {p : Participant} {st : PqParty}
    (hp : st.party = partyTagOf ks p) :
    addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr p ∧
    addrOfParty ks.aliceAddr ks.bobAddr st.party.other =
      peerOfPair ks.alice ks.aliceAddr ks.bobAddr p := by
  rw [hp]; unfold partyTagOf addrOfPair peerOfPair; split_ifs <;> exact ⟨rfl, rfl⟩

theorem wfPqFor_of_partyInvFor_cap {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot}
    (hP : PartyInvFor interp realPEParams ks accepted p st d)
    (hbnd : FilesBoundedKg d) :
    PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st := by
  obtain ⟨hmy_eq, hpr_eq⟩ := addrOfParty_eq_addrOfPair hP.party_eq
  refine Symbolic.Proofs.Keygen.SlotEnv.wfPqFor_of_partyInvFor hwf hP hbnd ?_
  rw [← hmy_eq, ← hpr_eq]
  have hmy_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party) := by
    cases st.party
    · exact hwf.2.1.1
    · exact hwf.2.1.2.1
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      realPEParams (addrOfParty ks.aliceAddr ks.bobAddr st.party)
      (addrOfParty ks.aliceAddr ks.bobAddr st.party.other)
      (textBytes_validCliAddress_le_fileCap hmy_valid)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.aliceAddr ks.bobAddr)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse ks.bobAddr ks.aliceAddr) st
      (fun x g hsess => by
        obtain ⟨⟨g₀, hR₀, _, hs₀⟩, _⟩ := hP.session_reach x g hsess
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_for hR₀, hs₀⟩)
  intro f hf hnbk; apply hcap f _ hnbk
  unfold encodeDirForAddrs at hf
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

theorem regularFileList_encodeDirFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) :
    RegularFileList (encodeDirFor W aA aB st) ∧
    ∀ f ∈ encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath := by
  have h1 : ∀ f ∈ encodeDirFor W aA aB st,
      (Arm64.normalizePath f.1 ≠ [] ∧
       Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
       (∀ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
       (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
         ∃ d ∈ Symbolic.Swarm.CREF.Cli.topFileDirs, pref = [d])) ∧
      (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath) := by
    intro f hf; unfold encodeDirFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl),
        fun pref hp => by simp [addressFile, Arm64.normalizePath, Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl),
        fun pref hp => by simp [identityKeyPairFile, Arm64.normalizePath, Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl),
        fun pref hp => by simp [registrationIdFile, Arm64.normalizePath, Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h
        have hnp := normalizePath_identityFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · cases hs : st.session with
      | none => simp [hs] at h
      | some _ =>
        simp only [hs, List.mem_singleton] at h; subst h
        have hnp := normalizePath_sessionFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp := norm_signedPreKeyFile i
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp := norm_oneTimePreKeyFile i
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp := norm_oneTimeKyberPreKeyFile i
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hnp := norm_lastResortKyberPreKeyFile i
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
      · have hnp := norm_baseKeysFile i
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
  exact ⟨fun f hf => (h1 f hf).1, fun f hf => (h1 f hf).2⟩

theorem regularFileList_coins (bs : HwBytes) :
    RegularFileList [(coinsFile, bs)] ∧
    ∀ f ∈ [(coinsFile, bs)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath := by
  refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro f hf pref hp
  rw [List.mem_singleton.mp hf] at hp
  simp [coinsFile, Arm64.normalizePath, Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp

theorem regularFileList_of_bundleFilesFlat {files : List (String × HwBytes)}
    (hflat : BundleFilesFlatRaw files) :
    RegularFileList files ∧
    (∀ f ∈ files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ∈ (partyDirs ++ [bundleDir]).map Arm64.normalizePath) ∧
    (∀ id : BitVec 32, filesOf files (baseKeysFile id) = none) := by
  have hreg : RegularFileList files := fun f hf => by
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  refine ⟨hreg, ?_, ?_⟩
  · intro f hf pref hp
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf; rw [hnp] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map_cons, List.map_nil,
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.mem_singleton] at hp
    subst hp; decide
  · intro id
    refine filesOf_eq_none_of_forall_ne hreg fun f hf heq => ?_
    obtain ⟨⟨nm, hnp⟩, _⟩ := hflat f hf
    rw [norm_baseKeysFile, hnp] at heq; exact absurd (List.cons.inj heq).1 (by decide)

theorem regularFileList_bundleFromPublic (d : DirectorySnapshot)
    (kpkChoice : Sum Unit Nat) (opkChoice : Option Nat) :
    RegularFileList (bundleFromPublic d kpkChoice opkChoice) ∧
    (∀ f ∈ bundleFromPublic d kpkChoice opkChoice,
      ∃ nm, Arm64.normalizePath f.1 = [bundleDir, nm]) ∧
    ∀ id : BitVec 32, filesOf (bundleFromPublic d kpkChoice opkChoice) (baseKeysFile id) = none := by
  have h1 : ∀ f ∈ bundleFromPublic d kpkChoice opkChoice,
      ∃ nm, Arm64.normalizePath f.1 = [bundleDir, nm] := by
    intro f hf; unfold bundleFromPublic at hf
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
  have hreg : RegularFileList (bundleFromPublic d kpkChoice opkChoice) := fun f hf => by
    obtain ⟨nm, hnp⟩ := h1 f hf; exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  refine ⟨hreg, h1, fun id => filesOf_eq_none_of_forall_ne hreg fun f hf heq => ?_⟩
  obtain ⟨nm, hnp⟩ := h1 f hf; rw [norm_baseKeysFile, hnp] at heq
  exact absurd (List.cons.inj heq).1 (by decide)

theorem regularFileList_encodeDirForAddrs (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf; unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (norm_signedPreKeyFile i) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (norm_oneTimePreKeyFile i) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (norm_oneTimeKyberPreKeyFile i) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact regularFile_two (norm_lastResortKyberPreKeyFile i) (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact regularFile_two (norm_baseKeysFile i) (by decide) _ (List.mem_singleton.mpr rfl)

theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs
    (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv
      (filesOf (encodeDirFor W aA aB st))
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)) := by
  have hreg2 := regularFileList_encodeDirForAddrs W (addrOfParty aA aB st.party) hpeer st
  cases hseen : seen with
  | cons hd tl =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]; rfl
    rw [heq]; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | nil =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st ++
          [(baseKeysFile 1#32, [])] := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
      simp [baseKeysBytes, List.append_assoc]; rfl
    have hreg_bk : RegularFileList [(baseKeysFile 1#32, [])] :=
      regularFile_two (norm_baseKeysFile 1#32) (by decide)
    rw [heq]; constructor
    · intro p _ hnbk
      rw [filesOf_append_of_regular hreg2 hreg_bk p]
      have hnone : filesOf [(baseKeysFile 1#32, [])] p = none :=
        filesOf_eq_none_of_forall_ne hreg_bk fun f hf heq_p => by
          rw [List.mem_singleton.mp hf] at heq_p; exact hnbk ⟨1#32, heq_p⟩
      rw [hnone, Option.none_or]
    · intro i
      rw [filesOf_append_of_regular hreg2 hreg_bk (baseKeysFile i)]
      have hnone2 : filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
          (addrOfParty aA aB st.party.other) st) (baseKeysFile i) = none := by
        apply filesOf_eq_none_of_forall_ne hreg2
        intro f hf heq_p; rw [norm_baseKeysFile] at heq_p
        unfold encodeDirForAddrs at hf; rw [hklr, hseen] at hf
        simp only [List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | rfl
        · dsimp only at heq_p; rw [show Arm64.normalizePath addressFile = ["address"] by decide] at heq_p; simp at heq_p
        · dsimp only at heq_p; rw [show Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] by decide] at heq_p; simp at heq_p
        · dsimp only at heq_p; rw [show Arm64.normalizePath registrationIdFile = ["registration-id"] by decide] at heq_p; simp at heq_p
        · cases hp' : st.peerId with
          | none => simp [hp'] at h
          | some _ => simp only [hp', List.mem_singleton] at h; subst h; rw [normalizePath_identityFile_of_valid hpeer] at heq_p; simp at heq_p
        · cases hs : st.session with
          | none => simp [hs] at h
          | some _ => simp only [hs, List.mem_singleton] at h; subst h; rw [normalizePath_sessionFile_of_valid hpeer] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩; rw [norm_signedPreKeyFile] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩; rw [norm_oneTimePreKeyFile] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩; rw [norm_oneTimeKyberPreKeyFile] at heq_p; simp at heq_p
        · have hne_lr := Symbolic.Swarm.CREF.Cli.baseKeysFile_norm_ne_lr 1#32 i
          rw [norm_baseKeysFile] at hne_lr; exact hne_lr heq_p.symm
      rw [hnone2]
      by_cases hi : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile 1#32)
      · rw [filesOf_eq_optFold hreg_bk]; simp [hi]
      · have hnone_bk : filesOf [(baseKeysFile 1#32, [])] (baseKeysFile i) = none :=
          filesOf_eq_none_of_forall_ne hreg_bk fun f hf heq_p => by
            rw [List.mem_singleton.mp hf] at heq_p; exact hi heq_p
        rw [hnone_bk]; rfl

theorem dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg
    (W : PEParams) (aA aB : Address) {st : PqParty} {d : DirectorySnapshot}
    {c : CliCallKg} {i : Inputs} {cmd : Cmd} {refExtra : List (String × HwBytes)}
    {coins stdin : HwBytes} {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hcmd_eq : c.cmd = cmd)
    (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = bundleDir)
    (hstdin_eq : c.stdin = stdin) (hcoins_eq : c.coins = coins)
    (hreg_refExtra : RegularFileList refExtra)
    (hpref_refExtra : ∀ f ∈ refExtra,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (pqInputsFor W aA aB st cmd refExtra coins stdin).dirs.map Arm64.normalizePath)
    (hreg_cbun : RegularFileList c.bundle)
    (hbun_eq : filesOf c.bundle = filesOf refExtra)
    (hbun_bk_none : ∀ id : BitVec 32, filesOf refExtra (baseKeysFile id) = none) :
    DirReadEquiv (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files) (filesOf i.files) ∧
    IsFsTwin (pqInputsFor W aA aB st cmd refExtra coins stdin) i := by
  let ref := pqInputsFor W aA aB st cmd refExtra coins stdin
  have hval : InputsFsValid i := Symbolic.Proofs.Keygen.SlotEnv.inputsFsValid_of_inputsForKg hin hdir_init
  have hargv : i.argv = ref.argv := by rw [hin.1, hcmd_eq]; rfl
  have hstdin : i.stdin = ref.stdin := by rw [hin.2.2.1, hstdin_eq]; rfl
  have hdirs_cases : ref.dirs = partyDirs ∨ ref.dirs = partyDirs ++ [bundleDir] := by
    have h1 : ∀ c₀ : Cmd, (∀ peer dir, c₀ = .init peer dir → dir = bundleDir) →
        (partyDirs ++ match c₀ with | .init _ dir => [dir] | _ => []) = partyDirs ∨
        (partyDirs ++ match c₀ with | .init _ dir => [dir] | _ => []) = partyDirs ++ [bundleDir] := by
      intro c₀ hc₀
      cases c₀ with
      | init peer dir => exact Or.inr (by rw [hc₀ peer dir rfl])
      | keygen _ _ | send _ | recv _ => exact Or.inl (by simp)
    exact h1 cmd (fun peer dir hc => hdir_init peer dir (hcmd_eq.trans hc))
  have hi_dirs : i.dirs = ref.dirs := by rw [hin.2.1, hcmd_eq]; rfl
  obtain ⟨hreg_ed, hpref_ed⟩ := regularFileList_encodeDirFor W aA aB st hpeer
  obtain ⟨hreg_c, hpref_c⟩ := regularFileList_coins coins
  have hreg_ref : RegularFileList ref.files := (hreg_ed.append hreg_refExtra).append hreg_c
  have hpref_sub : ∀ q ∈ partyDirs.map Arm64.normalizePath, q ∈ ref.dirs.map Arm64.normalizePath := by
    intro q hq; rcases hdirs_cases with h | h <;> rw [h]
    · exact hq
    · simp only [List.map_append, List.mem_append]; exact Or.inl hq
  have hpref_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ ref.dirs.map Arm64.normalizePath := by
    intro f hf pref hp
    simp only [ref, pqInputsFor, List.mem_append] at hf
    rcases hf with (h1 | h2) | h3
    · exact hpref_sub pref (hpref_ed f h1 pref hp)
    · exact hpref_refExtra f h2 pref hp
    · exact hpref_sub pref (hpref_c f h3 pref hp)
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  have hdeq_files : DirReadEquiv (filesOf ref.files) (filesOf i.files) := by
    have href_fo : ∀ p, filesOf ref.files p =
        (filesOf [(coinsFile, coins)] p).or ((filesOf refExtra p).or (filesOf (encodeDirFor W aA aB st) p)) := fun p => by
      change filesOf (encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) p = _
      rw [filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
          filesOf_append_of_regular hreg_ed hreg_refExtra p]
    have hi_fo : ∀ p, p ∉ stdioPaths → filesOf i.files p =
        (filesOf [(coinsFile, coins)] p).or ((filesOf refExtra p).or (d p)) := fun p hp => by
      rw [hin.2.2.2.1 p hp]; unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
      rw [hcoins_eq, filesOf_append_of_regular hreg_cbun hreg_c p, hbun_eq]
      cases filesOf [(coinsFile, coins)] p <;> cases filesOf refExtra p <;> rfl
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ stdioPaths
      · simp [filesOf, CryptoVerification.SignalSession.fsView, List.mem_map_of_mem hstd]
      · rw [href_fo p, hi_fo p hstd, hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : baseKeysFile id ∉ stdioPaths := by
        intro hm
        have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm); rw [norm_baseKeysFile] at this; simp at this
      have hcoins_none : filesOf [(coinsFile, coins)] (baseKeysFile id) = none :=
        filesOf_eq_none_of_forall_ne hreg_c fun f hf heq => by
          rw [List.mem_singleton.mp hf] at heq
          rw [norm_baseKeysFile, show Arm64.normalizePath coinsFile = ["coins"] by decide] at heq
          simp at heq
      rw [href_fo, hi_fo _ hstd, hcoins_none, hbun_bk_none id, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files, hval, hargv, hstdin,
    fsReadEquiv_of_dirReadEquiv_dirs hdirs_cases rfl hi_dirs hreg_ref hpref_ref hin.2.2.2.2 hdeq_files⟩

theorem isFsTwin_pqInputsFor_of_inputsForKg
    (W : PEParams) (aA aB : Address) {st : PqParty} {d : DirectorySnapshot}
    {c : CliCallKg} {i : Inputs} {cmd : Cmd} {refExtra : List (String × HwBytes)}
    {coins stdin : HwBytes} {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hcmd_eq : c.cmd = cmd)
    (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = bundleDir)
    (hstdin_eq : c.stdin = stdin) (hcoins_eq : c.coins = coins)
    (hreg_refExtra : RegularFileList refExtra)
    (hpref_refExtra : ∀ f ∈ refExtra,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ (pqInputsFor W aA aB st cmd refExtra coins stdin).dirs.map Arm64.normalizePath)
    (hreg_cbun : RegularFileList c.bundle)
    (hbun_eq : filesOf c.bundle = filesOf refExtra)
    (hbun_bk_none : ∀ id : BitVec 32, filesOf refExtra (baseKeysFile id) = none) :
    IsFsTwin (pqInputsFor W aA aB st cmd refExtra coins stdin) i :=
  (dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg W aA aB hpeer hklr hdeq_d hin hcmd_eq
    hdir_init hstdin_eq hcoins_eq hreg_refExtra hpref_refExtra hreg_cbun hbun_eq hbun_bk_none).2

/-- Specialized `DirReadEquiv ∧ FsReadEquiv` for `pqSendInputsFor` (`c.bundle = []`). -/
theorem fsReadEquiv_pqSendInputsFor_of_inputsForKg
    (W : PEParams) (aA aB : Address) {st : PqParty} {d : DirectorySnapshot}
    {c : CliCallKg} {i : Inputs} {pt : HwBytes} {sc : List.Vector (BitVec 8) 64}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i)
    (hcmd : c.cmd = .send (addrOfParty aA aB st.party.other))
    (hbun : c.bundle = []) (hstdin : c.stdin = pt)
    (hcoins : c.coins = sc.toList) :
    let ref := pqSendInputsFor W aA aB st pt sc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) := by
  have h := dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg W aA aB (cmd := .send (addrOfParty aA aB st.party.other))
    (refExtra := []) (coins := sc.toList) (stdin := pt) hpeer hklr hdeq_d hin hcmd
    (fun _ _ h => by rw [hcmd] at h; cases h) hstdin hcoins
    (fun _ h => by cases h) (fun _ h => by cases h)
    (by rw [hbun]; exact fun _ h => by cases h) (by rw [hbun])
    (fun _ => filesOf_eq_none_of_forall_ne (fun _ h => by cases h) (fun _ h => by cases h))
  exact ⟨h.1, h.2.2.2.2⟩

/-- Specialized `DirReadEquiv ∧ FsReadEquiv` for `pqRecvInputsFor` (`c.bundle = []`). -/
theorem fsReadEquiv_pqRecvInputsFor_of_inputsForKg
    (W : PEParams) (aA aB : Address) {st : PqParty} {d : DirectorySnapshot}
    {c : CliCallKg} {i : Inputs} {wire : HwBytes} {rc : BitVec 256}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i)
    (hcmd : c.cmd = .recv (addrOfParty aA aB st.party.other))
    (hbun : c.bundle = []) (hstdin : c.stdin = wire)
    (hcoins : c.coins = CryptoGames.HMAC.keyToBytes32 rc) :
    let ref := pqRecvInputsFor W aA aB st wire rc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv
      (Arm64.Process.initFsState (cliProcessInputs ref))
      (Arm64.Process.initFsState (cliProcessInputs i)) := by
  have h := dirReadEquiv_and_isFsTwin_pqInputsFor_of_inputsForKg W aA aB (cmd := .recv (addrOfParty aA aB st.party.other))
    (refExtra := []) (coins := CryptoGames.HMAC.keyToBytes32 rc) (stdin := wire) hpeer hklr hdeq_d hin hcmd
    (fun _ _ h => by rw [hcmd] at h; cases h) hstdin hcoins
    (fun _ h => by cases h) (fun _ h => by cases h)
    (by rw [hbun]; exact fun _ h => by cases h) (by rw [hbun])
    (fun _ => filesOf_eq_none_of_forall_ne (fun _ h => by cases h) (fun _ h => by cases h))
  exact ⟨h.1, h.2.2.2.2⟩

/-! ## 4. `scrubDir` Preservation Across Reject, Accept, & No-Match Pre-Key -/

theorem peerId_eq_of_trusts {st : PqParty} {pk remote : IdentityKey}
    (hp : st.peerId = some pk) (ht : st.trusts remote = true) :
    remote = pk := by
  unfold PqParty.trusts at ht; rw [hp] at ht
  exact (beq_iff_eq.mp (by simpa using ht)).symm

theorem filesOf_encodeDirFor_coins_none (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {p : String} (hp : samePath p coinsFile = true) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor W aA aB st hpeer).1
  have hpc : Arm64.normalizePath p = ["coins"] := (beq_iff_eq.mp hp).trans (by decide)
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq; rw [hpc] at heq; unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ => simp only [hp', List.mem_singleton] at h; subst h; rw [normalizePath_identityFile_of_valid hpeer] at heq; simp at heq
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ => simp only [hs, List.mem_singleton] at h; subst h; rw [normalizePath_sessionFile_of_valid hpeer] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_signedPreKeyFile] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_oneTimePreKeyFile] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_oneTimeKyberPreKeyFile] at heq; simp at heq
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [norm_lastResortKyberPreKeyFile] at heq; simp at heq
    · rw [norm_baseKeysFile] at heq; simp at heq

theorem filesOf_encodeDirFor_bundle_none (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {p : String} (hp : (Arm64.normalizePath p).head? = some bundleDir) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor W aA aB st hpeer).1
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hhd : (Arm64.normalizePath f.1).head? = some bundleDir := heq ▸ hp
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ => simp only [hp', List.mem_singleton] at h; subst h; rw [normalizePath_identityFile_of_valid hpeer] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ => simp only [hs, List.mem_singleton] at h; subst h; rw [normalizePath_sessionFile_of_valid hpeer] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_signedPreKeyFile] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_oneTimePreKeyFile] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; rw [norm_oneTimeKyberPreKeyFile] at hhd; exact absurd (Option.some.inj hhd) (by decide)
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [norm_lastResortKyberPreKeyFile] at hhd; exact absurd (Option.some.inj hhd) (by decide)
    · rw [norm_baseKeysFile] at hhd; exact absurd (Option.some.inj hhd) (by decide)

theorem filesOf_eq_none_of_not_samePath_coins {bs : HwBytes} {p : String}
    (h : samePath p coinsFile = false) :
    filesOf [(coinsFile, bs)] p = none := by
  apply filesOf_eq_none_of_forall_ne (regularFileList_coins bs).1
  intro f hf heq; rw [List.mem_singleton.mp hf] at heq
  exact absurd (beq_iff_eq.mpr heq) (by simpa [samePath] using h)

theorem filesOf_bundle_none_of_head_ne {files : List (String × HwBytes)}
    (hreg : RegularFileList files)
    (hhead : ∀ f ∈ files, (Arm64.normalizePath f.1).head? = some bundleDir)
    {p : String} (hp : (Arm64.normalizePath p).head? ≠ some bundleDir) :
    filesOf files p = none :=
  filesOf_eq_none_of_forall_ne hreg fun f hf heq => hp (heq ▸ hhead f hf)

theorem filesOf_eq_none_of_same_paths {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : RegularFileList l₁) (hreg₂ : RegularFileList l₂)
    (hpaths : ∀ f ∈ l₁, ∃ g ∈ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnone : filesOf l₂ p = none) :
    filesOf l₁ p = none := by
  by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
  · simp [filesOf, CryptoVerification.SignalSession.fsView, hstd]
  · apply filesOf_eq_none_of_forall_ne hreg₁
    intro f hf heq; obtain ⟨g, hg, hfg⟩ := hpaths f hf
    have hmem_fold : ∀ (init : Option HwBytes) (l : List (String × HwBytes)),
        (∃ x ∈ l, Arm64.normalizePath p = Arm64.normalizePath x.1) →
        (l.foldl (fun acc x =>
          if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) init).isSome = true := by
      intro init l; induction l generalizing init with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
        rintro ⟨x, hx, hxp⟩; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp only [beq_iff_eq.mpr hxp, ↓reduceIte]
          have hsome : ∀ (l' : List (String × HwBytes)) (v : HwBytes),
              (l'.foldl (fun acc x =>
                if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) (some v)).isSome = true := by
            intro l'; induction l' with
            | nil => intro _; rfl
            | cons a tl' ih2 => intro v; simp only [List.foldl_cons]; split_ifs <;> [exact ih2 a.2; exact ih2 v]
          exact hsome tl x.2
        · exact ih _ ⟨x, hxt, hxp⟩
    have hsome := hmem_fold none l₂ ⟨g, hg, heq.trans hfg⟩
    rw [← filesOf_eq_optFold hreg₂ p, hnone] at hsome; cases hsome

theorem scrubDir_public_eq_of_outcome
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    (hin : InputsForKg c d i) (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hpub_out : ∀ path, isPublicPath path = true → files path = filesOf i.files path) :
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  intro path hpub
  have hhd : (Arm64.normalizePath path).head? = some "public" := by
    unfold isPublicPath at hpub; split at hpub
    · rename_i heq; rw [heq]; rfl
    · cases hpub
  have hsc : samePath path coinsFile = false := by
    unfold samePath; rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
    cases h : Arm64.normalizePath path with
    | nil => rw [h] at hhd; cases hhd
    | cons x xs => rw [h] at hhd; injection hhd with hx; subst hx; rfl
  have hsb : ((Arm64.normalizePath path).head? == some bundleDir) = false := by rw [hhd]; rfl
  have hstd : path ∉ stdioPaths := by
    intro hm
    have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.head? ≠ some "public" := by decide
    exact h1 _ (List.mem_map_of_mem hm) hhd
  unfold scrubDir; simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hpub_out path hpub, hin.2.2.2.1 path hstd]
  unfold DY.Libsignal.Composed.Refinement.Keygen.CliCallKg.extra
  rw [filesOf_append_of_regular hreg_cbun (regularFileList_coins c.coins).1 path,
      filesOf_eq_none_of_not_samePath_coins hsc,
      filesOf_bundle_none_of_head_ne hreg_cbun hhead_cbun (by rw [hhd]; decide),
      Option.none_or, Option.none_or]

theorem scrubDir_after_reject
    (W : PEParams) (aA aB : Address) {st : PqParty}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs} {cmd : Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin : HwBytes} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files))
      (.exited code out files)) :
    code = c₁ ∧ DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, _, hdeq_out, hpub_out⟩ := hodeq
  have hreg_ed := (regularFileList_encodeDirFor W aA aB st hpeer).1
  have hreg_c := (regularFileList_coins coins).1
  have hdeq_scrub_ed : DirReadEquiv (scrubDir files) (filesOf (encodeDirFor W aA aB st)) := by
    constructor
    · intro p hnpub hnbk; unfold scrubDir
      by_cases hsc : samePath p coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]; exact (filesOf_encodeDirFor_coins_none W aA aB st hpeer hsc).symm
      · have hscF := Bool.eq_false_iff.mpr hsc
        by_cases hsb : ((Arm64.normalizePath p).head? == some bundleDir) = true
        · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
          exact (filesOf_encodeDirFor_bundle_none W aA aB st hpeer (beq_iff_eq.mp hsb)).symm
        · have hsbF := Bool.eq_false_iff.mpr hsb
          simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk]
          change filesOf (encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) p = _
          rw [filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
              filesOf_append_of_regular hreg_ed hreg_refExtra p,
              filesOf_eq_none_of_not_samePath_coins hscF,
              filesOf_bundle_none_of_head_ne hreg_refExtra hhead_refExtra (beq_eq_false_iff_ne.mp hsbF),
              Option.none_or, Option.none_or]
    · intro id
      have hscF := samePath_baseKeysFile_coinsFile id
      have hsbF := head_baseKeysFile_ne_bundleDir id
      unfold scrubDir; simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id]
      change (filesOf (encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) _).getD [] = _
      rw [filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c,
          filesOf_append_of_regular hreg_ed hreg_refExtra,
          filesOf_eq_none_of_not_samePath_coins hscF,
          filesOf_bundle_none_of_head_ne hreg_refExtra hhead_refExtra (beq_eq_false_iff_ne.mp hsbF),
          Option.none_or, Option.none_or]
  exact ⟨hcode.symm,
    dirReadEquiv_trans
      (dirReadEquiv_trans hdeq_scrub_ed (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st hpeer hklr))
      (dirReadEquiv_symm hdeq_d),
    scrubDir_public_eq_of_outcome hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

theorem scrubDir_after_ok
    (W : PEParams) (aA aB : Address) {st st' : PqParty}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs} {cmd : Cmd}
    {refExtra : List (String × HwBytes)} {coins stdin expOut : HwBytes} {code : Nat} {out : HwBytes}
    {k' : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hparty_eq : st'.party = st.party) (hklr' : st'.kyberLastResort = [(1#32, k', seen')])
    (hsame_paths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
    (hin : InputsForKg c d i) (hreg_refExtra : RegularFileList refExtra)
    (hhead_refExtra : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cbun : RegularFileList c.bundle)
    (hhead_cbun : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor W aA aB st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited 0 expOut (filesOf ((pqInputsFor W aA aB st cmd refExtra coins stdin).files ++ encodeDirFor W aA aB st')))
      (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := by rw [hparty_eq]; exact hpeer
  have hreg_ed := (regularFileList_encodeDirFor W aA aB st hpeer).1
  have hreg_ed' := (regularFileList_encodeDirFor W aA aB st' hpeer').1
  have hreg_c := (regularFileList_coins coins).1
  have hmerge : ∀ p, samePath p coinsFile = false →
      (Arm64.normalizePath p).head? ≠ some bundleDir →
      filesOf ((pqInputsFor W aA aB st cmd refExtra coins stdin).files ++ encodeDirFor W aA aB st') p =
      filesOf (encodeDirFor W aA aB st') p := fun p hsc hsb => by
    change filesOf ((encodeDirFor W aA aB st ++ refExtra ++ [(coinsFile, coins)]) ++ encodeDirFor W aA aB st') p = _
    rw [filesOf_append_of_regular ((hreg_ed.append hreg_refExtra).append hreg_c) hreg_ed' p,
        filesOf_append_of_regular (hreg_ed.append hreg_refExtra) hreg_c p,
        filesOf_append_of_regular hreg_ed hreg_refExtra p,
        filesOf_eq_none_of_not_samePath_coins hsc,
        filesOf_bundle_none_of_head_ne hreg_refExtra hhead_refExtra hsb,
        Option.none_or, Option.none_or]
    cases h' : filesOf (encodeDirFor W aA aB st') p with
    | some v => rfl
    | none => exact filesOf_eq_none_of_same_paths hreg_ed hreg_ed' hsame_paths h'
  have hdeq_scrub_ed' : DirReadEquiv (scrubDir files) (filesOf (encodeDirFor W aA aB st')) := by
    constructor
    · intro p hnpub hnbk; unfold scrubDir
      by_cases hsc : samePath p coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]; exact (filesOf_encodeDirFor_coins_none W aA aB st' hpeer' hsc).symm
      · have hscF := Bool.eq_false_iff.mpr hsc
        by_cases hsb : ((Arm64.normalizePath p).head? == some bundleDir) = true
        · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
          exact (filesOf_encodeDirFor_bundle_none W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
        · have hsbF := Bool.eq_false_iff.mpr hsb
          simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, hmerge p hscF (beq_eq_false_iff_ne.mp hsbF)]
    · intro id
      have hscF := samePath_baseKeysFile_coinsFile id
      have hsbF := head_baseKeysFile_ne_bundleDir id
      unfold scrubDir; simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, hmerge _ hscF (beq_eq_false_iff_ne.mp hsbF)]
  exact ⟨hcode.symm, hout.symm,
    dirReadEquiv_trans hdeq_scrub_ed' (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st' hpeer' hklr'),
    scrubDir_public_eq_of_outcome hin hreg_cbun hhead_cbun fun p hp => (hpub_out p hp).2⟩

theorem scrubDir_after_nomatch_ok
    (W : PEParams) (aA aB : Address) {st st' : PqParty}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {body expOut : HwBytes} {rc : BitVec 256} {code : Nat} {out : HwBytes}
    {k' : PqKyberKey} {seen' : List (BitVec 32 × List.Vector (BitVec 8) 32)} {o₁ : Outcome}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hparty_eq : st'.party = st.party) (hklr' : st'.kyberLastResort = [(1#32, k', seen')])
    (hsame_paths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1)
    (hin : InputsForKg c d i) (hbun : c.bundle = [])
    (hagree : Outcome.AgreeExcept (sessionFile (addrOfParty aA aB st.party.other)) o₁
      (.exited 0 expOut (filesOf ((pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files ++ encodeDirFor W aA aB st'))))
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files) o₁ (.exited code out files)) :
    code = 0 ∧ out = expOut ∧
    ∃ d₀ : DirectorySnapshot,
      (∀ q, samePath q (sessionFile (addrOfParty aA aB st.party.other)) = false → scrubDir files q = d₀ q) ∧
      DirReadEquiv d₀ (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
      ∀ path, isPublicPath path = true → d₀ path = d path := by
  cases o₁ with
  | aborted => cases hagree
  | exited c₁ out₁ fs₁ =>
    obtain ⟨hc₁, hout₁, hfs₁⟩ := hagree; subst hc₁; subst hout₁
    obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
    have hpeer' : ValidCliAddress (addrOfParty aA aB st'.party.other) := by rw [hparty_eq]; exact hpeer
    have hreg_ed := (regularFileList_encodeDirFor W aA aB st hpeer).1
    have hreg_ed' := (regularFileList_encodeDirFor W aA aB st' hpeer').1
    have hreg_c := (regularFileList_coins (CryptoGames.HMAC.keyToBytes32 rc)).1
    let sp := sessionFile (addrOfParty aA aB st.party.other)
    let d₀ : DirectorySnapshot := fun p =>
      if samePath p sp then filesOf (encodeDirFor W aA aB st') p else scrubDir files p
    have hmerge : ∀ p, samePath p coinsFile = false →
        (Arm64.normalizePath p).head? ≠ some bundleDir →
        filesOf ((pqRecvInputsFor W aA aB st (wirePrekey :: body) rc).files ++ encodeDirFor W aA aB st') p =
        filesOf (encodeDirFor W aA aB st') p := fun p hsc _ => by
      change filesOf ((encodeDirFor W aA aB st ++ [] ++ [(coinsFile, CryptoGames.HMAC.keyToBytes32 rc)]) ++ encodeDirFor W aA aB st') p = _
      simp only [List.append_nil]
      rw [filesOf_append_of_regular (hreg_ed.append hreg_c) hreg_ed' p,
          filesOf_append_of_regular hreg_ed hreg_c p, filesOf_eq_none_of_not_samePath_coins hsc, Option.none_or]
      cases h' : filesOf (encodeDirFor W aA aB st') p with
      | some _ => rfl
      | none => exact filesOf_eq_none_of_same_paths hreg_ed hreg_ed' hsame_paths h'
    have hdeq_d₀ : DirReadEquiv d₀ (filesOf (encodeDirFor W aA aB st')) := by
      constructor
      · intro p hnpub hnbk; dsimp only [d₀]
        by_cases hsp : samePath p sp = true
        · simp [hsp]
        · have hspF := Bool.eq_false_iff.mpr hsp
          simp only [hspF, Bool.false_eq_true, ↓reduceIte]
          have hne_sp : Arm64.normalizePath p ≠ Arm64.normalizePath sp := beq_eq_false_iff_ne.mp hspF
          unfold scrubDir
          by_cases hsc : samePath p coinsFile = true
          · simp only [hsc, Bool.true_or, ↓reduceIte]; exact (filesOf_encodeDirFor_coins_none W aA aB st' hpeer' hsc).symm
          · have hscF := Bool.eq_false_iff.mpr hsc
            by_cases hsb : ((Arm64.normalizePath p).head? == some bundleDir) = true
            · simp only [hscF, hsb, Bool.false_or, ↓reduceIte]
              exact (filesOf_encodeDirFor_bundle_none W aA aB st' hpeer' (beq_iff_eq.mp hsb)).symm
            · have hsbF := Bool.eq_false_iff.mpr hsb
              simp only [hscF, hsbF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              rw [← hdeq_out.1 p hnpub hnbk, hfs₁ p hne_sp, hmerge p hscF (beq_eq_false_iff_ne.mp hsbF)]
      · intro id
        have hsp_np := normalizePath_sessionFile_of_valid hpeer
        have hne_sp : Arm64.normalizePath (baseKeysFile id) ≠ Arm64.normalizePath sp := by
          rw [norm_baseKeysFile, hsp_np]; simp
        have hspF : samePath (baseKeysFile id) sp = false := beq_false_of_ne hne_sp
        have hscF := samePath_baseKeysFile_coinsFile id
        have hsbF := head_baseKeysFile_ne_bundleDir id
        dsimp only [d₀]
        simp only [hspF, Bool.false_eq_true, ↓reduceIte, scrubDir, hscF, hsbF, Bool.or_self]
        rw [← hdeq_out.2 id, hfs₁ _ hne_sp, hmerge _ hscF (beq_eq_false_iff_ne.mp hsbF)]
    have hpub_d₀ : ∀ path, isPublicPath path = true → d₀ path = d path := by
      intro path hpub
      have hhd : (Arm64.normalizePath path).head? = some "public" := by
        unfold isPublicPath at hpub; split at hpub
        · rename_i heq; rw [heq]; rfl
        · cases hpub
      have hsp_np := normalizePath_sessionFile_of_valid hpeer
      have hspF : samePath path sp = false :=
        beq_false_of_ne fun heq => by
          have := congrArg List.head? heq; rw [hhd, hsp_np] at this; exact absurd (Option.some.inj this) (by decide)
      dsimp only [d₀]; simp only [hspF, Bool.false_eq_true, ↓reduceIte]
      exact scrubDir_public_eq_of_outcome hin (by rw [hbun]; exact fun _ h => by cases h)
        (by rw [hbun]; exact fun _ h => by cases h) (fun p hp => (hpub_out p hp).2) path hpub
    exact ⟨hcode.symm, hout.symm, d₀,
      fun q hq => by dsimp only [d₀, sp]; simp only [hq, Bool.false_eq_true, ↓reduceIte],
      dirReadEquiv_trans hdeq_d₀ (dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st' hpeer' hklr'),
      hpub_d₀⟩

theorem same_paths_of_session_update (W : PEParams) (aA aB : Address) (st st' : PqParty)
    (hp : st'.party = st.party) (hpid : st'.peerId = st.peerId)
    (hsess : st.session = none ∨ st'.session.isSome = true)
    (hsig : st'.signed.map Prod.fst = st.signed.map Prod.fst)
    (hot : st'.oneTime.map Prod.fst = st.oneTime.map Prod.fst)
    (hkot : st'.kyberOneTime.map Prod.fst = st.kyberOneTime.map Prod.fst)
    (hklr : st'.kyberLastResort.map Prod.fst = st.kyberLastResort.map Prod.fst) :
    ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1 := by
  intro f hf; unfold encodeDirFor at hf ⊢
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
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp (hsig ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩)
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩))))), rfl⟩
  · rcases h with ⟨⟨j, k⟩, hmem, rfl⟩
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp (hot ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩)
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩)))))), rfl⟩
  · rcases h with ⟨⟨j, k⟩, hmem, rfl⟩
    obtain ⟨⟨j', k'⟩, hmem', hj'⟩ := List.mem_map.mp (hkot ▸ List.mem_map.mpr ⟨(j, k), hmem, rfl⟩)
    dsimp only at hj'; subst hj'
    exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j', k'), hmem', rfl⟩))))))), rfl⟩
  · rcases h with ⟨l, ⟨⟨j, k, s⟩, hmem, rfl⟩, hl⟩
    obtain ⟨⟨j', k', s'⟩, hmem', hj'⟩ := List.mem_map.mp (hklr ▸ List.mem_map.mpr ⟨(j, k, s), hmem, rfl⟩)
    dsimp only at hj'; subst hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j', k', s'), hmem', rfl⟩, List.mem_cons_self ..⟩))))))), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ⟨(j', k', s'), hmem', rfl⟩, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩))))))), rfl⟩

/-! ## 5. `PartyInvFor`, `PqBobInvFor`, & Pre-Key Promotion Helpers -/

@[expose] def dummyUnreachedPrimsKg : UnreachedPqxdhPrimitives where
  sigPkGen _ := []
  sigSign _ _ _ := []
  scalarMul _ _ := []
  scalarAdd _ _ := []
  kemKeyGen _ := ([], [])
  pow8 _ := []
  isValidDhTriple _ _ _ := false

theorem partyInvFor_records_eq {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvFor interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs P myAddr hpeer st
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? =
      some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hdir_eq : t.dirs p (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      filesOf (encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st)
        (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) :=
    h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hsh (by decide))
      (not_isBaseKeysPath_of_head_ne hsh (by decide))
  unfold CliTurnKg.records; rw [hdir_eq]
  cases hsess : st.session with
  | some xg =>
    rcases xg with ⟨x, g⟩
    have hmem_s : (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p,
        encodeRecordUnderExtras (fun _ => x) g) ∈
        encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st := by
      unfold encodeDirForAddrs sessionPathOfPair; simp [hsess]
    rw [filesOf_eq_some_of_mem_nodup hreg hnd hmem_s rfl]; simp [encodeRecordX_ne_nil x g]
  | none =>
    have hnone : filesOf (encodeDirForAddrs P myAddr (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st)
        (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = none := by
      apply filesOf_eq_none_of_forall_ne hreg
      intro f hf heq
      have hne_sess : (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
        unfold encodeDirForAddrs at hf
        simp only [hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
          List.mem_flatten, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | hf | hf | hf | hf | hf
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · cases hpid : st.peerId <;> simp [hpid] at hf
          subst hf; rw [normalizePath_identityFile_of_valid hpeer]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf; rw [norm_signedPreKeyFile]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf; rw [norm_oneTimePreKeyFile]; simp
        · obtain ⟨⟨i, _⟩, _, rfl⟩ := hf; rw [norm_oneTimeKyberPreKeyFile]; simp
        · obtain ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩ := hf
          cases List.mem_cons.mp hl with
          | inl h => subst h; rw [norm_lastResortKyberPreKeyFile]; simp
          | inr h => cases hse : seen.isEmpty <;> simp [hse] at h; subst h; rw [norm_baseKeysFile]; simp
      exact hne_sess (by rw [← heq, hsh])
    rw [hnone]; rfl

theorem partyInvFor_update_session {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d d' : DirectorySnapshot} {k : IdentityKey} {x : RecordExtras}
    {g' : GhostState HwBytes}
    (hinv : PartyInvFor interp P ks accepted p st d) (ht : st.trusts k = true)
    (hreach : (∃ g₀, ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr st.me x g₀ ∧
        g₀.party = g'.party ∧ g₀.session = g'.session) ∧ g'.party = st.party)
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs P
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      { st with peerId := some k, session := some (x, g') })))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    PartyInvFor interp P ks accepted p { st with peerId := some k, session := some (x, g') } d' := by
  have hpeer : some k = st.peerId := by
    unfold PqParty.trusts at ht; rw [hinv.peerId_eq] at ht
    simp only [decide_eq_true_eq] at ht; rw [hinv.peerId_eq, ht]
  refine ⟨hinv.party_eq, hinv.me_eq, hpeer.trans hinv.peerId_eq, hinv.signed_eq, hinv.oneTime_len,
    hinv.oneTime_entries, hinv.kyberOneTime_len, hinv.kyberOneTime_entries, hinv.kyberLastResort_inv,
    ?_, hdeq, ?_⟩
  · intro x₁ g₁ hs₁; rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl⟩; exact hreach
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := hinv.public_matches; rw [hc] at hpm
    exact (partyPublicMatches_of_agree_public hpub).mpr hpm

theorem partyInvFor_of_pqInitModel {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant}
    {st st' : PqParty} {d d' : DirectorySnapshot} {X : UnreachedPqxdhPrimitives}
    {b : PreKeyBundleFields} {tape : List.Vector (BitVec 8) initiateTapeLen} {out : HwBytes}
    (hinv : PartyInvFor interp realPEParams ks accepted p st d)
    (hmod : pqInitModelFor X realPEParams st b tape = some (some (st', out)))
    (hdeq : DirReadEquiv d' (filesOf (encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st')))
    (hpub : ∀ q, isPublicPath q = true → d' q = d q) :
    out = [] ∧ PartyInvFor interp realPEParams ks accepted p st' d' := by
  unfold pqInitModelFor pqInitModel at hmod
  cases ht : st.trusts ⟨⟨b.idPub⟩⟩
  · simp [ht] at hmod
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
    cases hi : CryptoVerification.E2E.initiateState X realPEParams st.party st.me b tape with
    | none => rw [hi] at hmod; cases hmod
    | some xg =>
      rcases xg with ⟨x, g⟩; rw [hi] at hmod
      rcases Option.some.inj (Option.some.inj hmod) with ⟨rfl, rfl⟩
      have hgp : g.party = st.party := by
        unfold CryptoVerification.E2E.initiateState at hi
        split at hi <;> [cases hi; (dsimp only at hi; split at hi <;> [cases hi;
          (rcases Option.some.inj hi with ⟨_, rfl⟩; rfl)])]
      exact ⟨rfl, partyInvFor_update_session hinv ht
        ⟨⟨g, ReachablePqxdhSessionFor.initiate X st.party st.me b tape x g hi, rfl, rfl⟩, hgp⟩
        hdeq hpub⟩

/-- Shared `bobDir` one-time key monotonicity across any non-prekey-consuming Bob/Alice step
(replaces the duplicated 154L `bobDir_of_{send,recv}_step_same_keys` proofs in `SlotSend` and `SlotRecvW`). -/
theorem bobDir_of_step_same_keys
    {interp : ExternInterpretation} {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg} {out : HwBytes}
    {files : DirectorySnapshot} {st : PqParty} {peerId' : Option IdentityKey}
    {x : RecordExtras} {g' : GhostState HwBytes}
    (hbo : BobCallAllowedKg ks t c) (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hP_bob : c.party = ks.bob → PartyInvFor interp realPEParams ks accepted ks.bob st (t.dirs ks.bob))
    (hdeq' : c.party = ks.bob →
      DirReadEquiv (scrubDir files)
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          { st with peerId := peerId', session := some (x, g') })))
    {stB : PqParty}
    (hB' : PqBobInvFor interp realPEParams ks accepted (t.after ks c 0 out files).bobOff
      stB ((t.after ks c 0 out files).dirs ks.bob)) :
    (∀ kidx, kidx < ks.nB →
      (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      ∃ stB₀, PqBobInvFor interp realPEParams ks accepted t.bobOff stB₀ (t.dirs ks.bob) ∧
        ∃ ky₀, stB₀.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
    (∀ oidx, oidx < ks.nB →
      (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      ∃ stB₀, PqBobInvFor interp realPEParams ks accepted t.bobOff stB₀ (t.dirs ks.bob) ∧
        ∃ sk₀, stB₀.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) := by
  have hbo_after : (t.after ks c 0 out files).bobOff = t.bobOff := by
    unfold CliTurnKg.after; simp [hnot_nm]
  by_cases hcb : c.party = ks.bob
  · have hboF : t.bobOff = false := by
      cases hb : t.bobOff
      · rfl
      · exact absurd hcb (hbo hb)
    have hP₀ := hP_bob hcb; have hdeq₀ := hdeq' hcb
    rw [hbo_after, hboF] at hB'
    unfold PqBobInvFor at hB'; simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hcb] at hB'
    have hB₀ : PqBobInvFor interp realPEParams ks accepted t.bobOff st (t.dirs ks.bob) := by
      rw [hboF]; unfold PqBobInvFor; simp only [Bool.false_eq_true, ↓reduceIte]; exact hP₀
    have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
    let myB := addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let peerB := peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob
    let st' : PqParty := { st with peerId := peerId', session := some (x, g') }
    have hdeq_stB_st' : DirReadEquiv (filesOf (encodeDirForAddrs realPEParams myB peerB stB))
        (filesOf (encodeDirForAddrs realPEParams myB peerB st')) :=
      dirReadEquiv_trans (dirReadEquiv_symm hB'.dir_read_equiv) hdeq₀
    obtain ⟨hsigB, hotB, hkotB, hklrB⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hB'
    obtain ⟨hsig0, hot0, hkot0, hklr0⟩ := Symbolic.Proofs.Keygen.SlotEnv.partyInvFor_keys_nodup hwf hP₀
    have hndB := encodeDirForAddrs_norm_nodup realPEParams myB hpeer stB hsigB hotB hkotB hklrB
    have hnd' := encodeDirForAddrs_norm_nodup realPEParams myB hpeer st' hsig0 hot0 hkot0 hklr0
    have hregB := regularFileList_encodeDirForAddrs realPEParams myB hpeer stB
    have hreg' := regularFileList_encodeDirForAddrs realPEParams myB hpeer st'
    constructor
    · intro kidx hkidx ⟨ky, hky⟩; refine ⟨st, hB₀, ?_⟩
      have hhd : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)))).head? =
          some "one-time-kyber-pre-keys" := by rw [norm_oneTimeKyberPreKeyFile]; rfl
      have hmemB : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)),
          kyberRecordBytes (BitVec.ofNat 32 (kidx + 2)) ky) ∈ encodeDirForAddrs realPEParams myB peerB stB := by
        unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨_, List.mem_of_getElem? hky, rfl⟩)
      have hfoB := filesOf_eq_some_of_mem_nodup hregB hndB hmemB rfl
      have hfo_eq := hdeq_stB_st'.1 _ (isPublicPath_false_of_head_ne hhd (by decide))
        (not_isBaseKeysPath_of_head_ne hhd (by decide))
      have hkot0_e := hP₀.kyberOneTime_entries
      simp only [coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hkot0_e
      rcases hkot0_e kidx hkidx with hsome0 | hnone0
      · exact ⟨_, hsome0⟩
      · exfalso
        have hmem' : (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (kidx + 2)), []) ∈
            encodeDirForAddrs realPEParams myB peerB st' := by
          unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨_, List.mem_of_getElem? hnone0, rfl⟩)
        rw [hfoB, filesOf_eq_some_of_mem_nodup hreg' hnd' hmem' rfl] at hfo_eq
        exact Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil _ _ (Option.some.inj hfo_eq)
    · intro oidx hoidx ⟨sk, hsk⟩; refine ⟨st, hB₀, ?_⟩
      have hhd : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)))).head? =
          some "one-time-pre-keys" := by rw [norm_oneTimePreKeyFile]; rfl
      have hmemB : (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)),
          oneTimeRecordBytes realPEParams.C (BitVec.ofNat 32 (oidx + 1)) sk) ∈
          encodeDirForAddrs realPEParams myB peerB stB := by
        unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨_, List.mem_of_getElem? hsk, rfl⟩))
      have hfoB := filesOf_eq_some_of_mem_nodup hregB hndB hmemB rfl
      have hfo_eq := hdeq_stB_st'.1 _ (isPublicPath_false_of_head_ne hhd (by decide))
        (not_isBaseKeysPath_of_head_ne hhd (by decide))
      have hot0_e := hP₀.oneTime_entries
      simp only [coinsOfParty, Ne.symm hwf.1, ↓reduceIte] at hot0_e
      rcases hot0_e oidx hoidx with hsome0 | hnone0
      · exact ⟨_, hsome0⟩
      · exfalso
        have hmem' : (oneTimePreKeyFile (BitVec.ofNat 32 (oidx + 1)), []) ∈
            encodeDirForAddrs realPEParams myB peerB st' := by
          unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨_, List.mem_of_getElem? hnone0, rfl⟩))
        rw [hfoB, filesOf_eq_some_of_mem_nodup hreg' hnd' hmem' rfl] at hfo_eq
        exact Symbolic.Swarm.CREF.Cli.oneTimeRecordBytes_ne_nil realPEParams.C _ sk (Option.some.inj hfo_eq)
  · have hB₀ : PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) := by
      rw [hbo_after] at hB'; simpa [CliTurnKg.after, Ne.symm hcb] using hB'
    exact ⟨fun _ _ h => ⟨stB, hB₀, h⟩, fun _ _ h => ⟨stB, hB₀, h⟩⟩

theorem not_eligible_of_not_pqFieldsMatch
    {W : PEParams} {aA aB : Address} {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {q : PreKeyFields} {m : PreKeyMessageFields}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (hq : parsePreKey body = some q) (hpre : preKeyOfBody? body = some m)
    (hnomatch : ¬ PqSessionMatches x g m) :
    ¬ EligibleForSessionPromotion (encodeRecordUnderExtras (fun _ => x) g) (wirePrekey :: body) := by
  intro ⟨rr, p, hrec_eq, _, hp_wire, habk⟩
  have hp_q : parsePreKeyWire (wirePrekey :: body) = some q := by
    rw [DY.Libsignal.Composed.Refinement.Cli.ParD3.parsePreKeyWire_wirePrekey_cons]; exact hq
  cases Option.some.inj (hp_q.symm.trans hp_wire)
  have hlen31 := (hwf.1 x g hsess).2.2
  have henc := Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord
      ⟨some (Symbolic.Swarm.CREF.Cli.pqSession x g)⟩).length < 2 ^ 63 := by rw [← henc]; omega
  have hrb := Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
    (Symbolic.Swarm.CREF.Cli.pqSession x g) hlt63
  have hnp := Symbolic.Swarm.CREF.TR.recordBytes_injective (hrec_eq.symm.trans (henc.trans hrb.symm))
  have habk_eq : rr.current.aliceBaseKey = x.aliceBaseKey := congrArg (fun r => r.current.aliceBaseKey) hnp
  have hver4 : g.session.sessionVersion = 4#32 :=
    (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).1.1
  have hqv4 : q.version = 4 := by
    obtain ⟨q₁, hq₁, hv4, _⟩ := DY.Libsignal.Composed.Refinement.Cli.ParD3.preKeyOfBody?_some_inv hpre
    cases Option.some.inj (hq.symm.trans hq₁); exact hv4
  exact hnomatch ((DY.Libsignal.Composed.Refinement.Cli.ParD3.pqFieldsMatch_iff_pqSessionMatches
    x g hq hpre).mp ⟨habk_eq.symm.trans habk, by rw [hver4, hqv4]; rfl⟩)

theorem not_preKeyNoMatchKg_of_records_none {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    (hrec : t.records ks ks.bob = none) : ¬ PreKeyNoMatchKg ks t c := by
  rintro ⟨_, _, _, rec, hrec', _⟩; rw [hrec] at hrec'; cases hrec'

theorem after_bobOff_of_not_preKeyNoMatchKg {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    (hnm : ¬ PreKeyNoMatchKg ks t c) (code : Nat) (out : HwBytes) (files : DirectorySnapshot) :
    (t.after ks c code out files).bobOff = t.bobOff := by
  unfold CliTurnKg.after; simp only [hnm, and_false, decide_false, Bool.or_false]

end Symbolic.Proofs.DyWP.FsBootEnv
