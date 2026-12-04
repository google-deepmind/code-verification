/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.TraceEvents -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Direct-ELF Real-Primitive 5-Call CLI Implementation Trace Builder for `DhRatchetNoSendStepCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at `CliSetupMatchesReal dhSetup` on any
`H : Arm64.Process.ElfImage` to five `cliRunElf H addrs` call outcomes (`dhInp0`, `dhInp1 files0`,
`dhInp2`, `dhInp3 files2`, `dhInp4 files1` → `dhOut0..4`) validated by `ValidCall0Files`,
`ValidCall1Files`, and `ValidCall2Files` with zero `RealHooksAgreeOnInput` guards:

- Call 0: `alice init` bundle → `files0` (Alice session created)
- Call 1: `alice send` (`"alice-initial-hello"`) using `scrub(files0)` → `files1`, prekey msg `out1Bytes`
- Call 2: `bob recv` (fresh Bob state) on `out1Bytes` → `files2`, `"alice-initial-hello"`
- Call 3: `bob send` (`"bob-unratcheted-reply"`) using `scrub(files2)` → `files3`, whisper `out3Bytes`
- Call 4: `alice recv` (using `scrub(files1)`) on `out3Bytes` → `files4`, `"bob-unratcheted-reply"`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ImplTrace

open Arm64 (normalizePath)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs Outcome PublicBundle addressFile bundleDir cliRunElf
  filesOf identityFile identityKeyPairFile le32 partyDirs
  registrationIdFile sessionFile stdioPaths
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (
  PqFromHonest ProtocolSetup ProtocolSetupWF clamp ecKey kyberKey parsePreKeyWire secretBytes
  sentBody
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
  InputsFor PreKeyNoMatch StdinBounded ValidCall aliceUuid bobPreKeyFiles bobUuid bundleBlob
  commonFiles initDirs peerNameOf peerOf realCliHooks runEventOf runInput scrub sessionPathOf
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal fillFresh)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compLookupPub)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  aliceSessPath checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn
  scrubList scrub_filesOf_eq_filesOf_scrubList sessionFile_bobUuid_eq stdinBounded_recv_of_check
  textBytesFast
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (
  RealPubKeysMatchTable after_alice_mkTurn_real bobFiles_real_eq cliSetupMatchesReal_of_plausible
  commonFiles_alice_real_eq compRecordsReal compRecordsReal_randomsAt
  compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_mkTurn
  realAliceBaseFiles realBobBaseFiles realBundle realPubKeysMatchTable_hb
)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.TraceEvents (
  body3Bytes bun0Bytes bun0Raw_eq coins0Bytes coins0Raw_eq coins1Bytes coins1Raw_eq coins2Bytes
  coins2Raw_eq coins3Bytes coins3Raw_eq coins4Bytes coins4Raw_eq dhEvents dhEvents_eq ev0 ev1 ev2
  ev3 ev4 out0Raw_eq out1Bytes out1Raw_eq out3Bytes out3Raw_eq out3_split_eq pt1Bytes pt1Raw_eq
  pt3Bytes pt3Raw_eq
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath cliEvalAt
  cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
  commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
  honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
  initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## Concrete Constants, Directories, and Call Definitions -/

@[expose] def dhSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup

/-- Bob's session record path for peer Alice (`<aliceUuid>.1`). -/
@[expose] def dhBobSessPath : String :=
  "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

@[expose] def dhC0Coins : HwBytes := coins0Bytes
@[expose] def dhC1Pt : HwBytes := pt1Bytes
@[expose] def dhC1Coins : HwBytes := coins1Bytes
@[expose] def dhC1Out : HwBytes := out1Bytes
@[expose] def dhC2Msg : HwBytes := out1Bytes
@[expose] def dhC2Coins : HwBytes := coins2Bytes
@[expose] def dhC2Out : HwBytes := pt1Bytes
@[expose] def dhC3Pt : HwBytes := pt3Bytes
@[expose] def dhC3Coins : HwBytes := coins3Bytes
@[expose] def dhC3Out : HwBytes := out3Bytes
@[expose] def dhC4Msg : HwBytes := out3Bytes
@[expose] def dhC4Coins : HwBytes := coins4Bytes
@[expose] def dhC4Out : HwBytes := pt3Bytes

@[expose] def dhBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (compLookupPub (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (compLookupPub (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

@[expose] def dhAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (compLookupPub (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, le32 w.regIdA),
   (identityFile bobUuid, ecKey (compLookupPub (clamp w.bobId)))]

@[expose] def dhBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (compLookupPub (clamp w.bobId)), w.bobId⟩),
   (registrationIdFile, le32 w.regIdB),
   (identityFile aliceUuid, ecKey (compLookupPub (clamp w.aliceId))),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨w.spkId, ecKey (compLookupPub (clamp w.spk)), w.spk, w.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨w.kpkId, kyberKey w.kyberPk, kyberKey (w.kyberSec.drop 1), w.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

@[expose] def dhCall0 : CliCall where
  party := "alice"
  cmd := .init ⟨bobUuid, 1⟩ bundleDir
  bundle := (dhBundle dhSetup).files bundleDir
  stdin := []
  coins := dhC0Coins

@[expose] def dhCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := dhC1Pt
  coins := dhC1Coins

@[expose] def dhCall2 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := dhC2Msg
  coins := dhC2Coins

@[expose] def dhCall3 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := dhC3Pt
  coins := dhC3Coins

@[expose] def dhCall4 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := dhC4Msg
  coins := dhC4Coins

@[expose] def dhInp0 : Inputs where
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
  dirs := partyDirs ++ [bundleDir]
  files := dhAliceBaseFiles dhSetup ++ dhCall0.extra
  stdin := []

@[expose] def dhInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ dhCall1.extra
  stdin := dhC1Pt

@[expose] def dhInp2 : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := dhBobBaseFiles dhSetup ++ dhCall2.extra
  stdin := dhC2Msg

@[expose] def dhInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ dhCall3.extra
  stdin := dhC3Pt

@[expose] def dhInp4 (files1 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files1 ++ dhCall4.extra
  stdin := dhC4Msg

@[expose] def dhOut0 (files0 : List (String × HwBytes)) : Outcome := .exited 0 [] (filesOf files0)
@[expose] def dhOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 dhC1Out (filesOf files1)
@[expose] def dhOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 dhC2Out (filesOf files2)
@[expose] def dhOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 dhC3Out (filesOf files3)
@[expose] def dhOut4 (files4 : List (String × HwBytes)) : Outcome := .exited 0 dhC4Out (filesOf files4)

/-! ## Decidable Post-Call File Snapshot Checks -/

/-- Validates Alice's Call 0 output files (`files0`): valid paths, bounded after scrubbing, and a
non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-- Validates Alice's Call 1 output files (`files1`): valid paths, bounded after scrubbing, and a
non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall1Files (files1 : List (String × HwBytes)) : Bool :=
  files1.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files1).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-- Validates Bob's mutated Call 2 output files (`files2`): valid paths, bounded after scrubbing,
and a non-empty session record at `dhBobSessPath`. -/
@[expose] def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath dhBobSessPath) none (scrubList files2) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-! ## Real-Primitive Setup and Directory Agreement Lemmas -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem sessionFile_aliceUuid_eq : sessionFile ⟨aliceUuid, 1⟩ = dhBobSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, aliceUuid, dhBobSessPath,
    nat_repr_one]

private theorem realPubKeysMatchTable_dh : RealPubKeysMatchTable dhSetup :=
  realPubKeysMatchTable_hb

private theorem realBundle_eq_dhBundle {w : PQXDHSpqrSetup} (h : RealPubKeysMatchTable w) :
    realBundle w = dhBundle w := by
  unfold realBundle dhBundle
  rw [h.2.1, h.2.2]

private theorem realAliceBaseFiles_eq_dhAliceBaseFiles {w : PQXDHSpqrSetup}
    (h : RealPubKeysMatchTable w) :
    realAliceBaseFiles w = dhAliceBaseFiles w := by
  unfold realAliceBaseFiles dhAliceBaseFiles
  rw [h.1, h.2.1]

private theorem realBobBaseFiles_eq_dhBobBaseFiles {w : PQXDHSpqrSetup}
    (h : RealPubKeysMatchTable w) :
    realBobBaseFiles w = dhBobBaseFiles w := by
  unfold realBobBaseFiles dhBobBaseFiles
  rw [h.1, h.2.1, h.2.2]

/-! ## `ValidCall{0,1,2}Files` Unpackers & Turn-State Lemmas -/

private theorem validCall0Files_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) : ∀ x ∈ files0, CliFilePath x.1 := by
  unfold ValidCall0Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall0Files_scrub_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
  fun x hx => validCall0Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall0Files_scrub_len {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) : ∀ x ∈ scrubList files0, x.2.length < 2 ^ 31 := by
  unfold ValidCall0Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall0Files_scrub_bounded {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) : FilesBounded (filesOf (scrubList files0)) :=
  filesBounded_of_cliFilePaths (validCall0Files_scrub_cliFilePath h) (validCall0Files_scrub_len h)

private theorem validCall0Files_alice_records_ne_none {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn (filesOf (scrubList files0)) bDir sent bobOff).records r "alice" ≠ none := by
  have hsp : sessionPathOf r "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files0) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) := by
    rw [cliFilesOf_eq_evalAt (validCall0Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidCall0Files at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records mkTurn
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

private theorem validCall1Files_cliFilePath {files1 : List (String × HwBytes)}
    (h : ValidCall1Files files1 = true) : ∀ x ∈ files1, CliFilePath x.1 := by
  unfold ValidCall1Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall1Files_scrub_cliFilePath {files1 : List (String × HwBytes)}
    (h : ValidCall1Files files1 = true) : ∀ x ∈ scrubList files1, CliFilePath x.1 :=
  fun x hx => validCall1Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall1Files_scrub_len {files1 : List (String × HwBytes)}
    (h : ValidCall1Files files1 = true) : ∀ x ∈ scrubList files1, x.2.length < 2 ^ 31 := by
  unfold ValidCall1Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall1Files_scrub_bounded {files1 : List (String × HwBytes)}
    (h : ValidCall1Files files1 = true) : FilesBounded (filesOf (scrubList files1)) :=
  filesBounded_of_cliFilePaths (validCall1Files_scrub_cliFilePath h) (validCall1Files_scrub_len h)

private theorem validCall1Files_alice_records_ne_none {files1 : List (String × HwBytes)}
    (h : ValidCall1Files files1 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn (filesOf (scrubList files1)) bDir sent bobOff).records r "alice" ≠ none := by
  have hsp : sessionPathOf r "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files1) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) := by
    rw [cliFilesOf_eq_evalAt (validCall1Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidCall1Files at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records mkTurn
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

private theorem validCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall2Files_scrub_len {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : ∀ x ∈ scrubList files2, x.2.length < 2 ^ 31 := by
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) :=
  filesBounded_of_cliFilePaths (validCall2Files_scrub_cliFilePath h) (validCall2Files_scrub_len h)

private theorem validCall2Files_bob_records_ne_none {files2 : List (String × HwBytes)}
    (h : ValidCall2Files files2 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (scrubList files2)) sent bobOff).records r "bob" ≠ none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = dhBobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hnot_stdio : normalizePath dhBobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath dhBobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files2) dhBobSessPath =
      cliEvalAt (normalizePath dhBobSessPath) none (scrubList files2) := by
    rw [cliFilesOf_eq_evalAt (validCall2Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath dhBobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

private theorem bobBaseFiles_no_session {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (dhBobBaseFiles dhSetup)) sent bobOff).records r "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = dhBobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hfp : ∀ x ∈ dhBobBaseFiles dhSetup, CliFilePath x.1 := by
    have hall : ((dhBobBaseFiles dhSetup).all fun f => decide (CliFilePath f.1)) = true := by
      decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hnot_stdio : normalizePath dhBobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath dhBobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (dhBobBaseFiles dhSetup) dhBobSessPath =
      cliEvalAt (normalizePath dhBobSessPath) none (dhBobBaseFiles dhSetup) := by
    rw [cliFilesOf_eq_evalAt hfp]
    simp [hnot_stdio, hnot_empty]
  have hev : cliEvalAt (normalizePath dhBobSessPath) none (dhBobBaseFiles dhSetup) = none := by
    decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hev]

/-! ## `CliTurn` Transition Lemmas -/

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

open Classical in
private theorem after_bob_mkTurn_real {r : ProtocolSetup}
    {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "bob")
    (hno : ¬ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :
    (mkTurn aDir bDir sent false).after r c 0 out outDir =
      mkTurn aDir (scrub outDir)
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) :=
    fun ⟨_, h⟩ => hno h
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  have hba : ("bob" : String) ≠ "alice" := by decide
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqb : q = "bob"
  · subst hqb; simp [hba]
  · by_cases hqa : q = "alice" <;> simp [hqb, hqa]

/-! ## `PqFromHonest`, `mkInp`, and `runEventOf` Bridges -/

private theorem dhBundle_blob_eq :
    bundleBlob (dhBundle dhSetup) = bun0Bytes := by
  decide +kernel

private theorem dhInp0_eq_mkInp :
    dhInp0 = mkInp dhCall0 (dhAliceBaseFiles dhSetup) := by
  simp [dhInp0, mkInp, dhCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem dhInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    dhInp1 files0 = mkInp dhCall1 (scrubList files0) := by
  simp [dhInp1, mkInp, dhCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem dhInp2_eq_mkInp :
    dhInp2 = mkInp dhCall2 (dhBobBaseFiles dhSetup) := by
  simp [dhInp2, mkInp, dhCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem dhInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    dhInp3 files2 = mkInp dhCall3 (scrubList files2) := by
  simp [dhInp3, mkInp, dhCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem dhInp4_eq_mkInp (files1 : List (String × HwBytes)) :
    dhInp4 files1 = mkInp dhCall4 (scrubList files1) := by
  simp [dhInp4, mkInp, dhCall4, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem dhC2_head_ne_whisper : dhC2Msg.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem dhC2_pqFromHonest :
    ∀ q, parsePreKeyWire dhC2Msg = some q →
      PqFromHonest (sentBody dhC1Out).toList q.message := by
  intro q hq m hm
  have hsb : sentBody dhC1Out = some q.message := by
    change sentBody out1Bytes = some q.message
    change parsePreKeyWire out1Bytes = some q at hq
    cases hout : out1Bytes with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne : t ≠ wireWhisperTag := by
        have h := dhC2_head_ne_whisper
        change out1Bytes.head? ≠ some wireWhisperTag at h
        rw [hout] at h
        intro he; exact h (congrArg some he)
      unfold sentBody
      simp only [hne, ↓reduceIte]
      change (parsePreKeyWire (t :: body)).map (·.message) = some q.message
      rw [← hout, hq]
      rfl
  refine ⟨q.message, ?_, m, hm, rfl⟩
  rw [hsb]
  exact List.mem_singleton_self q.message

private theorem dhC4_pqFromHonest :
    PqFromHonest ((sentBody dhC1Out).toList ++ (sentBody dhC3Out).toList) body3Bytes := by
  intro m hm
  have hsb3 : sentBody dhC3Out = some body3Bytes := by
    change sentBody out3Bytes = some body3Bytes
    rw [out3_split_eq]
    rfl
  refine ⟨body3Bytes, ?_, m, hm, rfl⟩
  apply List.mem_append_right
  rw [hsb3]
  exact List.mem_singleton_self body3Bytes

/-! ## Top-Level Direct-ELF Real-Primitive 5-Call `ImplHalf` Theorem -/

/-- Direct-ELF real-primitive `ImplHalf` for `DhRatchetNoSendStepCli` from five concrete CLI runs
with zero `RealHooksAgreeOnInput` guards. -/
theorem impl_half_real_of_five_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs dhInp0 = some (dhOut0 files0))
    (hRun1 : cliRunElf H addrs (dhInp1 files0) = some (dhOut1 files1))
    (hRun2 : cliRunElf H addrs dhInp2 = some (dhOut2 files2))
    (hRun3 : cliRunElf H addrs (dhInp3 files2) = some (dhOut3 files3))
    (hRun4 : cliRunElf H addrs (dhInp4 files1) = some (dhOut4 files4)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned
        Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  have hPlaus : dhSetup.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable dhSetup := realPubKeysMatchTable_dh
  let r := compRecordsReal interp dhSetup
  have hSec345 :
      secretBytes r 3 = fillFresh 11 64 ∧
      secretBytes r 4 = fillFresh 16 64 ∧
      secretBytes r 5 = fillFresh 17 64 := by
    have hR := compRecordsReal_randomsAt interp dhSetup
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [r]; rw [secretBytes, hR];
       simp [compRecordsReal, PQXDHSpqrSetup.fresh, show dhSetup.withOpk = false from rfl])
  have hFits : CliSetupMatchesRealPinned dhSetup (interp, realCliHooks) r :=
    ⟨cliSetupMatchesReal_of_plausible dhSetup hPlaus hc hReal, hSec345, rfl, rfl⟩
  have hwf := compRecordsReal_wf_of_plausible interp dhSetup hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← dhEvents_eq]
    have hHonBun : HonestBundleDir interp r (dhBundle dhSetup) := by
      rw [← realBundle_eq_dhBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = dhAliceBaseFiles dhSetup :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_dhAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r =
        dhBobBaseFiles dhSetup :=
      (bobFiles_real_eq hPlaus hReal rfl rfl rfl).trans (realBobBaseFiles_eq_dhBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ dhAliceBaseFiles dhSetup, CliFilePath x.1 := by
      rw [← hAliceEq]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ dhBobBaseFiles dhSetup, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (dhAliceBaseFiles dhSetup)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths
        (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (dhBobBaseFiles dhSetup)) := by
      rw [← hBobEq]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf rfl x h2
    have hInitTurn :
        CliTurn.init (initDirs interp r) =
          mkTurn (filesOf (dhAliceBaseFiles dhSetup)) (filesOf (dhBobBaseFiles dhSetup)) [] false := by
      dsimp only [r]
      rw [initTurn_real_eq_mkTurn hPlaus hReal rfl rfl rfl,
        realAliceBaseFiles_eq_dhAliceBaseFiles hPub,
        realBobBaseFiles_eq_dhBobBaseFiles hPub]
    let t0 := mkTurn (filesOf (dhAliceBaseFiles dhSetup)) (filesOf (dhBobBaseFiles dhSetup)) [] false
    rw [hInitTurn]
    -- Call 0: alice init
    have hVal0 : ValidCall interp r t0 dhCall0 := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← hInitTurn]
        exact initDirs_alice_no_session interp r
      have hc0Len : dhC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, dhCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor dhCall0 (t0.dirs "alice") dhInp0 := by
      rw [dhInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths dhCall0 (dhAliceBaseFiles dhSetup) hAliceFp
        (bundleFiles_cliFilePath (dhBundle dhSetup))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change dhC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf dhCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput dhCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, dhBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (dhBobBaseFiles dhSetup)) [] false
    have hAfter0 : t0.after r dhCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
      rfl
    -- Call 1: alice send
    have hVal1 : ValidCall interp r t1 dhCall1 := by
      have hc1Len : dhC1Coins.length = 64 := by decide +kernel
      have hptLen : dhC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, dhCall1, t1]
      exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by dsimp [mkTurn]; decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (dhBobBaseFiles dhSetup)) [] false⟩
    have hInp1 : InputsFor dhCall1 (t1.dirs "alice") (dhInp1 files0) := by
      rw [dhInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths dhCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (validCall0Files_scrub_len hValid0) (fun _ h => nomatch h)
        (by change dhC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf dhCall1 (some (0, dhC1Out)) = ev1 := by
      unfold runEventOf runInput dhCall1 ev1
      rw [pt1Raw_eq, coins1Raw_eq, out1Raw_eq]
      rfl
    let t2 := mkTurn (filesOf (scrubList files1)) (filesOf (dhBobBaseFiles dhSetup))
      (sentBody dhC1Out).toList false
    have hAfter1 : t1.after r dhCall1 0 dhC1Out (filesOf files1) = t2 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall1Files_cliFilePath hValid1)]
      rfl
    -- Call 2: bob recv prekey
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 dhCall2 := by
      have hc2Len : dhC2Coins.length = 32 := by decide +kernel
      have hStdin2 : checkRecvStdinBounded dhC2Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, dhCall2, t2]
      exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl dhC2_head_ne_whisper, dhC2_pqFromHonest⟩⟩
    have hInp2 : InputsFor dhCall2 (t2.dirs "bob") dhInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [dhInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths dhCall2 (dhBobBaseFiles dhSetup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change dhC2Coins.length < 2 ^ 31; decide +kernel)
    have hEv2 : runEventOf dhCall2 (some (0, dhC2Out)) = ev2 := by
      unfold runEventOf runInput dhCall2 ev2
      rw [out1Raw_eq, coins2Raw_eq, pt1Raw_eq]
      rfl
    have hNoMatch2 : ¬ PreKeyNoMatch r t2 dhCall2 := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      have hnone := bobBaseFiles_no_session (r := r) rfl (filesOf (scrubList files1))
        (sentBody dhC1Out).toList false
      nomatch (hnone.symm.trans hrec)
    let t3 := mkTurn (filesOf (scrubList files1)) (filesOf (scrubList files2))
      (sentBody dhC1Out).toList false
    have hAfter2 : t2.after r dhCall2 0 dhC2Out (filesOf files2) = t3 := by
      rw [after_bob_mkTurn_real rfl hNoMatch2,
        scrub_filesOf_eq_filesOf_scrubList (validCall2Files_cliFilePath hValid2)]
      simp [t3, dhCall2]
    -- Call 3: bob send
    have hVal3 : ValidCall interp r t3 dhCall3 := by
      have hc3Len : dhC3Coins.length = 64 := by decide +kernel
      have hpt3Len : dhC3Pt.length < 2 ^ 32 := by decide +kernel
      have hsentLen : (sentBody dhC1Out).toList.length < 2 ^ 32 - 1 := by
        cases sentBody dhC1Out <;> simp
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, dhCall3, t3]
      exact ⟨hc3Len, hpt3Len, by simpa [mkTurn, hba] using validCall2Files_scrub_bounded hValid2,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl, hsentLen,
        validCall2Files_bob_records_ne_none hValid2 rfl (filesOf (scrubList files1))
          (sentBody dhC1Out).toList false⟩
    have hInp3 : InputsFor dhCall3 (t3.dirs "bob") (dhInp3 files2) := by
      dsimp only [t3, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [dhInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths dhCall3 (scrubList files2)
        (validCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (validCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
        (by change dhC3Coins.length < 2 ^ 31; decide +kernel)
    have hEv3 : runEventOf dhCall3 (some (0, dhC3Out)) = ev3 := by
      unfold runEventOf runInput dhCall3 ev3
      rw [pt3Raw_eq, coins3Raw_eq, out3Raw_eq]
      rfl
    have hNoMatch3 : ¬ PreKeyNoMatch r t3 dhCall3 := by
      rintro ⟨_, ⟨_, hc3⟩, _⟩
      nomatch hc3
    let t4 := mkTurn (filesOf (scrubList files1)) (scrub (filesOf files3))
      ((sentBody dhC1Out).toList ++ (sentBody dhC3Out).toList) false
    have hAfter3 : t3.after r dhCall3 0 dhC3Out (filesOf files3) = t4 := by
      rw [after_bob_mkTurn_real rfl hNoMatch3]
      rfl
    -- Call 4: alice recv whisper
    have hVal4 : ValidCall interp r t4 dhCall4 := by
      have hc4Len : dhC4Coins.length = 32 := by decide +kernel
      have hStdin4 : checkRecvStdinBounded dhC4Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, dhCall4, t4]
      exact ⟨hc4Len, stdinBounded_recv_of_check hStdin4,
        by simpa [mkTurn] using validCall1Files_scrub_bounded hValid1, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl,
        Or.inl ⟨validCall1Files_alice_records_ne_none hValid1 rfl (scrub (filesOf files3))
          ((sentBody dhC1Out).toList ++ (sentBody dhC3Out).toList) false,
          body3Bytes, out3_split_eq, dhC4_pqFromHonest⟩⟩
    have hInp4 : InputsFor dhCall4 (t4.dirs "alice") (dhInp4 files1) := by
      dsimp only [t4, mkTurn]
      simp only [↓reduceIte]
      rw [dhInp4_eq_mkInp]
      exact inputsFor_of_cliFilePaths dhCall4 (scrubList files1)
        (validCall1Files_scrub_cliFilePath hValid1) (fun _ h => nomatch h)
        (validCall1Files_scrub_len hValid1) (fun _ h => nomatch h)
        (by change dhC4Coins.length < 2 ^ 31; decide +kernel)
    have hEv4 : runEventOf dhCall4 (some (0, dhC4Out)) = ev4 := by
      unfold runEventOf runInput dhCall4 ev4
      rw [out3Raw_eq, coins4Raw_eq, pt3Raw_eq]
      rfl
    -- Assemble the 5-step CliTraces derivation on elfRel
    unfold dhEvents
    rw [← hEv0, ← hEv1, ← hEv2, ← hEv3, ← hEv4]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    rw [hAfter2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 ?_
    rw [hAfter3]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal4 hInp4 hRun4 ?_
    exact CliTraces.done _
  · rw [← dhEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.ImplTrace
