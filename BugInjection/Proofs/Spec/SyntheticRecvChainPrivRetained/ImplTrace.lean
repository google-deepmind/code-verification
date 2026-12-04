/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import Symbolic.Specifications.Concrete.SessionRecord
public import Symbolic.Specifications.Concrete.SessionRecordDecidable
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.TraceEvents -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519

/-!
# Real-Primitive Direct-ELF 6-Call CLI Implementation Trace Builder for `RecvChainPrivRetainedCli`

Reduces `(cliCompShapeReal addrs).ImplHalf (CliSetupMatchesReal rcprSetup)` on any
`H : Arm64.Process.ElfImage` to six `cliRunElf H addrs` call outcomes (`rcprInp0`,
`rcprInp1 files0`, `rcprInp2`, `rcprInp3 files2`, `rcprInp4 files1`, `rcprInp5 files3` →
`rcprOut0..5`) validated by `ValidCall0Files..ValidCall4Files`, with zero `RealHooksAgreeOnInput`
guards:

- Call 0: `alice init` bundle → `files0`
- Call 1: `alice send` (`"m0"`) using `scrub(files0)` → `files1`, prekey msg `out1Bytes`
- Call 2: `bob recv` (fresh Bob state) on `out1Bytes` → `files2`, `"m0"`
- Call 3: `bob send` (`"m1"`) using `scrub(files2)` → `files3`, whisper `out3Bytes`
- Call 4: `alice recv` (using `scrub(files1)`) on `out3Bytes` → `files4`, `"m1"` (mutant retains
  Alice's rotated-out `dhs_A0` private key `rcprLeakKey1` in
  `receiverChains[1].senderRatchetKeyPrivate`, alongside `rcprSpqrState1` in `pqRatchetState`)
- Leaks before Call 5 (at `t5`): `[.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1)]`
  discharged via `ValidCall4Files` (`rec4 == recordBytes (decodeRecordRaw rec4)`)
- Call 5: `bob recv` empty stdin with 32 zero coins using `scrub(files3)` → `files5`, exit `1`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ImplTrace

open Arm64 (normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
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
open DY.Libsignal.Rust (recordBytes)
open DY.Libsignal.Rust.DecodeRecord (decodeRecordRaw)
open DY.Libsignal.Composed.Refinement (
  PqFromHonest ProtocolSetup ProtocolSetupWF clamp ecKey kyberKey parsePreKeyWire secretBytes
  sentBody
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
  InputsFor LeaksFrom PreKeyNoMatch RealPrimsMatch StdinBounded ValidCall aliceUuid bobPreKeyFiles
  bobUuid bundleBlob commonFiles initDirs peerNameOf peerOf realCliHooks runEventOf runInput scrub
  sessionPathOf
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  aliceSessPath checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn
  scrubList scrub_filesOf_eq_filesOf_scrubList sessionFile_bobUuid_eq stdinBounded_recv_of_check
  textBytesFast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (x25519Fast x25519Fast_eq)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (
  after_alice_mkTurn_real bobFiles_real_eq cliSetupMatchesReal_of_plausible
  commonFiles_alice_real_eq compRecordsReal compRecordsReal_randomsAt
  compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_mkTurn
  realAliceBaseFiles realBobBaseFiles realBundle
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (
  CliSetupMatchesRealPinned rcprLeakKey1 rcprLookupPub rcprSpqrState1 rcprStopEv rcprTrace
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.TraceEvents (
  body3Bytes bun0Bytes bun0Raw_eq coins0Bytes coins0Raw_eq coins1Bytes coins1Raw_eq coins2Bytes
  coins2Raw_eq coins3Bytes coins3Raw_eq coins4Bytes coins4Raw_eq ev0 ev1 ev2 ev3 ev4 leakKey1Bytes
  out0Raw_eq out1Bytes out1Raw_eq out3Bytes out3Raw_eq out3_split_eq pt1Bytes pt1Raw_eq pt3Bytes
  pt3Raw_eq rcprEvents rcprEvents_eq rcprLeakKey1_eq
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath cliEvalAt
  cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
  commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
  honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest initDirs_alice_no_session
  inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## Concrete Constants, Directories, and Call Definitions -/

@[expose] def rcprSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli.setup

/-- Session path of Bob's peer (Alice) inside Bob's CLI directory. -/
@[expose] def bobSessPath : String :=
  "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

@[expose] def rcprC0Coins : HwBytes := coins0Bytes
@[expose] def rcprC1Pt : HwBytes := pt1Bytes
@[expose] def rcprC1Coins : HwBytes := coins1Bytes
@[expose] def rcprC1Out : HwBytes := out1Bytes
@[expose] def rcprC2Msg : HwBytes := out1Bytes
@[expose] def rcprC2Coins : HwBytes := coins2Bytes
@[expose] def rcprC2Out : HwBytes := pt1Bytes
@[expose] def rcprC3Pt : HwBytes := pt3Bytes
@[expose] def rcprC3Coins : HwBytes := coins3Bytes
@[expose] def rcprC3Out : HwBytes := out3Bytes
@[expose] def rcprC4Msg : HwBytes := out3Bytes
@[expose] def rcprC4Coins : HwBytes := coins4Bytes
@[expose] def rcprC4Out : HwBytes := pt3Bytes
@[expose] def rcprC5Coins : HwBytes := List.replicate 32 0#8

@[expose] def rcprBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (rcprLookupPub (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (rcprLookupPub (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

@[expose] def rcprAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (rcprLookupPub (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, le32 w.regIdA),
   (identityFile bobUuid, ecKey (rcprLookupPub (clamp w.bobId)))]

@[expose] def rcprBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (rcprLookupPub (clamp w.bobId)), w.bobId⟩),
   (registrationIdFile, le32 w.regIdB),
   (identityFile aliceUuid, ecKey (rcprLookupPub (clamp w.aliceId))),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨w.spkId, ecKey (rcprLookupPub (clamp w.spk)), w.spk, w.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨w.kpkId, kyberKey w.kyberPk, kyberKey (w.kyberSec.drop 1), w.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

@[expose] def rcprCall0 : CliCall where
  party := "alice"
  cmd := .init ⟨bobUuid, 1⟩ bundleDir
  bundle := (rcprBundle rcprSetup).files bundleDir
  stdin := []
  coins := rcprC0Coins

@[expose] def rcprCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := rcprC1Pt
  coins := rcprC1Coins

@[expose] def rcprCall2 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := rcprC2Msg
  coins := rcprC2Coins

@[expose] def rcprCall3 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := rcprC3Pt
  coins := rcprC3Coins

@[expose] def rcprCall4 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := rcprC4Msg
  coins := rcprC4Coins

@[expose] def rcprCall5 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := []
  coins := rcprC5Coins

@[expose] def rcprInp0 : Inputs where
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
  dirs := partyDirs ++ [bundleDir]
  files := rcprAliceBaseFiles rcprSetup ++ rcprCall0.extra
  stdin := []

@[expose] def rcprInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ rcprCall1.extra
  stdin := rcprC1Pt

@[expose] def rcprInp2 : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := rcprBobBaseFiles rcprSetup ++ rcprCall2.extra
  stdin := rcprC2Msg

@[expose] def rcprInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ rcprCall3.extra
  stdin := rcprC3Pt

@[expose] def rcprInp4 (files1 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files1 ++ rcprCall4.extra
  stdin := rcprC4Msg

@[expose] def rcprInp5 (files3 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files3 ++ rcprCall5.extra
  stdin := []

@[expose] def rcprOut0 (files0 : List (String × HwBytes)) : Outcome := .exited 0 [] (filesOf files0)
@[expose] def rcprOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 rcprC1Out (filesOf files1)
@[expose] def rcprOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 rcprC2Out (filesOf files2)
@[expose] def rcprOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 rcprC3Out (filesOf files3)
@[expose] def rcprOut4 (files4 : List (String × HwBytes)) : Outcome := .exited 0 rcprC4Out (filesOf files4)
@[expose] def rcprOut5 (files5 : List (String × HwBytes)) : Outcome := .exited 1 [] (filesOf files5)

/-! ## Decidable Post-Call File Snapshot Checks -/

/-- Validates Alice's Call 0 output files (`files0`): valid paths, bounded after scrubbing, and a
non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
   | some rec_ => !rec_.isEmpty
   | none => false)

/-- Validates Alice's Call 1 output files (`files1`): valid paths, bounded after scrubbing, and a
non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall1Files (files1 : List (String × HwBytes)) : Bool :=
  files1.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files1).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
   | some rec_ => !rec_.isEmpty
   | none => false)

/-- Validates Bob's Call 2 output files (`files2`): valid paths, bounded after scrubbing, and a
non-empty session record at `bobSessPath`. -/
@[expose] def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
   | some rec_ => !rec_.isEmpty
   | none => false)

/-- Validates Bob's Call 3 output files (`files3`): valid paths, bounded after scrubbing, and a
non-empty session record at `bobSessPath`. -/
@[expose] def ValidCall3Files (files3 : List (String × HwBytes)) : Bool :=
  files3.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files3).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath bobSessPath) none (scrubList files3) with
   | some rec_ => !rec_.isEmpty
   | none => false)

/-- Validates Alice's mutated Call 4 output files (`files4`): valid paths, canonical `recordBytes`
decoding of `aliceSessPath`, containing both `leakKey1Bytes` (`rcprLeakKey1`, 3rd disjunct of
`KeyInRecord` via `receiverChains[*].senderRatchetKeyPrivate`) and `rcprSpqrState1` (4th disjunct
of `KeyInRecord` via `pqRatchetState`). -/
@[expose] def ValidCall4Files (files4 : List (String × HwBytes)) : Bool :=
  files4.all (fun f => decide (CliFilePath f.1)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files4) with
   | some rec_ =>
     let rr := decodeRecordRaw rec_
     !rec_.isEmpty &&
     (rec_ == recordBytes rr) &&
     rr.current.receiverChains.any (fun rc =>
       !rc.senderRatchetKeyPrivate.isEmpty && (leakKey1Bytes == rc.senderRatchetKeyPrivate)) &&
     (rcprSpqrState1 == rr.current.pqRatchetState)
   | none => false)

/-! ## Real-Primitive Public Key & Initial Directory Bridges -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem sessionFile_aliceUuid_eq : sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, aliceUuid, bobSessPath,
    nat_repr_one]

private theorem x25519Pubkey_eq_rcprLookupPub {s : HwBytes}
    (h : x25519Fast s CryptoGames.RFC7748.x25519Basepoint = rcprLookupPub s) :
    CryptoGames.RFC7748.x25519Pubkey s = rcprLookupPub s := by
  unfold CryptoGames.RFC7748.x25519Pubkey
  rw [← x25519Fast_eq]
  exact h

private theorem rcprSetup_plausible : rcprSetup.Plausible := by
  decide +kernel

private theorem rcprPub_aliceId :
    CryptoGames.RFC7748.x25519Pubkey (clamp rcprSetup.aliceId) =
      rcprLookupPub (clamp rcprSetup.aliceId) :=
  x25519Pubkey_eq_rcprLookupPub (by decide +kernel)

private theorem rcprPub_bobId :
    CryptoGames.RFC7748.x25519Pubkey (clamp rcprSetup.bobId) =
      rcprLookupPub (clamp rcprSetup.bobId) :=
  x25519Pubkey_eq_rcprLookupPub (by decide +kernel)

private theorem rcprPub_spk :
    CryptoGames.RFC7748.x25519Pubkey (clamp rcprSetup.spk) =
      rcprLookupPub (clamp rcprSetup.spk) :=
  x25519Pubkey_eq_rcprLookupPub (by decide +kernel)

private theorem realBundle_eq_rcprBundle :
    realBundle rcprSetup = rcprBundle rcprSetup := by
  unfold realBundle rcprBundle
  rw [rcprPub_bobId, rcprPub_spk]

private theorem realAliceBaseFiles_eq_rcprAliceBaseFiles :
    realAliceBaseFiles rcprSetup = rcprAliceBaseFiles rcprSetup := by
  unfold realAliceBaseFiles rcprAliceBaseFiles
  rw [rcprPub_aliceId, rcprPub_bobId]

private theorem realBobBaseFiles_eq_rcprBobBaseFiles :
    realBobBaseFiles rcprSetup = rcprBobBaseFiles rcprSetup := by
  unfold realBobBaseFiles rcprBobBaseFiles
  rw [rcprPub_aliceId, rcprPub_bobId, rcprPub_spk]

private theorem initTurn_real_eq_rcprMkTurn {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    CliTurn.init (initDirs interp (compRecordsReal interp rcprSetup)) =
      mkTurn (filesOf (rcprAliceBaseFiles rcprSetup))
        (filesOf (rcprBobBaseFiles rcprSetup)) [] false := by
  rw [initTurn_real_eq_mkTurn rcprSetup_plausible hReal rfl rfl rfl,
    realAliceBaseFiles_eq_rcprAliceBaseFiles, realBobBaseFiles_eq_rcprBobBaseFiles]

/-! ## `ValidCall{0..4}Files` Unpackers & Turn-State Lemmas -/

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
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files2) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (scrubList files2) := by
    rw [cliFilesOf_eq_evalAt (validCall2Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidCall2Files at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

private theorem validCall3Files_cliFilePath {files3 : List (String × HwBytes)}
    (h : ValidCall3Files files3 = true) : ∀ x ∈ files3, CliFilePath x.1 := by
  unfold ValidCall3Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validCall3Files_scrub_cliFilePath {files3 : List (String × HwBytes)}
    (h : ValidCall3Files files3 = true) : ∀ x ∈ scrubList files3, CliFilePath x.1 :=
  fun x hx => validCall3Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall3Files_scrub_len {files3 : List (String × HwBytes)}
    (h : ValidCall3Files files3 = true) : ∀ x ∈ scrubList files3, x.2.length < 2 ^ 31 := by
  unfold ValidCall3Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validCall3Files_scrub_bounded {files3 : List (String × HwBytes)}
    (h : ValidCall3Files files3 = true) : FilesBounded (filesOf (scrubList files3)) :=
  filesBounded_of_cliFilePaths (validCall3Files_scrub_cliFilePath h) (validCall3Files_scrub_len h)

private theorem validCall4Files_cliFilePath {files4 : List (String × HwBytes)}
    (h : ValidCall4Files files4 = true) : ∀ x ∈ files4, CliFilePath x.1 := by
  unfold ValidCall4Files at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1 x hx)

private theorem validCall4Files_scrub_cliFilePath {files4 : List (String × HwBytes)}
    (h : ValidCall4Files files4 = true) : ∀ x ∈ scrubList files4, CliFilePath x.1 :=
  fun x hx => validCall4Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validCall4Files_leaksFrom {files4 : List (String × HwBytes)}
    (h : ValidCall4Files files4 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    LeaksFrom r (mkTurn (filesOf (scrubList files4)) bDir sent bobOff)
      [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1)] := by
  have hsp : sessionPathOf r "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files4) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files4) := by
    rw [cliFilesOf_eq_evalAt (validCall4Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  have hval := h
  unfold ValidCall4Files at hval
  simp only [Bool.and_eq_true] at hval
  have hrec := hval.2
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files4) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true] at hrec
    obtain ⟨⟨⟨hne, hcanon⟩, hany⟩, hspqr⟩ := hrec
    have hne' : rec_ ≠ [] := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
      exact hne
    have hcanon' : rec_ = recordBytes (decodeRecordRaw rec_) := beq_iff_eq.mp hcanon
    have hspqr' : rcprSpqrState1 = (decodeRecordRaw rec_).current.pqRatchetState := beq_iff_eq.mp hspqr
    obtain ⟨rc, hrc_mem, hrc_ok⟩ := List.any_eq_true.mp hany
    obtain ⟨hrc_ne, hrc_eq⟩ := (Bool.and_eq_true _ _).mp hrc_ok
    have hrc_ne' : rc.senderRatchetKeyPrivate ≠ [] := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrc_ne
      exact hrc_ne
    have hrc_eq' : rcprLeakKey1 = rc.senderRatchetKeyPrivate :=
      rcprLeakKey1_eq.trans (beq_iff_eq.mp hrc_eq)
    have hrecord_eq :
        (mkTurn (filesOf (scrubList files4)) bDir sent bobOff).records
          r "alice" = some (recordBytes (decodeRecordRaw rec_)) := by
      unfold CliTurn.records mkTurn
      simp only [↓reduceIte, hsp, hf, hev]
      split
      · exact absurd ‹_› hne'
      · exact congrArg some hcanon'
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨"alice", rcprLeakKey1, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq, ?_⟩), rfl⟩
      exact Or.inr (Or.inr (Or.inl ⟨rc, hrc_mem, Or.inl ⟨hrc_ne', hrc_eq'⟩⟩))
    · refine ⟨"alice", rcprSpqrState1, Or.inr (Or.inr ⟨decodeRecordRaw rec_, hrecord_eq, ?_⟩), rfl⟩
      exact Or.inr (Or.inr (Or.inr hspqr'))

private theorem bobBaseFiles_no_session {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (rcprBobBaseFiles rcprSetup)) sent bobOff).records r "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hfp : ∀ x ∈ rcprBobBaseFiles rcprSetup, CliFilePath x.1 := by
    have hall : ((rcprBobBaseFiles rcprSetup).all fun f => decide (CliFilePath f.1)) = true := by
      decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (rcprBobBaseFiles rcprSetup) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (rcprBobBaseFiles rcprSetup) := by
    rw [cliFilesOf_eq_evalAt hfp]
    simp [hnot_stdio, hnot_empty]
  have hev : cliEvalAt (normalizePath bobSessPath) none (rcprBobBaseFiles rcprSetup) = none := by
    decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hev]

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

private theorem rcprBundle_blob_eq :
    bundleBlob (rcprBundle rcprSetup) = bun0Bytes := by
  decide +kernel

private theorem rcprInp0_eq_mkInp :
    rcprInp0 = mkInp rcprCall0 (rcprAliceBaseFiles rcprSetup) := by
  simp [rcprInp0, mkInp, rcprCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem rcprInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    rcprInp1 files0 = mkInp rcprCall1 (scrubList files0) := by
  simp [rcprInp1, mkInp, rcprCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem rcprInp2_eq_mkInp :
    rcprInp2 = mkInp rcprCall2 (rcprBobBaseFiles rcprSetup) := by
  simp [rcprInp2, mkInp, rcprCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem rcprInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    rcprInp3 files2 = mkInp rcprCall3 (scrubList files2) := by
  simp [rcprInp3, mkInp, rcprCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem rcprInp4_eq_mkInp (files1 : List (String × HwBytes)) :
    rcprInp4 files1 = mkInp rcprCall4 (scrubList files1) := by
  simp [rcprInp4, mkInp, rcprCall4, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem rcprInp5_eq_mkInp (files3 : List (String × HwBytes)) :
    rcprInp5 files3 = mkInp rcprCall5 (scrubList files3) := by
  simp [rcprInp5, mkInp, rcprCall5, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem rcprC2_head_ne_whisper : rcprC2Msg.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem rcprC2_pqFromHonest :
    ∀ q, parsePreKeyWire rcprC2Msg = some q →
      PqFromHonest (sentBody rcprC1Out).toList q.message := by
  intro q hq m hm
  have hsb : sentBody rcprC1Out = some q.message := by
    change sentBody out1Bytes = some q.message
    change parsePreKeyWire out1Bytes = some q at hq
    cases hout : out1Bytes with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne : t ≠ wireWhisperTag := by
        have h := rcprC2_head_ne_whisper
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

private theorem rcprC4_pqFromHonest :
    PqFromHonest ((sentBody rcprC1Out).toList ++ (sentBody rcprC3Out).toList) body3Bytes := by
  intro m hm
  have hsb3 : sentBody rcprC3Out = some body3Bytes := by
    change sentBody out3Bytes = some body3Bytes
    rw [out3_split_eq]
    rfl
  refine ⟨body3Bytes, ?_, m, hm, rfl⟩
  apply List.mem_append_right
  rw [hsb3]
  exact List.mem_singleton_self body3Bytes

/-! ## Top-Level Real-Primitive Direct-ELF 6-Call `ImplHalf` Theorem -/

/-- Real-primitive direct-ELF `ImplHalf` for `RecvChainPrivRetainedCli` (`rcprTrace`: 6 calls + 2
Alice leaks) from six concrete CLI runs, with zero `RealHooksAgreeOnInput` guards. -/
theorem impl_half_real_of_six_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hValid3 : ValidCall3Files files3 = true)
    (hValid4 : ValidCall4Files files4 = true)
    (hRun0 : cliRunElf H addrs rcprInp0 = some (rcprOut0 files0))
    (hRun1 : cliRunElf H addrs (rcprInp1 files0) = some (rcprOut1 files1))
    (hRun2 : cliRunElf H addrs rcprInp2 = some (rcprOut2 files2))
    (hRun3 : cliRunElf H addrs (rcprInp3 files2) = some (rcprOut3 files3))
    (hRun4 : cliRunElf H addrs (rcprInp4 files1) = some (rcprOut4 files4))
    (hRun5 : cliRunElf H addrs (rcprInp5 files3) = some (rcprOut5 files5)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned rcprSetup)
      H rcprTrace := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp rcprSetup
  have hFitsBase := cliSetupMatchesReal_of_plausible rcprSetup rcprSetup_plausible hc hReal
  have hR := compRecordsReal_randomsAt interp rcprSetup
  have hs3 : secretBytes r 3 = fillFresh 11 64 := by
    dsimp only [r]; rw [secretBytes, hR]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, rcprSetup]
  have hs4 : secretBytes r 4 = fillFresh 16 64 := by
    dsimp only [r]; rw [secretBytes, hR]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, rcprSetup]
  have hs5 : secretBytes r 5 = fillFresh 17 64 := by
    dsimp only [r]; rw [secretBytes, hR]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, rcprSetup]
  have hFits : CliSetupMatchesRealPinned rcprSetup (interp, realCliHooks) r :=
    ⟨hFitsBase, ⟨hs3, hs4, hs5⟩, rfl, rfl⟩
  have hwf : ProtocolSetupWF r := compRecordsReal_wf_of_plausible interp rcprSetup rcprSetup_plausible
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← rcprEvents_eq]
    have hHonBun : HonestBundleDir interp r (rcprBundle rcprSetup) := by
      rw [← realBundle_eq_rcprBundle, ← honestPublicBundle_real_eq rcprSetup_plausible hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = rcprAliceBaseFiles rcprSetup :=
      (commonFiles_alice_real_eq rcprSetup_plausible hReal).trans realAliceBaseFiles_eq_rcprAliceBaseFiles
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = rcprBobBaseFiles rcprSetup :=
      (bobFiles_real_eq rcprSetup_plausible hReal rfl rfl rfl).trans realBobBaseFiles_eq_rcprBobBaseFiles
    have hAliceFp : ∀ x ∈ rcprAliceBaseFiles rcprSetup, CliFilePath x.1 := by
      rw [← hAliceEq]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ rcprBobBaseFiles rcprSetup, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (rcprAliceBaseFiles rcprSetup)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths
        (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (rcprBobBaseFiles rcprSetup)) := by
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
    let t0 := mkTurn (filesOf (rcprAliceBaseFiles rcprSetup)) (filesOf (rcprBobBaseFiles rcprSetup)) [] false
    rw [initTurn_real_eq_rcprMkTurn hReal]
    -- Call 0: alice init
    have hVal0 : ValidCall interp r t0 rcprCall0 := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_rcprMkTurn hReal]
        exact initDirs_alice_no_session interp r
      have hc0Len : rcprC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, rcprCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor rcprCall0 (t0.dirs "alice") rcprInp0 := by
      rw [rcprInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall0 (rcprAliceBaseFiles rcprSetup) hAliceFp
        (bundleFiles_cliFilePath (rcprBundle rcprSetup))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change rcprC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf rcprCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput rcprCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, rcprBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (rcprBobBaseFiles rcprSetup)) [] false
    have hAfter0 : t0.after r rcprCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
      rfl
    -- Call 1: alice send
    have hVal1 : ValidCall interp r t1 rcprCall1 := by
      have hc1Len : rcprC1Coins.length = 64 := by decide +kernel
      have hptLen : rcprC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, rcprCall1, t1]
      exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by dsimp [mkTurn]; decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (rcprBobBaseFiles rcprSetup)) [] false⟩
    have hInp1 : InputsFor rcprCall1 (t1.dirs "alice") (rcprInp1 files0) := by
      rw [rcprInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (validCall0Files_scrub_len hValid0) (fun _ h => nomatch h)
        (by change rcprC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf rcprCall1 (some (0, rcprC1Out)) = ev1 := by
      unfold runEventOf runInput rcprCall1 ev1
      rw [pt1Raw_eq, coins1Raw_eq, out1Raw_eq]
      rfl
    let t2 := mkTurn (filesOf (scrubList files1)) (filesOf (rcprBobBaseFiles rcprSetup))
      (sentBody rcprC1Out).toList false
    have hAfter1 : t1.after r rcprCall1 0 rcprC1Out (filesOf files1) = t2 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall1Files_cliFilePath hValid1)]
      rfl
    -- Call 2: bob recv prekey
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 rcprCall2 := by
      have hc2Len : rcprC2Coins.length = 32 := by decide +kernel
      have hStdin2 : checkRecvStdinBounded rcprC2Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, rcprCall2, t2]
      exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl rcprC2_head_ne_whisper, rcprC2_pqFromHonest⟩⟩
    have hInp2 : InputsFor rcprCall2 (t2.dirs "bob") rcprInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [rcprInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall2 (rcprBobBaseFiles rcprSetup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change rcprC2Coins.length < 2 ^ 31; decide +kernel)
    have hEv2 : runEventOf rcprCall2 (some (0, rcprC2Out)) = ev2 := by
      unfold runEventOf runInput rcprCall2 ev2
      rw [out1Raw_eq, coins2Raw_eq, pt1Raw_eq]
      rfl
    have hNoMatch2 : ¬ PreKeyNoMatch r t2 rcprCall2 := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      have hnone := bobBaseFiles_no_session (r := r) rfl (filesOf (scrubList files1))
        (sentBody rcprC1Out).toList false
      nomatch (hnone.symm.trans hrec)
    let t3 := mkTurn (filesOf (scrubList files1)) (filesOf (scrubList files2))
      (sentBody rcprC1Out).toList false
    have hAfter2 : t2.after r rcprCall2 0 rcprC2Out (filesOf files2) = t3 := by
      rw [after_bob_mkTurn_real rfl hNoMatch2,
        scrub_filesOf_eq_filesOf_scrubList (validCall2Files_cliFilePath hValid2)]
      simp [t3, rcprCall2]
    -- Call 3: bob send
    have hVal3 : ValidCall interp r t3 rcprCall3 := by
      have hc3Len : rcprC3Coins.length = 64 := by decide +kernel
      have hpt3Len : rcprC3Pt.length < 2 ^ 32 := by decide +kernel
      have hsentLen : (sentBody rcprC1Out).toList.length < 2 ^ 32 - 1 := by
        cases sentBody rcprC1Out <;> simp
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, rcprCall3, t3]
      exact ⟨hc3Len, hpt3Len, by simpa [mkTurn, hba] using validCall2Files_scrub_bounded hValid2,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl, hsentLen,
        validCall2Files_bob_records_ne_none hValid2 rfl (filesOf (scrubList files1))
          (sentBody rcprC1Out).toList false⟩
    have hInp3 : InputsFor rcprCall3 (t3.dirs "bob") (rcprInp3 files2) := by
      dsimp only [t3, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [rcprInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall3 (scrubList files2)
        (validCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (validCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
        (by change rcprC3Coins.length < 2 ^ 31; decide +kernel)
    have hEv3 : runEventOf rcprCall3 (some (0, rcprC3Out)) = ev3 := by
      unfold runEventOf runInput rcprCall3 ev3
      rw [pt3Raw_eq, coins3Raw_eq, out3Raw_eq]
      rfl
    have hNoMatch3 : ¬ PreKeyNoMatch r t3 rcprCall3 := by
      rintro ⟨_, ⟨_, hc_cmd⟩, _⟩
      nomatch hc_cmd
    let t4 := mkTurn (filesOf (scrubList files1)) (filesOf (scrubList files3))
      ((sentBody rcprC1Out).toList ++ (sentBody rcprC3Out).toList) false
    have hAfter3 : t3.after r rcprCall3 0 rcprC3Out (filesOf files3) = t4 := by
      rw [after_bob_mkTurn_real rfl hNoMatch3,
        scrub_filesOf_eq_filesOf_scrubList (validCall3Files_cliFilePath hValid3)]
      rfl
    -- Call 4: alice recv whisper
    have hVal4 : ValidCall interp r t4 rcprCall4 := by
      have hc4Len : rcprC4Coins.length = 32 := by decide +kernel
      have hStdin4 : checkRecvStdinBounded rcprC4Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, rcprCall4, t4]
      exact ⟨hc4Len, stdinBounded_recv_of_check hStdin4,
        by simpa [mkTurn] using validCall1Files_scrub_bounded hValid1, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl,
        Or.inl ⟨validCall1Files_alice_records_ne_none hValid1 rfl (filesOf (scrubList files3))
          ((sentBody rcprC1Out).toList ++ (sentBody rcprC3Out).toList) false,
          body3Bytes, out3_split_eq, rcprC4_pqFromHonest⟩⟩
    have hInp4 : InputsFor rcprCall4 (t4.dirs "alice") (rcprInp4 files1) := by
      dsimp only [t4, mkTurn]
      simp only [↓reduceIte]
      rw [rcprInp4_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall4 (scrubList files1)
        (validCall1Files_scrub_cliFilePath hValid1) (fun _ h => nomatch h)
        (validCall1Files_scrub_len hValid1) (fun _ h => nomatch h)
        (by change rcprC4Coins.length < 2 ^ 31; decide +kernel)
    have hEv4 : runEventOf rcprCall4 (some (0, rcprC4Out)) = ev4 := by
      unfold runEventOf runInput rcprCall4 ev4
      rw [out3Raw_eq, coins4Raw_eq, pt3Raw_eq]
      rfl
    let t5 := mkTurn (filesOf (scrubList files4)) (filesOf (scrubList files3))
      ((sentBody rcprC1Out).toList ++ (sentBody rcprC3Out).toList) false
    have hAfter4 : t4.after r rcprCall4 0 rcprC4Out (filesOf files4) = t5 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall4Files_cliFilePath hValid4)]
      simp [t5, rcprCall4]
    -- Leaks at t5: [rcprLeakKey1, rcprSpqrState1]
    have hLeaks5 : LeaksFrom r t5
        [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1)] :=
      validCall4Files_leaksFrom hValid4 rfl (filesOf (scrubList files3))
        ((sentBody rcprC1Out).toList ++ (sentBody rcprC3Out).toList) false
    -- Call 5: bob recv [] (exit 1)
    have hVal5 : ValidCall interp r t5 rcprCall5 := by
      have hc5Len : rcprC5Coins.length = 32 := by decide
      have hStdin5 : checkRecvStdinBounded [] = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, rcprCall5, t5]
      exact ⟨hc5Len, stdinBounded_recv_of_check hStdin5,
        by simpa [mkTurn, hba] using validCall3Files_scrub_bounded hValid3, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl (by decide), fun q hq => by simp [parsePreKeyWire] at hq⟩⟩
    have hInp5 : InputsFor rcprCall5 (t5.dirs "bob") (rcprInp5 files3) := by
      dsimp only [t5, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [rcprInp5_eq_mkInp]
      exact inputsFor_of_cliFilePaths rcprCall5 (scrubList files3)
        (validCall3Files_scrub_cliFilePath hValid3) (fun _ h => nomatch h)
        (validCall3Files_scrub_len hValid3) (fun _ h => nomatch h)
        (by change rcprC5Coins.length < 2 ^ 31; decide)
    have hEv5 : runEventOf rcprCall5 (some (1, [])) = rcprStopEv := rfl
    -- Assemble the 6-step CliTraces derivation over elfRel (zero RealHooksAgreeOnInput guards)
    unfold rcprEvents
    rw [← hEv0, ← hEv1, ← hEv2, ← hEv3, ← hEv4, ← hEv5]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    rw [hAfter2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 ?_
    rw [hAfter3]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal4 hInp4 hRun4 ?_
    rw [hAfter4]
    refine CliTraces.step
      (leaks := [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1)])
      hLeaks5 hVal5 hInp5 hRun5 ?_
    exact CliTraces.done _
  · rw [← rcprEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ImplTrace
