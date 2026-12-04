/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CompI7003 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import Symbolic.Proofs.SpecLemmas.ElfBindingSha256
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.WIT.RealX25519Laws
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness

/-!
# Direct-ELF 5-Call Real-Primitive CLI Implementation Trace Builder for `SignalMsgCanonicalMacCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesReal SignalMsgCanonicalMacCli.setup` on any `H : Arm64.Process.ElfImage` to five
`cliRunElf H addrs` call outcomes (`smInp0`, `smInp1 files0`, `smInp2`, `smInp3 files2`,
`smInp4 files1` → `smOut0..4`) validated by `ValidCall0Files`, `ValidCall1Files`, and
`ValidCall2Files` with zero `RealHooksAgreeOnInput` guards:

- Call 0: `alice init` bundle → `files0` (Alice session created)
- Call 1: `alice send` (`"establish-session"`) using `scrub(files0)` → `files1`, prekey msg `out1M2Bytes`
- Call 2: `bob recv` (fresh Bob state) on `out1M2Bytes` → `files2`, `"establish-session"` (`bobOff = false`)
- Call 3: `bob send` (`"authenticated-reply"`) using `scrub(files2)` → `files3`, whisper msg `out3M2Bytes`
- Call 4: `alice recv` (using `scrub(files1)`) on non-canonical whisper `in4M2Bytes` → `files4`, `"authenticated-reply"`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.ImplTrace

open Arm64 (normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (
  Address CliElfAddrs Inputs Outcome PublicBundle addressFile baseKeysFile bundleDir cliRunElf
  coinsFile filesOf identityFile identityKeyPairFile lastResortKyberPreKeyFile le32 partyDirs
  registrationIdFile sessionFile signedPreKeyFile stdioPaths
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (
  PqFromHonest ProtocolSetup ProtocolSetupWF clamp concretizeAll concretizeKemPk
  concretizeRandom concretizeSign ecKey gamma gamma' kyberKey parsePreKeyWire preKeyWire pubBytes
  randTerm secretBytes sentBody setupPublic setupRandomsAt slice
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot ExternContractsHoldCli FilesBounded
  HonestBundleDir InputsFor InvertsGuarded PreKeyNoMatch RealPrimsMatch SamePath StdinBounded
  ValidCall addrOf aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles idSecret initDirs nameOf
  peerIdSecret peerNameOf peerOf realCliHooks regIdOf runEventOf runInput scrub sessionPathOf
  textBytes
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (
  CliSetupMatchesReal PQXDHSpqrSetup SetupMatches cliCompShapeReal fillFresh fillFresh_ne_11_17
)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  interp_x25519Pub_real x25519PubBytesFast
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compLookupPub)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  CliSetupMatchesRealPinned InterpLengthsAligned body3M2Bytes body4M2Bytes bun0Bytes bun0Raw_eq
  coins0Bytes coins0Raw_eq coins1Bytes coins1Raw_eq coins2Bytes coins2Raw_eq coins3M2Bytes
  coins3M2Raw_eq coins4M2Bytes coins4M2Raw_eq ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 in4M2Bytes
  in4M2Raw_eq in4M2_split_eq m2Events m2Events_eq out0Bytes out0Raw_eq out1M2Bytes out1M2Raw_eq
  out3M2Bytes out3M2Raw_eq out3M2_split_eq pt1M2Bytes pt1M2Raw_eq pt3M2Bytes pt3M2Raw_eq
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath cliEvalAt
  cliEvalAt_idle cliFilesOf_eq_evalAt cliStepAt commonFiles_alice_bounded
  commonFiles_alice_cliFilePath commonFiles_bob_bounded commonFiles_bob_cliFilePath
  filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
  honestBundleDir_to_flat_and_honest honestPublicBundle initDirs_alice_no_session
  inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir textBytes_eq_flatMap
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## Local File-Scrubbing & CLI Turn Helpers -/

@[expose] def aliceSessPath : String := "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"

@[expose] def isScrubbedPath (p : String) : Bool :=
  SamePath p coinsFile || (normalizePath p).head? == some bundleDir

@[expose] def scrubList (files : List (String × HwBytes)) : List (String × HwBytes) :=
  files.filter fun f => !isScrubbedPath f.1

@[expose] def textBytesFast (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map fun b => BitVec.ofNat 8 b.toNat

private theorem textBytes_eq_textBytesFast (s : String) :
    textBytes s = textBytesFast s :=
  textBytes_eq_flatMap s

private def mkInp (c : CliCall) (base : List (String × HwBytes)) : Inputs where
  argv := c.cmd.argv
  dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])
  files := base ++ c.extra
  stdin := c.stdin

private def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn :=
  { dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none
    sent
    bobOff }

private theorem isScrubbedPath_of_norm_eq {p q : String}
    (h : normalizePath p = normalizePath q) :
    isScrubbedPath p = isScrubbedPath q := by
  unfold isScrubbedPath SamePath
  rw [h]

private theorem cliEvalAt_scrubList_of_false {p : String} (hp : isScrubbedPath p = false) :
    ∀ (files : List (String × HwBytes)) (v : Option HwBytes),
      cliEvalAt (normalizePath p) v (scrubList files) =
        cliEvalAt (normalizePath p) v files
  | [], _ => rfl
  | f :: rest, v => by
    simp only [scrubList, List.filter_cons, cliEvalAt, List.foldl_cons]
    cases hs : isScrubbedPath f.1
    · simp only [Bool.not_false, ↓reduceIte]
      exact cliEvalAt_scrubList_of_false hp rest (cliStepAt (normalizePath p) v f)
    · simp only [Bool.not_true]
      have hne : normalizePath p ≠ normalizePath f.1 := by
        intro heq
        have := (isScrubbedPath_of_norm_eq heq).symm.trans hp
        rw [hs] at this
        cases this
      have hstep : cliStepAt (normalizePath p) v f = v := by
        unfold cliStepAt
        simp [hne]
      rw [hstep]
      exact cliEvalAt_scrubList_of_false hp rest v

private theorem scrub_filesOf_eq_filesOf_scrubList {files : List (String × HwBytes)}
    (hl : ∀ x ∈ files, CliFilePath x.1) :
    scrub (filesOf files) = filesOf (scrubList files) := by
  have hl' : ∀ x ∈ scrubList files, CliFilePath x.1 :=
    fun x hx => hl x (List.mem_of_mem_filter hx)
  funext p
  change (if isScrubbedPath p then none else filesOf files p) = filesOf (scrubList files) p
  cases hp : isScrubbedPath p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cliFilesOf_eq_evalAt hl, cliFilesOf_eq_evalAt hl']
    split
    · rfl
    · split
      · rfl
      · exact (cliEvalAt_scrubList_of_false hp files none).symm
  · simp only [↓reduceIte]
    rw [cliFilesOf_eq_evalAt hl']
    split
    · rfl
    · split
      · rfl
      · symm
        apply cliEvalAt_idle
        intro x hx heq
        have hfx : (!isScrubbedPath x.1) = true := (List.mem_filter.mp hx).2
        rw [isScrubbedPath_of_norm_eq heq, hp] at hfx
        cases hfx

private def isNotInvertEvent : CliEvent → Bool
  | .env (.invertDH _ _) => false
  | .env (.invertKEM _ _) => false
  | _ => true

private theorem invertsGuarded_of_noInverts {interp : ExternInterpretation} {r : ProtocolSetup}
    {evs : List CliEvent} (h : evs.all isNotInvertEvent = true) :
    InvertsGuarded interp r evs := by
  intro pre post e heq
  have hmem : CliEvent.env e ∈ evs := by rw [heq]; simp
  have hni : isNotInvertEvent (.env e) = true := List.all_eq_true.mp h _ hmem
  cases e <;> simp [isNotInvertEvent] at hni ⊢

private theorem msg_length_le_preKeyWire (preKeyId : Option (BitVec 32))
    (spkId kpkId regId : BitVec 32) (ik ek ct msg : HwBytes) :
    msg.length ≤ (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).length := by
  unfold preKeyWire DY.Libsignal.PQXDH.Refinement.PreKeyProto.encode
    CryptoVerification.LibsignalProtoCodec.encodeBytesField
  simp only [List.length_cons, List.length_append]; omega

private def checkRecvStdinBounded (stdin : HwBytes) : Bool :=
  decide (stdin.length + 2048 < 2 ^ 32) &&
  match parsePreKeyWire stdin with
  | some q => decide (q.message.length + 2048 < 2 ^ 32)
  | none => true

private theorem stdinBounded_recv_of_check {party : Participant} {peer : Address}
    {stdin coins : HwBytes} (h : checkRecvStdinBounded stdin = true) :
    StdinBounded { party, cmd := .recv peer, bundle := [], stdin, coins } := by
  unfold checkRecvStdinBounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, hq_bound⟩ := h
  unfold StdinBounded
  dsimp only
  refine ⟨?_, fun _ => by omega, ?_, ?_⟩
  · intro body hb; rw [hb] at hlt; simp at hlt; omega
  · intro q hq
    simp only [hq, decide_eq_true_eq] at hq_bound
    exact hq_bound
  · intro preKeyId spkId kpkId regId ik ek ct msg _ _ _ hst
    have hle := msg_length_le_preKeyWire preKeyId spkId kpkId regId (ecKey ik) ek ct msg
    rw [← hst] at hle; omega

/-! ## Concrete Constants, Directories, and Call Definitions -/

@[expose] def smSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli.setup

@[expose] def bobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

@[expose] def smC0Coins : HwBytes := coins0Bytes
@[expose] def smC1Pt : HwBytes := pt1M2Bytes
@[expose] def smC1Coins : HwBytes := coins1Bytes
@[expose] def smC1Out : HwBytes := out1M2Bytes
@[expose] def smC2Msg : HwBytes := out1M2Bytes
@[expose] def smC2Coins : HwBytes := coins2Bytes
@[expose] def smC2Out : HwBytes := pt1M2Bytes
@[expose] def smC3Pt : HwBytes := pt3M2Bytes
@[expose] def smC3Coins : HwBytes := coins3M2Bytes
@[expose] def smC3Out : HwBytes := out3M2Bytes
@[expose] def smC4Msg : HwBytes := in4M2Bytes
@[expose] def smC4Coins : HwBytes := coins4M2Bytes
@[expose] def smC4Out : HwBytes := pt3M2Bytes

@[expose] def smBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (compLookupPub (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (compLookupPub (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

@[expose] def smAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (compLookupPub (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, le32 w.regIdA),
   (identityFile bobUuid, ecKey (compLookupPub (clamp w.bobId)))]

@[expose] def smBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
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

@[expose] def smCall0 : CliCall where
  party := "alice"
  cmd := .init ⟨bobUuid, 1⟩ bundleDir
  bundle := (smBundle smSetup).files bundleDir
  stdin := []
  coins := smC0Coins

@[expose] def smCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := smC1Pt
  coins := smC1Coins

@[expose] def smCall2 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := smC2Msg
  coins := smC2Coins

@[expose] def smCall3 : CliCall where
  party := "bob"
  cmd := .send ⟨aliceUuid, 1⟩
  bundle := []
  stdin := smC3Pt
  coins := smC3Coins

@[expose] def smCall4 : CliCall where
  party := "alice"
  cmd := .recv ⟨bobUuid, 1⟩
  bundle := []
  stdin := smC4Msg
  coins := smC4Coins

@[expose] def smInp0 : Inputs where
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
  dirs := partyDirs ++ [bundleDir]
  files := smAliceBaseFiles smSetup ++ smCall0.extra
  stdin := []

@[expose] def smInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ smCall1.extra
  stdin := smC1Pt

@[expose] def smInp2 : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := smBobBaseFiles smSetup ++ smCall2.extra
  stdin := smC2Msg

@[expose] def smInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ smCall3.extra
  stdin := smC3Pt

@[expose] def smInp4 (files1 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files1 ++ smCall4.extra
  stdin := smC4Msg

@[expose] def smOut0 (files0 : List (String × HwBytes)) : Outcome := .exited 0 [] (filesOf files0)
@[expose] def smOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 smC1Out (filesOf files1)
@[expose] def smOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 smC2Out (filesOf files2)
@[expose] def smOut3 (files3 : List (String × HwBytes)) : Outcome := .exited 0 smC3Out (filesOf files3)
@[expose] def smOut4 (files4 : List (String × HwBytes)) : Outcome := .exited 0 smC4Out (filesOf files4)

/-! ## Decidable Post-Call File Snapshot Checks -/

/-- Validates Alice's Call 0 output files (`files0`): valid paths, bounded after scrubbing,
and a non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-- Validates Alice's Call 1 output files (`files1`): valid paths, bounded after scrubbing,
and a non-empty session record at `aliceSessPath`. -/
@[expose] def ValidCall1Files (files1 : List (String × HwBytes)) : Bool :=
  files1.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files1).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath aliceSessPath) none (scrubList files1) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-- Validates Bob's Call 2 output files (`files2`): valid paths, bounded after scrubbing,
and a non-empty session record at `bobSessPath`. -/
@[expose] def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath bobSessPath) none (scrubList files2) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-! ## Real-Primitive Setup, Records, and `CliSetupMatchesReal` Witness Lemmas -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl

private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

private theorem sessionFile_bobUuid_eq : sessionFile ⟨bobUuid, 1⟩ = aliceSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, bobUuid, aliceSessPath,
    nat_repr_one]

private theorem sessionFile_aliceUuid_eq : sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [sessionFile, CryptoVerification.SignalSession.Address.text, aliceUuid, bobSessPath,
    nat_repr_one]

private def compRecordsReal (interp : ExternInterpretation) (w : PQXDHSpqrSetup) : ProtocolSetup :=
  { alice := "alice", bob := "bob", withOpk := w.withOpk, regIdA := w.regIdA, regIdB := w.regIdB,
    spkId := w.spkId, kpkId := w.kpkId, opkId := w.opkId, kyberSecB := w.kyberSec, fresh := w.fresh,
    opaqueBytes := gamma interp w.compSem w.compGhost }

private theorem gamma_randTerm_pos (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (i n : Nat) (hn : n ≠ 0) :
    gamma interp w.compSem w.compGhost (randTerm i n) = w.compGhost.σ i n := by
  unfold gamma gamma'
  conv => lhs; unfold randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom w.compGhost) (concretizeAll interp w.compSem w.compGhost)]
  simp only [concretizeRandom, hn, ite_false]
  rfl

private theorem gamma_kemPk_eq (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (sk : DY.Bytes) :
    gamma interp w.compSem w.compGhost (DY.PQKem.kemPk sk) =
      w.compSem.kemPk (gamma interp w.compSem w.compGhost sk) := by
  unfold gamma gamma'
  show ((({ sk } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
    (concretizeAll interp w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk w.compSem) (concretizeAll interp w.compSem w.compGhost)]
  rfl

private theorem gamma_sign_eq (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (sk n m : DY.Bytes) :
    gamma interp w.compSem w.compGhost (DY.Signature.sign sk n m) =
      w.compSem.sign
        (gamma interp w.compSem w.compGhost sk)
        (gamma interp w.compSem w.compGhost n)
        (gamma interp w.compSem w.compGhost m) := by
  unfold gamma gamma'
  show ((({ sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll interp w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign w.compSem) (concretizeAll interp w.compSem w.compGhost)]
  rfl

private theorem compRecordsReal_ne (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    (compRecordsReal interp w).alice ≠ (compRecordsReal interp w).bob := by
  show ("alice" : String) ≠ "bob"; decide

private theorem compRecordsReal_randomsAt (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    setupRandomsAt (compRecordsReal interp w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if w.withOpk then [(22, 32)] else [] :=
  Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (compRecordsReal interp w) (compRecordsReal_ne interp w)

private theorem compRecordsReal_public (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    setupPublic (compRecordsReal interp w) 5 =
      DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) ∧
    setupPublic (compRecordsReal interp w) 6 =
      DY.PQKem.kemPk (randTerm 16 64) ∧
    setupPublic (compRecordsReal interp w) 7 =
      DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) :=
  ⟨Symbolic.Swarm.CREF.b1_setupPublic_5 (compRecordsReal interp w) (compRecordsReal_ne interp w),
   Symbolic.Swarm.CREF.b1_setupPublic_6 (compRecordsReal interp w) (compRecordsReal_ne interp w),
   Symbolic.Swarm.CREF.b1_setupPublic_7 (compRecordsReal interp w) (compRecordsReal_ne interp w)⟩

private theorem compRecordsReal_opaque (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    (compRecordsReal interp w).opaqueBytes (setupPublic (compRecordsReal interp w) 5) = w.spkSig ∧
    (compRecordsReal interp w).opaqueBytes (setupPublic (compRecordsReal interp w) 6) = w.kyberPk ∧
    (compRecordsReal interp w).opaqueBytes (setupPublic (compRecordsReal interp w) 7) = w.kyberPkSig := by
  obtain ⟨h5, h6, h7⟩ := compRecordsReal_public interp w
  refine ⟨?_, ?_, ?_⟩
  · rw [h5]
    show gamma interp w.compSem w.compGhost _ = _
    rw [gamma_sign_eq]
    show (if gamma interp w.compSem w.compGhost (randTerm 11 64) = fillFresh 11 64
      then _ else _) = _
    rw [gamma_randTerm_pos interp w 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  · rw [h6]
    show gamma interp w.compSem w.compGhost _ = _
    rw [gamma_kemPk_eq]; rfl
  · rw [h7]
    show gamma interp w.compSem w.compGhost _ = _
    rw [gamma_sign_eq]
    show (if gamma interp w.compSem w.compGhost (randTerm 17 64) = fillFresh 11 64
      then _ else _) = _
    rw [gamma_randTerm_pos interp w 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]

private theorem compRecordsReal_secrets (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    secretBytes (compRecordsReal interp w) 0 = w.aliceId ∧
    secretBytes (compRecordsReal interp w) 1 = w.bobId ∧
    secretBytes (compRecordsReal interp w) 2 = w.spk ∧
    secretBytes (compRecordsReal interp w) 3 = fillFresh 11 64 ∧
    secretBytes (compRecordsReal interp w) 4 = fillFresh 16 64 ∧
    secretBytes (compRecordsReal interp w) 5 = fillFresh 17 64 := by
  have hR := compRecordsReal_randomsAt interp w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; cases w.withOpk <;> simp [compRecordsReal, PQXDHSpqrSetup.fresh])

private theorem compRecordsReal_wf_of_plausible (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (h : w.Plausible) :
    ProtocolSetupWF (compRecordsReal interp w) := by
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, hopk_len, _⟩ := h
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp w
  have hR := compRecordsReal_randomsAt interp w
  refine ⟨compRecordsReal_ne interp w, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
  · rw [hR]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [compRecordsReal, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
    · cases hw : w.withOpk
      · simp [hw] at hp
      · simp [hw] at hp; subst hp
        simp [compRecordsReal, PQXDHSpqrSetup.fresh, hopk_len hw]
  · rw [hR]
    cases hw : w.withOpk <;>
      simpa [hw, compRecordsReal, PQXDHSpqrSetup.fresh] using hnd
  · dsimp only [ProtocolSetup.spkSigTerm]; rw [o5]; exact hss
  · dsimp only [ProtocolSetup.pqpkPubTerm]; rw [o6]; exact hk
  · dsimp only [ProtocolSetup.pqpkSigTerm]; rw [o7]; exact hks
  · show slice w.kyberSec 1537 1568 = _
    dsimp only [ProtocolSetup.pqpkPubTerm]; rw [o6]; exact hslice

private theorem cliSetupMatchesRealPinned_of_plausible {interp : ExternInterpretation}
    (w : PQXDHSpqrSetup) (h : w.Plausible)
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hAlign : InterpLengthsAligned interp) :
    CliSetupMatchesRealPinned w (interp, realCliHooks) (compRecordsReal interp w) := by
  have hwf := compRecordsReal_wf_of_plausible interp w h
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := compRecordsReal_secrets interp w
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp w
  have hopk_fit :
      (match w.withOpk with
       | false => (compRecordsReal interp w).withOpk = false
       | true =>
         (compRecordsReal interp w).withOpk = true ∧
           (compRecordsReal interp w).opkId = w.opkId ∧
           secretBytes (compRecordsReal interp w) 6 = w.opk) := by
    cases hw : w.withOpk
    · simp [compRecordsReal, hw]
    · refine ⟨by simp [compRecordsReal, hw], rfl, ?_⟩
      rw [secretBytes, compRecordsReal_randomsAt]
      simp [compRecordsReal, PQXDHSpqrSetup.fresh, hw]
  have hsetup : SetupMatches { w with kyberCts := [] } interp (compRecordsReal interp w) :=
    ⟨hwf, hopk_fit, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
     hc.1, hc.2.1, fun _ hm => nomatch hm⟩
  exact ⟨⟨hsetup, hc, hReal⟩, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩, hAlign⟩

private theorem smSetup_plausible : smSetup.Plausible := by
  decide +kernel

private theorem pubBytes_real_eq_fast {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {sk : HwBytes} (hsk : sk.length = 32) :
    pubBytes interp sk = x25519PubBytesFast sk := by
  unfold pubBytes
  exact interp_x25519Pub_real hReal hsk

private theorem smSetup_pubKeys_eq :
    x25519PubBytesFast smSetup.aliceId = compLookupPub (clamp smSetup.aliceId) ∧
    x25519PubBytesFast smSetup.bobId = compLookupPub (clamp smSetup.bobId) ∧
    x25519PubBytesFast smSetup.spk = compLookupPub (clamp smSetup.spk) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem honestPublicBundle_real_eq_smBundle {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    honestPublicBundle interp (compRecordsReal interp smSetup) = smBundle smSetup := by
  obtain ⟨_, hb, hs, _⟩ := smSetup_plausible
  obtain ⟨_, hs1, hs2, _, _, _⟩ := compRecordsReal_secrets interp smSetup
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp smSetup
  obtain ⟨_, hpb, hps⟩ := smSetup_pubKeys_eq
  unfold honestPublicBundle smBundle
  rw [hs1, hs2, o5, o6, o7,
    pubBytes_real_eq_fast hReal hb, pubBytes_real_eq_fast hReal hs, hpb, hps]
  rfl

private theorem commonFiles_alice_real_eq_smAliceBaseFiles {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp smSetup) "alice" = smAliceBaseFiles smSetup := by
  obtain ⟨ha, hb, _⟩ := smSetup_plausible
  obtain ⟨hs0, hs1, _, _, _, _⟩ := compRecordsReal_secrets interp smSetup
  obtain ⟨hpa, hpb, _⟩ := smSetup_pubKeys_eq
  have haddr : (addrOf (compRecordsReal interp smSetup) "alice").text =
      "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, compRecordsReal, aliceUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  unfold commonFiles smAliceBaseFiles
  rw [haddr, textBytes_eq_textBytesFast]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    regIdOf, peerNameOf,
    show (compRecordsReal interp smSetup).alice = "alice" from rfl, ↓reduceIte,
    hs0, hs1, pubBytes_real_eq_fast hReal ha, pubBytes_real_eq_fast hReal hb, hpa, hpb]
  rfl

private theorem bobFiles_real_eq_smBobBaseFiles {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp smSetup) "bob" ++
      bobPreKeyFiles interp (compRecordsReal interp smSetup) = smBobBaseFiles smSetup := by
  obtain ⟨ha, hb, hs, _⟩ := smSetup_plausible
  obtain ⟨hs0, hs1, hs2, _, _, _⟩ := compRecordsReal_secrets interp smSetup
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp smSetup
  obtain ⟨hpa, hpb, hps⟩ := smSetup_pubKeys_eq
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddr : (addrOf (compRecordsReal interp smSetup) "bob").text =
      "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, compRecordsReal, hba, bobUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  have hspkF : signedPreKeyFile (compRecordsReal interp smSetup).spkId = "signed-pre-keys/7" := by
    change signedPreKeyFile 7 = "signed-pre-keys/7"
    unfold signedPreKeyFile
    rw [show (7 : BitVec 32).toNat = 7 from rfl, toString_seven]
    rfl
  have hkpkF : lastResortKyberPreKeyFile (compRecordsReal interp smSetup).kpkId =
      "last-resort-kyber-pre-keys/9" := by
    change lastResortKyberPreKeyFile 9 = "last-resort-kyber-pre-keys/9"
    unfold lastResortKyberPreKeyFile
    rw [show (9 : BitVec 32).toNat = 9 from rfl, toString_nine]
    rfl
  have hbkF : baseKeysFile (compRecordsReal interp smSetup).kpkId =
      "last-resort-kyber-pre-keys/9.base-keys" := by
    change baseKeysFile 9 = "last-resort-kyber-pre-keys/9.base-keys"
    unfold baseKeysFile
    rw [show (9 : BitVec 32).toNat = 9 from rfl, toString_nine]
    rfl
  unfold commonFiles bobPreKeyFiles smBobBaseFiles
  rw [haddr, textBytes_eq_textBytesFast, hspkF, hkpkF, hbkF]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
    ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf,
    show (compRecordsReal interp smSetup).alice = "alice" from rfl,
    show (compRecordsReal interp smSetup).withOpk = false from rfl,
    hba, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    hs0, hs1, hs2, o5, o6, o7,
    pubBytes_real_eq_fast hReal ha, pubBytes_real_eq_fast hReal hb,
    pubBytes_real_eq_fast hReal hs, hpa, hpb, hps]
  rfl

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

private theorem bobBaseFiles_no_session {r : ProtocolSetup} (ha : r.alice = "alice")
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (smBobBaseFiles smSetup)) sent bobOff).records r "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, hba, sessionFile_aliceUuid_eq]
  have hfp : ∀ x ∈ smBobBaseFiles smSetup, CliFilePath x.1 := by
    have hall : ((smBobBaseFiles smSetup).all fun f => decide (CliFilePath f.1)) = true := by
      decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (smBobBaseFiles smSetup) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (smBobBaseFiles smSetup) := by
    rw [cliFilesOf_eq_evalAt hfp]
    simp [hnot_stdio, hnot_empty]
  have hev : cliEvalAt (normalizePath bobSessPath) none (smBobBaseFiles smSetup) = none := by
    decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hev]

/-! ## `CliTurn` Transition Lemmas -/

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_real_eq_mkTurn {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    CliTurn.init (initDirs interp (compRecordsReal interp smSetup)) =
      mkTurn (filesOf (smAliceBaseFiles smSetup)) (filesOf (smBobBaseFiles smSetup)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsReal interp smSetup).alice = "alice" from rfl,
    show (compRecordsReal interp smSetup).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_real_eq_smAliceBaseFiles hReal]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_real_eq_smBobBaseFiles hReal]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {r : ProtocolSetup} (hb : r.bob = "bob")
    {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after r c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans (hbob.trans hb)
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

open Classical in
private theorem after_bob_mkTurn {r : ProtocolSetup}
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

private theorem smBundle_blob_eq :
    bundleBlob (smBundle smSetup) = bun0Bytes := by
  decide +kernel

private theorem smInp0_eq_mkInp :
    smInp0 = mkInp smCall0 (smAliceBaseFiles smSetup) := by
  simp [smInp0, mkInp, smCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem smInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    smInp1 files0 = mkInp smCall1 (scrubList files0) := by
  simp [smInp1, mkInp, smCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem smInp2_eq_mkInp :
    smInp2 = mkInp smCall2 (smBobBaseFiles smSetup) := by
  simp [smInp2, mkInp, smCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem smInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    smInp3 files2 = mkInp smCall3 (scrubList files2) := by
  simp [smInp3, mkInp, smCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem smInp4_eq_mkInp (files1 : List (String × HwBytes)) :
    smInp4 files1 = mkInp smCall4 (scrubList files1) := by
  simp [smInp4, mkInp, smCall4, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem smC2_head_ne_whisper : smC2Msg.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem smC2_pqFromHonest :
    ∀ q, parsePreKeyWire smC2Msg = some q →
      PqFromHonest (sentBody smC1Out).toList q.message := by
  intro q hq m hm
  have hsb : sentBody smC1Out = some q.message := by
    change sentBody out1M2Bytes = some q.message
    change parsePreKeyWire out1M2Bytes = some q at hq
    cases hout : out1M2Bytes with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne : t ≠ wireWhisperTag := by
        have h := smC2_head_ne_whisper
        change out1M2Bytes.head? ≠ some wireWhisperTag at h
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

private def checkCall4PqMatch : Bool :=
  match SignalMessage.tryFrom protoSignalCodec body3M2Bytes,
        SignalMessage.tryFrom protoSignalCodec body4M2Bytes with
  | .ok m3, .ok m4 => decide (m3.pqRatchet = m4.pqRatchet)
  | _, _ => false

private theorem checkCall4PqMatch_ok : checkCall4PqMatch = true := by
  decide +kernel

private theorem smC4_pqFromHonest :
    PqFromHonest ((sentBody smC1Out).toList ++ (sentBody smC3Out).toList) body4M2Bytes := by
  intro m hm
  have hok := checkCall4PqMatch_ok
  unfold checkCall4PqMatch at hok
  cases hm3 : SignalMessage.tryFrom protoSignalCodec body3M2Bytes with
  | error _ => simp [hm3] at hok
  | ok m3 =>
    rw [hm3] at hok
    rw [hm] at hok
    have hpq : m3.pqRatchet = m.pqRatchet := of_decide_eq_true hok
    have hsb3 : sentBody smC3Out = some body3M2Bytes := by
      change sentBody out3M2Bytes = some body3M2Bytes
      rw [out3M2_split_eq.1]
      rfl
    refine ⟨body3M2Bytes, ?_, m3, hm3, hpq⟩
    apply List.mem_append_right
    rw [hsb3]
    exact List.mem_singleton_self body3M2Bytes

/-! ## Concrete `smRealInterp` Witness & Top-Level Direct-ELF 5-Call `ImplHalf` -/

private noncomputable def smRealInterp : ExternInterpretation := fun s args =>
  if s = DY.Libsignal.Refinement.sha256CompressSymbol then
    match args with
    | [stBytes, blk] =>
      some (DY.Libsignal.Refinement.shaStateBytes
        (CryptoVerification.LibsignalSpqrV1.sha256Compress
          (DY.Libsignal.Refinement.shaStateOfBytes stBytes) blk))
    | _ => none
  else if s = DY.Libsignal.Refinement.aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] =>
      some (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => none
  else if s = DY.Libsignal.Refinement.aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] =>
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519PublicKeySymbol then
    match args with
    | [secret] => some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Pubkey secret)
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519AgreementSymbol then
    match args with
    | [secret, point] =>
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519 secret point)
    | _ => none
  else if s = DY.Libsignal.Refinement.x25519TorsionSymbol then
    none
  else if s = DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol then
    match args with
    | [pk, rand] =>
      if hpk : pk.length = 1568 then
        if hr : rand.length = 32 then
          let out :=
            LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.kyber1024EncapsVec
              ⟨pk, hpk⟩ ⟨rand, hr⟩
          some (out.1.toList ++ out.2.toList)
        else
          some (List.replicate 1600 0#8)
      else
        some (List.replicate 1600 0#8)
    | _ => some (List.replicate 1600 0#8)
  else
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem s args

private theorem smRealInterp_publicKey (secret : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519PublicKeySymbol [secret] =
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Pubkey secret) := by
  have h1 : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have h2 : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol := by decide
  have h3 : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
  simp [smRealInterp, h1, h2, h3]

private theorem smRealInterp_agreement (secret point : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519AgreementSymbol [secret, point] =
      some (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519 secret point) := by
  have h1 : DY.Libsignal.Refinement.x25519AgreementSymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have h2 : DY.Libsignal.Refinement.x25519AgreementSymbol ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol := by decide
  have h3 : DY.Libsignal.Refinement.x25519AgreementSymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
  have h4 : DY.Libsignal.Refinement.x25519AgreementSymbol ≠ DY.Libsignal.Refinement.x25519PublicKeySymbol := by decide
  simp [smRealInterp, h1, h2, h3, h4]

private theorem smRealInterp_torsion_none (args : List HwBytes) :
    smRealInterp DY.Libsignal.Refinement.x25519TorsionSymbol args = none := by
  have h1 : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have h2 : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol := by decide
  have h3 : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
  have h4 : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ DY.Libsignal.Refinement.x25519PublicKeySymbol := by decide
  have h5 : DY.Libsignal.Refinement.x25519TorsionSymbol ≠ DY.Libsignal.Refinement.x25519AgreementSymbol := by decide
  simp [smRealInterp, h1, h2, h3, h4, h5]

private theorem smRealInterp_aesEnc (p k iv : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.aesCbcEncryptSymbol [p, k, iv] =
      some (CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p) := by
  have h1 : DY.Libsignal.Refinement.aesCbcEncryptSymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  simp [smRealInterp, h1]

private theorem smRealInterp_aesDec (c k iv : HwBytes) :
    smRealInterp DY.Libsignal.Refinement.aesCbcDecryptSymbol [c, k, iv] =
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c := by
  have h1 : DY.Libsignal.Refinement.aesCbcDecryptSymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have h2 : DY.Libsignal.Refinement.aesCbcDecryptSymbol ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol := by decide
  simp [smRealInterp, h1, h2]

private theorem smRealInterp_kyberEncaps (args : List HwBytes) :
    smRealInterp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol args =
      match args with
      | [pk, rand] =>
        if hpk : pk.length = 1568 then
          if hr : rand.length = 32 then
            let out :=
              LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs.kyber1024EncapsVec
                ⟨pk, hpk⟩ ⟨rand, hr⟩
            some (out.1.toList ++ out.2.toList)
          else
            some (List.replicate 1600 0#8)
        else
          some (List.replicate 1600 0#8)
      | _ => some (List.replicate 1600 0#8) := by
  have h1 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have h2 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol := by decide
  have h3 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol := by decide
  have h4 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.x25519PublicKeySymbol := by decide
  have h5 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.x25519AgreementSymbol := by decide
  have h6 : DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol ≠ DY.Libsignal.Refinement.x25519TorsionSymbol := by decide
  rcases args with _ | ⟨pk, _ | ⟨rand, _ | _⟩⟩ <;>
    simp only [smRealInterp, h1, h2, h3, h4, h5, h6, ↓reduceIte]

private theorem smRealInterp_other {s : DY.Libsignal.Refinement.StubSymbol}
    (h1 : s ≠ DY.Libsignal.Refinement.sha256CompressSymbol)
    (h2 : s ≠ DY.Libsignal.Refinement.aesCbcEncryptSymbol)
    (h3 : s ≠ DY.Libsignal.Refinement.aesCbcDecryptSymbol)
    (h4 : s ≠ DY.Libsignal.Refinement.x25519PublicKeySymbol)
    (h5 : s ≠ DY.Libsignal.Refinement.x25519AgreementSymbol)
    (h6 : s ≠ DY.Libsignal.Refinement.x25519TorsionSymbol)
    (h7 : s ≠ DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol) :
    smRealInterp s =
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem s := by
  funext args; simp [smRealInterp, h1, h2, h3, h4, h5, h6, h7]

private theorem smRealInterp_contracts_matches_aligned :
    ExternContractsHoldCli smRealInterp ∧
    RealPrimsMatch smRealInterp ∧
    InterpLengthsAligned smRealInterp := by
  have hhmac_eq : smRealInterp DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol =
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem
        DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol :=
    smRealInterp_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hkyb_dec : smRealInterp DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol =
      Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem
        DY.Libsignal.PQXDH.Refinement.kyberDecapsSymbol :=
    smRealInterp_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact Symbolic.Proofs.Swarm.WIT.RealX25519Laws.externContractsHoldCli_of_realX25519 smRealInterp
      smRealInterp_publicKey smRealInterp_agreement smRealInterp_torsion_none
      (fun pt k iv => by
        rw [smRealInterp_aesEnc, Option.getD_some, smRealInterp_aesDec]
        exact LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcDecrypt_aes256Enc _ _ pt)
      (fun c k iv p _ _ hdec => by
        rw [smRealInterp_aesDec] at hdec; rw [smRealInterp_aesEnc]
        exact congrArg some
          (LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcEncrypt_of_aesCbcDecrypt hdec))
      (fun k d tag h => by
        rw [hhmac_eq] at h
        exact Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessInterpMlKem_cryptoEquationsHold.hmac_tag_length k d tag h)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsha : DY.Libsignal.Refinement.sha256CompressFunction smRealInterp =
          CryptoVerification.LibsignalSpqrV1.sha256Compress := by
        funext st blk
        simp [DY.Libsignal.Refinement.sha256CompressFunction, smRealInterp,
          DY.Libsignal.Composed.Refinement.Cli.shaStateOfBytes_shaStateBytes]
      exact hsha.symm
    · intro p k iv _ _; exact smRealInterp_aesEnc p k iv
    · intro c k iv _ _; exact smRealInterp_aesDec c k iv
    · intro a b; rw [smRealInterp_agreement]
      exact congrArg some
        (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Ref_toList a b).symm
    · intro a; rw [smRealInterp_publicKey]
      exact congrArg some
        (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_toList a).symm
    · intro pk rand
      rw [smRealInterp_kyberEncaps]
      have hpk : pk.toList.length = 1568 := pk.toList_length
      have hr : rand.toList.length = 32 := rand.toList_length
      have heta1 : (⟨pk.toList, hpk⟩ : List.Vector (BitVec 8) 1568) = pk := Subtype.ext rfl
      have heta2 : (⟨rand.toList, hr⟩ : List.Vector (BitVec 8) 32) = rand := Subtype.ext rfl
      simp only [hpk, hr, ↓reduceDIte, heta1, heta2]
      rfl
    · intro sk ct
      have hag := Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessHooksMlKem_agree.2.2.2.2.2.2 sk ct
      rw [Symbolic.Proofs.TopLevelHelpers.Composed.Cli.MlKemExternWitness.cliWitnessHooksMlKem_decaps] at hag
      rw [hkyb_dec]; exact hag
  · refine ⟨fun p k iv => ?_, fun pk e => ?_⟩
    · rw [smRealInterp_aesEnc, Option.getD_some,
        Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase.aesCbcEncrypt_eq_byteSpecs]
      have hblk_len : ∀ xs : List CryptoGames.CBC.Block,
          (xs.flatMap ByteSpecs.blockToBytesLE).length = 16 * xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          have hx : (ByteSpecs.blockToBytesLE x).length = 16 := rfl
          omega
      rw [hblk_len]
      omega
    · rw [smRealInterp_kyberEncaps]
      by_cases hpk : pk.length = 1568 <;> by_cases hr : e.length = 32 <;>
        simp [hpk, hr, List.Vector.toList_length]

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned smSetup iw r := by
  obtain ⟨hc, hReal, hAlign⟩ := smRealInterp_contracts_matches_aligned
  exact ⟨(smRealInterp, realCliHooks), compRecordsReal smRealInterp smSetup,
    cliSetupMatchesRealPinned_of_plausible smSetup smSetup_plausible hc hReal hAlign⟩

/-- Direct-ELF real-primitive `ImplHalf` for `SignalMsgCanonicalMacCli` from five concrete CLI runs. -/
theorem impl_half_real_of_five_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs smInp0 = some (smOut0 files0))
    (hRun1 : cliRunElf H addrs (smInp1 files0) = some (smOut1 files1))
    (hRun2 : cliRunElf H addrs smInp2 = some (smOut2 files2))
    (hRun3 : cliRunElf H addrs (smInp3 files2) = some (smOut3 files3))
    (hRun4 : cliRunElf H addrs (smInp4 files1) = some (smOut4 files4)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli.trace := by
  let interp := smRealInterp
  obtain ⟨hc, hReal, hAlign⟩ := smRealInterp_contracts_matches_aligned
  let r := compRecordsReal interp smSetup
  have hFits := cliSetupMatchesRealPinned_of_plausible smSetup smSetup_plausible hc hReal hAlign
  have hwf := compRecordsReal_wf_of_plausible interp smSetup smSetup_plausible
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← m2Events_eq]
    have hHonBun : HonestBundleDir interp r (smBundle smSetup) := by
      rw [← honestPublicBundle_real_eq_smBundle hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceFp : ∀ x ∈ smAliceBaseFiles smSetup, CliFilePath x.1 := by
      rw [← commonFiles_alice_real_eq_smAliceBaseFiles hReal]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ smBobBaseFiles smSetup, CliFilePath x.1 := by
      rw [← bobFiles_real_eq_smBobBaseFiles hReal]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (smAliceBaseFiles smSetup)) := by
      rw [← commonFiles_alice_real_eq_smAliceBaseFiles hReal]
      exact filesBounded_of_cliFilePaths
        (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (smBobBaseFiles smSetup)) := by
      rw [← bobFiles_real_eq_smBobBaseFiles hReal]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf rfl x h2
    let t0 := mkTurn (filesOf (smAliceBaseFiles smSetup)) (filesOf (smBobBaseFiles smSetup)) [] false
    rw [initTurn_real_eq_mkTurn hReal]
    -- Call 0: alice init
    have hVal0 : ValidCall interp r t0 smCall0 := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_mkTurn hReal]
        exact initDirs_alice_no_session interp r
      have hc0Len : smC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, smCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor smCall0 (t0.dirs "alice") smInp0 := by
      rw [smInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths smCall0 (smAliceBaseFiles smSetup) hAliceFp
        (bundleFiles_cliFilePath (smBundle smSetup))
        (by rw [← commonFiles_alice_real_eq_smAliceBaseFiles hReal]
            exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change smC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf smCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput smCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, smBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (smBobBaseFiles smSetup)) [] false
    have hAfter0 : t0.after r smCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
      rfl
    -- Call 1: alice send
    have hVal1 : ValidCall interp r t1 smCall1 := by
      have hc1Len : smC1Coins.length = 64 := by decide +kernel
      have hptLen : smC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, smCall1, t1]
      exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by dsimp [mkTurn]; decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (smBobBaseFiles smSetup)) [] false⟩
    have hInp1 : InputsFor smCall1 (t1.dirs "alice") (smInp1 files0) := by
      rw [smInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths smCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (validCall0Files_scrub_len hValid0) (fun _ h => nomatch h)
        (by change smC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf smCall1 (some (0, smC1Out)) = ev1_m2 := by
      unfold runEventOf runInput smCall1 ev1_m2
      rw [pt1M2Raw_eq, coins1Raw_eq, out1M2Raw_eq]
      rfl
    let t2 := mkTurn (filesOf (scrubList files1)) (filesOf (smBobBaseFiles smSetup))
      (sentBody smC1Out).toList false
    have hAfter1 : t1.after r smCall1 0 smC1Out (filesOf files1) = t2 := by
      rw [after_alice_mkTurn rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall1Files_cliFilePath hValid1)]
      rfl
    -- Call 2: bob recv prekey
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hVal2 : ValidCall interp r t2 smCall2 := by
      have hc2Len : smC2Coins.length = 32 := by decide +kernel
      have hStdin2 : checkRecvStdinBounded smC2Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, smCall2, t2]
      exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl smC2_head_ne_whisper, smC2_pqFromHonest⟩⟩
    have hInp2 : InputsFor smCall2 (t2.dirs "bob") smInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [smInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths smCall2 (smBobBaseFiles smSetup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_real_eq_smBobBaseFiles hReal]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change smC2Coins.length < 2 ^ 31; decide +kernel)
    have hEv2 : runEventOf smCall2 (some (0, smC2Out)) = ev2_m2 := by
      unfold runEventOf runInput smCall2 ev2_m2
      rw [out1M2Raw_eq, coins2Raw_eq, pt1M2Raw_eq]
      rfl
    have hNoMatch2 : ¬ PreKeyNoMatch r t2 smCall2 := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      have hnone := bobBaseFiles_no_session (r := r) rfl (filesOf (scrubList files1))
        (sentBody smC1Out).toList false
      nomatch (hnone.symm.trans hrec)
    let t3 := mkTurn (filesOf (scrubList files1)) (filesOf (scrubList files2))
      (sentBody smC1Out).toList false
    have hAfter2 : t2.after r smCall2 0 smC2Out (filesOf files2) = t3 := by
      rw [after_bob_mkTurn rfl hNoMatch2,
        scrub_filesOf_eq_filesOf_scrubList (validCall2Files_cliFilePath hValid2)]
      simp [t3, smCall2]
    -- Call 3: bob send
    have hVal3 : ValidCall interp r t3 smCall3 := by
      have hc3Len : smC3Coins.length = 64 := by decide +kernel
      have hpt3Len : smC3Pt.length < 2 ^ 32 := by decide +kernel
      have hsentLen : (sentBody smC1Out).toList.length < 2 ^ 32 - 1 := by
        cases sentBody smC1Out <;> simp
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, smCall3, t3]
      exact ⟨hc3Len, hpt3Len, by simpa [mkTurn, hba] using validCall2Files_scrub_bounded hValid2,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl, hsentLen,
        validCall2Files_bob_records_ne_none hValid2 rfl (filesOf (scrubList files1))
          (sentBody smC1Out).toList false⟩
    have hInp3 : InputsFor smCall3 (t3.dirs "bob") (smInp3 files2) := by
      dsimp only [t3, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [smInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths smCall3 (scrubList files2)
        (validCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (validCall2Files_scrub_len hValid2) (fun _ h => nomatch h)
        (by change smC3Coins.length < 2 ^ 31; decide +kernel)
    have hEv3 : runEventOf smCall3 (some (0, smC3Out)) = ev3_m2 := by
      unfold runEventOf runInput smCall3 ev3_m2
      rw [pt3M2Raw_eq, coins3M2Raw_eq, out3M2Raw_eq]
      rfl
    have hNoMatch3 : ¬ PreKeyNoMatch r t3 smCall3 := by
      rintro ⟨_, ⟨_, hc⟩, _⟩
      nomatch hc
    let t4 := mkTurn (filesOf (scrubList files1)) (scrub (filesOf files3))
      ((sentBody smC1Out).toList ++ (sentBody smC3Out).toList) false
    have hAfter3 : t3.after r smCall3 0 smC3Out (filesOf files3) = t4 := by
      rw [after_bob_mkTurn rfl hNoMatch3]
      rfl
    -- Call 4: alice recv whisper
    have hVal4 : ValidCall interp r t4 smCall4 := by
      have hc4Len : smC4Coins.length = 32 := by decide +kernel
      have hStdin4 : checkRecvStdinBounded smC4Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, smCall4, t4]
      exact ⟨hc4Len, stdinBounded_recv_of_check hStdin4,
        by simpa [mkTurn] using validCall1Files_scrub_bounded hValid1, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl,
        Or.inl ⟨validCall1Files_alice_records_ne_none hValid1 rfl (scrub (filesOf files3))
          ((sentBody smC1Out).toList ++ (sentBody smC3Out).toList) false,
          body4M2Bytes, in4M2_split_eq.1, smC4_pqFromHonest⟩⟩
    have hInp4 : InputsFor smCall4 (t4.dirs "alice") (smInp4 files1) := by
      dsimp only [t4, mkTurn]
      simp only [↓reduceIte]
      rw [smInp4_eq_mkInp]
      exact inputsFor_of_cliFilePaths smCall4 (scrubList files1)
        (validCall1Files_scrub_cliFilePath hValid1) (fun _ h => nomatch h)
        (validCall1Files_scrub_len hValid1) (fun _ h => nomatch h)
        (by change smC4Coins.length < 2 ^ 31; decide +kernel)
    have hEv4 : runEventOf smCall4 (some (0, smC4Out)) = ev4_m2 := by
      unfold runEventOf runInput smCall4 ev4_m2
      rw [in4M2Raw_eq, coins4M2Raw_eq, pt3M2Raw_eq]
      rfl
    -- Assemble the 5-step CliTraces derivation on elfRel (zero RealHooksAgreeOnInput guards)
    unfold m2Events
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
  · rw [← m2Events_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.ImplTrace
