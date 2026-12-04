/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CompI7003 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceEvents7003 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
import Symbolic.Proofs.Swarm.CREF.Sem
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003X25519

/-!
# Direct-ELF 4-Call Real-Primitive CLI Implementation Trace Builder for `DecryptCloneNotPersistedCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` (`elfRel`, zero `RealHooksAgreeOnInput` guards) at
`CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup` (and `CliSetupMatchesReal`) on any
`H : Arm64.Process.ElfImage` to four `cliRunElf H addrs` call outcomes (`dcpInp0`, `dcpInp1`,
`dcpInp2`, `dcpInp3` → `dcpOut0`, `dcpOut1`, `dcpOut2`, `dcpOut3`), validated by
`ValidDcpCall0Files`, `ValidDcpCall1Files`, and `ValidDcpCall2Files`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.ImplTrace

open Arm64 (normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (
  Address CliElfAddrs Inputs Outcome PublicBundle addressFile baseKeysFile bundleDir cliRunElf
  coinsFile filesOf identityFile identityKeyPairFile lastResortKyberPreKeyFile partyDirs
  registrationIdFile sessionFile signedPreKeyFile stdioPaths
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (
  PqFromHonest ProtocolSetup ProtocolSetupWF clamp concretizeAll concretizeKemPk concretizeRandom
  concretizeSign ecKey gamma gamma' kyberKey parsePreKeyWire preKeyWire pubBytes randTerm
  secretBytes sentBody setupPublic setupRandomsAt slice
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot ExternContractsHoldCli FilesBounded
  HonestBundleDir InvertsGuarded InputsFor PreKeyNoMatch RealPrimsMatch SamePath StdinBounded
  ValidCall addrOf aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles idSecret initDirs
  nameOf peerIdSecret peerNameOf peerOf realCliHooks regIdOf runEventOf runInput scrub
  sessionPathOf
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (
  CliSetupMatchesReal PQXDHSpqrSetup SetupMatches cliCompShapeReal fillFresh fillFresh_ne_11_17
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compLookupPub)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003X25519 (
  compLookupPub_eq_x25519Pubkey_of_secretIdx7003
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003 (
  bun0Bytes bun0Raw_eq coins0Bytes coins0Raw_eq coins1Bytes coins1Raw_eq coins2Bytes coins2Raw_eq
  coins3M1Bytes coins3M1Raw_eq ev0 ev1_m1 ev2_m1 ev3_m1 m1Events m1Events_eq out0Raw_eq out1M1Bytes
  out1M1Raw_eq pt1M1Bytes pt1M1Raw_eq setup7003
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

/-! ## Local Path, Scrubbing, and UTF-8 Helpers -/

/-- UTF-8 byte encoder that avoids `ByteArray` for kernel reduction. -/
@[expose] def textBytesFast (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map fun b => BitVec.ofNat 8 b.toNat

private theorem textBytes_eq_textBytesFast (s : String) :
    DY.Libsignal.Composed.Refinement.Cli.textBytes s = textBytesFast s :=
  textBytes_eq_flatMap s

@[expose] def isScrubbedPath (p : String) : Bool :=
  SamePath p coinsFile || (normalizePath p).head? == some bundleDir

/-- List counterpart of `scrub` that drops `coins` and `bundle/*` entries. -/
@[expose] def scrubList (files : List (String × HwBytes)) : List (String × HwBytes) :=
  files.filter fun f => !isScrubbedPath f.1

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

/-- Alice's session path written without `toString` so `Arm64.normalizePath` reduces in the kernel. -/
@[expose] def aliceSessPath : String := "sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"

/-- Bob's session path written without `toString` so `Arm64.normalizePath` reduces in the kernel. -/
@[expose] def bobSessPath : String := "sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"

/-! ## Concrete `setup_seed = 7003` Bundle, Base Directories, Calls, Inputs, and Outcomes -/

@[expose] def dcpBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (compLookupPub (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (compLookupPub (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

@[expose] def dcpAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (compLookupPub (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, CryptoVerification.SignalSession.le32 w.regIdA),
   (identityFile bobUuid, ecKey (compLookupPub (clamp w.bobId)))]

@[expose] def dcpBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (compLookupPub (clamp w.bobId)), w.bobId⟩),
   (registrationIdFile, CryptoVerification.SignalSession.le32 w.regIdB),
   (identityFile aliceUuid, ecKey (compLookupPub (clamp w.aliceId))),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨w.spkId, ecKey (compLookupPub (clamp w.spk)), w.spk, w.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨w.kpkId, kyberKey w.kyberPk, kyberKey (w.kyberSec.drop 1), w.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

@[expose] def dcpC0Coins : HwBytes := coins0Bytes
@[expose] def dcpC1Pt : HwBytes := pt1M1Bytes
@[expose] def dcpC1Coins : HwBytes := coins1Bytes
@[expose] def dcpC1Out : HwBytes := out1M1Bytes
@[expose] def dcpC2Coins : HwBytes := coins2Bytes
@[expose] def dcpC2Out : HwBytes := pt1M1Bytes
@[expose] def dcpC3Coins : HwBytes := coins3M1Bytes
@[expose] def dcpC3Out : HwBytes := pt1M1Bytes

@[expose] def dcpCall0 : CliCall where
  party := "alice"
  cmd := .init ⟨bobUuid, 1⟩ bundleDir
  bundle := (dcpBundle setup7003).files bundleDir
  stdin := []
  coins := dcpC0Coins

@[expose] def dcpCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := dcpC1Pt
  coins := dcpC1Coins

@[expose] def dcpCall2 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := dcpC1Out
  coins := dcpC2Coins

@[expose] def dcpCall3 : CliCall where
  party := "bob"
  cmd := .recv ⟨aliceUuid, 1⟩
  bundle := []
  stdin := dcpC1Out
  coins := dcpC3Coins

@[expose] def dcpInp0 : Inputs where
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", bundleDir]
  dirs := partyDirs ++ [bundleDir]
  files := dcpAliceBaseFiles setup7003 ++ dcpCall0.extra
  stdin := []

@[expose] def dcpInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ dcpCall1.extra
  stdin := dcpC1Pt

@[expose] def dcpInp2 : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := dcpBobBaseFiles setup7003 ++ dcpCall2.extra
  stdin := dcpC1Out

@[expose] def dcpInp3 (files2 : List (String × HwBytes)) : Inputs where
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := partyDirs
  files := scrubList files2 ++ dcpCall3.extra
  stdin := dcpC1Out

@[expose] def dcpOut0 (files0 : List (String × HwBytes)) : Outcome :=
  .exited 0 [] (filesOf files0)

@[expose] def dcpOut1 (files1 : List (String × HwBytes)) : Outcome :=
  .exited 0 dcpC1Out (filesOf files1)

@[expose] def dcpOut2 (files2 : List (String × HwBytes)) : Outcome :=
  .exited 0 dcpC2Out (filesOf files2)

@[expose] def dcpOut3 (files3 : List (String × HwBytes)) : Outcome :=
  .exited 0 dcpC3Out (filesOf files3)

/-! ## Exit-File Validation Predicates (`ValidDcpCall0Files`, `ValidDcpCall1Files`, `ValidDcpCall2Files`) -/

/-- Checks that `files0` uses valid `CliFilePath`s, remains `< 2^31` bytes per file after
scrubbing, and leaves a non-empty session record at `aliceSessPath`. -/
@[expose] def ValidDcpCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | some rec_ => !rec_.isEmpty
  | none => false

/-- Vacuous post-condition on Alice's Call 1 output files, since Calls 2 and 3 run on Bob's
directory. -/
@[expose] def ValidDcpCall1Files (_files1 : List (String × HwBytes)) : Bool := true

/-- Checks that `files2` uses valid `CliFilePath`s and remains `< 2^31` bytes per file after
scrubbing. -/
@[expose] def ValidDcpCall2Files (files2 : List (String × HwBytes)) : Bool :=
  files2.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files2).all (fun f => decide (f.2.length < 2 ^ 31))

/-! ## Real-Primitive Setup Reduction & File-Validity Helpers -/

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

private theorem pubBytes_of_realPrimsMatch {interp : ExternInterpretation} {sk : HwBytes}
    (hReal : RealPrimsMatch interp) (hsk : sk.length = 32) :
    pubBytes interp sk = x25519Pubkey (clamp sk) := by
  have hcl : (clamp sk).length = 32 := by simp [clamp, hsk]
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, hcl⟩
  have hv : interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList] =
      some (realCliHooks.C.pubKey v).toList := hReal.2.2.2.2.1 v
  unfold pubBytes
  change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD [] = _
  rw [hv, Option.getD_some]
  rfl

private theorem realPubKeysMatchTable_7003 :
    x25519Pubkey (clamp setup7003.aliceId) = compLookupPub (clamp setup7003.aliceId) ∧
    x25519Pubkey (clamp setup7003.bobId) = compLookupPub (clamp setup7003.bobId) ∧
    x25519Pubkey (clamp setup7003.spk) = compLookupPub (clamp setup7003.spk) :=
  ⟨(compLookupPub_eq_x25519Pubkey_of_secretIdx7003 (i := ⟨0, by omega⟩) (by decide +kernel)).symm,
   (compLookupPub_eq_x25519Pubkey_of_secretIdx7003 (i := ⟨1, by omega⟩) (by decide +kernel)).symm,
   (compLookupPub_eq_x25519Pubkey_of_secretIdx7003 (i := ⟨2, by omega⟩) (by decide +kernel)).symm⟩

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
  show ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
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
  show ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec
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
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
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
  exact ⟨⟨hsetup, hc, hReal⟩, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩⟩

private theorem honestPublicBundle_real_eq_7003 {interp : ExternInterpretation}
    (hPlaus : setup7003.Plausible) (hReal : RealPrimsMatch interp) :
    honestPublicBundle interp (compRecordsReal interp setup7003) = dcpBundle setup7003 := by
  obtain ⟨_, hb, hs, _⟩ := hPlaus
  obtain ⟨_, hs1, hs2, _, _, _⟩ := compRecordsReal_secrets interp setup7003
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp setup7003
  obtain ⟨_, hpb, hps⟩ := realPubKeysMatchTable_7003
  unfold honestPublicBundle dcpBundle
  rw [hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal hb, pubBytes_of_realPrimsMatch hReal hs, hpb, hps]
  rfl

private theorem commonFiles_alice_real_eq_7003 {interp : ExternInterpretation}
    (hPlaus : setup7003.Plausible) (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp setup7003) "alice" = dcpAliceBaseFiles setup7003 := by
  obtain ⟨ha, hb, _⟩ := hPlaus
  obtain ⟨hs0, hs1, _, _, _, _⟩ := compRecordsReal_secrets interp setup7003
  obtain ⟨hpa, hpb, _⟩ := realPubKeysMatchTable_7003
  have haddr : (addrOf (compRecordsReal interp setup7003) "alice").text =
      "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, compRecordsReal, aliceUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  unfold commonFiles dcpAliceBaseFiles
  rw [haddr, textBytes_eq_textBytesFast]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    regIdOf, peerNameOf,
    show (compRecordsReal interp setup7003).alice = "alice" from rfl, ↓reduceIte,
    hs0, hs1, pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb, hpa, hpb]
  rfl

private theorem bobFiles_real_eq_7003 {interp : ExternInterpretation}
    (hPlaus : setup7003.Plausible) (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp setup7003) "bob" ++
      bobPreKeyFiles interp (compRecordsReal interp setup7003) = dcpBobBaseFiles setup7003 := by
  obtain ⟨ha, hb, hs, _⟩ := hPlaus
  obtain ⟨hs0, hs1, hs2, _, _, _⟩ := compRecordsReal_secrets interp setup7003
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp setup7003
  obtain ⟨hpa, hpb, hps⟩ := realPubKeysMatchTable_7003
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddr : (addrOf (compRecordsReal interp setup7003) "bob").text =
      "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, compRecordsReal, hba, bobUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  have h7 : (7 : BitVec 32).toNat = 7 := rfl
  have h9 : (9 : BitVec 32).toNat = 9 := rfl
  have hspkF : signedPreKeyFile (compRecordsReal interp setup7003).spkId = "signed-pre-keys/7" := by
    change signedPreKeyFile 7 = _; unfold signedPreKeyFile; rw [h7, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile (compRecordsReal interp setup7003).kpkId =
      "last-resort-kyber-pre-keys/9" := by
    change lastResortKyberPreKeyFile 9 = _; unfold lastResortKyberPreKeyFile; rw [h9, toString_nine]; rfl
  have hbkF : baseKeysFile (compRecordsReal interp setup7003).kpkId =
      "last-resort-kyber-pre-keys/9.base-keys" := by
    change baseKeysFile 9 = _; unfold baseKeysFile; rw [h9, toString_nine]; rfl
  unfold commonFiles bobPreKeyFiles dcpBobBaseFiles
  rw [haddr, textBytes_eq_textBytesFast, hspkF, hkpkF, hbkF]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
    ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf,
    show (compRecordsReal interp setup7003).alice = "alice" from rfl,
    show (compRecordsReal interp setup7003).withOpk = false from rfl,
    hba, ↓reduceIte, Bool.false_eq_true, List.append_nil, hs0, hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb,
    pubBytes_of_realPrimsMatch hReal hs, hpa, hpb, hps]
  rfl

private theorem validDcpCall0Files_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidDcpCall0Files files0 = true) : ∀ x ∈ files0, CliFilePath x.1 := by
  unfold ValidDcpCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

private theorem validDcpCall0Files_scrub_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidDcpCall0Files files0 = true) : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
  fun x hx => validDcpCall0Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validDcpCall0Files_scrub_bounded {files0 : List (String × HwBytes)}
    (h : ValidDcpCall0Files files0 = true) : FilesBounded (filesOf (scrubList files0)) := by
  apply filesBounded_of_cliFilePaths (validDcpCall0Files_scrub_cliFilePath h)
  unfold ValidDcpCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

private theorem validDcpCall0Files_alice_records_ne_none {files0 : List (String × HwBytes)}
    (h : ValidDcpCall0Files files0 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    ({ dirs := fun q => if q = "alice" then filesOf (scrubList files0)
                        else if q = "bob" then bDir else fun _ => none
       sent, bobOff } : CliTurn).records r "alice" ≠ none := by
  have hsp : sessionPathOf r "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by
    decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by
    decide +kernel
  have hf : filesOf (scrubList files0) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) := by
    rw [cliFilesOf_eq_evalAt (validDcpCall0Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidDcpCall0Files at h
  simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

private theorem validDcpCall2Files_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidDcpCall2Files files2 = true) : ∀ x ∈ files2, CliFilePath x.1 := by
  unfold ValidDcpCall2Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1 x hx)

private theorem validDcpCall2Files_scrub_cliFilePath {files2 : List (String × HwBytes)}
    (h : ValidDcpCall2Files files2 = true) : ∀ x ∈ scrubList files2, CliFilePath x.1 :=
  fun x hx => validDcpCall2Files_cliFilePath h x (List.mem_of_mem_filter hx)

private theorem validDcpCall2Files_scrub_bounded {files2 : List (String × HwBytes)}
    (h : ValidDcpCall2Files files2 = true) : FilesBounded (filesOf (scrubList files2)) := by
  apply filesBounded_of_cliFilePaths (validDcpCall2Files_scrub_cliFilePath h)
  unfold ValidDcpCall2Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.2 x hx)

/-! ## Turn-Transition, Stdin-Bound, and 4-Call `ImplHalf` Assembly -/

private def mkInp (c : CliCall) (base : List (String × HwBytes)) : Inputs where
  argv := c.cmd.argv
  dirs := partyDirs ++ (match c.cmd with | .init _ dir => [dir] | _ => [])
  files := base ++ c.extra
  stdin := c.stdin

private def mkTurn (aDir bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) : CliTurn where
  dirs := fun q => if q = "alice" then aDir else if q = "bob" then bDir else fun _ => none
  sent := sent
  bobOff := bobOff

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

private theorem dcpInp0_eq_mkInp : dcpInp0 = mkInp dcpCall0 (dcpAliceBaseFiles setup7003) := by
  simp [dcpInp0, mkInp, dcpCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem dcpInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    dcpInp1 files0 = mkInp dcpCall1 (scrubList files0) := by
  simp [dcpInp1, mkInp, dcpCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem dcpInp2_eq_mkInp : dcpInp2 = mkInp dcpCall2 (dcpBobBaseFiles setup7003) := by
  simp [dcpInp2, mkInp, dcpCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem dcpInp3_eq_mkInp (files2 : List (String × HwBytes)) :
    dcpInp3 files2 = mkInp dcpCall3 (scrubList files2) := by
  simp [dcpInp3, mkInp, dcpCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_real_eq_mkTurn_7003 {interp : ExternInterpretation}
    (hPlaus : setup7003.Plausible) (hReal : RealPrimsMatch interp) :
    CliTurn.init (initDirs interp (compRecordsReal interp setup7003)) =
      mkTurn (filesOf (dcpAliceBaseFiles setup7003)) (filesOf (dcpBobBaseFiles setup7003)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsReal interp setup7003).alice = "alice" from rfl,
    show (compRecordsReal interp setup7003).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_real_eq_7003 hPlaus hReal]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_real_eq_7003 hPlaus hReal]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn_real {r : ProtocolSetup} (hb : r.bob = "bob")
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

private theorem bobBaseFiles_no_session (w : PQXDHSpqrSetup)
    (hfp : ∀ x ∈ dcpBobBaseFiles w, CliFilePath x.1) :
    filesOf (dcpBobBaseFiles w) bobSessPath = none := by
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by
    decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by
    decide +kernel
  rw [cliFilesOf_eq_evalAt hfp]
  simp only [hnot_stdio, ↓reduceIte, hnot_empty, Bool.false_eq_true]
  apply cliEvalAt_idle
  intro x hx heq
  unfold dcpBobBaseFiles at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only at heq; exact absurd heq (by decide))

open Classical in
private theorem after_bob_no_session_mkTurn_real {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes}
    {c : CliCall} {out : HwBytes}
    (hp : c.party = "bob")
    (hcmd : ∃ peer, c.cmd = .recv peer)
    (hNoSess : bDir bobSessPath = none) :
    (mkTurn aDir bDir sent false).after r c 0 out outDir =
      mkTurn aDir (scrub outDir) sent false := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf r "bob" = bobSessPath := by
    unfold sessionPathOf peerOf peerNameOf
    rw [ha, ite_eq_right hba, sessionFile_aliceUuid_eq]
  have hrecNone : (mkTurn aDir bDir sent false).records r "bob" = none := by
    have hdir : (mkTurn aDir bDir sent false).dirs "bob" = bDir := by
      unfold mkTurn; dsimp only; rw [ite_eq_right hba, ite_eq_left rfl]
    unfold CliTurn.records
    rw [hdir, hsp, hNoSess]
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, _, _, _, rec_, hrec, _⟩
    rw [hb] at hrec
    change (mkTurn aDir bDir sent false).records r "bob" = some rec_ at hrec
    rw [hrecNone] at hrec
    nomatch hrec
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch r (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after
  rw [hbob]
  rcases hcmd with ⟨peer, hcmd⟩
  refine cliTurn_mk_eq (funext fun q => ?_) (by rw [hcmd]; exact List.append_nil sent) rfl
  rw [hp]
  by_cases hqa : q = "alice"
  · subst hqa
    have hab : ("alice" : String) ≠ "bob" := by decide
    rw [ite_eq_right hab]
    unfold mkTurn
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · by_cases hqb : q = "bob"
    · subst hqb
      rw [ite_eq_left rfl]
      rw [ite_eq_right hba, ite_eq_left rfl]
    · rw [ite_eq_right hqb]
      unfold mkTurn
      dsimp only
      rw [ite_eq_right hqa, ite_eq_right hqb, ite_eq_right hqa, ite_eq_right hqb]

private theorem dcpBundle_blob_eq :
    bundleBlob (dcpBundle setup7003) = bun0Bytes := by
  rfl_kernel

private theorem dcpC1Out_head_eq : dcpC1Out.head? = some 0x03#8 := by
  decide

private theorem dcpC1Out_head_ne_whisper : dcpC1Out.head? ≠ some wireWhisperTag := by
  rw [dcpC1Out_head_eq]; decide

private theorem dcp_pqFromHonest :
    ∀ q, parsePreKeyWire dcpC1Out = some q →
      PqFromHonest (sentBody dcpC1Out).toList q.message := by
  intro q hq m hm
  cases h : dcpC1Out with
  | nil =>
    have hh := dcpC1Out_head_eq
    rw [h] at hh
    nomatch hh
  | cons t body =>
    have ht : t = 0x03#8 := by
      have hh := dcpC1Out_head_eq
      rw [h] at hh
      exact Option.some.inj hh
    have hne : t ≠ wireWhisperTag := by rw [ht]; decide
    have hsb : sentBody (t :: body) = some q.message := by
      unfold sentBody
      dsimp only
      rw [ite_eq_right hne, ← h, hq]
      rfl
    rw [hsb]
    exact ⟨q.message, List.mem_singleton_self _, m, hm, rfl⟩

/-- Direct-ELF real-primitive `ImplHalf` (`elfRel`, zero `RealHooksAgreeOnInput` guards) for
`DecryptCloneNotPersistedCli` from four concrete CLI runs (`alice init`, `alice send`,
`bob recv` #1, `bob recv` #2 replay). -/
theorem impl_half_real_of_four_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidDcpCall0Files files0 = true)
    (_hValid1 : ValidDcpCall1Files files1 = true)
    (hValid2 : ValidDcpCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs dcpInp0 = some (dcpOut0 files0))
    (hRun1 : cliRunElf H addrs (dcpInp1 files0) = some (dcpOut1 files1))
    (hRun2 : cliRunElf H addrs dcpInp2 = some (dcpOut2 files2))
    (hRun3 : cliRunElf H addrs (dcpInp3 files2) = some (dcpOut3 files3)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned
        Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli.trace := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let w := setup7003
  let r := compRecordsReal interp w
  have hPlaus : w.Plausible := by decide +kernel
  have hSpkId : w.spkId = 7 := rfl
  have hKpkId : w.kpkId = 9 := rfl
  have hFits := cliSetupMatchesRealPinned_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← m1Events_eq]
    have hHonBun : HonestBundleDir interp r (dcpBundle w) := by
      rw [← honestPublicBundle_real_eq_7003 hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceFp : ∀ x ∈ dcpAliceBaseFiles w, CliFilePath x.1 := by
      rw [← commonFiles_alice_real_eq_7003 hPlaus hReal]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ dcpBobBaseFiles w, CliFilePath x.1 := by
      rw [← bobFiles_real_eq_7003 hPlaus hReal]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl hSpkId hKpkId x h2
    have hAliceBd : FilesBounded (filesOf (dcpAliceBaseFiles w)) := by
      rw [← commonFiles_alice_real_eq_7003 hPlaus hReal]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (dcpBobBaseFiles w)) := by
      rw [← bobFiles_real_eq_7003 hPlaus hReal]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl hSpkId hKpkId x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf rfl x h2
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hStdinRecv : checkRecvStdinBounded dcpC1Out = true := by decide +kernel
    let t0 := mkTurn (filesOf (dcpAliceBaseFiles w)) (filesOf (dcpBobBaseFiles w)) [] false
    rw [initTurn_real_eq_mkTurn_7003 hPlaus hReal]
    have hVal0 : ValidCall interp r t0 dcpCall0 := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_mkTurn_7003 hPlaus hReal]
        exact initDirs_alice_no_session interp r
      have hc0Len : dcpC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, dcpCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor dcpCall0 (t0.dirs "alice") dcpInp0 := by
      rw [dcpInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths dcpCall0 (dcpAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (dcpBundle w))
        (by rw [← commonFiles_alice_real_eq_7003 hPlaus hReal]
            exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change dcpC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf dcpCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput dcpCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, dcpBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (dcpBobBaseFiles w)) [] false
    have hAfter0 : t0.after r dcpCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validDcpCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall interp r t1 dcpCall1 := by
      have hc1Len : dcpC1Coins.length = 64 := by decide +kernel
      have hptLen : dcpC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, dcpCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen,
        validDcpCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validDcpCall0Files_alice_records_ne_none hValid0 rfl (filesOf (dcpBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor dcpCall1 (t1.dirs "alice") (dcpInp1 files0) := by
      rw [dcpInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths dcpCall1 (scrubList files0)
        (validDcpCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidDcpCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change dcpC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf dcpCall1 (some (0, dcpC1Out)) = ev1_m1 := by
      unfold runEventOf runInput dcpCall1 ev1_m1
      rw [pt1M1Raw_eq, coins1Raw_eq, out1M1Raw_eq]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (dcpBobBaseFiles w))
      (sentBody dcpC1Out).toList false
    have hAfter1 : t1.after r dcpCall1 0 dcpC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real rfl rfl
    have hVal2 : ValidCall interp r t2 dcpCall2 := by
      have hc2Len : dcpC2Coins.length = 32 := by decide +kernel
      have hdir2 : t2.dirs "bob" = filesOf (dcpBobBaseFiles w) := by
        unfold t2 mkTurn; dsimp only; rw [ite_eq_right hba, ite_eq_left rfl]
      dsimp only [ValidCall, BobCallAllowed, dcpCall2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdinRecv,
        hdir2 ▸ hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl dcpC1Out_head_ne_whisper, dcp_pqFromHonest⟩⟩
    have hInp2 : InputsFor dcpCall2 (t2.dirs "bob") dcpInp2 := by
      have hdir2 : t2.dirs "bob" = filesOf (dcpBobBaseFiles w) := by
        unfold t2 mkTurn; dsimp only; rw [ite_eq_right hba, ite_eq_left rfl]
      rw [hdir2, dcpInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths dcpCall2 (dcpBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_real_eq_7003 hPlaus hReal]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change dcpC2Coins.length < 2 ^ 31; decide +kernel)
    have hEv2 : runEventOf dcpCall2 (some (0, dcpC2Out)) = ev2_m1 := by
      unfold runEventOf runInput dcpCall2 ev2_m1
      rw [out1M1Raw_eq, coins2Raw_eq, pt1M1Raw_eq]
      rfl
    let t3 := mkTurn (scrub (filesOf files1)) (filesOf (scrubList files2))
      (sentBody dcpC1Out).toList false
    have hAfter2 : t2.after r dcpCall2 0 dcpC2Out (filesOf files2) = t3 := by
      rw [after_bob_no_session_mkTurn_real rfl rfl rfl ⟨⟨aliceUuid, 1⟩, rfl⟩
            (bobBaseFiles_no_session w hBobFp),
          scrub_filesOf_eq_filesOf_scrubList (validDcpCall2Files_cliFilePath hValid2)]
    have hVal3 : ValidCall interp r t3 dcpCall3 := by
      have hc3Len : dcpC3Coins.length = 32 := by decide +kernel
      have hdir3 : t3.dirs "bob" = filesOf (scrubList files2) := by
        unfold t3 mkTurn; dsimp only; rw [ite_eq_right hba, ite_eq_left rfl]
      dsimp only [ValidCall, BobCallAllowed, dcpCall3]
      refine ⟨hc3Len, stdinBounded_recv_of_check hStdinRecv,
        hdir3 ▸ validDcpCall2Files_scrub_bounded hValid2, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl dcpC1Out_head_ne_whisper, dcp_pqFromHonest⟩⟩
    have hInp3 : InputsFor dcpCall3 (t3.dirs "bob") (dcpInp3 files2) := by
      have hdir3 : t3.dirs "bob" = filesOf (scrubList files2) := by
        unfold t3 mkTurn; dsimp only; rw [ite_eq_right hba, ite_eq_left rfl]
      rw [hdir3, dcpInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths dcpCall3 (scrubList files2)
        (validDcpCall2Files_scrub_cliFilePath hValid2) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid2; unfold ValidDcpCall2Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.2 x hx))
        (fun _ h => nomatch h)
        (by change dcpC3Coins.length < 2 ^ 31; decide +kernel)
    have hEv3 : runEventOf dcpCall3 (some (0, dcpC3Out)) = ev3_m1 := by
      unfold runEventOf runInput dcpCall3 ev3_m1
      rw [out1M1Raw_eq, coins3M1Raw_eq, pt1M1Raw_eq]
      rfl
    unfold m1Events
    rw [← hEv0, ← hEv1, ← hEv2, ← hEv3]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    rw [hAfter2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 ?_
    exact CliTraces.done _
  · rw [← m1Events_eq]
    exact invertsGuarded_of_noInverts rfl

/-- Corollary weakening `CliSetupMatchesRealPinned` to `CliSetupMatchesReal`. -/
theorem impl_half_real_unpinned_of_four_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 : List (String × HwBytes))
    (hValid0 : ValidDcpCall0Files files0 = true)
    (hValid1 : ValidDcpCall1Files files1 = true)
    (hValid2 : ValidDcpCall2Files files2 = true)
    (hRun0 : cliRunElf H addrs dcpInp0 = some (dcpOut0 files0))
    (hRun1 : cliRunElf H addrs (dcpInp1 files0) = some (dcpOut1 files1))
    (hRun2 : cliRunElf H addrs dcpInp2 = some (dcpOut2 files2))
    (hRun3 : cliRunElf H addrs (dcpInp3 files2) = some (dcpOut3 files3)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal
        Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli.trace := by
  obtain ⟨iw, r, hfits, hrest⟩ := impl_half_real_of_four_calls_elf H addrs
    files0 files1 files2 files3 hValid0 hValid1 hValid2 hRun0 hRun1 hRun2 hRun3
  exact ⟨iw, r, hfits.1, hrest⟩

end

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.ImplTrace
