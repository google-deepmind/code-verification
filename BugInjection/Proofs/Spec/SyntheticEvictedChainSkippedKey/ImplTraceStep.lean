/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.I0Laws -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.TraceEvents -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvChainUnreach -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuardCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceCalls -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceValid -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard

/-!
# Generic Step, `InputsEquiv`, and `CliTurn` Bridges for `EvictedChainSkippedKeyCli`

Provides reusable proof combinators so `ImplTrace.lean` chains all 25 CLI calls without duplicating
unpackers or `sent`-list membership proofs:
- Setup & fits witness (`evCompFitsPinned_evHooks`, base directory bridges, `initTurn_eq_mkTurn`)
- Generic `ValidSameFiles` and `ValidSixChainFiles` unpackers (for Alice and Bob)
- Vacuous 6-chain `RealHooksAgreeOnInput` dischargers (Call 22 Alice and Call 24 Bob)
- Generic `InputsEquiv` bridges (`inputsEquiv_send_of_validSame`, `inputsEquiv_recvWhisper_of_validSame`)
- Base call `InputsEquiv` bridges (`evInp0_inputsEquiv`, `evInp3_inputsEquiv`)
- `PqFromHonest` and `sentBody` helpers + generic `CliTurn.after` transition lemmas
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceStep

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (FsPath normalizePath)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (wirePrekey wireWhisper)
open CryptoVerification.SignalSession (
  Inputs PqParty baseKeysFile coinsFile filesOf lastResortKyberPreKeyFile pqInitInputs pqRecvInputs
  pqSendInputs signedPreKeyFile stdioPaths
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (
  PqFromHonest ProtocolSetup ProtocolSetupWF parsePreKeyWire pubBytes secretBytes sentBody
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTurn DirectorySnapshot FilesBounded HonestBundleDir InputsFor
  PreKeyNoMatch RealHooksAgreeOnInput StdinBounded ValidCall addrOf aliceUuid bobPreKeyFiles
  bobUuid bundleBlob commonFiles idSecret initDirs nameOf peerIdSecret peerNameOf peerOf regIdOf
  scrub sessionPathOf
)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  checkRecvStdinBounded mkInp mkTurn sameCliEval scrubList scrub_filesOf_eq_filesOf_scrubList
  sessionFile_bobUuid_eq stdinBounded_recv_of_check textBytes_eq_textBytesFast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  encodeDirFast pqInitInputsFast pqInitInputs_eq_fast pqRecvInputsFast pqRecvInputs_eq_fast
  pqSendInputsFast pqSendInputs_eq_fast
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedCompFitsPinned evictedHooks0 evictedI0 evictedLookupPub evictedRecordsI0
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws (
  evictedI0_cryptoEquationsHold evictedI0_externContractsHoldCli evictedI0_gamma_kemPk
  evictedI0_gamma_randTerm_pos evictedI0_gamma_sign evictedI0_hooksAgree
  evictedI0_kyberCorrectOn evictedI0_pubCanonical evictedI0_torsionShiftsRejected
  evictedRecordsI0_ne evictedRecordsI0_randomsAt
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (
  aliceSessPath bobSessPath evP0 realHooksAgreeOnInput_of_nonInit_sixRecvChains
  realHooksAgreeOnInput_of_nonInit_sixRecvChains_alice
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  evAlice0 evBob0 evBundleFields evRc3 evTape0
  evAlice1Files evAlice2Files evAlice3Files evAlice4Files evAlice5Files evAlice6Files
  evAlice7Files evAlice8Files evAlice9Files evAlice10Files evAlice11Files
  evBob1Files evBob2Files evBob3Files evBob4Files evBob5Files evBob6Files
  evBob7Files evBob8Files evBob9Files evBob10Files
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body2Bytes bun0Bytes out1Bytes out2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evAliceBaseFiles evBobBaseFiles evBundle evInp0 evInp3 evSetup
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidSameFiles ValidSixChainFiles
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath cliEvalAt cliEvalAt_idle
  cliFilesOf_eq_evalAt cliStepAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
  commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
  honestBundleDir_honestPublicBundle honestPublicBundle inputsFor_of_cliFilePaths
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## Setup, Records, and `evictedCompFitsPinned` Witness Lemmas -/

theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl

theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

theorem sessionFile_aliceUuid_eq :
    CryptoVerification.SignalSession.sessionFile ⟨aliceUuid, 1⟩ = bobSessPath := by
  simp [CryptoVerification.SignalSession.sessionFile, CryptoVerification.SignalSession.Address.text,
    aliceUuid, bobSessPath, nat_repr_one]

theorem sessionFile_bobUuid_eq' :
    CryptoVerification.SignalSession.sessionFile ⟨bobUuid, 1⟩ = aliceSessPath := by
  exact sessionFile_bobUuid_eq

private theorem evRecordsI0_secrets (w : PQXDHSpqrSetup) :
    secretBytes (evictedRecordsI0 w) 0 = w.aliceId ∧
    secretBytes (evictedRecordsI0 w) 1 = w.bobId ∧
    secretBytes (evictedRecordsI0 w) 2 = w.spk ∧
    secretBytes (evictedRecordsI0 w) 3 = fillFresh 11 64 ∧
    secretBytes (evictedRecordsI0 w) 4 = fillFresh 16 64 ∧
    secretBytes (evictedRecordsI0 w) 5 = fillFresh 17 64 := by
  have hR := evictedRecordsI0_randomsAt w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh])

private theorem evRecordsI0_opaque (w : PQXDHSpqrSetup) :
    (evictedRecordsI0 w).opaqueBytes
        (DY.Libsignal.Composed.Refinement.setupPublic (evictedRecordsI0 w) 5) = w.spkSig ∧
    (evictedRecordsI0 w).opaqueBytes
        (DY.Libsignal.Composed.Refinement.setupPublic (evictedRecordsI0 w) 6) = w.kyberPk ∧
    (evictedRecordsI0 w).opaqueBytes
        (DY.Libsignal.Composed.Refinement.setupPublic (evictedRecordsI0 w) 7) = w.kyberPkSig := by
  have h5 := Symbolic.Swarm.CREF.b1_setupPublic_5 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  have h6 := Symbolic.Swarm.CREF.b1_setupPublic_6 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  have h7 := Symbolic.Swarm.CREF.b1_setupPublic_7 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  refine ⟨?_, ?_, ?_⟩
  · rw [h5]
    show DY.Libsignal.Composed.Refinement.gamma evictedI0 w.compSem w.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if DY.Libsignal.Composed.Refinement.gamma evictedI0 w.compSem w.compGhost
        (DY.Libsignal.Composed.Refinement.randTerm 11 64) = fillFresh 11 64
      then _ else _) = _
    rw [evictedI0_gamma_randTerm_pos w 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  · rw [h6]
    show DY.Libsignal.Composed.Refinement.gamma evictedI0 w.compSem w.compGhost _ = _
    rw [evictedI0_gamma_kemPk]; rfl
  · rw [h7]
    show DY.Libsignal.Composed.Refinement.gamma evictedI0 w.compSem w.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if DY.Libsignal.Composed.Refinement.gamma evictedI0 w.compSem w.compGhost
        (DY.Libsignal.Composed.Refinement.randTerm 17 64) = fillFresh 11 64
      then _ else _) = _
    rw [evictedI0_gamma_randTerm_pos w 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, Symbolic.BugInjection.fillFresh_ne_11_17]

private theorem evRecordsI0_wf_of_plausible (w : PQXDHSpqrSetup) (h : w.Plausible)
    (hw : w.withOpk = false := by rfl) :
    ProtocolSetupWF (evictedRecordsI0 w) := by
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _, _⟩ := h
  obtain ⟨o5, o6, o7⟩ := evRecordsI0_opaque w
  have hR := evictedRecordsI0_randomsAt w
  refine ⟨evictedRecordsI0_ne w, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
  · rw [hR]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [evictedRecordsI0, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
  · rw [hR]
    simpa [hw, evictedRecordsI0, PQXDHSpqrSetup.fresh] using hnd
  · exact (congrArg List.length o5).trans hss
  · exact (congrArg List.length o6).trans hk
  · exact (congrArg List.length o7).trans hks
  · exact hslice.trans o6.symm

theorem evCompFitsPinned_evHooks :
    evictedCompFitsPinned (evictedI0, evictedHooks0) (evictedRecordsI0 evSetup) := by
  have hPlaus : evSetup.Plausible := by decide +kernel
  have hwf := evRecordsI0_wf_of_plausible evSetup hPlaus rfl
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := evRecordsI0_secrets evSetup
  obtain ⟨o5, o6, o7⟩ := evRecordsI0_opaque evSetup
  exact ⟨⟨⟨hwf, rfl, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
      evictedI0_cryptoEquationsHold, evictedI0_pubCanonical,
      evictedI0_kyberCorrectOn (evictedRecordsI0 evSetup) evSetup.kyberCts⟩,
     rfl, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩,
     evictedI0_torsionShiftsRejected, (fun _ h => nomatch h)⟩,
    evictedI0_externContractsHoldCli, evictedI0_hooksAgree⟩

private theorem pubBytes_evI0_eq (sk : HwBytes) :
    pubBytes evictedI0 sk = evictedLookupPub (DY.Libsignal.Composed.Refinement.clamp sk) := rfl

theorem honestPublicBundle_eq_evBundle (w : PQXDHSpqrSetup) :
    honestPublicBundle evictedI0 (evictedRecordsI0 w) = evBundle w := by
  obtain ⟨_, hs1, hs2, _, _, _⟩ := evRecordsI0_secrets w
  obtain ⟨o5, o6, o7⟩ := evRecordsI0_opaque w
  unfold honestPublicBundle evBundle
  rw [hs1, hs2, o5, o6, o7, pubBytes_evI0_eq, pubBytes_evI0_eq]
  rfl

theorem commonFiles_alice_eq_evAliceBaseFiles (w : PQXDHSpqrSetup) :
    commonFiles evictedI0 (evictedRecordsI0 w) "alice" = evAliceBaseFiles w := by
  obtain ⟨hs0, hs1, _, _, _, _⟩ := evRecordsI0_secrets w
  have haddr : (addrOf (evictedRecordsI0 w) "alice").text =
      "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, evictedRecordsI0, aliceUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  unfold commonFiles evAliceBaseFiles
  rw [haddr, textBytes_eq_textBytesFast]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    regIdOf, peerNameOf,
    show (evictedRecordsI0 w).alice = "alice" from rfl, ↓reduceIte,
    hs0, hs1, pubBytes_evI0_eq]
  rfl

theorem bobFiles_eq_evBobBaseFiles (w : PQXDHSpqrSetup)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) :
    commonFiles evictedI0 (evictedRecordsI0 w) "bob" ++ bobPreKeyFiles evictedI0 (evictedRecordsI0 w) =
      evBobBaseFiles w := by
  obtain ⟨hs0, hs1, hs2, _, _, _⟩ := evRecordsI0_secrets w
  obtain ⟨o5, o6, o7⟩ := evRecordsI0_opaque w
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddr : (addrOf (evictedRecordsI0 w) "bob").text =
      "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, evictedRecordsI0, hba, bobUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  have hspkIdR : (evictedRecordsI0 w).spkId = w.spkId := rfl
  have hkpkIdR : (evictedRecordsI0 w).kpkId = w.kpkId := rfl
  have h7 : (7 : BitVec 32).toNat = 7 := rfl
  have h9 : (9 : BitVec 32).toNat = 9 := rfl
  have hspkF : signedPreKeyFile (evictedRecordsI0 w).spkId = "signed-pre-keys/7" := by
    rw [hspkIdR, hSpk]; unfold signedPreKeyFile; rw [h7, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile (evictedRecordsI0 w).kpkId =
      "last-resort-kyber-pre-keys/9" := by
    rw [hkpkIdR, hKpk]; unfold lastResortKyberPreKeyFile; rw [h9, toString_nine]; rfl
  have hbkF : baseKeysFile (evictedRecordsI0 w).kpkId =
      "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkIdR, hKpk]; unfold baseKeysFile; rw [h9, toString_nine]; rfl
  unfold commonFiles bobPreKeyFiles evBobBaseFiles
  rw [haddr, textBytes_eq_textBytesFast, hspkF, hkpkF, hbkF]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
    ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf,
    show (evictedRecordsI0 w).alice = "alice" from rfl,
    show (evictedRecordsI0 w).withOpk = false from rfl,
    hba, ↓reduceIte, Bool.false_eq_true, List.append_nil,
    hs0, hs1, hs2, o5, o6, o7, pubBytes_evI0_eq]
  rfl

theorem bobBaseFiles_no_session (aDir : DirectorySnapshot) (sent : List HwBytes)
    (bobOff : Bool) :
    (mkTurn aDir (filesOf (evBobBaseFiles evSetup)) sent bobOff).records
        (evictedRecordsI0 evSetup) "bob" = none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf (evictedRecordsI0 evSetup) "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, evictedRecordsI0, hba, sessionFile_aliceUuid_eq]
  have hfp : ∀ x ∈ evBobBaseFiles evSetup, CliFilePath x.1 := by
    have hall : ((evBobBaseFiles evSetup).all fun f => decide (CliFilePath f.1)) = true := by
      decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (evBobBaseFiles evSetup) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (evBobBaseFiles evSetup) := by
    rw [cliFilesOf_eq_evalAt hfp]
    simp [hnot_stdio, hnot_empty]
  have hev : cliEvalAt (normalizePath bobSessPath) none (evBobBaseFiles evSetup) = none := by
    decide +kernel
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf, hev]

set_option maxRecDepth 4000000 in
theorem evBundle_blob_eq : bundleBlob (evBundle evSetup) = bun0Bytes := by
  rfl_kernel

/-! ## Generic `ValidSameFiles` & `ValidSixChainFiles` Unpackers -/

theorem validSameFiles_cliFilePath {sessPath : String} {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles sessPath refFiles files = true) : ∀ x ∈ files, CliFilePath x.1 := by
  unfold ValidSameFiles at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

theorem validSameFiles_scrub_cliFilePath {sessPath : String} {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles sessPath refFiles files = true) :
    ∀ x ∈ scrubList files, CliFilePath x.1 :=
  fun x hx => validSameFiles_cliFilePath h x (List.mem_of_mem_filter hx)

theorem validSameFiles_scrub_len {sessPath : String} {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles sessPath refFiles files = true) :
    ∀ x ∈ scrubList files, x.2.length < 2 ^ 31 := by
  unfold ValidSameFiles at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

theorem validSameFiles_scrub_bounded {sessPath : String} {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles sessPath refFiles files = true) :
    FilesBounded (filesOf (scrubList files)) :=
  filesBounded_of_cliFilePaths (validSameFiles_scrub_cliFilePath h) (validSameFiles_scrub_len h)

theorem validSameFiles_sameCliEval {sessPath : String} {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles sessPath refFiles files = true) :
    sameCliEval (scrubList files) refFiles = true := by
  unfold ValidSameFiles at h; simp only [Bool.and_eq_true] at h; exact h.2.2

theorem validSameFiles_alice_records_ne_none {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles aliceSessPath refFiles files = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn (filesOf (scrubList files)) bDir sent bobOff).records
        (evictedRecordsI0 evSetup) "alice" ≠ none := by
  have hsp : sessionPathOf (evictedRecordsI0 evSetup) "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, evictedRecordsI0, sessionFile_bobUuid_eq']
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files) := by
    rw [cliFilesOf_eq_evalAt (validSameFiles_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidSameFiles at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2.1
  unfold CliTurn.records mkTurn
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

theorem validSameFiles_bob_records_ne_none {refFiles files : List (String × HwBytes)}
    (h : ValidSameFiles bobSessPath refFiles files = true)
    (aDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn aDir (filesOf (scrubList files)) sent bobOff).records
        (evictedRecordsI0 evSetup) "bob" ≠ none := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hsp : sessionPathOf (evictedRecordsI0 evSetup) "bob" = bobSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, evictedRecordsI0, hba, sessionFile_aliceUuid_eq]
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files) bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (scrubList files) := by
    rw [cliFilesOf_eq_evalAt (validSameFiles_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidSameFiles at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2.1
  unfold CliTurn.records mkTurn
  simp only [hba, ↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

theorem validSixChainFiles_cliFilePath {sessPath : String} {files : List (String × HwBytes)}
    (h : ValidSixChainFiles sessPath files = true) : ∀ x ∈ files, CliFilePath x.1 := by
  unfold ValidSixChainFiles at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

theorem validSixChainFiles_scrub_cliFilePath {sessPath : String} {files : List (String × HwBytes)}
    (h : ValidSixChainFiles sessPath files = true) : ∀ x ∈ scrubList files, CliFilePath x.1 :=
  fun x hx => validSixChainFiles_cliFilePath h x (List.mem_of_mem_filter hx)

theorem validSixChainFiles_scrub_len {sessPath : String} {files : List (String × HwBytes)}
    (h : ValidSixChainFiles sessPath files = true) :
    ∀ x ∈ scrubList files, x.2.length < 2 ^ 31 := by
  unfold ValidSixChainFiles at h; simp only [Bool.and_eq_true] at h
  intro x hx; exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

theorem validSixChainFiles_scrub_bounded {sessPath : String} {files : List (String × HwBytes)}
    (h : ValidSixChainFiles sessPath files = true) :
    FilesBounded (filesOf (scrubList files)) :=
  filesBounded_of_cliFilePaths (validSixChainFiles_scrub_cliFilePath h)
    (validSixChainFiles_scrub_len h)

theorem validSixChainFiles_alice_records_ne_none {files : List (String × HwBytes)}
    (h : ValidSixChainFiles aliceSessPath files = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    (mkTurn (filesOf (scrubList files)) bDir sent bobOff).records
        (evictedRecordsI0 evSetup) "alice" ≠ none := by
  have hsp : sessionPathOf (evictedRecordsI0 evSetup) "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, evictedRecordsI0, sessionFile_bobUuid_eq']
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files) := by
    rw [cliFilesOf_eq_evalAt (validSixChainFiles_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidSixChainFiles at h; simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records mkTurn
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec.1.1]

theorem coinsFile_cliFilePath (c : HwBytes) :
    ∀ x ∈ ([(coinsFile, c)] : List (String × HwBytes)), CliFilePath x.1 := by
  have h : decide (CliFilePath coinsFile) = true := by decide +kernel
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact of_decide_eq_true h

theorem realHooksAgreeOnInput_of_validSixChain_alice {files : List (String × HwBytes)}
    {coins : HwBytes} {inp : Inputs}
    (hValid : ValidSixChainFiles aliceSessPath files = true)
    (hne_init : inp.argv.head? ≠ some "init")
    (hfiles : inp.files = scrubList files ++ [(coinsFile, coins)]) :
    RealHooksAgreeOnInput evictedHooks0 inp := by
  have hfp_all : ∀ x ∈ scrubList files ++ [(coinsFile, coins)], CliFilePath x.1 := by
    intro x hx
    exact (List.mem_append.mp hx).elim
      (validSixChainFiles_scrub_cliFilePath hValid x)
      (coinsFile_cliFilePath coins x)
  have hnot_stdio : normalizePath aliceSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hne_coins : normalizePath aliceSessPath ≠ normalizePath coinsFile := by decide
  have hf_eq : filesOf inp.files aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files) := by
    rw [hfiles, cliFilesOf_eq_evalAt hfp_all]
    simp only [hnot_stdio, ↓reduceIte, hnot_empty, Bool.false_eq_true]
    unfold cliEvalAt
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, cliStepAt, hne_coins, ↓reduceIte]
  have hV := hValid
  unfold ValidSixChainFiles at hV; simp only [Bool.and_eq_true] at hV
  have hrec := hV.2
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrec
    exact realHooksAgreeOnInput_of_nonInit_sixRecvChains_alice hne_init (hf_eq.trans hev)
      hrec.1.2 hrec.2

theorem realHooksAgreeOnInput_of_validSixChain_bob {files : List (String × HwBytes)}
    {coins : HwBytes} {inp : Inputs}
    (hValid : ValidSixChainFiles bobSessPath files = true)
    (hne_init : inp.argv.head? ≠ some "init")
    (hfiles : inp.files = scrubList files ++ [(coinsFile, coins)]) :
    RealHooksAgreeOnInput evictedHooks0 inp := by
  have hfp_all : ∀ x ∈ scrubList files ++ [(coinsFile, coins)], CliFilePath x.1 := by
    intro x hx
    exact (List.mem_append.mp hx).elim
      (validSixChainFiles_scrub_cliFilePath hValid x)
      (coinsFile_cliFilePath coins x)
  have hnot_stdio : normalizePath bobSessPath ∉ stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath bobSessPath).isEmpty = false := by decide +kernel
  have hne_coins : normalizePath bobSessPath ≠ normalizePath coinsFile := by decide
  have hf_eq : filesOf inp.files bobSessPath =
      cliEvalAt (normalizePath bobSessPath) none (scrubList files) := by
    rw [hfiles, cliFilesOf_eq_evalAt hfp_all]
    simp only [hnot_stdio, ↓reduceIte, hnot_empty, Bool.false_eq_true]
    unfold cliEvalAt
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, cliStepAt, hne_coins, ↓reduceIte]
  have hV := hValid
  unfold ValidSixChainFiles at hV; simp only [Bool.and_eq_true] at hV
  have hrec := hV.2
  cases hev : cliEvalAt (normalizePath bobSessPath) none (scrubList files) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrec
    exact realHooksAgreeOnInput_of_nonInit_sixRecvChains hne_init (hf_eq.trans hev)
      hrec.1.2 hrec.2

/-! ## `CliTurn` Transition Lemmas -/

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

theorem initTurn_eq_mkTurn :
    CliTurn.init (initDirs evictedI0 (evictedRecordsI0 evSetup)) =
      mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (evictedRecordsI0 evSetup).alice = "alice" from rfl,
    show (evictedRecordsI0 evSetup).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_eq_evAliceBaseFiles evSetup]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_eq_evBobBaseFiles evSetup rfl rfl]
    · simp [hpa, hpb]

open Classical in
theorem after_alice_mkTurn {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (evictedRecordsI0 evSetup) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (evictedRecordsI0 evSetup) (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (evictedRecordsI0 evSetup) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

open Classical in
theorem after_bob_mkTurn {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "bob")
    (hno : ¬ PreKeyNoMatch (evictedRecordsI0 evSetup) (mkTurn aDir bDir sent false) c) :
    (mkTurn aDir bDir sent false).after (evictedRecordsI0 evSetup) c 0 out outDir =
      mkTurn aDir (scrub outDir)
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (evictedRecordsI0 evSetup) (mkTurn aDir bDir sent false) c) :=
    fun ⟨_, h⟩ => hno h
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (evictedRecordsI0 evSetup) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  have hba : ("bob" : String) ≠ "alice" := by decide
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqb : q = "bob"
  · subst hqb; simp [hba]
  · by_cases hqa : q = "alice" <;> simp [hqb, hqa]

theorem not_preKeyNoMatch_of_send {t : CliTurn} {c : CliCall} {peer} (hcmd : c.cmd = .send peer) :
    ¬ PreKeyNoMatch (evictedRecordsI0 evSetup) t c := by
  rintro ⟨_, ⟨_, hc⟩, _⟩
  rw [hcmd] at hc; nomatch hc

theorem not_preKeyNoMatch_of_whisper {t : CliTurn} {c : CliCall} {body : HwBytes}
    (hstdin : c.stdin = wireWhisperTag :: body) :
    ¬ PreKeyNoMatch (evictedRecordsI0 evSetup) t c := by
  rintro ⟨_, _, hne, _⟩
  exact hne (by rw [hstdin]; rfl)

/-! ## `InputsEquiv` Bridges -/

theorem cliEvalAt_eq_of_sameCliEval {l1 l2 : List (String × HwBytes)}
    (hsame : sameCliEval l1 l2 = true) (q : FsPath) :
    cliEvalAt q none l1 = cliEvalAt q none l2 := by
  unfold sameCliEval at hsame
  obtain ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hsame
  by_cases hm1 : ∃ x ∈ l1, normalizePath x.1 = q
  · obtain ⟨x, hx, hnx⟩ := hm1
    rw [← hnx]
    exact beq_iff_eq.mp (List.all_eq_true.mp ha1 x hx)
  · by_cases hm2 : ∃ x ∈ l2, normalizePath x.1 = q
    · obtain ⟨x, hx, hnx⟩ := hm2
      rw [← hnx]
      exact beq_iff_eq.mp (List.all_eq_true.mp ha2 x hx)
    · rw [cliEvalAt_idle (fun x hx h => hm1 ⟨x, hx, h⟩) none,
          cliEvalAt_idle (fun x hx h => hm2 ⟨x, hx, h⟩) none]

theorem filesOf_append_eq_of_sameCliEval {l1 l2 extra : List (String × HwBytes)}
    (hl1 : ∀ x ∈ l1, CliFilePath x.1) (hl2 : ∀ x ∈ l2, CliFilePath x.1)
    (hex : ∀ x ∈ extra, CliFilePath x.1)
    (hsame : sameCliEval l1 l2 = true) (p : String) :
    filesOf (l1 ++ extra) p = filesOf (l2 ++ extra) p := by
  have hl1' : ∀ x ∈ l1 ++ extra, CliFilePath x.1 := fun x hx =>
    (List.mem_append.mp hx).elim (hl1 x) (hex x)
  have hl2' : ∀ x ∈ l2 ++ extra, CliFilePath x.1 := fun x hx =>
    (List.mem_append.mp hx).elim (hl2 x) (hex x)
  rw [cliFilesOf_eq_evalAt hl1', cliFilesOf_eq_evalAt hl2']
  split
  · rfl
  · split
    · rfl
    · unfold cliEvalAt
      rw [List.foldl_append, List.foldl_append]
      exact congrArg (fun v => extra.foldl _ v) (cliEvalAt_eq_of_sameCliEval hsame (normalizePath p))

theorem inputsEquiv_of_eq {i j j' : Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  ⟨h.1.trans (congrArg Inputs.argv hj.symm),
   h.2.1.trans (congrArg Inputs.dirs hj.symm),
   h.2.2.1.trans (congrArg Inputs.stdin hj.symm),
   fun p => (h.2.2.2 p).trans
     (congrArg (fun x => filesOf x.files p) hj.symm)⟩

theorem cliFilePath_of_all {fs : List (String × HwBytes)}
    (h : (fs.all fun f => decide (CliFilePath f.1)) = true) :
    ∀ x ∈ fs, CliFilePath x.1 :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem inputsEquiv_send_of_validSame {sessPath : String} {st : PqParty}
    {pt : HwBytes} {coins : List.Vector (BitVec 8) 64}
    {prevFiles : List (String × HwBytes)} {inp : Inputs}
    (hValid : ValidSameFiles sessPath (encodeDirFast evP0 st) prevFiles = true)
    (hRefFp : ∀ x ∈ encodeDirFast evP0 st, CliFilePath x.1)
    (hargv : inp.argv = (pqSendInputsFast evP0 st pt coins).argv)
    (hdirs : inp.dirs = (pqSendInputsFast evP0 st pt coins).dirs)
    (hstdin : inp.stdin = pt)
    (hfiles : inp.files = scrubList prevFiles ++ [(coinsFile, coins.toList)]) :
    InputsEquiv inp (pqSendInputs evP0 st pt coins) := by
  refine inputsEquiv_of_eq (pqSendInputs_eq_fast evP0 st pt coins)
    ⟨hargv, hdirs, hstdin, fun p => ?_⟩
  rw [hfiles]
  exact filesOf_append_eq_of_sameCliEval
    (validSameFiles_scrub_cliFilePath hValid) hRefFp
    (coinsFile_cliFilePath coins.toList)
    (validSameFiles_sameCliEval hValid) p

theorem inputsEquiv_recvWhisper_of_validSame {sessPath : String} {st : PqParty}
    {body : HwBytes} {rc : BitVec 256}
    {prevFiles : List (String × HwBytes)} {inp : Inputs}
    (hValid : ValidSameFiles sessPath (encodeDirFast evP0 st) prevFiles = true)
    (hRefFp : ∀ x ∈ encodeDirFast evP0 st, CliFilePath x.1)
    (hargv : inp.argv = (pqRecvInputsFast evP0 st (wireWhisper :: body) rc).argv)
    (hdirs : inp.dirs = (pqRecvInputsFast evP0 st (wireWhisper :: body) rc).dirs)
    (hstdin : inp.stdin = wireWhisper :: body)
    (hfiles : inp.files = scrubList prevFiles ++ [(coinsFile, keyToBytes32 rc)]) :
    InputsEquiv inp (pqRecvInputs evP0 st (wireWhisper :: body) rc) := by
  refine inputsEquiv_of_eq (pqRecvInputs_eq_fast evP0 st (wireWhisper :: body) rc)
    ⟨hargv, hdirs, hstdin, fun p => ?_⟩
  rw [hfiles]
  exact filesOf_append_eq_of_sameCliEval
    (validSameFiles_scrub_cliFilePath hValid) hRefFp
    (coinsFile_cliFilePath (keyToBytes32 rc))
    (validSameFiles_sameCliEval hValid) p

/-! ## `CliFilePath` Certificates for Checkpointed `RealGuardCore` Directories -/

theorem evAlice1Files_cliFilePath : ∀ x ∈ evAlice1Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice2Files_cliFilePath : ∀ x ∈ evAlice2Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice3Files_cliFilePath : ∀ x ∈ evAlice3Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice4Files_cliFilePath : ∀ x ∈ evAlice4Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice5Files_cliFilePath : ∀ x ∈ evAlice5Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice6Files_cliFilePath : ∀ x ∈ evAlice6Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice7Files_cliFilePath : ∀ x ∈ evAlice7Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice8Files_cliFilePath : ∀ x ∈ evAlice8Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice9Files_cliFilePath : ∀ x ∈ evAlice9Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice10Files_cliFilePath : ∀ x ∈ evAlice10Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evAlice11Files_cliFilePath : ∀ x ∈ evAlice11Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)

theorem evBob1Files_cliFilePath : ∀ x ∈ evBob1Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob2Files_cliFilePath : ∀ x ∈ evBob2Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob3Files_cliFilePath : ∀ x ∈ evBob3Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob4Files_cliFilePath : ∀ x ∈ evBob4Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob5Files_cliFilePath : ∀ x ∈ evBob5Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob6Files_cliFilePath : ∀ x ∈ evBob6Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob7Files_cliFilePath : ∀ x ∈ evBob7Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob8Files_cliFilePath : ∀ x ∈ evBob8Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob9Files_cliFilePath : ∀ x ∈ evBob9Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)
theorem evBob10Files_cliFilePath : ∀ x ∈ evBob10Files, CliFilePath x.1 :=
  cliFilePath_of_all (by rfl_kernel)

set_option maxRecDepth 4000000 in
theorem evInp0_inputsEquiv :
    InputsEquiv evInp0 (pqInitInputs evP0 evAlice0 evBundleFields evTape0) :=
  inputsEquiv_of_eq (pqInitInputs_eq_fast evP0 evAlice0 evBundleFields evTape0)
    ⟨by rfl_kernel, by rfl_kernel, rfl,
     fun p => congrArg (fun fs => filesOf fs p)
       (by rfl_kernel :
         evInp0.files = (pqInitInputsFast evP0 evAlice0 evBundleFields evTape0).files)⟩

set_option maxRecDepth 4000000 in
theorem evInp3_inputsEquiv :
    InputsEquiv evInp3 (pqRecvInputs evP0 evBob0 (wirePrekey :: body2Bytes) evRc3) :=
  inputsEquiv_of_eq (pqRecvInputs_eq_fast evP0 evBob0 (wirePrekey :: body2Bytes) evRc3)
    ⟨by rfl_kernel, rfl, by rfl_kernel,
     fun p => congrArg (fun fs => filesOf fs p)
       (by rfl_kernel :
         evInp3.files = (pqRecvInputsFast evP0 evBob0 (wirePrekey :: body2Bytes) evRc3).files)⟩

/-! ## `PqFromHonest` & `sentBody` Helpers -/

theorem sentBody_of_whisper {out body : HwBytes} (h : out = wireWhisperTag :: body) :
    sentBody out = some body := by
  rw [h]; rfl

theorem sentBody_toList_length_le_one (out : HwBytes) :
    (sentBody out).toList.length ≤ 1 := by
  cases sentBody out <;> simp

theorem pqFromHonest_of_mem {sent : List HwBytes} {body : HwBytes} (hmem : body ∈ sent) :
    PqFromHonest sent body :=
  fun m hm => ⟨body, hmem, m, hm, rfl⟩

theorem pqFromHonest_of_prekey_mem {sent : List HwBytes} {out : HwBytes}
    (hne : out.head? ≠ some wireWhisperTag)
    (hmem : ∀ m, sentBody out = some m → m ∈ sent) :
    ∀ q, parsePreKeyWire out = some q → PqFromHonest sent q.message := by
  intro q hq m hm
  have hsb : sentBody out = some q.message := by
    cases hout : out with
    | nil => rw [hout] at hq; simp [parsePreKeyWire] at hq
    | cons t body =>
      have hne' : t ≠ wireWhisperTag := by
        rw [hout] at hne
        intro he; exact hne (congrArg some he)
      unfold sentBody
      simp only [hne', ↓reduceIte]
      change (parsePreKeyWire (t :: body)).map (·.message) = some q.message
      rw [← hout, hq]
      rfl
  exact ⟨q.message, hmem q.message hsb, m, hm, rfl⟩

theorem out1_head_ne_whisper : out1Bytes.head? ≠ some wireWhisperTag := by
  decide +kernel

theorem out2_head_ne_whisper : out2Bytes.head? ≠ some wireWhisperTag := by
  decide +kernel

theorem mem_sentBody_toList {out m : HwBytes} (h : sentBody out = some m) :
    m ∈ (sentBody out).toList := by
  rw [h]; exact List.mem_singleton_self m

theorem mem_append_left_of_forall {sent extra : List HwBytes} {out : HwBytes}
    (h : ∀ m, sentBody out = some m → m ∈ sent) :
    ∀ m, sentBody out = some m → m ∈ sent ++ extra :=
  fun m hm => List.mem_append_left extra (h m hm)

theorem mem_sentBody_append_right {sent : List HwBytes} {out body : HwBytes}
    (hsplit : out = wireWhisperTag :: body) :
    body ∈ sent ++ (sentBody out).toList := by
  apply List.mem_append_right
  rw [sentBody_of_whisper hsplit]
  exact List.mem_singleton_self body

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceStep
