/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.Top
public import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.Top
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519
import Symbolic.Proofs.Swarm.CREF.Sem

/-!
# Real-Primitive `initDirs`, `ValidCall`, and 2-Call `ImplHalf` Assembly

Verifies end-to-end how `ImplPlaced` / `ImplTrace` connects concrete witness setup keys, bundles,
and initial directories to `initDirs interp r` and `ValidCall interp r` under `RealPrimsMatch interp`
(`elfRel`, zero `RealHooksAgreeOnInput` guards):

1. `pubBytes_of_realPrimsMatch`: for any 32-byte secret `sk` and `RealPrimsMatch interp`,
   `pubBytes interp sk = CryptoGames.RFC7748.x25519Pubkey (clamp sk)` (computable RFC 7748 X25519).
2. `compRecordsReal` and `cliSetupMatchesReal_satisfiable`: every `Plausible` `PQXDHSpqrSetup`
   satisfies `CliSetupMatchesReal` at `(interp, realCliHooks)` for the witness of
   `RealPrimsAdmissibleLegacy` (`RealPrimsWitness.real_prims_admissible_witness`).
3. `initTurn_real_eq_mkTurn` & `initTurn_real_eq_ssMkTurn`: `initDirs interp (compRecordsReal interp w)`
   and `honestPublicBundle interp (compRecordsReal interp w)` reduce directly to computable
   `x25519Pubkey`-derived files (`realBundle`, `realAliceBaseFiles`, `realBobBaseFiles`), which
   agree with `ssBundle` / `ssAliceBaseFiles` / `ssBobBaseFiles` by `decide +kernel`
   (`realPubKeysMatchTable_hb`, `realPubKeysMatchTable_ak`, `realPubKeysMatchTable_uo`).
4. `impl_half_real_of_two_calls_elf`, `not_signalSessionSecureReal_ak_of_runs`, and
   `not_signalSessionSecureReal_uo_of_runs`: complete 0-guard real-primitive `ImplHalf` and
   `¬ SignalSessionSecureLegacy` wrappers for `AddrKeyLeakCli` and `UnackPrekeyOmittedCli`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.RecordCodecs
  (IdentityKeyPairStructure SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession
  (CliElfAddrs Inputs Outcome PublicBundle addressFile baseKeysFile bundleDir cliRunElf
   filesOf identityFile identityKeyPairFile lastResortKyberPreKeyFile partyDirs
   registrationIdFile signedPreKeyFile stdioPaths)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (PqFromHonest ProtocolSetup ProtocolSetupWF clamp concretizeAll concretizeKemPk concretizeRandom
   concretizeSign ecKey gamma gamma' kyberKey parsePreKeyWire pubBytes randTerm secretBytes sentBody
   setupPublic setupRandomsAt slice)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot ExternContractsHoldCli
   FilesBounded HonestBundleDir InputsFor PreKeyNoMatch RealPrimsAdmissibleLegacy RealPrimsMatch
   StdinBounded ValidCall addrOf aliceUuid bobPreKeyFiles bobUuid bundleBlob commonFiles
   idSecret initDirs nameOf peerIdSecret peerNameOf peerOf realCliHooks regIdOf runEventOf
   runInput scrub sessionPathOf)
open Symbolic.BugInjection
  (CliSetupMatchesReal PQXDHSpqrSetup SetupMatches cliCompShapeReal fillFresh fillFresh_ne_11_17)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compLookupPub)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast sentWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files aliceSessPath cB_eq_ssC1Coins canonicalPreKey_head_ne_whisper
   canonicalPreKey_of_check checkCanonicalPreKey checkRecvStdinBounded cliCoins0_eq_ssC0Coins
   invertsGuarded_of_noInverts mkInp mkTurn ptB_eq_ssC1Pt scrubList scrub_filesOf_eq_filesOf_scrubList
   sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out sessionFile_bobUuid_eq ssAliceBaseFiles
   ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins ssCall0 ssCall1 ssCall2
   ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check textBytesFast
   textBytes_eq_textBytesFast validCall0Files_alice_records_ne_none validCall0Files_cliFilePath
   validCall0Files_scrub_bounded validCall0Files_scrub_cliFilePath)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   cliEvalAt cliFilesOf_eq_evalAt commonFiles_alice_bounded commonFiles_alice_cliFilePath
   commonFiles_bob_bounded commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths
   honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest honestPublicBundle
   initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)

/-! ## 1. `pubBytes` Under `RealPrimsMatch` & Computable Key-Table Agreement -/

/-- Under `RealPrimsMatch interp`, `pubBytes interp sk` on any 32-byte secret `sk` equals the
computable RFC 7748 public-key function `CryptoGames.RFC7748.x25519Pubkey (clamp sk)`. -/
theorem pubBytes_of_realPrimsMatch {interp : ExternInterpretation} {sk : HwBytes}
    (hReal : RealPrimsMatch interp) (hsk : sk.length = 32) :
    pubBytes interp sk = CryptoGames.RFC7748.x25519Pubkey (clamp sk) := by
  have hcl : (clamp sk).length = 32 := by simp [clamp, hsk]
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, hcl⟩
  have hv : interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList] =
      some (realCliHooks.C.pubKey v).toList := hReal.2.2.2.2.1 v
  unfold pubBytes
  change (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD [] = _
  rw [hv, Option.getD_some]
  rfl

/-- Proposition that the computable RFC 7748 public keys of `w.aliceId`, `w.bobId`, and `w.spk`
match `compLookupPub`. -/
def RealPubKeysMatchTable (w : PQXDHSpqrSetup) : Prop :=
  CryptoGames.RFC7748.x25519Pubkey (clamp w.aliceId) = compLookupPub (clamp w.aliceId) ∧
  CryptoGames.RFC7748.x25519Pubkey (clamp w.bobId) = compLookupPub (clamp w.bobId) ∧
  CryptoGames.RFC7748.x25519Pubkey (clamp w.spk) = compLookupPub (clamp w.spk)

private theorem x25519Pubkey_eq_compLookupPub_of_idx {s : HwBytes} {i : Fin 12}
    (hidx : CliExec.CompHooks0.Interp0.compSecretIdx s = some i)
    (htbl : CliExec.CompHooks0.Interp0.compLookupPub s = compLookupPub s) :
    CryptoGames.RFC7748.x25519Pubkey s = compLookupPub s :=
  (CliExec.CompHooks0RealX25519.compLookupPub_eq_x25519Pubkey_of_secretIdx hidx).symm.trans htbl

theorem realPubKeysMatchTable_hb :
    RealPubKeysMatchTable Witnesses.Cheval26SmallSubgroupHighBitCli.setup :=
  ⟨x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨0, by omega⟩) (by decide +kernel) (by decide +kernel),
   x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨4, by omega⟩) (by decide +kernel) (by decide +kernel),
   x25519Pubkey_eq_compLookupPub_of_idx (i := ⟨3, by omega⟩) (by decide +kernel) (by decide +kernel)⟩

theorem realPubKeysMatchTable_ak :
    RealPubKeysMatchTable Synthetic.Witnesses.AddrKeyLeakCli.setup :=
  realPubKeysMatchTable_hb

theorem realPubKeysMatchTable_uo :
    RealPubKeysMatchTable Synthetic.Witnesses.UnackPrekeyOmittedCli.setup :=
  realPubKeysMatchTable_hb

/-! ## 2. `compRecordsReal` and Satisfiability of `CliSetupMatchesReal` -/

/-- Canonical `ProtocolSetup` built from `w` under an arbitrary `interp`. -/
def compRecordsReal (interp : ExternInterpretation) (w : PQXDHSpqrSetup) : ProtocolSetup :=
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

theorem compRecordsReal_ne (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    (compRecordsReal interp w).alice ≠ (compRecordsReal interp w).bob := by
  show ("alice" : String) ≠ "bob"; decide

theorem compRecordsReal_randomsAt (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    setupRandomsAt (compRecordsReal interp w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if w.withOpk then [(22, 32)] else [] :=
  Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (compRecordsReal interp w) (compRecordsReal_ne interp w)

theorem compRecordsReal_public (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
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

theorem compRecordsReal_opaque (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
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

theorem compRecordsReal_secrets (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    secretBytes (compRecordsReal interp w) 0 = w.aliceId ∧
    secretBytes (compRecordsReal interp w) 1 = w.bobId ∧
    secretBytes (compRecordsReal interp w) 2 = w.spk := by
  have hR := compRecordsReal_randomsAt interp w
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; cases w.withOpk <;> simp [compRecordsReal, PQXDHSpqrSetup.fresh])

theorem compRecordsReal_wf_of_plausible (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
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

theorem cliSetupMatchesReal_of_plausible {interp : ExternInterpretation} (w : PQXDHSpqrSetup)
    (h : w.Plausible) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
    CliSetupMatchesReal w (interp, realCliHooks) (compRecordsReal interp w) := by
  have hwf := compRecordsReal_wf_of_plausible interp w h
  obtain ⟨hs0, hs1, hs2⟩ := compRecordsReal_secrets interp w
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
  exact ⟨hsetup, hc, hReal⟩

/-- Every `Plausible` setup satisfies `CliSetupMatchesReal` via `RealPrimsAdmissibleLegacy`. -/
theorem cliSetupMatchesReal_satisfiable (w : PQXDHSpqrSetup) (h : w.Plausible) :
    ∃ iw r, CliSetupMatchesReal w iw r := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  exact ⟨(interp, realCliHooks), compRecordsReal interp w,
    cliSetupMatchesReal_of_plausible w h hc hReal⟩

/-- Real-primitive witness setup compatibility predicate pinning the three 64-byte setup nonces/seeds
(`secretBytes r 3 = fillFresh 11 64`, `secretBytes r 4 = fillFresh 16 64`,
`secretBytes r 5 = fillFresh 17 64`) and participant names (`r.alice = "alice"`, `r.bob = "bob"`),
preventing accidental `MemoCollisionOn` between `randTerm 16 64` and 64-byte SPQR session coin draws
on `4+`-call witnesses. -/
def CliSetupMatchesRealPinned (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks)
    (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
    (secretBytes r 3 = fillFresh 11 64 ∧
     secretBytes r 4 = fillFresh 16 64 ∧
     secretBytes r 5 = fillFresh 17 64) ∧
    (r.alice = "alice" ∧ r.bob = "bob")

theorem compRecordsReal_secrets_3_4_5 (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    secretBytes (compRecordsReal interp w) 3 = fillFresh 11 64 ∧
    secretBytes (compRecordsReal interp w) 4 = fillFresh 16 64 ∧
    secretBytes (compRecordsReal interp w) 5 = fillFresh 17 64 := by
  have hR := compRecordsReal_randomsAt interp w
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; cases w.withOpk <;> simp [compRecordsReal, PQXDHSpqrSetup.fresh])

theorem cliSetupMatchesRealPinned_of_plausible {interp : ExternInterpretation} (w : PQXDHSpqrSetup)
    (h : w.Plausible) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
    CliSetupMatchesRealPinned w (interp, realCliHooks) (compRecordsReal interp w) :=
  ⟨cliSetupMatchesReal_of_plausible w h hc hReal,
   compRecordsReal_secrets_3_4_5 interp w,
   ⟨rfl, rfl⟩⟩

theorem cliSetupMatchesRealPinned_satisfiable (w : PQXDHSpqrSetup) (h : w.Plausible) :
    ∃ iw r, CliSetupMatchesRealPinned w iw r := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  exact ⟨(interp, realCliHooks), compRecordsReal interp w,
    cliSetupMatchesRealPinned_of_plausible w h hc hReal⟩

/-! ## 3. Computable `initDirs` and `honestPublicBundle` Reduction Under `RealPrimsMatch` -/

/-- Computable pre-key bundle derived directly via RFC 7748 `x25519Pubkey`. -/
def realBundle (w : PQXDHSpqrSetup) : PublicBundle where
  registrationId := w.regIdB
  identityKey := ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.bobId))
  signedId := w.spkId
  signedKey := ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.spk))
  signedSig := w.spkSig
  kyberId := w.kpkId
  kyberKey := kyberKey w.kyberPk
  kyberSig := w.kyberPkSig
  oneTime := none

/-- Computable initial Alice directory entries derived directly via RFC 7748 `x25519Pubkey`. -/
def realAliceBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.aliceId)), w.aliceId⟩),
   (registrationIdFile, CryptoVerification.SignalSession.le32 w.regIdA),
   (identityFile bobUuid, ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.bobId)))]

/-- Computable initial Bob directory entries (`spkId = 7`, `kpkId = 9`, `withOpk = false`) derived
directly via RFC 7748 `x25519Pubkey`. -/
def realBobBaseFiles (w : PQXDHSpqrSetup) : List (String × HwBytes) :=
  [(addressFile, textBytesFast "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"),
   (identityKeyPairFile,
     IdentityKeyPairStructure.encode
       ⟨ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.bobId)), w.bobId⟩),
   (registrationIdFile, CryptoVerification.SignalSession.le32 w.regIdB),
   (identityFile aliceUuid, ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.aliceId))),
   ("signed-pre-keys/7", SignedPreKeyRecordStructure.encode
     ⟨w.spkId, ecKey (CryptoGames.RFC7748.x25519Pubkey (clamp w.spk)), w.spk, w.spkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9", SignedPreKeyRecordStructure.encode
     ⟨w.kpkId, kyberKey w.kyberPk, kyberKey (w.kyberSec.drop 1), w.kyberPkSig, 0⟩),
   ("last-resort-kyber-pre-keys/9.base-keys", [])]

theorem realBundle_eq_ssBundle {w : PQXDHSpqrSetup} (h : RealPubKeysMatchTable w) :
    realBundle w = ssBundle w := by
  unfold realBundle ssBundle
  rw [h.2.1, h.2.2]

theorem realAliceBaseFiles_eq_ssAliceBaseFiles {w : PQXDHSpqrSetup} (h : RealPubKeysMatchTable w) :
    realAliceBaseFiles w = ssAliceBaseFiles w := by
  unfold realAliceBaseFiles ssAliceBaseFiles
  rw [h.1, h.2.1]

theorem realBobBaseFiles_eq_ssBobBaseFiles {w : PQXDHSpqrSetup} (h : RealPubKeysMatchTable w) :
    realBobBaseFiles w = ssBobBaseFiles w := by
  unfold realBobBaseFiles ssBobBaseFiles
  rw [h.1, h.2.1, h.2.2]

theorem honestPublicBundle_real_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hReal : RealPrimsMatch interp) :
    honestPublicBundle interp (compRecordsReal interp w) = realBundle w := by
  obtain ⟨_, hb, hs, _⟩ := hPlaus
  obtain ⟨_, hs1, hs2⟩ := compRecordsReal_secrets interp w
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp w
  unfold honestPublicBundle realBundle
  rw [hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal hb, pubBytes_of_realPrimsMatch hReal hs]
  rfl

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem toString_seven : toString (7 : Nat) = "7" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_seven.mpr rfl]; rfl

private theorem toString_nine : toString (9 : Nat) = "9" := by
  rw [Nat.toString_eq_repr, Nat.repr_of_lt (by omega), Nat.digitChar_eq_nine.mpr rfl]; rfl

theorem commonFiles_alice_real_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp w) "alice" = realAliceBaseFiles w := by
  obtain ⟨ha, hb, _⟩ := hPlaus
  obtain ⟨hs0, hs1, _⟩ := compRecordsReal_secrets interp w
  have haddr : (addrOf (compRecordsReal interp w) "alice").text =
      "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, compRecordsReal, aliceUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  unfold commonFiles realAliceBaseFiles
  rw [haddr, textBytes_eq_textBytesFast]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    regIdOf, peerNameOf,
    show (compRecordsReal interp w).alice = "alice" from rfl, ↓reduceIte,
    hs0, hs1, pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb]
  rfl

theorem bobFiles_real_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hReal : RealPrimsMatch interp)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) (hw : w.withOpk = false) :
    commonFiles interp (compRecordsReal interp w) "bob" ++
      bobPreKeyFiles interp (compRecordsReal interp w) = realBobBaseFiles w := by
  obtain ⟨ha, hb, hs, _⟩ := hPlaus
  obtain ⟨hs0, hs1, hs2⟩ := compRecordsReal_secrets interp w
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp w
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddr : (addrOf (compRecordsReal interp w) "bob").text =
      "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, compRecordsReal, hba, bobUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  have hspkIdR : (compRecordsReal interp w).spkId = w.spkId := rfl
  have hkpkIdR : (compRecordsReal interp w).kpkId = w.kpkId := rfl
  have h7 : (7 : BitVec 32).toNat = 7 := rfl
  have h9 : (9 : BitVec 32).toNat = 9 := rfl
  have hspkF : signedPreKeyFile (compRecordsReal interp w).spkId = "signed-pre-keys/7" := by
    rw [hspkIdR, hSpk]; unfold signedPreKeyFile; rw [h7, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile (compRecordsReal interp w).kpkId =
      "last-resort-kyber-pre-keys/9" := by
    rw [hkpkIdR, hKpk]; unfold lastResortKyberPreKeyFile; rw [h9, toString_nine]; rfl
  have hbkF : baseKeysFile (compRecordsReal interp w).kpkId =
      "last-resort-kyber-pre-keys/9.base-keys" := by
    rw [hkpkIdR, hKpk]; unfold baseKeysFile; rw [h9, toString_nine]; rfl
  unfold commonFiles bobPreKeyFiles realBobBaseFiles
  rw [haddr, textBytes_eq_textBytesFast, hspkF, hkpkF, hbkF]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
    ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf,
    show (compRecordsReal interp w).alice = "alice" from rfl,
    show (compRecordsReal interp w).withOpk = w.withOpk from rfl, hw,
    hba, ↓reduceIte, Bool.false_eq_true, List.append_nil, hs0, hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb,
    pubBytes_of_realPrimsMatch hReal hs]
  rfl

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

theorem initTurn_real_eq_mkTurn {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hReal : RealPrimsMatch interp)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) (hw : w.withOpk = false) :
    CliTurn.init (initDirs interp (compRecordsReal interp w)) =
      mkTurn (filesOf (realAliceBaseFiles w)) (filesOf (realBobBaseFiles w)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsReal interp w).alice = "alice" from rfl,
    show (compRecordsReal interp w).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_real_eq hPlaus hReal]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_real_eq hPlaus hReal hSpk hKpk hw]
    · simp [hpa, hpb]

theorem initTurn_real_eq_ssMkTurn {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hReal : RealPrimsMatch interp) (hPub : RealPubKeysMatchTable w)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) (hw : w.withOpk = false) :
    CliTurn.init (initDirs interp (compRecordsReal interp w)) =
      mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false := by
  rw [initTurn_real_eq_mkTurn hPlaus hReal hSpk hKpk hw,
    realAliceBaseFiles_eq_ssAliceBaseFiles hPub, realBobBaseFiles_eq_ssBobBaseFiles hPub]

/-! ## 4. Minimal `ValidRealCall0Files` and 0-Guard 2-Call Real-Primitive `ImplHalf` -/

/-- Under `elfRel`, Call 1 (`send`) needs no `sameCliEval` check against `hbAlice1Files`:
only `CliFilePath`, `< 2^31` scrubbed file bounds, and a non-empty `aliceSessPath` record! -/
def ValidRealCall0Files (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  match cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) with
  | some rec_ => !rec_.isEmpty
  | none => false

theorem validRealCall0Files_of_validCall0Files {files0 : List (String × HwBytes)}
    (h : ValidCall0Files files0 = true) : ValidRealCall0Files files0 = true := by
  unfold ValidCall0Files at h
  unfold ValidRealCall0Files
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem validRealCall0Files_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidRealCall0Files files0 = true) : ∀ x ∈ files0, CliFilePath x.1 := by
  unfold ValidRealCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1 x hx)

theorem validRealCall0Files_scrub_cliFilePath {files0 : List (String × HwBytes)}
    (h : ValidRealCall0Files files0 = true) : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
  fun x hx => validRealCall0Files_cliFilePath h x (List.mem_of_mem_filter hx)

theorem validRealCall0Files_scrub_bounded {files0 : List (String × HwBytes)}
    (h : ValidRealCall0Files files0 = true) : FilesBounded (filesOf (scrubList files0)) := by
  apply filesBounded_of_cliFilePaths (validRealCall0Files_scrub_cliFilePath h)
  unfold ValidRealCall0Files at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h.1.2 x hx)

theorem validRealCall0Files_alice_records_ne_none {files0 : List (String × HwBytes)}
    (h : ValidRealCall0Files files0 = true) {r : ProtocolSetup} (ha : r.alice = "alice")
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    ({ dirs := fun q => if q = "alice" then filesOf (scrubList files0)
                        else if q = "bob" then bDir else fun _ => none
       sent, bobOff } : CliTurn).records r "alice" ≠ none := by
  have hsp : sessionPathOf r "alice" = aliceSessPath := by
    simp [sessionPathOf, peerOf, peerNameOf, ha, sessionFile_bobUuid_eq]
  have hnot_stdio : Arm64.normalizePath aliceSessPath ∉ stdioPaths.map Arm64.normalizePath := by
    decide +kernel
  have hnot_empty : (Arm64.normalizePath aliceSessPath).isEmpty = false := by
    decide +kernel
  have hf : filesOf (scrubList files0) aliceSessPath =
      cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) := by
    rw [cliFilesOf_eq_evalAt (validRealCall0Files_scrub_cliFilePath h)]
    simp [hnot_stdio, hnot_empty]
  unfold ValidRealCall0Files at h
  simp only [Bool.and_eq_true] at h
  have hrec := h.2
  unfold CliTurn.records
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (Arm64.normalizePath aliceSessPath) none (scrubList files0) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

def sendCallOf (pt coins : HwBytes) : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := pt
  coins := coins

def sendInpOf (pt coins : HwBytes) (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := partyDirs
  files := scrubList files0 ++ (sendCallOf pt coins).extra
  stdin := pt

theorem ssInp0_eq_mkInp (w : PQXDHSpqrSetup) :
    ssInp0 w = mkInp (ssCall0 w) (ssAliceBaseFiles w) := by
  simp [ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

theorem sendInpOf_eq_mkInp (pt coins : HwBytes) (files0 : List (String × HwBytes)) :
    sendInpOf pt coins files0 = mkInp (sendCallOf pt coins) (scrubList files0) := by
  simp [sendInpOf, mkInp, sendCallOf, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

theorem ssInp2_eq_mkInp (w : PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

open Classical in
theorem after_alice_mkTurn_real {r : ProtocolSetup}
    (hb : r.bob = "bob")
    {aDir bDir outDir : DirectorySnapshot} {sent : List HwBytes} {c : CliCall} {out : HwBytes}
    (hp : c.party = "alice") :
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

/-- Generic 2-call (`init` + `send`) real-primitive `ImplHalf` builder on `elfRel` with zero
`RealHooksAgreeOnInput` obligations. -/
theorem impl_half_real_of_two_calls_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9) (hw : w.withOpk = false)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c1Pt c1Coins c1Out : HwBytes} {ev1 : RunEvent}
    (hc1Coins : c1Coins.length = 64) (hc1Pt : c1Pt.length < 2 ^ 32)
    (hEv1 : runEventOf (sendCallOf c1Pt c1Coins) (some (0, c1Out)) = ev1)
    (hEvs : [CliEvent.run evInit, .run ev1] = evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (sendInpOf c1Pt c1Coins files0) =
      some (.exited 0 c1Out (filesOf files1))) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesReal w) H evs := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hFits := cliSetupMatchesReal_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← hEvs]
    have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
    have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall interp r t1 (sendCallOf c1Pt c1Coins) := by
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, sendCallOf, t1, mkTurn]
      exact ⟨hc1Coins, hc1Pt,
        validRealCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor (sendCallOf c1Pt c1Coins) (t1.dirs "alice")
        (sendInpOf c1Pt c1Coins files0) := by
      rw [sendInpOf_eq_mkInp]
      exact inputsFor_of_cliFilePaths (sendCallOf c1Pt c1Coins) (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by dsimp only [sendCallOf]; omega)
    rw [← hEv0, ← hEv1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    exact CliTraces.done _
  · rw [← hEvs]
    exact invertsGuarded_of_noInverts rfl

/-- Generic 3-call (`init` + Alice `send` + Bob PreKey `recv`) real-primitive pinned `ImplHalf`
builder on `elfRel` with zero `RealHooksAgreeOnInput` obligations. -/
theorem ss_impl_half_real_pinned_of_three_calls_dirs_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : RunEvent}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 : List (String × HwBytes)) (outDir1 outDir2 : DirectorySnapshot)
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 ssC1Out outDir1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (.exited 0 c2Out outDir2))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H evs := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hFits := cliSetupMatchesRealPinned_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← hEvs]
    have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles w :=
      (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
    have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles w :=
      (bobFiles_real_eq hPlaus hReal hSpkId hKpkId hw).trans (realBobBaseFiles_eq_ssBobBaseFiles hPub)
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← hBobEq]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath hw hSpkId hKpkId x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← hAliceEq]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← hBobEq]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath hw hSpkId hKpkId x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf hw x h2
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
    have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall interp r t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen,
        validRealCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub outDir1) (filesOf (ssBobBaseFiles w)) (sentBody ssC1Out).toList false
    have hAfter1 : t1.after r ssCall1 0 ssC1Out outDir1 = t2 := by
      rw [after_alice_mkTurn_real rfl rfl]
      rfl
    have hVal2 : ValidCall interp r t2 (ssCall2 c2Msg ssC2Coins) := by
      have hba : ("bob" : String) ≠ "alice" := by decide
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hHeadNe := canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, ?_⟩⟩
      intro q hq
      have hPq2' := hPq2 q hq
      rw [sentWireSS_eq_ssC1Out] at hPq2'
      exact hPq2'
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hInp2 : InputsFor (ssCall2 c2Msg ssC2Coins) (t2.dirs "bob")
        (ssInp2 w c2Msg ssC2Coins) := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [ssInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall2 c2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← hBobEq]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf hw x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← hEv1, ← hEv2]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    exact CliTraces.done _
  · rw [← hEvs]
    exact invertsGuarded_of_noInverts rfl

/-- Specialization of `ss_impl_half_real_pinned_of_three_calls_dirs_elf` to concrete post-call file lists. -/
theorem ss_impl_half_real_pinned_of_three_calls_elf
    {w : PQXDHSpqrSetup} {evs : List CliEvent}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9)
    (hBun : bundleBlob (ssBundle w) = bundleFast)
    {c2Msg c2Out : HwBytes} {ev2 : RunEvent}
    (hCanon : checkCanonicalPreKey c2Msg = true)
    (hStdin2 : checkRecvStdinBounded c2Msg = true)
    (hPq2 : ∀ q, parsePreKeyWire c2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message)
    (hEv2 : runEventOf (ssCall2 c2Msg ssC2Coins) (some (0, c2Out)) = ev2)
    (hEvs : [CliEvent.run evInit, .run evSend, .run ev2] = evs)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (ssOut1 files1))
    (hRun2 : cliRunElf H addrs (ssInp2 w c2Msg ssC2Coins) = some (ssOut2 c2Out files2))
    (hw : w.withOpk = false := by rfl) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H evs :=
  ss_impl_half_real_pinned_of_three_calls_dirs_elf hPlaus hPub hSpkId hKpkId hBun hCanon hStdin2
    hPq2 hEv2 hEvs H addrs files0 (filesOf files1) (filesOf files2)
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1 hRun2 hw

/-! ## 5. Concrete `AddrKeyLeakCli` and `UnackPrekeyOmittedCli` Specializations -/

private theorem akSetup_plausible :
    Synthetic.Witnesses.AddrKeyLeakCli.setup.Plausible := by
  decide +kernel

private theorem uoSetup_plausible :
    Synthetic.Witnesses.UnackPrekeyOmittedCli.setup.Plausible :=
  akSetup_plausible

private theorem cB_length : Proofs.Common443.CompRX0SS38.cB.length = 64 := by
  rw [← SyntheticAddrKeyLeak.Defs.coins1_eq_cB]
  exact SyntheticAddrKeyLeak.Defs.coins1_length

private theorem akBundle_blob_eq :
    bundleBlob (ssBundle Synthetic.Witnesses.AddrKeyLeakCli.setup) = bundleFast :=
  Cheval26SmallSubgroupHighBitComp443.ImplTrace.hbBundle_blob_eq

private theorem uoBundle_blob_eq :
    bundleBlob (ssBundle Synthetic.Witnesses.UnackPrekeyOmittedCli.setup) = bundleFast :=
  Cheval26SmallSubgroupHighBitComp443.ImplTrace.hbBundle_blob_eq

theorem ak_impl_half_real_of_two_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 Synthetic.Witnesses.AddrKeyLeakCli.setup) =
      some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs
        (sendInpOf SyntheticAddrKeyLeak.Defs.pt1 SyntheticAddrKeyLeak.Defs.coins1 files0) =
      some (.exited 0 SyntheticAddrKeyLeak.Defs.sentWire1 (filesOf files1))) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal Synthetic.Witnesses.AddrKeyLeakCli.setup)
      H Synthetic.Witnesses.AddrKeyLeakCli.trace :=
  impl_half_real_of_two_calls_elf
    (c1Pt := SyntheticAddrKeyLeak.Defs.pt1)
    (c1Coins := SyntheticAddrKeyLeak.Defs.coins1)
    (c1Out := SyntheticAddrKeyLeak.Defs.sentWire1)
    (ev1 := SyntheticAddrKeyLeak.Defs.evSend)
    akSetup_plausible realPubKeysMatchTable_ak rfl rfl rfl akBundle_blob_eq
    SyntheticAddrKeyLeak.Defs.coins1_length
    (by rw [SyntheticAddrKeyLeak.Defs.pt1_length]; decide)
    rfl SyntheticAddrKeyLeak.Defs.akEvents_eq
    H addrs files0 files1 hValid0 hRun0 hRun1

theorem uo_impl_half_real_of_two_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 Synthetic.Witnesses.UnackPrekeyOmittedCli.setup) =
      some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs
        (sendInpOf Proofs.Common443.CompRX0SS38.ptB Proofs.Common443.CompRX0SS38.cB files0) =
      some (.exited 0 SyntheticUnackPrekeyOmitted.Defs.uoSendOut (filesOf files1))) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      H Synthetic.Witnesses.UnackPrekeyOmittedCli.trace :=
  impl_half_real_of_two_calls_elf
    (c1Pt := Proofs.Common443.CompRX0SS38.ptB)
    (c1Coins := Proofs.Common443.CompRX0SS38.cB)
    (c1Out := SyntheticUnackPrekeyOmitted.Defs.uoSendOut)
    (ev1 := SyntheticUnackPrekeyOmitted.Defs.evSend SyntheticUnackPrekeyOmitted.Defs.uoSendOut)
    uoSetup_plausible realPubKeysMatchTable_uo rfl rfl rfl uoBundle_blob_eq
    cB_length
    (by
      rw [Cheval26SmallSubgroupHighBitComp443.CliBridge.ptB_eq_ptMsg35,
        Cheval26SmallSubgroupHighBitComp443.ptMsg35_length]
      decide)
    rfl SyntheticUnackPrekeyOmitted.Defs.uoEvents_eq
    H addrs files0 files1 hValid0 hRun0 hRun1

theorem not_signalSessionSecureReal_ak_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs (ssInp0 Synthetic.Witnesses.AddrKeyLeakCli.setup) =
          some (ssOut0 files0) ∧
        cliRunElf elf addrs
            (sendInpOf SyntheticAddrKeyLeak.Defs.pt1 SyntheticAddrKeyLeak.Defs.coins1 files0) =
          some (.exited 0 SyntheticAddrKeyLeak.Defs.sentWire1 (filesOf files1))) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  SyntheticAddrKeyLeak.Top.not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact ak_impl_half_real_of_two_calls_elf elf addrs files0 files1 hv0 hr0 hr1

theorem not_signalSessionSecureReal_uo_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs (ssInp0 Synthetic.Witnesses.UnackPrekeyOmittedCli.setup) =
          some (ssOut0 files0) ∧
        cliRunElf elf addrs
            (sendInpOf Proofs.Common443.CompRX0SS38.ptB Proofs.Common443.CompRX0SS38.cB files0) =
          some (.exited 0 SyntheticUnackPrekeyOmitted.Defs.uoSendOut (filesOf files1))) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  SyntheticUnackPrekeyOmitted.Top.not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact uo_impl_half_real_of_two_calls_elf elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
