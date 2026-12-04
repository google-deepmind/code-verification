/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceCalls -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceValid -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceStep
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.TraceEvents
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness
import Symbolic.Proofs.Swarm.CREF.Sem

/-!
# Real-Primitive Direct-ELF 25-Call `ImplHalf` for `EvictedChainSkippedKeyCli`

Assembles the 25-call `ImplHalf` over `elfRel` (`cliCompShapeReal addrs`) with zero
`RealHooksAgreeOnInput` obligations, leaving `ImplTrace.lean` untouched so existing `Call0..24`
artifacts remain valid.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceReal

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs baseKeysFile cliRunElf filesOf lastResortKyberPreKeyFile signedPreKeyFile
)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (
  ProtocolSetup ProtocolSetupWF clamp concretizeAll concretizeKemPk concretizeRandom
  concretizeSign gamma gamma' pubBytes randTerm secretBytes sentBody setupPublic setupRandomsAt
  slice
)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot ExternContractsHoldCli FilesBounded
  HonestBundleDir InputsFor PreKeyNoMatch RealPrimsMatch StdinBounded ValidCall addrOf aliceUuid
  bobPreKeyFiles bobUuid commonFiles elfRel idSecret initDirs nameOf peerIdSecret peerNameOf
  realCliHooks regIdOf runEventOf runInput scrub
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (
  CliSetupMatchesReal PQXDHSpqrSetup SetupMatches cliCompShape cliCompShapeReal fillFresh
  fillFresh_ne_11_17
)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn scrubList
  scrub_filesOf_eq_filesOf_scrubList stdinBounded_recv_of_check textBytes_eq_textBytesFast
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (x25519PubFast x25519PubFast_eq_ref)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedLookupPub evictedRecordsI0
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body4Bytes body6Bytes body8Bytes body10Bytes body12Bytes body14Bytes body16Bytes body18Bytes
  body20Bytes body22Bytes bun0Raw_eq out0Raw_eq
  coins0Raw_eq coins1Raw_eq coins2Raw_eq coins3Raw_eq coins4Raw_eq coins5Raw_eq coins6Raw_eq
  coins7Raw_eq coins8Raw_eq coins9Raw_eq coins10Raw_eq coins11Raw_eq coins12Raw_eq coins13Raw_eq
  coins14Raw_eq coins15Raw_eq coins16Raw_eq coins17Raw_eq coins18Raw_eq coins19Raw_eq coins20Raw_eq
  coins21Raw_eq coins22Raw_eq coins23Raw_eq coins24Raw_eq
  ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 ev8 ev9 ev10 ev11 ev12 ev13 ev14 ev15 ev16 ev17 ev18 ev19 ev20
  ev21 ev22 ev23 ev24 evEvents evEvents_eq
  out1Bytes out2Bytes
  out1Raw_eq out2Raw_eq out4Raw_eq out6Raw_eq out8Raw_eq out10Raw_eq out12Raw_eq out14Raw_eq
  out16Raw_eq out18Raw_eq out20Raw_eq out22Raw_eq
  out4_split_eq out6_split_eq out8_split_eq out10_split_eq out12_split_eq out14_split_eq
  out16_split_eq out18_split_eq out20_split_eq out22_split_eq
  pt1Raw_eq pt2Raw_eq pt4Raw_eq pt6Raw_eq pt8Raw_eq pt10Raw_eq pt12Raw_eq pt14Raw_eq pt16Raw_eq
  pt18Raw_eq pt20Raw_eq pt22Raw_eq
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evAliceBaseFiles evBobBaseFiles evBundle evSetup
  evC0Coins evC1Out evC2Out evC3Msg evC3Coins evC3Out evC4Out evC5Out evC6Out evC7Out evC8Out
  evC9Out evC10Out evC11Out evC12Out evC13Out evC14Out evC15Out evC16Out evC17Out evC18Out evC19Out
  evC20Out evC21Out evC22Out evC23Out evC24Msg evC24Coins evC24Out
  evCall0 evCall1 evCall2 evCall3 evCall4 evCall5 evCall6 evCall7 evCall8 evCall9 evCall10 evCall11
  evCall12 evCall13 evCall14 evCall15 evCall16 evCall17 evCall18 evCall19 evCall20 evCall21 evCall22
  evCall23 evCall24
  evInp0 evInp1 evInp2 evInp3 evInp4 evInp5 evInp6 evInp7 evInp8 evInp9 evInp10 evInp11 evInp12
  evInp13 evInp14 evInp15 evInp16 evInp17 evInp18 evInp19 evInp20 evInp21 evInp22 evInp23 evInp24
  evOut0 evOut1 evOut2 evOut3 evOut4 evOut5 evOut6 evOut7 evOut8 evOut9 evOut10 evOut11 evOut12
  evOut13 evOut14 evOut15 evOut16 evOut17 evOut18 evOut19 evOut20 evOut21 evOut22 evOut23 evOut24
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidCall0Files ValidCall1Files ValidCall2Files ValidCall3Files ValidCall4Files ValidCall5Files
  ValidCall6Files ValidCall7Files ValidCall8Files ValidCall9Files ValidCall10Files ValidCall11Files
  ValidCall12Files ValidCall13Files ValidCall14Files ValidCall15Files ValidCall16Files
  ValidCall17Files ValidCall18Files ValidCall19Files ValidCall20Files ValidCall21Files
  ValidCall23Files
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceStep (
  after_alice_mkTurn after_bob_mkTurn bobBaseFiles_no_session evBundle_blob_eq
  mem_append_left_of_forall mem_sentBody_append_right mem_sentBody_toList nat_repr_one
  not_preKeyNoMatch_of_send not_preKeyNoMatch_of_whisper out1_head_ne_whisper out2_head_ne_whisper
  pqFromHonest_of_mem pqFromHonest_of_prekey_mem sentBody_toList_length_le_one toString_nine
  toString_seven validSameFiles_alice_records_ne_none validSameFiles_bob_records_ne_none
  validSameFiles_cliFilePath validSameFiles_scrub_cliFilePath validSameFiles_scrub_len
  validSixChainFiles_alice_records_ne_none validSixChainFiles_cliFilePath
  validSixChainFiles_scrub_bounded validSixChainFiles_scrub_cliFilePath
  validSixChainFiles_scrub_len
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
  commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
  commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
  honestBundleDir_to_flat_and_honest honestPublicBundle initDirs_alice_no_session
  inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- Re-export of `DefsReal.evictedCompFitsReal`. -/
abbrev evictedCompFitsReal : cliCompShape.Interp → ProtocolSetup → Prop :=
  Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal.evictedCompFitsReal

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

private theorem compRecordsReal_secrets6 (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (hw : w.withOpk = false) :
    secretBytes (compRecordsReal interp w) 0 = w.aliceId ∧
    secretBytes (compRecordsReal interp w) 1 = w.bobId ∧
    secretBytes (compRecordsReal interp w) 2 = w.spk ∧
    secretBytes (compRecordsReal interp w) 3 = fillFresh 11 64 ∧
    secretBytes (compRecordsReal interp w) 4 = fillFresh 16 64 ∧
    secretBytes (compRecordsReal interp w) 5 = fillFresh 17 64 := by
  have hR := compRecordsReal_randomsAt interp w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [secretBytes, hR]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, hw])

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

private theorem evSetup_plausible : evSetup.Plausible := by decide +kernel

theorem evictedCompFitsReal_of_real {interp : ExternInterpretation}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
    evictedCompFitsReal (interp, realCliHooks) (compRecordsReal interp evSetup) := by
  have hwf := compRecordsReal_wf_of_plausible interp evSetup evSetup_plausible
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := compRecordsReal_secrets6 interp evSetup rfl
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp evSetup
  have hsetup : SetupMatches { evSetup with kyberCts := [] } interp
      (compRecordsReal interp evSetup) :=
    ⟨hwf, rfl, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
     hc.1, hc.2.1, fun _ hm => nomatch hm⟩
  exact ⟨⟨hsetup, hc, hReal⟩, rfl, rfl, hs3, hs4, hs5⟩

theorem evictedCompFitsReal_satisfiable : ∃ iw r, evictedCompFitsReal iw r := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  exact ⟨(interp, realCliHooks), compRecordsReal interp evSetup,
    evictedCompFitsReal_of_real hc hReal⟩

/-! ## Real-Primitive Public Key, Bundle, and Base Directory Bridges -/

private theorem pubBytes_of_realPrimsMatch {interp : ExternInterpretation} {sk : HwBytes}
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

private theorem x25519Pubkey_eq_of_fast {s p : HwBytes} (hs : s.length = 32)
    (h : ((x25519PubFast ⟨s, hs⟩).toList == p) = true) :
    CryptoGames.RFC7748.x25519Pubkey s = p := by
  have heq : (x25519PubFast ⟨s, hs⟩).toList = p := beq_iff_eq.mp h
  rwa [x25519PubFast_eq_ref] at heq

private theorem evSetup_pub_alice :
    CryptoGames.RFC7748.x25519Pubkey (clamp evSetup.aliceId) =
      evictedLookupPub (clamp evSetup.aliceId) :=
  x25519Pubkey_eq_of_fast (by decide) (by decide +kernel)

private theorem evSetup_pub_bob :
    CryptoGames.RFC7748.x25519Pubkey (clamp evSetup.bobId) =
      evictedLookupPub (clamp evSetup.bobId) :=
  x25519Pubkey_eq_of_fast (by decide) (by decide +kernel)

private theorem evSetup_pub_spk :
    CryptoGames.RFC7748.x25519Pubkey (clamp evSetup.spk) =
      evictedLookupPub (clamp evSetup.spk) :=
  x25519Pubkey_eq_of_fast (by decide) (by decide +kernel)

private theorem honestPublicBundle_real_eq_evBundle {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    honestPublicBundle interp (compRecordsReal interp evSetup) = evBundle evSetup := by
  obtain ⟨_, hb, hs, _⟩ := evSetup_plausible
  obtain ⟨_, hs1, hs2, _⟩ := compRecordsReal_secrets6 interp evSetup rfl
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp evSetup
  unfold honestPublicBundle evBundle
  rw [hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal hb, pubBytes_of_realPrimsMatch hReal hs,
    evSetup_pub_bob, evSetup_pub_spk]
  rfl

private theorem commonFiles_alice_real_eq_evAliceBaseFiles {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp evSetup) "alice" = evAliceBaseFiles evSetup := by
  obtain ⟨ha, hb, _⟩ := evSetup_plausible
  obtain ⟨hs0, hs1, _⟩ := compRecordsReal_secrets6 interp evSetup rfl
  have haddr : (addrOf (compRecordsReal interp evSetup) "alice").text =
      "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1" := by
    simp [addrOf, nameOf, compRecordsReal, aliceUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  unfold commonFiles evAliceBaseFiles
  rw [haddr, textBytes_eq_textBytesFast]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    regIdOf, peerNameOf,
    show (compRecordsReal interp evSetup).alice = "alice" from rfl, ↓reduceIte,
    hs0, hs1, pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb,
    evSetup_pub_alice, evSetup_pub_bob]
  rfl

private theorem bobFiles_real_eq_evBobBaseFiles {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    commonFiles interp (compRecordsReal interp evSetup) "bob" ++
      bobPreKeyFiles interp (compRecordsReal interp evSetup) = evBobBaseFiles evSetup := by
  obtain ⟨ha, hb, hs, _⟩ := evSetup_plausible
  obtain ⟨hs0, hs1, hs2, _⟩ := compRecordsReal_secrets6 interp evSetup rfl
  obtain ⟨o5, o6, o7⟩ := compRecordsReal_opaque interp evSetup
  have hba : ("bob" : String) ≠ "alice" := by decide
  have haddr : (addrOf (compRecordsReal interp evSetup) "bob").text =
      "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1" := by
    simp [addrOf, nameOf, compRecordsReal, hba, bobUuid,
      CryptoVerification.SignalSession.Address.text, nat_repr_one]
  have h7 : (7 : BitVec 32).toNat = 7 := rfl
  have h9 : (9 : BitVec 32).toNat = 9 := rfl
  have hspkF : signedPreKeyFile (compRecordsReal interp evSetup).spkId = "signed-pre-keys/7" := by
    change signedPreKeyFile 7 = "signed-pre-keys/7"
    unfold signedPreKeyFile; rw [h7, toString_seven]; rfl
  have hkpkF : lastResortKyberPreKeyFile (compRecordsReal interp evSetup).kpkId =
      "last-resort-kyber-pre-keys/9" := by
    change lastResortKyberPreKeyFile 9 = "last-resort-kyber-pre-keys/9"
    unfold lastResortKyberPreKeyFile; rw [h9, toString_nine]; rfl
  have hbkF : baseKeysFile (compRecordsReal interp evSetup).kpkId =
      "last-resort-kyber-pre-keys/9.base-keys" := by
    change baseKeysFile 9 = "last-resort-kyber-pre-keys/9.base-keys"
    unfold baseKeysFile; rw [h9, toString_nine]; rfl
  unfold commonFiles bobPreKeyFiles evBobBaseFiles
  rw [haddr, textBytes_eq_textBytesFast, hspkF, hkpkF, hbkF]
  simp only [idSecret, peerIdSecret, ProtocolSetup.ikASecBytes, ProtocolSetup.ikBSecBytes,
    ProtocolSetup.spkSecBytes, ProtocolSetup.spkSigTerm, ProtocolSetup.pqpkPubTerm,
    ProtocolSetup.pqpkSigTerm, regIdOf, peerNameOf,
    show (compRecordsReal interp evSetup).alice = "alice" from rfl,
    show (compRecordsReal interp evSetup).withOpk = false from rfl,
    hba, ↓reduceIte, Bool.false_eq_true, List.append_nil, hs0, hs1, hs2, o5, o6, o7,
    pubBytes_of_realPrimsMatch hReal ha, pubBytes_of_realPrimsMatch hReal hb,
    pubBytes_of_realPrimsMatch hReal hs,
    evSetup_pub_alice, evSetup_pub_bob, evSetup_pub_spk]
  rfl

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_real_eq_mkTurn {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    CliTurn.init (initDirs interp (compRecordsReal interp evSetup)) =
      mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsReal interp evSetup).alice = "alice" from rfl,
    show (compRecordsReal interp evSetup).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa; simp [commonFiles_alice_real_eq_evAliceBaseFiles hReal]
  · by_cases hpb : p = "bob"
    · subst hpb; simp [hpa, bobFiles_real_eq_evBobBaseFiles hReal]
    · simp [hpa, hpb]

/-! ## Generic 0-Guard Single-Step `CliTraces.step` Combinators on `elfRel` -/

private theorem aliceSendStepReal
    {interp : ExternInterpretation}
    {H : ElfImage} {addrs : CliElfAddrs}
    {bDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out : HwBytes} {ev : RunEvent}
    {evs : List CliEvent}
    (hparty : c.party = "alice")
    (hcmd : c.cmd = .send ⟨bobUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 64)
    (hptLen : c.stdin.length < 2 ^ 32)
    (hsentLen : sent.length < 2 ^ 32 - 1)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).records
        (evictedRecordsI0 evSetup) "alice" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn (scrub (filesOf outFiles)) bDir (sent ++ (sentBody out).toList) false) evs) :
    CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) (.run ev :: evs) := by
  have hVal : ValidCall interp (compRecordsReal interp evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) c := by
    unfold ValidCall StdinBounded BobCallAllowed
    rw [hcmd, hparty]
    refine ⟨?_, hptLen, by simpa [mkTurn] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inl rfl, rfl, hbundle, hsentLen, ?_⟩
    · simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
    · exact hRecNe
  have hInp : InputsFor c ((mkTurn (filesOf (scrubList prevFiles)) bDir sent false).dirs c.party)
      inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (compRecordsReal interp evSetup) c 0 out (filesOf outFiles) =
      mkTurn (scrub (filesOf outFiles)) bDir (sent ++ (sentBody out).toList) false := by
    change (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) = _
    rw [after_alice_mkTurn hparty, hcmd]
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp hRun ?_
  rw [hAfter]
  exact hCont

private theorem bobSendStepReal
    {interp : ExternInterpretation}
    {H : ElfImage} {addrs : CliElfAddrs}
    {aDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out : HwBytes} {ev : RunEvent}
    {evs : List CliEvent}
    (hparty : c.party = "bob")
    (hcmd : c.cmd = .send ⟨aliceUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 64)
    (hptLen : c.stdin.length < 2 ^ 32)
    (hsentLen : sent.length < 2 ^ 32 - 1)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).records
        (evictedRecordsI0 evSetup) "bob" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn aDir (scrub (filesOf outFiles)) (sent ++ (sentBody out).toList) false) evs) :
    CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) (.run ev :: evs) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal : ValidCall interp (compRecordsReal interp evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) c := by
    unfold ValidCall StdinBounded BobCallAllowed
    rw [hcmd, hparty]
    refine ⟨?_, hptLen, by simpa [mkTurn, hba] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inr rfl, rfl, hbundle, hsentLen, ?_⟩
    · simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
    · exact hRecNe
  have hInp : InputsFor c ((mkTurn aDir (filesOf (scrubList prevFiles)) sent false).dirs c.party)
      inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [hba, ↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (compRecordsReal interp evSetup) c 0 out (filesOf outFiles) =
      mkTurn aDir (scrub (filesOf outFiles)) (sent ++ (sentBody out).toList) false := by
    change (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) = _
    rw [after_bob_mkTurn hparty (not_preKeyNoMatch_of_send hcmd), hcmd]
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp hRun ?_
  rw [hAfter]
  exact hCont

private theorem aliceRecvWhisperStepReal
    {interp : ExternInterpretation}
    {H : ElfImage} {addrs : CliElfAddrs}
    {bDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out body : HwBytes} {ev : RunEvent}
    {evs : List CliEvent}
    (hparty : c.party = "alice")
    (hcmd : c.cmd = .recv ⟨bobUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 32)
    (hStdin : checkRecvStdinBounded c.stdin = true)
    (hSplit : c.stdin = wireWhisperTag :: body)
    (hMem : body ∈ sent)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).records
        (evictedRecordsI0 evSetup) "alice" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn (scrub (filesOf outFiles)) bDir sent false) evs) :
    CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) (.run ev :: evs) := by
  have hVal : ValidCall interp (compRecordsReal interp evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) c := by
    unfold ValidCall BobCallAllowed
    have hsb : StdinBounded c := by
      have hce : c = { party := c.party, cmd := .recv ⟨bobUuid, 1⟩, bundle := [],
                       stdin := c.stdin, coins := c.coins } := by
        cases c; cases hcmd; cases hbundle; rfl
      rw [hce]; exact stdinBounded_recv_of_check hStdin
    rw [hcmd, hparty]
    refine ⟨?_, hsb,
      by simpa [mkTurn] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inl rfl, rfl, hbundle,
      Or.inl ⟨hRecNe, body, hSplit, pqFromHonest_of_mem hMem⟩⟩
    simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
  have hInp : InputsFor c ((mkTurn (filesOf (scrubList prevFiles)) bDir sent false).dirs c.party)
      inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (compRecordsReal interp evSetup) c 0 out (filesOf outFiles) =
      mkTurn (scrub (filesOf outFiles)) bDir sent false := by
    change (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) = _
    rw [after_alice_mkTurn hparty, hcmd]; simp
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp hRun ?_
  rw [hAfter]
  exact hCont

private theorem bobRecvWhisperStepReal
    {interp : ExternInterpretation}
    {H : ElfImage} {addrs : CliElfAddrs}
    {aDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out body : HwBytes} {ev : RunEvent}
    {evs : List CliEvent}
    (hparty : c.party = "bob")
    (hcmd : c.cmd = .recv ⟨aliceUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 32)
    (hStdin : checkRecvStdinBounded c.stdin = true)
    (hSplit : c.stdin = wireWhisperTag :: body)
    (hMem : body ∈ sent)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).records
        (evictedRecordsI0 evSetup) "bob" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn aDir (scrub (filesOf outFiles)) sent false) evs) :
    CliTraces (elfRel H) interp (compRecordsReal interp evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) (.run ev :: evs) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal : ValidCall interp (compRecordsReal interp evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) c := by
    unfold ValidCall BobCallAllowed
    have hsb : StdinBounded c := by
      have hce : c = { party := c.party, cmd := .recv ⟨aliceUuid, 1⟩, bundle := [],
                       stdin := c.stdin, coins := c.coins } := by
        cases c; cases hcmd; cases hbundle; rfl
      rw [hce]; exact stdinBounded_recv_of_check hStdin
    rw [hcmd, hparty]
    refine ⟨?_, hsb,
      by simpa [mkTurn, hba] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inr rfl, rfl, hbundle,
      Or.inl ⟨hRecNe, body, hSplit, pqFromHonest_of_mem hMem⟩⟩
    simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
  have hInp : InputsFor c ((mkTurn aDir (filesOf (scrubList prevFiles)) sent false).dirs c.party)
      inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [hba, ↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (compRecordsReal interp evSetup) c 0 out (filesOf outFiles) =
      mkTurn aDir (scrub (filesOf outFiles)) sent false := by
    change (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) = _
    rw [after_bob_mkTurn hparty (not_preKeyNoMatch_of_whisper hSplit), hcmd]; simp
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp hRun ?_
  rw [hAfter]
  exact hCont

/-! ## Per-Call `mkInp` and `runEventOf` Bridges -/

private theorem evInp0_eq_mkInp :
    evInp0 = mkInp evCall0 (evAliceBaseFiles evSetup) := by
  simp [evInp0, mkInp, evCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp3_eq_mkInp :
    evInp3 = mkInp evCall3 (evBobBaseFiles evSetup) := by
  simp [evInp3, mkInp, evCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    evInp1 files0 = mkInp evCall1 (scrubList files0) := by
  simp [evInp1, mkInp, evCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp2_eq_mkInp (files1 : List (String × HwBytes)) :
    evInp2 files1 = mkInp evCall2 (scrubList files1) := by
  simp [evInp2, mkInp, evCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp4_eq_mkInp (files3 : List (String × HwBytes)) :
    evInp4 files3 = mkInp evCall4 (scrubList files3) := by
  simp [evInp4, mkInp, evCall4, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp5_eq_mkInp (files2 : List (String × HwBytes)) :
    evInp5 files2 = mkInp evCall5 (scrubList files2) := by
  simp [evInp5, mkInp, evCall5, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp6_eq_mkInp (files5 : List (String × HwBytes)) :
    evInp6 files5 = mkInp evCall6 (scrubList files5) := by
  simp [evInp6, mkInp, evCall6, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp7_eq_mkInp (files4 : List (String × HwBytes)) :
    evInp7 files4 = mkInp evCall7 (scrubList files4) := by
  simp [evInp7, mkInp, evCall7, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp8_eq_mkInp (files7 : List (String × HwBytes)) :
    evInp8 files7 = mkInp evCall8 (scrubList files7) := by
  simp [evInp8, mkInp, evCall8, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp9_eq_mkInp (files6 : List (String × HwBytes)) :
    evInp9 files6 = mkInp evCall9 (scrubList files6) := by
  simp [evInp9, mkInp, evCall9, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp10_eq_mkInp (files9 : List (String × HwBytes)) :
    evInp10 files9 = mkInp evCall10 (scrubList files9) := by
  simp [evInp10, mkInp, evCall10, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp11_eq_mkInp (files8 : List (String × HwBytes)) :
    evInp11 files8 = mkInp evCall11 (scrubList files8) := by
  simp [evInp11, mkInp, evCall11, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp12_eq_mkInp (files11 : List (String × HwBytes)) :
    evInp12 files11 = mkInp evCall12 (scrubList files11) := by
  simp [evInp12, mkInp, evCall12, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp13_eq_mkInp (files10 : List (String × HwBytes)) :
    evInp13 files10 = mkInp evCall13 (scrubList files10) := by
  simp [evInp13, mkInp, evCall13, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp14_eq_mkInp (files13 : List (String × HwBytes)) :
    evInp14 files13 = mkInp evCall14 (scrubList files13) := by
  simp [evInp14, mkInp, evCall14, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp15_eq_mkInp (files12 : List (String × HwBytes)) :
    evInp15 files12 = mkInp evCall15 (scrubList files12) := by
  simp [evInp15, mkInp, evCall15, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp16_eq_mkInp (files15 : List (String × HwBytes)) :
    evInp16 files15 = mkInp evCall16 (scrubList files15) := by
  simp [evInp16, mkInp, evCall16, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp17_eq_mkInp (files14 : List (String × HwBytes)) :
    evInp17 files14 = mkInp evCall17 (scrubList files14) := by
  simp [evInp17, mkInp, evCall17, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp18_eq_mkInp (files17 : List (String × HwBytes)) :
    evInp18 files17 = mkInp evCall18 (scrubList files17) := by
  simp [evInp18, mkInp, evCall18, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp19_eq_mkInp (files16 : List (String × HwBytes)) :
    evInp19 files16 = mkInp evCall19 (scrubList files16) := by
  simp [evInp19, mkInp, evCall19, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp20_eq_mkInp (files19 : List (String × HwBytes)) :
    evInp20 files19 = mkInp evCall20 (scrubList files19) := by
  simp [evInp20, mkInp, evCall20, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp21_eq_mkInp (files18 : List (String × HwBytes)) :
    evInp21 files18 = mkInp evCall21 (scrubList files18) := by
  simp [evInp21, mkInp, evCall21, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp22_eq_mkInp (files21 : List (String × HwBytes)) :
    evInp22 files21 = mkInp evCall22 (scrubList files21) := by
  simp [evInp22, mkInp, evCall22, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp23_eq_mkInp (files20 : List (String × HwBytes)) :
    evInp23 files20 = mkInp evCall23 (scrubList files20) := by
  simp [evInp23, mkInp, evCall23, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp24_eq_mkInp (files23 : List (String × HwBytes)) :
    evInp24 files23 = mkInp evCall24 (scrubList files23) := by
  simp [evInp24, mkInp, evCall24, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem ev1_run_eq : runEventOf evCall1 (some (0, evC1Out)) = ev1 := by
  unfold runEventOf runInput evCall1 ev1; rw [pt1Raw_eq, coins1Raw_eq, out1Raw_eq]; rfl
private theorem ev2_run_eq : runEventOf evCall2 (some (0, evC2Out)) = ev2 := by
  unfold runEventOf runInput evCall2 ev2; rw [pt2Raw_eq, coins2Raw_eq, out2Raw_eq]; rfl
private theorem ev4_run_eq : runEventOf evCall4 (some (0, evC4Out)) = ev4 := by
  unfold runEventOf runInput evCall4 ev4; rw [pt4Raw_eq, coins4Raw_eq, out4Raw_eq]; rfl
private theorem ev6_run_eq : runEventOf evCall6 (some (0, evC6Out)) = ev6 := by
  unfold runEventOf runInput evCall6 ev6; rw [pt6Raw_eq, coins6Raw_eq, out6Raw_eq]; rfl
private theorem ev8_run_eq : runEventOf evCall8 (some (0, evC8Out)) = ev8 := by
  unfold runEventOf runInput evCall8 ev8; rw [pt8Raw_eq, coins8Raw_eq, out8Raw_eq]; rfl
private theorem ev10_run_eq : runEventOf evCall10 (some (0, evC10Out)) = ev10 := by
  unfold runEventOf runInput evCall10 ev10; rw [pt10Raw_eq, coins10Raw_eq, out10Raw_eq]; rfl
private theorem ev12_run_eq : runEventOf evCall12 (some (0, evC12Out)) = ev12 := by
  unfold runEventOf runInput evCall12 ev12; rw [pt12Raw_eq, coins12Raw_eq, out12Raw_eq]; rfl
private theorem ev14_run_eq : runEventOf evCall14 (some (0, evC14Out)) = ev14 := by
  unfold runEventOf runInput evCall14 ev14; rw [pt14Raw_eq, coins14Raw_eq, out14Raw_eq]; rfl
private theorem ev16_run_eq : runEventOf evCall16 (some (0, evC16Out)) = ev16 := by
  unfold runEventOf runInput evCall16 ev16; rw [pt16Raw_eq, coins16Raw_eq, out16Raw_eq]; rfl
private theorem ev18_run_eq : runEventOf evCall18 (some (0, evC18Out)) = ev18 := by
  unfold runEventOf runInput evCall18 ev18; rw [pt18Raw_eq, coins18Raw_eq, out18Raw_eq]; rfl
private theorem ev20_run_eq : runEventOf evCall20 (some (0, evC20Out)) = ev20 := by
  unfold runEventOf runInput evCall20 ev20; rw [pt20Raw_eq, coins20Raw_eq, out20Raw_eq]; rfl
private theorem ev22_run_eq : runEventOf evCall22 (some (0, evC22Out)) = ev22 := by
  unfold runEventOf runInput evCall22 ev22; rw [pt22Raw_eq, coins22Raw_eq, out22Raw_eq]; rfl
private theorem ev3_run_eq : runEventOf evCall3 (some (0, evC3Out)) = ev3 := by
  unfold runEventOf runInput evCall3 ev3; rw [out2Raw_eq, coins3Raw_eq, pt2Raw_eq]; rfl
private theorem ev5_run_eq : runEventOf evCall5 (some (0, evC5Out)) = ev5 := by
  unfold runEventOf runInput evCall5 ev5; rw [out4Raw_eq, coins5Raw_eq, pt4Raw_eq]; rfl
private theorem ev7_run_eq : runEventOf evCall7 (some (0, evC7Out)) = ev7 := by
  unfold runEventOf runInput evCall7 ev7; rw [out6Raw_eq, coins7Raw_eq, pt6Raw_eq]; rfl
private theorem ev9_run_eq : runEventOf evCall9 (some (0, evC9Out)) = ev9 := by
  unfold runEventOf runInput evCall9 ev9; rw [out8Raw_eq, coins9Raw_eq, pt8Raw_eq]; rfl
private theorem ev11_run_eq : runEventOf evCall11 (some (0, evC11Out)) = ev11 := by
  unfold runEventOf runInput evCall11 ev11; rw [out10Raw_eq, coins11Raw_eq, pt10Raw_eq]; rfl
private theorem ev13_run_eq : runEventOf evCall13 (some (0, evC13Out)) = ev13 := by
  unfold runEventOf runInput evCall13 ev13; rw [out12Raw_eq, coins13Raw_eq, pt12Raw_eq]; rfl
private theorem ev15_run_eq : runEventOf evCall15 (some (0, evC15Out)) = ev15 := by
  unfold runEventOf runInput evCall15 ev15; rw [out14Raw_eq, coins15Raw_eq, pt14Raw_eq]; rfl
private theorem ev17_run_eq : runEventOf evCall17 (some (0, evC17Out)) = ev17 := by
  unfold runEventOf runInput evCall17 ev17; rw [out16Raw_eq, coins17Raw_eq, pt16Raw_eq]; rfl
private theorem ev19_run_eq : runEventOf evCall19 (some (0, evC19Out)) = ev19 := by
  unfold runEventOf runInput evCall19 ev19; rw [out18Raw_eq, coins19Raw_eq, pt18Raw_eq]; rfl
private theorem ev21_run_eq : runEventOf evCall21 (some (0, evC21Out)) = ev21 := by
  unfold runEventOf runInput evCall21 ev21; rw [out20Raw_eq, coins21Raw_eq, pt20Raw_eq]; rfl
private theorem ev23_run_eq : runEventOf evCall23 (some (0, evC23Out)) = ev23 := by
  unfold runEventOf runInput evCall23 ev23; rw [out22Raw_eq, coins23Raw_eq, pt22Raw_eq]; rfl
private theorem ev24_run_eq : runEventOf evCall24 (some (0, evC24Out)) = ev24 := by
  unfold runEventOf runInput evCall24 ev24; rw [out1Raw_eq, coins24Raw_eq, pt1Raw_eq]; rfl

/-! ## Top-Level Real-Primitive Direct-ELF 25-Call `ImplHalf` Theorems -/

/-- Direct-ELF real-primitive `ImplHalf` at `evictedCompFitsReal` (`25` calls, zero
`RealHooksAgreeOnInput` obligations). -/
theorem impl_half_real_pinned_of_25_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 files6 files7 files8
     files9 files10 files11 files12 files13 files14 files15 files16
     files17 files18 files19 files20 files21 files22 files23 files24 :
     List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hValid3 : ValidCall3Files files3 = true)
    (hValid4 : ValidCall4Files files4 = true)
    (hValid5 : ValidCall5Files files5 = true)
    (hValid6 : ValidCall6Files files6 = true)
    (hValid7 : ValidCall7Files files7 = true)
    (hValid8 : ValidCall8Files files8 = true)
    (hValid9 : ValidCall9Files files9 = true)
    (hValid10 : ValidCall10Files files10 = true)
    (hValid11 : ValidCall11Files files11 = true)
    (hValid12 : ValidCall12Files files12 = true)
    (hValid13 : ValidCall13Files files13 = true)
    (hValid14 : ValidCall14Files files14 = true)
    (hValid15 : ValidCall15Files files15 = true)
    (hValid16 : ValidCall16Files files16 = true)
    (hValid17 : ValidCall17Files files17 = true)
    (hValid18 : ValidCall18Files files18 = true)
    (hValid19 : ValidCall19Files files19 = true)
    (hValid20 : ValidCall20Files files20 = true)
    (hValid21 : ValidCall21Files files21 = true)
    (hValid23 : ValidCall23Files files23 = true)
    (hRun0 : cliRunElf H addrs evInp0 = some (evOut0 files0))
    (hRun1 : cliRunElf H addrs (evInp1 files0) = some (evOut1 files1))
    (hRun2 : cliRunElf H addrs (evInp2 files1) = some (evOut2 files2))
    (hRun3 : cliRunElf H addrs evInp3 = some (evOut3 files3))
    (hRun4 : cliRunElf H addrs (evInp4 files3) = some (evOut4 files4))
    (hRun5 : cliRunElf H addrs (evInp5 files2) = some (evOut5 files5))
    (hRun6 : cliRunElf H addrs (evInp6 files5) = some (evOut6 files6))
    (hRun7 : cliRunElf H addrs (evInp7 files4) = some (evOut7 files7))
    (hRun8 : cliRunElf H addrs (evInp8 files7) = some (evOut8 files8))
    (hRun9 : cliRunElf H addrs (evInp9 files6) = some (evOut9 files9))
    (hRun10 : cliRunElf H addrs (evInp10 files9) = some (evOut10 files10))
    (hRun11 : cliRunElf H addrs (evInp11 files8) = some (evOut11 files11))
    (hRun12 : cliRunElf H addrs (evInp12 files11) = some (evOut12 files12))
    (hRun13 : cliRunElf H addrs (evInp13 files10) = some (evOut13 files13))
    (hRun14 : cliRunElf H addrs (evInp14 files13) = some (evOut14 files14))
    (hRun15 : cliRunElf H addrs (evInp15 files12) = some (evOut15 files15))
    (hRun16 : cliRunElf H addrs (evInp16 files15) = some (evOut16 files16))
    (hRun17 : cliRunElf H addrs (evInp17 files14) = some (evOut17 files17))
    (hRun18 : cliRunElf H addrs (evInp18 files17) = some (evOut18 files18))
    (hRun19 : cliRunElf H addrs (evInp19 files16) = some (evOut19 files19))
    (hRun20 : cliRunElf H addrs (evInp20 files19) = some (evOut20 files20))
    (hRun21 : cliRunElf H addrs (evInp21 files18) = some (evOut21 files21))
    (hRun22 : cliRunElf H addrs (evInp22 files21) = some (evOut22 files22))
    (hRun23 : cliRunElf H addrs (evInp23 files20) = some (evOut23 files23))
    (hRun24 : cliRunElf H addrs (evInp24 files23) = some (evOut24 files24)) :
    (cliCompShapeReal addrs).ImplHalf
      evictedCompFitsReal
      H Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  have hFits := evictedCompFitsReal_of_real hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp evSetup evSetup_plausible
  refine ⟨(interp, realCliHooks), compRecordsReal interp evSetup, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← evEvents_eq]
    have hHonBun : HonestBundleDir interp (compRecordsReal interp evSetup) (evBundle evSetup) := by
      rw [← honestPublicBundle_real_eq_evBundle hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceFp : ∀ x ∈ evAliceBaseFiles evSetup, CliFilePath x.1 := by
      rw [← commonFiles_alice_real_eq_evAliceBaseFiles hReal]
      exact commonFiles_alice_cliFilePath interp (compRecordsReal interp evSetup)
    have hBobFp : ∀ x ∈ evBobBaseFiles evSetup, CliFilePath x.1 := by
      rw [← bobFiles_real_eq_evBobBaseFiles hReal]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (evAliceBaseFiles evSetup)) := by
      rw [← commonFiles_alice_real_eq_evAliceBaseFiles hReal]
      exact filesBounded_of_cliFilePaths
        (commonFiles_alice_cliFilePath interp (compRecordsReal interp evSetup))
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (evBobBaseFiles evSetup)) := by
      rw [← bobFiles_real_eq_evBobBaseFiles hReal]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf rfl x h2
    have hba : ("bob" : String) ≠ "alice" := by decide
    rw [initTurn_real_eq_mkTurn hReal]
    unfold evEvents
    -- Call 0: alice init
    have hVal0 : ValidCall interp (compRecordsReal interp evSetup)
        (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false)
        evCall0 := by
      have hNoSess0 :
          (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).records
            (compRecordsReal interp evSetup) "alice" = none := by
        rw [← initTurn_real_eq_mkTurn hReal]
        exact initDirs_alice_no_session interp (compRecordsReal interp evSetup)
      have hc0Len : evC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, evCall0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor evCall0
        ((mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).dirs "alice")
        evInp0 := by
      rw [evInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall0 (evAliceBaseFiles evSetup) hAliceFp
        (bundleFiles_cliFilePath (evBundle evSetup))
        (by rw [← commonFiles_alice_real_eq_evAliceBaseFiles hReal]
            exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change evC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf evCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput evCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, evBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    have hAfter0 :
        (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).after
          (compRecordsReal interp evSetup) evCall0 0 [] (filesOf files0) =
        mkTurn (filesOf (scrubList files0)) (filesOf (evBobBaseFiles evSetup)) [] false := by
      change (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).after
          (evictedRecordsI0 evSetup) evCall0 0 [] (filesOf files0) = _
      rw [after_alice_mkTurn rfl,
        scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid0)]
      rfl
    rw [← hEv0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    -- Call 1: alice send "skip-0"
    refine aliceSendStepReal (c := evCall1) (out := evC1Out) (ev := ev1)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide)
      (validSameFiles_scrub_cliFilePath hValid0) (validSameFiles_scrub_len hValid0)
      (validSameFiles_alice_records_ne_none hValid0 _ _ false) (evInp1_eq_mkInp files0)
      hRun1 ev1_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid1)]
    set s1 := ([] : List HwBytes) ++ (sentBody evC1Out).toList
    have hLen1 : s1.length ≤ 1 := by
      have := sentBody_toList_length_le_one evC1Out
      simp only [s1, List.nil_append]; omega
    have hMem1_1 : ∀ m, sentBody out1Bytes = some m → m ∈ s1 :=
      fun _ hm => mem_sentBody_toList hm
    -- Call 2: alice send "init-1"
    refine aliceSendStepReal (c := evCall2) (out := evC2Out) (ev := ev2)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid1) (validSameFiles_scrub_len hValid1)
      (validSameFiles_alice_records_ne_none hValid1 _ _ false) (evInp2_eq_mkInp files1)
      hRun2 ev2_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid2)]
    set s2 := s1 ++ (sentBody evC2Out).toList
    have hLen2 : s2.length ≤ 2 := by
      have := sentBody_toList_length_le_one evC2Out
      simp only [s2, List.length_append]; omega
    have hMem1_2 : ∀ m, sentBody out1Bytes = some m → m ∈ s2 :=
      mem_append_left_of_forall hMem1_1
    have hMem2_2 : ∀ m, sentBody out2Bytes = some m → m ∈ s2 :=
      fun _ hm => List.mem_append_right s1 (mem_sentBody_toList hm)
    -- Call 3: bob recv prekey "init-1"
    have hVal3 : ValidCall interp (compRecordsReal interp evSetup)
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false)
        evCall3 := by
      have hc3Len : evC3Coins.length = 32 := by decide +kernel
      have hStdin3 : checkRecvStdinBounded evC3Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, evCall3]
      exact ⟨hc3Len, stdinBounded_recv_of_check hStdin3,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl out2_head_ne_whisper,
          pqFromHonest_of_prekey_mem out2_head_ne_whisper hMem2_2⟩⟩
    have hInp3 : InputsFor evCall3
        ((mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false).dirs "bob")
        evInp3 := by
      dsimp only [mkTurn]; simp only [hba, ↓reduceIte]
      rw [evInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall3 (evBobBaseFiles evSetup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_real_eq_evBobBaseFiles hReal]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf rfl x))
        (fun _ h => nomatch h)
        (by change evC3Coins.length < 2 ^ 31; decide +kernel)
    have hNoMatch3 : ¬ PreKeyNoMatch (evictedRecordsI0 evSetup)
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false)
        evCall3 := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      nomatch ((bobBaseFiles_no_session (filesOf (scrubList files2)) s2 false).symm.trans hrec)
    have hAfter3 :
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false).after
          (compRecordsReal interp evSetup) evCall3 0 evC3Out (filesOf files3) =
        mkTurn (filesOf (scrubList files2)) (filesOf (scrubList files3)) s2 false := by
      change (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false).after
          (evictedRecordsI0 evSetup) evCall3 0 evC3Out (filesOf files3) = _
      rw [after_bob_mkTurn rfl hNoMatch3,
        scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid3)]
      simp [evCall3]
    rw [← ev3_run_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3 hRun3 ?_
    rw [hAfter3]
    -- Call 4: bob send
    refine bobSendStepReal (c := evCall4) (out := evC4Out) (ev := ev4)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid3) (validSameFiles_scrub_len hValid3)
      (validSameFiles_bob_records_ne_none hValid3 _ _ false) (evInp4_eq_mkInp files3)
      hRun4 ev4_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid4)]
    set s4 := s2 ++ (sentBody evC4Out).toList
    have hLen4 : s4.length ≤ 3 := by
      have := sentBody_toList_length_le_one evC4Out
      simp only [s4, List.length_append]; omega
    have hMem1_4 : ∀ m, sentBody out1Bytes = some m → m ∈ s4 :=
      mem_append_left_of_forall hMem1_2
    have hMem4 : body4Bytes ∈ s4 := mem_sentBody_append_right out4_split_eq
    -- Call 5: alice recv whisper
    refine aliceRecvWhisperStepReal (c := evCall5) (out := evC5Out) (body := body4Bytes) (ev := ev5)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out4_split_eq hMem4
      (validSameFiles_scrub_cliFilePath hValid2) (validSameFiles_scrub_len hValid2)
      (validSameFiles_alice_records_ne_none hValid2 _ _ false) (evInp5_eq_mkInp files2)
      hRun5 ev5_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid5)]
    -- Call 6: alice send
    refine aliceSendStepReal (c := evCall6) (out := evC6Out) (ev := ev6)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid5) (validSameFiles_scrub_len hValid5)
      (validSameFiles_alice_records_ne_none hValid5 _ _ false) (evInp6_eq_mkInp files5)
      hRun6 ev6_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid6)]
    set s6 := s4 ++ (sentBody evC6Out).toList
    have hLen6 : s6.length ≤ 4 := by
      have := sentBody_toList_length_le_one evC6Out
      simp only [s6, List.length_append]; omega
    have hMem1_6 : ∀ m, sentBody out1Bytes = some m → m ∈ s6 :=
      mem_append_left_of_forall hMem1_4
    have hMem6 : body6Bytes ∈ s6 := mem_sentBody_append_right out6_split_eq
    -- Call 7: bob recv whisper
    refine bobRecvWhisperStepReal (c := evCall7) (out := evC7Out) (body := body6Bytes) (ev := ev7)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out6_split_eq hMem6
      (validSameFiles_scrub_cliFilePath hValid4) (validSameFiles_scrub_len hValid4)
      (validSameFiles_bob_records_ne_none hValid4 _ _ false) (evInp7_eq_mkInp files4)
      hRun7 ev7_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid7)]
    -- Call 8: bob send
    refine bobSendStepReal (c := evCall8) (out := evC8Out) (ev := ev8)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid7) (validSameFiles_scrub_len hValid7)
      (validSameFiles_bob_records_ne_none hValid7 _ _ false) (evInp8_eq_mkInp files7)
      hRun8 ev8_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid8)]
    set s8 := s6 ++ (sentBody evC8Out).toList
    have hLen8 : s8.length ≤ 5 := by
      have := sentBody_toList_length_le_one evC8Out
      simp only [s8, List.length_append]; omega
    have hMem1_8 : ∀ m, sentBody out1Bytes = some m → m ∈ s8 :=
      mem_append_left_of_forall hMem1_6
    have hMem8 : body8Bytes ∈ s8 := mem_sentBody_append_right out8_split_eq
    -- Call 9: alice recv whisper
    refine aliceRecvWhisperStepReal (c := evCall9) (out := evC9Out) (body := body8Bytes) (ev := ev9)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out8_split_eq hMem8
      (validSameFiles_scrub_cliFilePath hValid6) (validSameFiles_scrub_len hValid6)
      (validSameFiles_alice_records_ne_none hValid6 _ _ false) (evInp9_eq_mkInp files6)
      hRun9 ev9_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid9)]
    -- Call 10: alice send
    refine aliceSendStepReal (c := evCall10) (out := evC10Out) (ev := ev10)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid9) (validSameFiles_scrub_len hValid9)
      (validSameFiles_alice_records_ne_none hValid9 _ _ false) (evInp10_eq_mkInp files9)
      hRun10 ev10_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid10)]
    set s10 := s8 ++ (sentBody evC10Out).toList
    have hLen10 : s10.length ≤ 6 := by
      have := sentBody_toList_length_le_one evC10Out
      simp only [s10, List.length_append]; omega
    have hMem1_10 : ∀ m, sentBody out1Bytes = some m → m ∈ s10 :=
      mem_append_left_of_forall hMem1_8
    have hMem10 : body10Bytes ∈ s10 := mem_sentBody_append_right out10_split_eq
    -- Call 11: bob recv whisper
    refine bobRecvWhisperStepReal (c := evCall11) (out := evC11Out) (body := body10Bytes) (ev := ev11)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out10_split_eq hMem10
      (validSameFiles_scrub_cliFilePath hValid8) (validSameFiles_scrub_len hValid8)
      (validSameFiles_bob_records_ne_none hValid8 _ _ false) (evInp11_eq_mkInp files8)
      hRun11 ev11_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid11)]
    -- Call 12: bob send
    refine bobSendStepReal (c := evCall12) (out := evC12Out) (ev := ev12)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid11) (validSameFiles_scrub_len hValid11)
      (validSameFiles_bob_records_ne_none hValid11 _ _ false) (evInp12_eq_mkInp files11)
      hRun12 ev12_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid12)]
    set s12 := s10 ++ (sentBody evC12Out).toList
    have hLen12 : s12.length ≤ 7 := by
      have := sentBody_toList_length_le_one evC12Out
      simp only [s12, List.length_append]; omega
    have hMem1_12 : ∀ m, sentBody out1Bytes = some m → m ∈ s12 :=
      mem_append_left_of_forall hMem1_10
    have hMem12 : body12Bytes ∈ s12 := mem_sentBody_append_right out12_split_eq
    -- Call 13: alice recv whisper
    refine aliceRecvWhisperStepReal (c := evCall13) (out := evC13Out) (body := body12Bytes) (ev := ev13)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out12_split_eq hMem12
      (validSameFiles_scrub_cliFilePath hValid10) (validSameFiles_scrub_len hValid10)
      (validSameFiles_alice_records_ne_none hValid10 _ _ false) (evInp13_eq_mkInp files10)
      hRun13 ev13_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid13)]
    -- Call 14: alice send
    refine aliceSendStepReal (c := evCall14) (out := evC14Out) (ev := ev14)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid13) (validSameFiles_scrub_len hValid13)
      (validSameFiles_alice_records_ne_none hValid13 _ _ false) (evInp14_eq_mkInp files13)
      hRun14 ev14_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid14)]
    set s14 := s12 ++ (sentBody evC14Out).toList
    have hLen14 : s14.length ≤ 8 := by
      have := sentBody_toList_length_le_one evC14Out
      simp only [s14, List.length_append]; omega
    have hMem1_14 : ∀ m, sentBody out1Bytes = some m → m ∈ s14 :=
      mem_append_left_of_forall hMem1_12
    have hMem14 : body14Bytes ∈ s14 := mem_sentBody_append_right out14_split_eq
    -- Call 15: bob recv whisper
    refine bobRecvWhisperStepReal (c := evCall15) (out := evC15Out) (body := body14Bytes) (ev := ev15)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out14_split_eq hMem14
      (validSameFiles_scrub_cliFilePath hValid12) (validSameFiles_scrub_len hValid12)
      (validSameFiles_bob_records_ne_none hValid12 _ _ false) (evInp15_eq_mkInp files12)
      hRun15 ev15_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid15)]
    -- Call 16: bob send
    refine bobSendStepReal (c := evCall16) (out := evC16Out) (ev := ev16)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid15) (validSameFiles_scrub_len hValid15)
      (validSameFiles_bob_records_ne_none hValid15 _ _ false) (evInp16_eq_mkInp files15)
      hRun16 ev16_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid16)]
    set s16 := s14 ++ (sentBody evC16Out).toList
    have hLen16 : s16.length ≤ 9 := by
      have := sentBody_toList_length_le_one evC16Out
      simp only [s16, List.length_append]; omega
    have hMem1_16 : ∀ m, sentBody out1Bytes = some m → m ∈ s16 :=
      mem_append_left_of_forall hMem1_14
    have hMem16 : body16Bytes ∈ s16 := mem_sentBody_append_right out16_split_eq
    -- Call 17: alice recv whisper
    refine aliceRecvWhisperStepReal (c := evCall17) (out := evC17Out) (body := body16Bytes) (ev := ev17)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out16_split_eq hMem16
      (validSameFiles_scrub_cliFilePath hValid14) (validSameFiles_scrub_len hValid14)
      (validSameFiles_alice_records_ne_none hValid14 _ _ false) (evInp17_eq_mkInp files14)
      hRun17 ev17_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid17)]
    -- Call 18: alice send
    refine aliceSendStepReal (c := evCall18) (out := evC18Out) (ev := ev18)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid17) (validSameFiles_scrub_len hValid17)
      (validSameFiles_alice_records_ne_none hValid17 _ _ false) (evInp18_eq_mkInp files17)
      hRun18 ev18_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid18)]
    set s18 := s16 ++ (sentBody evC18Out).toList
    have hLen18 : s18.length ≤ 10 := by
      have := sentBody_toList_length_le_one evC18Out
      simp only [s18, List.length_append]; omega
    have hMem1_18 : ∀ m, sentBody out1Bytes = some m → m ∈ s18 :=
      mem_append_left_of_forall hMem1_16
    have hMem18 : body18Bytes ∈ s18 := mem_sentBody_append_right out18_split_eq
    -- Call 19: bob recv whisper
    refine bobRecvWhisperStepReal (c := evCall19) (out := evC19Out) (body := body18Bytes) (ev := ev19)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out18_split_eq hMem18
      (validSameFiles_scrub_cliFilePath hValid16) (validSameFiles_scrub_len hValid16)
      (validSameFiles_bob_records_ne_none hValid16 _ _ false) (evInp19_eq_mkInp files16)
      hRun19 ev19_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid19)]
    -- Call 20: bob send
    refine bobSendStepReal (c := evCall20) (out := evC20Out) (ev := ev20)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid19) (validSameFiles_scrub_len hValid19)
      (validSameFiles_bob_records_ne_none hValid19 _ _ false) (evInp20_eq_mkInp files19)
      hRun20 ev20_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid20)]
    set s20 := s18 ++ (sentBody evC20Out).toList
    have hLen20 : s20.length ≤ 11 := by
      have := sentBody_toList_length_le_one evC20Out
      simp only [s20, List.length_append]; omega
    have hMem1_20 : ∀ m, sentBody out1Bytes = some m → m ∈ s20 :=
      mem_append_left_of_forall hMem1_18
    have hMem20 : body20Bytes ∈ s20 := mem_sentBody_append_right out20_split_eq
    -- Call 21: alice recv whisper
    refine aliceRecvWhisperStepReal (c := evCall21) (out := evC21Out) (body := body20Bytes) (ev := ev21)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out20_split_eq hMem20
      (validSameFiles_scrub_cliFilePath hValid18) (validSameFiles_scrub_len hValid18)
      (validSameFiles_alice_records_ne_none hValid18 _ _ false) (evInp21_eq_mkInp files18)
      hRun21 ev21_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSixChainFiles_cliFilePath hValid21)]
    -- Call 22: alice send "a5" (0 guards needed!)
    refine aliceSendStepReal (c := evCall22) (out := evC22Out) (ev := ev22)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSixChainFiles_scrub_cliFilePath hValid21) (validSixChainFiles_scrub_len hValid21)
      (validSixChainFiles_alice_records_ne_none hValid21 _ _ false) (evInp22_eq_mkInp files21)
      hRun22 ev22_run_eq ?_
    set s22 := s20 ++ (sentBody evC22Out).toList
    have hMem1_22 : ∀ m, sentBody out1Bytes = some m → m ∈ s22 :=
      mem_append_left_of_forall hMem1_20
    have hMem22 : body22Bytes ∈ s22 := mem_sentBody_append_right out22_split_eq
    -- Call 23: bob recv whisper "a5"
    refine bobRecvWhisperStepReal (c := evCall23) (out := evC23Out) (body := body22Bytes) (ev := ev23)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out22_split_eq hMem22
      (validSameFiles_scrub_cliFilePath hValid20) (validSameFiles_scrub_len hValid20)
      (validSameFiles_bob_records_ne_none hValid20 _ _ false) (evInp23_eq_mkInp files20)
      hRun23 ev23_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSixChainFiles_cliFilePath hValid23)]
    -- Call 24: bob recv prekey "skip-0" (0 guards needed!)
    have hVal24 : ValidCall interp (compRecordsReal interp evSetup)
        (mkTurn (scrub (filesOf files22)) (filesOf (scrubList files23)) s22 false)
        evCall24 := by
      have hc24Len : evC24Coins.length = 32 := by decide +kernel
      have hStdin24 : checkRecvStdinBounded evC24Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, evCall24]
      exact ⟨hc24Len, stdinBounded_recv_of_check hStdin24,
        by simpa [mkTurn, hba] using validSixChainFiles_scrub_bounded hValid23,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl out1_head_ne_whisper,
          pqFromHonest_of_prekey_mem out1_head_ne_whisper hMem1_22⟩⟩
    have hInp24 : InputsFor evCall24
        ((mkTurn (scrub (filesOf files22)) (filesOf (scrubList files23)) s22 false).dirs "bob")
        (evInp24 files23) := by
      dsimp only [mkTurn]; simp only [hba, ↓reduceIte]
      rw [evInp24_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall24 (scrubList files23)
        (validSixChainFiles_scrub_cliFilePath hValid23) (fun _ h => nomatch h)
        (validSixChainFiles_scrub_len hValid23) (fun _ h => nomatch h)
        (by change evC24Coins.length < 2 ^ 31; decide +kernel)
    rw [← ev24_run_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal24 hInp24 hRun24 ?_
    exact CliTraces.done _
  · rw [← evEvents_eq]
    exact invertsGuarded_of_noInverts rfl

/-- Direct-ELF real-primitive `ImplHalf` at `CliSetupMatchesReal evSetup`. -/
theorem impl_half_real_of_25_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 files6 files7 files8
     files9 files10 files11 files12 files13 files14 files15 files16
     files17 files18 files19 files20 files21 files22 files23 files24 :
     List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hValid3 : ValidCall3Files files3 = true)
    (hValid4 : ValidCall4Files files4 = true)
    (hValid5 : ValidCall5Files files5 = true)
    (hValid6 : ValidCall6Files files6 = true)
    (hValid7 : ValidCall7Files files7 = true)
    (hValid8 : ValidCall8Files files8 = true)
    (hValid9 : ValidCall9Files files9 = true)
    (hValid10 : ValidCall10Files files10 = true)
    (hValid11 : ValidCall11Files files11 = true)
    (hValid12 : ValidCall12Files files12 = true)
    (hValid13 : ValidCall13Files files13 = true)
    (hValid14 : ValidCall14Files files14 = true)
    (hValid15 : ValidCall15Files files15 = true)
    (hValid16 : ValidCall16Files files16 = true)
    (hValid17 : ValidCall17Files files17 = true)
    (hValid18 : ValidCall18Files files18 = true)
    (hValid19 : ValidCall19Files files19 = true)
    (hValid20 : ValidCall20Files files20 = true)
    (hValid21 : ValidCall21Files files21 = true)
    (hValid23 : ValidCall23Files files23 = true)
    (hRun0 : cliRunElf H addrs evInp0 = some (evOut0 files0))
    (hRun1 : cliRunElf H addrs (evInp1 files0) = some (evOut1 files1))
    (hRun2 : cliRunElf H addrs (evInp2 files1) = some (evOut2 files2))
    (hRun3 : cliRunElf H addrs evInp3 = some (evOut3 files3))
    (hRun4 : cliRunElf H addrs (evInp4 files3) = some (evOut4 files4))
    (hRun5 : cliRunElf H addrs (evInp5 files2) = some (evOut5 files5))
    (hRun6 : cliRunElf H addrs (evInp6 files5) = some (evOut6 files6))
    (hRun7 : cliRunElf H addrs (evInp7 files4) = some (evOut7 files7))
    (hRun8 : cliRunElf H addrs (evInp8 files7) = some (evOut8 files8))
    (hRun9 : cliRunElf H addrs (evInp9 files6) = some (evOut9 files9))
    (hRun10 : cliRunElf H addrs (evInp10 files9) = some (evOut10 files10))
    (hRun11 : cliRunElf H addrs (evInp11 files8) = some (evOut11 files11))
    (hRun12 : cliRunElf H addrs (evInp12 files11) = some (evOut12 files12))
    (hRun13 : cliRunElf H addrs (evInp13 files10) = some (evOut13 files13))
    (hRun14 : cliRunElf H addrs (evInp14 files13) = some (evOut14 files14))
    (hRun15 : cliRunElf H addrs (evInp15 files12) = some (evOut15 files15))
    (hRun16 : cliRunElf H addrs (evInp16 files15) = some (evOut16 files16))
    (hRun17 : cliRunElf H addrs (evInp17 files14) = some (evOut17 files17))
    (hRun18 : cliRunElf H addrs (evInp18 files17) = some (evOut18 files18))
    (hRun19 : cliRunElf H addrs (evInp19 files16) = some (evOut19 files19))
    (hRun20 : cliRunElf H addrs (evInp20 files19) = some (evOut20 files20))
    (hRun21 : cliRunElf H addrs (evInp21 files18) = some (evOut21 files21))
    (hRun22 : cliRunElf H addrs (evInp22 files21) = some (evOut22 files22))
    (hRun23 : cliRunElf H addrs (evInp23 files20) = some (evOut23 files23))
    (hRun24 : cliRunElf H addrs (evInp24 files23) = some (evOut24 files24)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal evSetup)
      H Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace := by
  obtain ⟨iw, r, hfit, hrest⟩ :=
    impl_half_real_pinned_of_25_calls_elf H addrs
      files0 files1 files2 files3 files4 files5 files6 files7 files8
      files9 files10 files11 files12 files13 files14 files15 files16
      files17 files18 files19 files20 files21 files22 files23 files24
      hValid0 hValid1 hValid2 hValid3 hValid4 hValid5 hValid6 hValid7
      hValid8 hValid9 hValid10 hValid11 hValid12 hValid13 hValid14 hValid15
      hValid16 hValid17 hValid18 hValid19 hValid20 hValid21 hValid23
      hRun0 hRun1 hRun2 hRun3 hRun4 hRun5 hRun6 hRun7 hRun8 hRun9 hRun10
      hRun11 hRun12 hRun13 hRun14 hRun15 hRun16 hRun17 hRun18 hRun19 hRun20
      hRun21 hRun22 hRun23 hRun24
  exact ⟨iw, r, hfit.1, hrest⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceReal
