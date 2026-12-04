/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealNoExplains -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Clean4Explain -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalTrials4 -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003

/-!
# Call-4 (`alice recv` Non-Canonical Whisper) Real-Primitive Non-Collision (`RealClean4.lean`)

Proves `explains_clean4_real`, `not_readCollisionCli_clean4_real`, `tMut4M2Pure_mem_recvReps_real`,
`not_reselectCollisionOn_clean4_real`, `not_recvCollisionOn_clean4_real`, and
`not_nextEventCollides_ev4_real` under `CliSetupMatchesRealPinned` + `RealSpqrMatch S`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree)
open DY.Libsignal.Refinement (WireFields canonicalVariation)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet (
  RecvChain TREvent TRSignalMsg TRState computeMac consumeMessageKey createChain findRecvChain
  hmac kdfCk kdfRk lit litByte messageVersion parseTrSignalMsg recvChainFor skippedSeeds spqrB2A
  trHonestWireMsg trMsgKeys x25519LowOrder
)
open DY.Libsignal.Composed.Refinement (
  Explains Ghost GhostAndSemMatchSetup MatchesEventsAt MemoCollisionOn OpaqueSymbolSemantics
  OutputsMatch ProtocolSetup RecvCollisionOn ReselectCollisionOn RunMatches Step TrialCtx VisEntry
  availableStates ecKey eventIdx gamma gamma' getMessageSentAt_attackerKnows honestSaltsOf
  isBobDone lastSent ofByteArray ownKeys parsePreKeyWire plaintextTerms randTerm
  recvRepresentationsOn rngEntry runSteps runTrace runWrapped setupTrace spqrKeyBytes stepView
  storedRatchetKeys storedSecrets storedStates trWireBytes trialTerms whisperTrials
)
open DY.Libsignal.Composed.Refinement.Cli (
  ExternContractsHoldCli NextEventCollides ReadCollisionCli RealPrimsMatch RealSpqrMatch
  StepReadsCollisionOn
)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.Swarm.CREF (b1_setupPublic_6)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (
  aliceSt createChain_comm encMsg encSig encSt notInit_recv parse_encMsg ratchetState recvSt
)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of m0_next_false)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (length_append_entry_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tCat tRnd tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision (not_nextEventCollides_accepted_recv)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003 (
  not_signalMsgAcceptedOnlyViaCollision_of_no_explains
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq leBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  aesCbcEncryptFast gamma'_kdfExtract_real gamma'_randTerm_nz gamma'_randTerm_zero gamma'_symEnc_real
  gamma'_trunc8 gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz hkdfBlock1Fast
  hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (bytesOf dhsBId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (if_pos')
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (NoSkippedKeys)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes (
  cBPure cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encMsg3Pure encSig1Pure encSig3Pure
  gClean7003 isAliceWire_tTrW_dhPk_rnd key0Pure key3Pure key3Pure_eq o1Pure o1_eq_pure pqMsg1Pure
  pqMsg3Pure stA0Pure stA1Pure stB0'Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq stB1Pure_sid_eq
  stB2Pure tMut4M2Pure wire4MutPure
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (
  ev0_nextBundleIds getMessageSentAt_le m1Clean m1Clean_props p1Of parse_out1Of runTrace_ssClean2
  setupTrace_eq_t4 spqrHeaded_computeMac ssClean2 t5_sent_25_26 t6Clean visClean2
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (
  bobDoneBaseKeys_t6Clean ghostWF_clean3 m2Clean m2Clean_next m2Clean_ok modelRunWF_clean3 ssClean3
  t7Clean t7Clean_length visClean3 vis_m2Clean
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac (
  ghostWF_clean4 honestSaltsOf_ssClean4 lastSent_t7Clean_t8Clean m3Clean m3Clean_props
  modelRunWF_clean4 noSkippedKeys_t8Clean plaintextTerms_visClean4 runTrace_ssClean4
  sendTerms_visClean4 ssClean4 storedSecrets_t8Clean storedStates_t8Clean t8Clean t8Clean_length
  visClean4 vis_m3Clean
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  body3M2Bytes body4M2Bytes checkWhisper4M2 checkWhisper4M2_eq ck0Bytes
  cksB0Bytes cksB1Bytes coins1Bytes coins2Bytes coins2Raw_eq ct1M2Bytes ct3M2Bytes dhsA0Bytes
  ek0Bytes encKey1Bytes encKey3Bytes ent0Bytes ev0 ev1_m2 ev2_m2 ev3_m2 ev4Variation ev4_m2
  in4M2Bytes in4M2Raw_eq in4M2_split_eq iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes
  mac3M2Bytes macKey1Bytes macKey3Bytes out1M2Bytes out1M2Raw_eq out3M2Bytes out3M2Raw out3M2Raw_eq
  out3M2_split_eq pqrBytes pqMsg1Bytes pqMsg3Bytes pt1M2Bytes pt1M2Raw pt1M2Raw_eq pt3M2Bytes
  pt3M2Raw_eq rk0Bytes rk1Bytes rk2Bytes salt1Bytes salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes
  wire3M2Bytes wire4M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers (
  CandEntry EntryCovered ListCovers computeTrMacFast gamma_computeMac_trMsgKeys_real
  gamma_litByte_eq gamma_spqrRecvKey_real listCovers_append listCovers_cons listCovers_nil
  not_kyberMismatchOn_of_kemEncap_bounded not_macTagForgeryOrCollision_of_ne
  not_memoCollisionOn_of_candHsBool
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (
  cksBB0Bytes coins_slice_props dh45Bytes dh55Bytes infoMessageKeysBytes infoRatchetBytes
  ivBlock1Bytes ivBlock3Bytes kyber_decaps_7003 kyber_encaps_7003 kyber_lengths_7003
  leBytes_eq_leBytesFast natBytes_eq_leBytesFast ofByteArray_info_labels prkB1Bytes prkBBBytes
  prkMsg3Bytes ratchet_b_facts_real ratchet_bb_facts_real seedBB0Bytes x25519_dh_comm_facts
  x25519_pub_facts
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr (
  call4_mac_mismatches call4_ownKeys_facts ownKeyA0Bytes ownKeyA1Bytes ownKeyB1Bytes ownKeyB2Bytes
  spqrStA0Bytes spqrStA1Bytes spqrStB0Bytes spqrStB1Bytes spqrStB2Bytes spqr_call2_facts
  spqr_call3_facts spqr_init_facts
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2 (
  CoversTerm aiCand aiTerms24 comparseSmallCands covers_agree_dhPk covers_concat
  covers_dhPk covers_kdf covers_list covers_litBytes covers_msgKeys covers_pqSecret covers_pts_nil
  covers_rand_nz
  covers_recvTailTerm_0_1 covers_recvTailTerm_1_2 covers_spqrInit covers_spqrRecvState
  covers_spqrSendKey covers_spqrSendMsg covers_spqrSendState covers_symEnc covers_trWire
  covers_trunc8 decEqCandEntry encKeyZ1Bytes gClean gClean_σ_facts
  ghostAndSemMatchSetup_gClean_real ivBlockZ1Bytes
  listCovers_flatMap_cons listCovers_flatMap_nil listCovers_of_eq listCovers_subset
  listCovers_trStateProxyRoots_oneRecv litCand macKeyZ1Bytes macZ1Bytes
  mkHandshakeBundle prkZ1Bytes ptCand runMatches_clean0_real
  runMatches_clean1_real shapeFnOf shape_tRnd_eq u32SmallBytesList xClean_mem_real
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains (not_explains_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalTrials4 (
  TrialGroupOk call4_bb_and_k3a_facts call4_trial_groups_ok ckK0BBBytes ckK0BBytes ckK3BBBytes
  ckZ3Bytes ckZBBBytes cksBB1Bytes fmac4K3ABytes fmacK0BBBytes fmacK0BBytes fmacK3BBBytes
  fmacZ3Bytes fmacZBBBytes ivK0BBBytes ivK0BBytes ivK3BBBytes ivZ3Bytes ivZBBBytes mac4K3ABytes
  macK0BBBytes macK0BBytes macK3BBBytes macZ3Bytes macZBBBytes mkK0BBBytes mkK0BBytes mkK3BBBytes
  mkZ3Bytes mkZBBBytes prkK0BBBytes prkK0BBytes prkK3BBBytes prkZ3Bytes prkZBBBytes rkBBBytes
)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] ByteSpecs.hmacWith
attribute [local irreducible] DY.Libsignal.Composed.Refinement.leBytes
attribute [local irreducible] Symbolic.BugInjection.natBytes
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

attribute [local instance 2000] decEqCandEntry

/-! ## 1. Call-3 / Call-4 Symbolic Terms, Trial Byte Constants, and `aiTerms4` -/

@[expose] def msgMut4Pure : TRSignalMsg :=
  { wire := wire4MutPure 64 0
    mac := (encSig3Pure 64 0).mac
    version := 4
    ratchetKey := dhPk dhsBPure
    counter := 0
    ciphertext := (encSig3Pure 64 0).ciphertext
    pqRatchet := pqMsg3Pure 64 0 }

theorem parseTrSignalMsg_tMut4M2Pure :
    parseTrSignalMsg (tMut4M2Pure 64 0) = some msgMut4Pure := by
  have hl : (DY.Concat.concat (wire4MutPure 64 0) (encSig3Pure 64 0).mac).length -
      DY.Trunc.trunc8Length = (wire4MutPure 64 0).length := by
    simp [encSig3Pure, encSig, computeMac, DY.Trunc.length_trunc8,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.length_hmac, DY.Trunc.trunc8Length]
  have ht : tMut4M2Pure 64 0 = DY.Concat.concat (wire4MutPure 64 0) (encSig3Pure 64 0).mac := rfl
  have hw : wire4MutPure 64 0 = DY.TrWire.trWireMsg 4 (dhPk dhsBPure) 0 0
      (encSig3Pure 64 0).ciphertext (pqMsg3Pure 64 0) ev4Variation := rfl
  rw [ht]
  simp only [parseTrSignalMsg, hl, DY.Concat.split_concat]
  rw [hw]
  simp only [bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

@[expose] noncomputable def ckBB0Pure : DY.Bytes :=
  (createChain (stB1Pure 64).rk (dhPk dhsBPure) dhsBPure).2

@[expose] noncomputable def trialAiEntries (salt seed peerIk myIk wire : DY.Bytes) : List DY.Bytes :=
  [ hmac salt seed,
    (trMsgKeys salt seed).cipherKey,
    (trMsgKeys salt seed).macKey,
    (trMsgKeys salt seed).iv,
    hmac (trMsgKeys salt seed).macKey (DY.Concat.concat peerIk (DY.Concat.concat myIk wire)),
    computeMac (trMsgKeys salt seed).macKey peerIk myIk wire ]

@[expose] noncomputable def aiTerms4Tail : List DY.Bytes :=
  [ -- j = 0..4 (tags 48..52): Bob ratchet + symmetric step
    hmac stA0Pure.rk (agree (dhPk (tRnd 24 32)) dhsBPure),
    (stB1Pure 64).rk,
    (stB1Pure 64).cks,
    (kdfCk (stB1Pure 64).cks).2,
    (stB2Pure 64 0).cks,
    -- j = 5..11 (tags 53..59): Call-3 honest encrypt (key3Pure 64 0, seedB0)
    hmac (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2,
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).cipherKey,
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey,
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).iv,
    (encSig3Pure 64 0).ciphertext,
    hmac (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey
      (DY.Concat.concat stA0Pure.peerIk (DY.Concat.concat stA0Pure.myIk (encSig3Pure 64 0).wire)),
    (encSig3Pure 64 0).mac,
    -- j = 12..15 (tags 60..63): BB self-ratchet (createChain (stB1Pure 64).rk (dhPk dhsBPure) dhsBPure)
    hmac (stB1Pure 64).rk (agree (dhPk dhsBPure) dhsBPure),
    ckBB0Pure,
    (kdfCk ckBB0Pure).2,
    (kdfCk ckBB0Pure).1,
    -- j = 16..17 (tags 64..65): Call-4 trial MAC on wire4MutPure under (key3Pure 64 0, seedB0)
    hmac (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey
      (DY.Concat.concat stA0Pure.peerIk (DY.Concat.concat stA0Pure.myIk (wire4MutPure 64 0))),
    computeMac (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey
      stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0) ] ++
  -- j = 18..23 (tags 66..71): (zeroKey, seedB0)
  trialAiEntries DY.Spqr.zeroKey (kdfCk (stB1Pure 64).cks).2 stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0) ++
  -- j = 24..29 (tags 72..77): (key0Pure, seedB0)
  trialAiEntries key0Pure (kdfCk (stB1Pure 64).cks).2 stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0) ++
  -- j = 30..35 (tags 78..83): (zeroKey, seedBB0)
  trialAiEntries DY.Spqr.zeroKey (kdfCk ckBB0Pure).2 stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0) ++
  -- j = 36..41 (tags 84..89): (key0Pure, seedBB0)
  trialAiEntries key0Pure (kdfCk ckBB0Pure).2 stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0) ++
  -- j = 42..47 (tags 90..95): (key3Pure 64 0, seedBB0)
  trialAiEntries (key3Pure 64 0) (kdfCk ckBB0Pure).2 stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0) ++
  -- j = 48 (tag 96): rkBB
  [ (createChain (stB1Pure 64).rk (dhPk dhsBPure) dhsBPure).1 ]

@[expose] noncomputable def aiTerms4 : List DY.Bytes := aiTerms24 ++ aiTerms4Tail

theorem covers_rand_zero {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (ts : Nat) :
    CoversTerm interp S g pts sf [] [] (tRnd ts 0) := by
  have hg' := gamma'_randTerm_zero interp S g ts
  refine ⟨by change (gamma' interp S g (randTerm ts 0)).bytes = []; rw [hg'], ?_⟩
  change ListCovers pts sf [] (gamma' interp S g (randTerm ts 0)).memo
  rw [hg']; exact listCovers_nil _ _ _

theorem pqMsg3Pure_eq :
    pqMsg3Pure 64 0 =
      ({ st := (stB1Pure 64).spqr, coins := tRnd 48 0 } : DY.Spqr.SendMsg.SubF DY.Bytes).pack := by
  dsimp only [pqMsg3Pure, stB1Pure, DY.Spqr.spqrSend]

theorem stB2Pure_spqr_eq :
    (stB2Pure 64 0).spqr =
      ({ st := (stB1Pure 64).spqr, coins := tRnd 48 0 } : DY.Spqr.SendState.SubF DY.Bytes).pack := by
  dsimp only [stB2Pure, encSt, stB1Pure, DY.Spqr.spqrSend]

@[expose] def candEq (a b : CandEntry) : Bool :=
  Nat.beq a.shapeTag b.shapeTag && (a.ai == b.ai) && (a.isPt == b.isPt) &&
    Nat.beq (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey a.bytes)
      (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey b.bytes) &&
    (a.bytes == b.bytes)

private theorem candEq_eq_true {a b : CandEntry} (h : candEq a b = true) : a = b := by
  cases a; cases b
  dsimp only [candEq] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h4⟩
  subst h1 h2 h3 h4; rfl

@[expose] def insertCand (c : CandEntry) : List CandEntry → List CandEntry
  | [] => [c]
  | x :: xs => if candEq c x then x :: xs else x :: insertCand c xs

@[expose] def dedupCandsAux : List CandEntry → List CandEntry → List CandEntry
  | [], acc => acc
  | c :: cs, acc => dedupCandsAux cs (insertCand c acc)

@[expose] def dedupCands (cs : List CandEntry) : List CandEntry :=
  dedupCandsAux cs []

private theorem mem_insertCand_self (c : CandEntry) : ∀ xs : List CandEntry, c ∈ insertCand c xs
  | [] => List.mem_singleton.mpr rfl
  | x :: xs => by
    dsimp only [insertCand]; split
    · next h => rw [candEq_eq_true h]; exact List.mem_cons_self
    · next _ => exact List.mem_cons_of_mem x (mem_insertCand_self c xs)

private theorem mem_insertCand_of_mem {a : CandEntry} (c : CandEntry) :
    ∀ {xs : List CandEntry}, a ∈ xs → a ∈ insertCand c xs
  | [], h => nomatch h
  | x :: xs, h => by
    dsimp only [insertCand]; split
    · exact h
    · rcases List.mem_cons.mp h with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_insertCand_of_mem c hxs)

private theorem mem_dedupCandsAux {a : CandEntry} :
    ∀ (cs acc : List CandEntry), (a ∈ cs ∨ a ∈ acc) → a ∈ dedupCandsAux cs acc
  | [], _, h => h.elim (fun hc => nomatch hc) id
  | c :: cs, acc, h =>
    mem_dedupCandsAux cs (insertCand c acc) <| by
      rcases h with hc | hacc
      · rcases List.mem_cons.mp hc with rfl | hcs
        · exact Or.inr (mem_insertCand_self a acc)
        · exact Or.inl hcs
      · exact Or.inr (mem_insertCand_of_mem c hacc)

theorem listCovers_dedup {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {cs : List CandEntry} {ms : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h : ListCovers pts sf cs ms) : ListCovers pts sf (dedupCands cs) ms :=
  listCovers_subset (fun _ hc => mem_dedupCandsAux cs [] (Or.inl hc)) h

theorem covers_dedup {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {bs : HwBytes} {cs : List CandEntry} {t : DY.Bytes}
    (h : CoversTerm interp S g pts sf bs cs t) :
    CoversTerm interp S g pts sf bs (dedupCands cs) t :=
  ⟨h.1, listCovers_dedup h.2⟩

theorem covers_trial_group {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {baseTag : Nat} {bsSalt bsSeed bsPeerIk bsMyIk prk ck mk iv fmac mac : HwBytes}
    {csSalt csSeed csPeerIk csMyIk csWire : List CandEntry}
    {salt seed peerIk myIk wire : DY.Bytes}
    (hok : TrialGroupOk bsSalt bsSeed bsPeerIk bsMyIk prk ck mk iv fmac mac)
    (hsalt : CoversTerm interp S g pts sf bsSalt csSalt salt)
    (hseed : CoversTerm interp S g pts sf bsSeed csSeed seed)
    (hpeer : CoversTerm interp S g pts sf bsPeerIk csPeerIk peerIk)
    (hmy : CoversTerm interp S g pts sf bsMyIk csMyIk myIk)
    (hwire : CoversTerm interp S g pts sf wire4M2Bytes csWire wire)
    (hs0 : baseTag ≠ 0 → (gamma' interp S g (hmac salt seed)).shape = sf baseTag)
    (hs1 : baseTag + 1 ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).cipherKey).shape = sf (baseTag + 1))
    (hs2 : baseTag + 2 ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).macKey).shape = sf (baseTag + 2))
    (hs3 : baseTag + 3 ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).iv).shape = sf (baseTag + 3))
    (hs4 : baseTag + 4 ≠ 0 →
      (gamma' interp S g (hmac (trMsgKeys salt seed).macKey
        (DY.Concat.concat peerIk (DY.Concat.concat myIk wire)))).shape = sf (baseTag + 4))
    (hs5 : baseTag + 5 ≠ 0 →
      (gamma' interp S g (computeMac (trMsgKeys salt seed).macKey peerIk myIk wire)).shape =
        sf (baseTag + 5)) :
    let csPrk := aiCand baseTag prk :: (csSalt ++ csSeed)
    let csInfo := [litCand infoMessageKeysBytes]
    let csCat1 := litCand (infoMessageKeysBytes ++ [1#8]) :: (csInfo ++ [litCand [1#8]])
    let csCk := aiCand (baseTag + 1) ck :: (csPrk ++ csCat1)
    let csCat2a := litCand (infoMessageKeysBytes ++ [2#8]) :: (csInfo ++ [litCand [2#8]])
    let csCat2 := litCand (ck ++ (infoMessageKeysBytes ++ [2#8])) :: (csCk ++ csCat2a)
    let csMk := aiCand (baseTag + 2) mk :: (csPrk ++ csCat2)
    let csCat3a := litCand (infoMessageKeysBytes ++ [3#8]) :: (csInfo ++ [litCand [3#8]])
    let csCat3 := litCand (mk ++ (infoMessageKeysBytes ++ [3#8])) :: (csMk ++ csCat3a)
    let csIv := aiCand (baseTag + 3) iv :: (csPrk ++ csCat3)
    let csIn1 := litCand (bsMyIk ++ wire4M2Bytes) :: (csMyIk ++ csWire)
    let csIn := litCand (bsPeerIk ++ (bsMyIk ++ wire4M2Bytes)) :: (csPeerIk ++ csIn1)
    let csFmac := aiCand (baseTag + 4) fmac :: (csMk ++ csIn)
    let csMac := aiCand (baseTag + 5) mac :: csFmac
    CoversTerm interp S g pts sf ck (dedupCands csCk) (trMsgKeys salt seed).cipherKey ∧
    CoversTerm interp S g pts sf mk (dedupCands csMk) (trMsgKeys salt seed).macKey ∧
    CoversTerm interp S g pts sf iv (dedupCands csIv) (trMsgKeys salt seed).iv ∧
    CoversTerm interp S g pts sf mac (dedupCands csMac)
      (computeMac (trMsgKeys salt seed).macKey peerIk myIk wire) := by
  intro csPrk csInfo csCat1 csCk csCat2a csCat2 csMk csCat3a csCat3 csIv csIn1 csIn csFmac csMac
  obtain ⟨hprk, hck0, hmk0, hiv0, hfmac0, hmac0⟩ := hok
  obtain ⟨hck, hmk, hiv⟩ := covers_msgKeys hReal hsalt hseed hprk hck0 hmk0 hiv0 hs0 hs1 hs2 hs3
  have hmi : CoversTerm interp S g pts sf (bsPeerIk ++ (bsMyIk ++ wire4M2Bytes)) csIn
      (DY.Concat.concat peerIk (DY.Concat.concat myIk wire)) :=
    covers_concat hpeer (covers_concat hmy hwire rfl) rfl
  have hfmac : CoversTerm interp S g pts sf fmac csFmac
      (hmac (trMsgKeys salt seed).macKey (DY.Concat.concat peerIk (DY.Concat.concat myIk wire))) :=
    covers_kdf hReal hmk hmi hfmac0 hs4
  have hmac : CoversTerm interp S g pts sf mac csMac
      (computeMac (trMsgKeys salt seed).macKey peerIk myIk wire) :=
    covers_trunc8 hfmac hmac0 hs5
  exact ⟨covers_dedup hck, covers_dedup hmk, covers_dedup hiv, covers_dedup hmac⟩

structure Call4Bundle (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (sf : Nat → DY.Bytes) where
  hb : RealClean2.HandshakeBundle interp S pts sf
  csDhsB : List CandEntry
  csPk5 : List CandEntry
  csRk2 : List CandEntry
  csCksB0 : List CandEntry
  csSeedB0 : List CandEntry
  csCksB1 : List CandEntry
  csStB1Spqr : List CandEntry
  csStB2Spqr : List CandEntry
  csKey3 : List CandEntry
  csPqMsg3 : List CandEntry
  csCt3 : List CandEntry
  csWire3 : List CandEntry
  csMac3 : List CandEntry
  csOut3 : List CandEntry
  csWire4Mut : List CandEntry
  csTMut4 : List CandEntry
  csCkBB0 : List CandEntry
  csCksBB1 : List CandEntry
  csCk3 : List CandEntry
  csMk3 : List CandEntry
  csIv3 : List CandEntry
  csMac4K3A : List CandEntry
  cDhsB : CoversTerm interp S gClean pts sf (bytesOf dhsBId) csDhsB dhsBPure
  cPk5 : CoversTerm interp S gClean pts sf (compPubOfIdx 5) csPk5 (dhPk dhsBPure)
  cRk2 : CoversTerm interp S gClean pts sf rk2Bytes csRk2 (stB1Pure 64).rk
  cCksB0 : CoversTerm interp S gClean pts sf cksB0Bytes csCksB0 (stB1Pure 64).cks
  cSeedB0 : CoversTerm interp S gClean pts sf seedB0Bytes csSeedB0 (kdfCk (stB1Pure 64).cks).2
  cCksB1 : CoversTerm interp S gClean pts sf cksB1Bytes csCksB1 (stB2Pure 64 0).cks
  cStB1Spqr : CoversTerm interp S gClean pts sf spqrStB1Bytes csStB1Spqr (stB1Pure 64).spqr
  cStB2Spqr : CoversTerm interp S gClean pts sf spqrStB2Bytes csStB2Spqr (stB2Pure 64 0).spqr
  cKey3 : CoversTerm interp S gClean pts sf salt3Bytes csKey3 (key3Pure 64 0)
  cPqMsg3 : CoversTerm interp S gClean pts sf pqMsg3Bytes csPqMsg3 (pqMsg3Pure 64 0)
  cCt3 : CoversTerm interp S gClean pts sf ct3M2Bytes csCt3 (encSig3Pure 64 0).ciphertext
  cWire3 : CoversTerm interp S gClean pts sf wire3M2Bytes csWire3 (encSig3Pure 64 0).wire
  cMac3 : CoversTerm interp S gClean pts sf mac3M2Bytes csMac3 (encSig3Pure 64 0).mac
  cOut3 : CoversTerm interp S gClean pts sf body3M2Bytes csOut3 (encMsg3Pure 64 0)
  cWire4Mut : CoversTerm interp S gClean pts sf wire4M2Bytes csWire4Mut (wire4MutPure 64 0)
  cTMut4 : CoversTerm interp S gClean pts sf body4M2Bytes csTMut4 (tMut4M2Pure 64 0)
  cCkBB0 : CoversTerm interp S gClean pts sf cksBB0Bytes csCkBB0 ckBB0Pure
  cCksBB1 : CoversTerm interp S gClean pts sf cksBB1Bytes csCksBB1 (kdfCk ckBB0Pure).1
  cCk3 : CoversTerm interp S gClean pts sf encKey3Bytes csCk3
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).cipherKey
  cMk3 : CoversTerm interp S gClean pts sf macKey3Bytes csMk3
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey
  cIv3 : CoversTerm interp S gClean pts sf ivBlock3Bytes csIv3
    (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).iv
  cMac4K3A : CoversTerm interp S gClean pts sf mac4K3ABytes csMac4K3A
    (computeMac (trMsgKeys (key3Pure 64 0) (kdfCk (stB1Pure 64).cks).2).macKey
      stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0))
  csTrialsOther : List CandEntry
  cTrialsOther : ListCovers pts sf csTrialsOther
    (([ (trMsgKeys DY.Spqr.zeroKey (kdfCk (stB1Pure 64).cks).2).cipherKey,
        (trMsgKeys DY.Spqr.zeroKey (kdfCk (stB1Pure 64).cks).2).macKey,
        (trMsgKeys DY.Spqr.zeroKey (kdfCk (stB1Pure 64).cks).2).iv,
        computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk (stB1Pure 64).cks).2).macKey
          stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0),
        (trMsgKeys key0Pure (kdfCk (stB1Pure 64).cks).2).cipherKey,
        (trMsgKeys key0Pure (kdfCk (stB1Pure 64).cks).2).macKey,
        (trMsgKeys key0Pure (kdfCk (stB1Pure 64).cks).2).iv,
        computeMac (trMsgKeys key0Pure (kdfCk (stB1Pure 64).cks).2).macKey
          stA0Pure.peerIk stA0Pure.myIk (wire4MutPure 64 0),
        (trMsgKeys DY.Spqr.zeroKey (kdfCk ckBB0Pure).2).cipherKey,
        (trMsgKeys DY.Spqr.zeroKey (kdfCk ckBB0Pure).2).macKey,
        (trMsgKeys DY.Spqr.zeroKey (kdfCk ckBB0Pure).2).iv,
        computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk ckBB0Pure).2).macKey
          stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0),
        (trMsgKeys key0Pure (kdfCk ckBB0Pure).2).cipherKey,
        (trMsgKeys key0Pure (kdfCk ckBB0Pure).2).macKey,
        (trMsgKeys key0Pure (kdfCk ckBB0Pure).2).iv,
        computeMac (trMsgKeys key0Pure (kdfCk ckBB0Pure).2).macKey
          stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0),
        (trMsgKeys (key3Pure 64 0) (kdfCk ckBB0Pure).2).cipherKey,
        (trMsgKeys (key3Pure 64 0) (kdfCk ckBB0Pure).2).macKey,
        (trMsgKeys (key3Pure 64 0) (kdfCk ckBB0Pure).2).iv,
        computeMac (trMsgKeys (key3Pure 64 0) (kdfCk ckBB0Pure).2).macKey
          stA0Pure.myIk stA0Pure.peerIk (wire4MutPure 64 0) ]).flatMap
      fun t => (gamma' interp S gClean t).memo)

@[expose] noncomputable def mkCall4Bundle {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let pts := [tRnd 31 32, tRnd 47 32]
    let sf := shapeFnOf interp S gClean aiTerms4
    Call4Bundle interp S pts sf := by
  let pts := [tRnd 31 32, tRnd 47 32]
  let sf := shapeFnOf interp S gClean aiTerms4
  let hb := mkHandshakeBundle hc hReal hSpqr hkpk (pts := pts) (aiList := aiTerms4)
    List.mem_cons_self ⟨aiTerms4Tail, rfl⟩
  have hlen24 : aiTerms24.length = 47 := rfl
  have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
      k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := by
    intro k hk _
    unfold sf shapeFnOf aiTerms4
    rw [Nat.add_sub_cancel, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hgetT : ∀ (j : Nat) (hj : j < aiTerms4Tail.length),
      48 + j ≠ 0 → (gamma' interp S gClean (aiTerms4Tail[j]'hj)).shape = sf (48 + j) := by
    intro j hj _
    unfold sf shapeFnOf aiTerms4
    have hidx : 48 + j - 1 = aiTerms24.length + j := by rw [hlen24]; omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
  -- Random draws 24, 38, 47, 48
  have hr24 := hb.cDhsA
  have hr38 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 10) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.1
    (fun _ => shape_tRnd_eq (by decide) (hget24 9 (by decide) (by decide)))
    (fun h => Bool.noConfusion h)
  have hr47 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 11) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2
    (fun _ => shape_tRnd_eq (by decide) (hget24 10 (by decide) (by decide)))
    (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
  have hr48 := covers_rand_zero (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) 48
  have hpk5 : CoversTerm interp S gClean pts sf (compPubOfIdx 5) _ (dhPk dhsBPure) :=
    covers_dhPk hReal hr38 (by decide +kernel) x25519_pub_facts.2.2.2.2.2.1 (hget24 16 (by decide))
  -- DH(24, 38) and DH(38, 38)
  have hdh45 := covers_agree_dhPk hc hReal hr38 hr24
    (by decide +kernel) (by decide +kernel)
    x25519_pub_facts.2.2.2.2.2.1 x25519_pub_facts.2.2.2.2.1
    x25519_dh_comm_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hget24 21 (by decide)) (hget24 16 (by decide)) (hget24 15 (by decide))
  have hdh55 := covers_agree_dhPk hc hReal hr38 hr38
    (by decide +kernel) (by decide +kernel)
    x25519_pub_facts.2.2.2.2.2.1 x25519_pub_facts.2.2.2.2.2.1
    x25519_dh_comm_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hget24 22 (by decide)) (hget24 16 (by decide)) (hget24 16 (by decide))
  -- Bob ratchet (`stB1Pure 64`, `stB2Pure 64 0`)
  have hInfoR := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    ofByteArray_info_labels.2.1
  have hcB1 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (bs := [1#8]) (b := ByteArray.mk #[1]) (by decide)
  have hcB2 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (bs := [2#8]) (b := ByteArray.mk #[2]) (by decide)
  have hPrkB1 := covers_dedup <|
    covers_kdf hReal (covers_dedup hb.cRk1) hdh45 ratchet_b_facts_real.1 (hgetT 0 (by decide))
  have hRk2_raw : CoversTerm interp S gClean pts sf rk2Bytes _
      (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).1 :=
    covers_dedup <| covers_kdf (tag := 48 + 1) hReal hPrkB1 (covers_concat hInfoR hcB1 rfl) ratchet_b_facts_real.2.1
      (by change 48 + 1 ≠ 0 →
            (gamma' interp S gClean (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).1).shape =
              sf (48 + 1)
          rw [← stB1Pure_rk_eq]; exact hgetT 1 (by decide))
  have hRk2 := (stB1Pure_rk_eq (cl₁ := 64)).symm ▸ hRk2_raw
  have hCksB0_raw : CoversTerm interp S gClean pts sf cksB0Bytes _
      (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).2 :=
    covers_dedup <| covers_kdf (tag := 48 + 2) hReal hPrkB1
      (covers_concat hRk2_raw (covers_concat hInfoR hcB2 rfl) rfl)
      (by have h := ratchet_b_facts_real.2.2.1
          unfold hkdfBlock2Fast at h; rw [forceListBV8_eq, ratchet_b_facts_real.2.1] at h; exact h)
      (by change 48 + 2 ≠ 0 →
            (gamma' interp S gClean (createChain stA0Pure.rk (dhPk (tRnd 24 32)) dhsBPure).2).shape =
              sf (48 + 2)
          rw [← stB1Pure_cks_eq]; exact hgetT 2 (by decide))
  have hCksB0 := (stB1Pure_cks_eq (cl₁ := 64)).symm ▸ hCksB0_raw
  have hSeedB0 := covers_dedup <| covers_kdf hReal hCksB0 hcB1 ratchet_b_facts_real.2.2.2.1 (hgetT 3 (by decide))
  have hCksB1 : CoversTerm interp S gClean pts sf cksB1Bytes _ (stB2Pure 64 0).cks :=
    covers_dedup <| covers_kdf hReal hCksB0 hcB2 ratchet_b_facts_real.2.2.2.2.1 (hgetT 4 (by decide))
  -- SPQR states & Call-3 SPQR key/msg
  have hSpqrB0 := covers_dedup <| covers_spqrInit hSpqr (covers_dedup hb.cPqr)
    (covers_litBytes (bs := [1#8]) (b := ByteArray.mk #[1]) (by decide)) spqr_init_facts.2
  have hStB1Spqr : CoversTerm interp S gClean pts sf spqrStB1Bytes _ (stB1Pure 64).spqr :=
    covers_dedup <| covers_spqrRecvState hSpqr hSpqrB0 (covers_dedup hb.cPqMsg1) spqr_call2_facts.1 spqr_call2_facts.2.2.1
  have hKey3 := covers_dedup <| (key3Pure_eq 64 0).symm ▸ covers_spqrSendKey (bsOut := salt3Bytes) hSpqr hStB1Spqr hr48
    spqr_call3_facts.1 (by rw [spqr_call3_facts.2.2.2.1]; decide +kernel)
  have hPqMsg3 := covers_dedup <| pqMsg3Pure_eq.symm ▸
    covers_spqrSendMsg hSpqr hStB1Spqr hr48 spqr_call3_facts.1 spqr_call3_facts.2.2.2.2
  have hStB2Spqr := covers_dedup <| stB2Pure_spqr_eq.symm ▸
    covers_spqrSendState hSpqr hStB1Spqr hr48 spqr_call3_facts.1 spqr_call3_facts.2.2.1
  -- Call-3 honest `trMsgKeys`, `ciphertext`, `wire`, `mac`, `encMsg3Pure`
  obtain ⟨hCk3_0, hMk3_0, hIv3_0⟩ := covers_msgKeys hReal hKey3 hSeedB0
    ratchet_b_facts_real.2.2.2.2.2.1
    ratchet_b_facts_real.2.2.2.2.2.2.1
    ratchet_b_facts_real.2.2.2.2.2.2.2.1
    ratchet_b_facts_real.2.2.2.2.2.2.2.2.1
    (hgetT 5 (by decide)) (hgetT 6 (by decide)) (hgetT 7 (by decide)) (hgetT 8 (by decide))
  have hCk3 := covers_dedup hCk3_0
  have hMk3 := covers_dedup hMk3_0
  have hIv3 := covers_dedup hIv3_0
  have hCt3 : CoversTerm interp S gClean pts sf ct3M2Bytes _ (encSig3Pure 64 0).ciphertext :=
    covers_dedup <| covers_symEnc hReal hCk3 hIv3 hr47 (by decide +kernel) (by decide +kernel)
      (by unfold aesCbcEncryptFast; rw [forceListBV8_eq, forceListBV8_eq,
          ratchet_b_facts_real.2.2.2.2.2.2.2.2.2.1]
          have h := ratchet_b_facts_real.2.2.2.2.2.2.2.2.2.2.1
          unfold aesCbcEncryptFast at h; rw [forceListBV8_eq, forceListBV8_eq] at h
          have hi16 : iv3Bytes.take 16 = iv3Bytes := by decide +kernel
          rwa [hi16] at h)
      (hgetT 9 (by decide))
  have hWire3 := covers_dedup <| covers_trWire (v := 4) (c := 0) (pc := 0) (ev := canonicalVariation)
    (bsW := wire3M2Bytes) hpk5 hCt3 hPqMsg3 (by
    have haddr : gClean.addr (encSig3Pure 64 0).wire = [] := by
      dsimp only [gClean, gClean7003, encSig3Pure, encSig, trHonestWireMsg]
      have hdhs : (stB1Pure 64).dhs = tRnd 38 32 := rfl
      rw [hdhs]; erw [isAliceWire_tTrW_dhPk_rnd]; rfl
    exact haddr ▸ Defs.trWireBytes_m2_3_eq)
  have hMi3 := covers_concat hb.cIk1s (covers_concat hb.cIk0s hWire3 rfl) rfl
  have hFullMac3 := covers_kdf hReal hMk3 hMi3 rfl (hgetT 10 (by decide))
  have hMac3 : CoversTerm interp S gClean pts sf mac3M2Bytes _ (encSig3Pure 64 0).mac :=
    covers_dedup <| covers_trunc8 hFullMac3 ratchet_b_facts_real.2.2.2.2.2.2.2.2.2.2.2.2 (hgetT 11 (by decide))
  have hOut3 : CoversTerm interp S gClean pts sf body3M2Bytes _ (encMsg3Pure 64 0) :=
    covers_dedup <| covers_concat hWire3 hMac3 out3M2_split_eq.2.1.symm
  -- Mutated Call-4 wire (`wire4MutPure 64 0`) & `tMut4M2Pure 64 0`
  have hWire4Mut := covers_dedup <| covers_trWire (v := 4) (c := 0) (pc := 0) (ev := ev4Variation)
    (bsW := wire4M2Bytes) hpk5 hCt3 hPqMsg3 (by
    have haddr : gClean.addr (wire4MutPure 64 0) = [] := by
      dsimp only [gClean, gClean7003, wire4MutPure, dhsBPure]
      erw [isAliceWire_tTrW_dhPk_rnd]; rfl
    exact haddr ▸ Defs.trWireBytes_ev4Variation_eq)
  have hTMut4 : CoversTerm interp S gClean pts sf body4M2Bytes _ (tMut4M2Pure 64 0) :=
    covers_dedup <| covers_concat hWire4Mut hMac3 in4M2_split_eq.2.1.symm
  -- BB self-ratchet (`ckBB0Pure`)
  have hPrkBB := covers_dedup <| covers_kdf hReal hRk2 hdh55 ratchet_bb_facts_real.1 (hgetT 12 (by decide))
  have hRkBB : CoversTerm interp S gClean pts sf rkBBBytes _
      (createChain (stB1Pure 64).rk (dhPk dhsBPure) dhsBPure).1 :=
    covers_dedup <| covers_kdf hReal hPrkBB (covers_concat hInfoR hcB1 rfl)
      call4_bb_and_k3a_facts.1 (hgetT 48 (by decide))
  have hCkBB0 := covers_dedup <| covers_kdf (bsOut := cksBB0Bytes) hReal hPrkBB
    (covers_concat hRkBB (covers_concat hInfoR hcB2 rfl) rfl)
    (by have h := ratchet_bb_facts_real.2.1
        unfold hkdfBlock2Fast at h; rw [forceListBV8_eq, call4_bb_and_k3a_facts.1] at h; exact h)
    (hgetT 13 (by decide))
  have hSeedBB0 := covers_dedup <| covers_kdf hReal hCkBB0 hcB1 ratchet_bb_facts_real.2.2 (hgetT 14 (by decide))
  have hCksBB1 := covers_dedup <| covers_kdf hReal hCkBB0 hcB2 call4_bb_and_k3a_facts.2.1 (hgetT 15 (by decide))
  -- Call-4 trial MAC on `wire4MutPure 64 0` under `(key3Pure 64 0, seedB0)`
  have hMi4A := covers_concat hb.cIk1s (covers_concat hb.cIk0s hWire4Mut rfl) rfl
  have hFmac4K3A := covers_kdf hReal hMk3 hMi4A call4_bb_and_k3a_facts.2.2.1 (hgetT 16 (by decide))
  have hMac4K3A := covers_dedup <| covers_trunc8 hFmac4K3A call4_bb_and_k3a_facts.2.2.2 (hgetT 17 (by decide))
  -- Remaining 5 trial `(salt, seed)` groups (`j = 18..47`, tags `66..95`)
  have hzSalt : CoversTerm interp S gClean pts sf (List.replicate 32 0#8) _ DY.Spqr.zeroKey :=
    covers_litBytes (b := ByteArray.mk (Array.replicate 32 0)) (by decide)
  have hKey0D := covers_dedup hb.cKey0
  obtain ⟨hok1, hok2, hok3, hok4, hok5⟩ := call4_trial_groups_ok
  obtain ⟨hZ3Ck, hZ3Mk, hZ3Iv, hZ3Mac⟩ := covers_trial_group hReal (baseTag := 66) hok1
    hzSalt hSeedB0 hb.cIk1s hb.cIk0s hWire4Mut
    (hgetT 18 (by decide)) (hgetT 19 (by decide)) (hgetT 20 (by decide))
    (hgetT 21 (by decide)) (hgetT 22 (by decide)) (hgetT 23 (by decide))
  obtain ⟨hK0_3Ck, hK0_3Mk, hK0_3Iv, hK0_3Mac⟩ := covers_trial_group hReal (baseTag := 72) hok2
    hKey0D hSeedB0 hb.cIk1s hb.cIk0s hWire4Mut
    (hgetT 24 (by decide)) (hgetT 25 (by decide)) (hgetT 26 (by decide))
    (hgetT 27 (by decide)) (hgetT 28 (by decide)) (hgetT 29 (by decide))
  obtain ⟨hZBBCk, hZBBMk, hZBBIv, hZBBMac⟩ := covers_trial_group hReal (baseTag := 78) hok3
    hzSalt hSeedBB0 hb.cIk0s hb.cIk1s hWire4Mut
    (hgetT 30 (by decide)) (hgetT 31 (by decide)) (hgetT 32 (by decide))
    (hgetT 33 (by decide)) (hgetT 34 (by decide)) (hgetT 35 (by decide))
  obtain ⟨hK0BBCk, hK0BBMk, hK0BBIv, hK0BBMac⟩ := covers_trial_group hReal (baseTag := 84) hok4
    hKey0D hSeedBB0 hb.cIk0s hb.cIk1s hWire4Mut
    (hgetT 36 (by decide)) (hgetT 37 (by decide)) (hgetT 38 (by decide))
    (hgetT 39 (by decide)) (hgetT 40 (by decide)) (hgetT 41 (by decide))
  obtain ⟨hK3BBCk, hK3BBMk, hK3BBIv, hK3BBMac⟩ := covers_trial_group hReal (baseTag := 90) hok5
    hKey3 hSeedBB0 hb.cIk0s hb.cIk1s hWire4Mut
    (hgetT 42 (by decide)) (hgetT 43 (by decide)) (hgetT 44 (by decide))
    (hgetT 45 (by decide)) (hgetT 46 (by decide)) (hgetT 47 (by decide))
  have hOther := listCovers_dedup <|
    listCovers_flatMap_cons hZ3Ck <| listCovers_flatMap_cons hZ3Mk <|
    listCovers_flatMap_cons hZ3Iv <| listCovers_flatMap_cons hZ3Mac <|
    listCovers_flatMap_cons hK0_3Ck <| listCovers_flatMap_cons hK0_3Mk <|
    listCovers_flatMap_cons hK0_3Iv <| listCovers_flatMap_cons hK0_3Mac <|
    listCovers_flatMap_cons hZBBCk <| listCovers_flatMap_cons hZBBMk <|
    listCovers_flatMap_cons hZBBIv <| listCovers_flatMap_cons hZBBMac <|
    listCovers_flatMap_cons hK0BBCk <| listCovers_flatMap_cons hK0BBMk <|
    listCovers_flatMap_cons hK0BBIv <| listCovers_flatMap_cons hK0BBMac <|
    listCovers_flatMap_cons hK3BBCk <| listCovers_flatMap_cons hK3BBMk <|
    listCovers_flatMap_cons hK3BBIv <| listCovers_flatMap_cons hK3BBMac <|
    listCovers_flatMap_nil interp S gClean pts sf
  exact ⟨hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hr38, hpk5, hRk2, hCksB0, hSeedB0, hCksB1, hStB1Spqr, hStB2Spqr, hKey3, hPqMsg3,
    hCt3, hWire3, hMac3, hOut3, hWire4Mut, hTMut4, hCkBB0, hCksBB1, hCk3, hMk3, hIv3, hMac4K3A,
    _, hOther⟩

/-! ## 2. Clean 4-Step Explanation (`explains_clean4_real`) & `¬ ReadCollisionCli` -/

theorem runMatches_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    RunMatches iw.1 r S gClean
      ((m1Clean 64).next ((m0Of false).next (setupTrace r))) m2Clean ev2_m2
      (stepView m2Clean (t6Clean 64) true) (some (none, 7#32, 9#32)) := by
  let interp := iw.1
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  have htr2 : (m1Clean 64).next ((m0Of false).next (setupTrace r)) = t6Clean 64 := by
    rw [setupTrace_eq_t4 ha hbob hopk, m0_next_false, (m1Clean_props 64).2.2.1]
  have hx := xClean_mem_real hFits hSpqr hkpk
  rw [runTrace_ssClean2 ha hbob hopk] at hx
  have hin2 : ev2_m2.input = out1M2Bytes := out1M2Raw_eq
  let inp2 : VisEntry := ⟨.recv, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeyRecv, none⟩
  let drs2 : List VisEntry := [rngEntry (randTerm 38 32)]
  let out2 : VisEntry :=
    ⟨.accept, [tRnd 31 32], .single, eventIdx isBobDone (t6Clean 64) (t7Clean 64)⟩
  refine ⟨rfl, rfl, trivial, ha.symm,
    by rw [htr2]; exact m2Clean_ok 64,
    ⟨pt1M2Raw, rfl⟩,
    by rw [htr2, vis_m2Clean 64 (runWrapped ev2_m2), vis_m2Clean 64 true],
    inp2, drs2, [out2], by rw [vis_m2Clean]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    rw [hin2]
    refine ⟨hx.2.2.2.1, p1Of true, parse_out1Of true, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; decide +kernel
  · refine ⟨[coins2Bytes],
      fun p hp => by rcases List.mem_singleton.mp hp with rfl; decide +kernel,
      by dsimp [ev2_m2]; rw [coins2Raw_eq, List.append_nil],
      List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil⟩
    dsimp only [rngEntry, List.map]
    rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.1]
  · dsimp only [OutputsMatch, ev2_m2]; rw [pt1M2Raw_eq]
    refine ⟨out2, rfl, rfl, ?_⟩
    dsimp only [out2, List.map]
    rw [show tRnd 31 32 = randTerm 31 32 from rfl,
        gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.1]
  · rw [htr2, hin2]; exact hx
  · rw [htr2]; dsimp only [DY.Libsignal.Composed.Refinement.PathFaithfulAt, m2Clean]
    intro p _ ⟨ek, hek, _⟩; rw [bobDoneBaseKeys_t6Clean] at hek; cases hek

theorem runMatches_clean3_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    RunMatches iw.1 r S gClean
      (m2Clean.next ((m1Clean 64).next ((m0Of false).next (setupTrace r)))) (m3Clean 0) ev3_m2
      (stepView (m3Clean 0) (t7Clean 64) false) (some (none, 7#32, 9#32)) := by
  let interp := iw.1
  have b4 := mkCall4Bundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  have htr3 : m2Clean.next ((m1Clean 64).next ((m0Of false).next (setupTrace r))) = t7Clean 64 := by
    rw [setupTrace_eq_t4 ha hbob hopk, m0_next_false, (m1Clean_props 64).2.2.1, m2Clean_next]
  have hw3 : runWrapped ev3_m2 = false := by
    unfold runWrapped; dsimp only [ev3_m2]; rw [out3M2Raw_eq, out3M2_split_eq.1]; decide +kernel
  let inp3 : VisEntry := ⟨.pt, [tRnd 47 32], .single, none⟩
  let out3 : VisEntry := ⟨.send, [encMsg3Pure 64 0], .whisper, none⟩
  have hvis3 : stepView (m3Clean 0) (t7Clean 64) false = inp3 :: ([] ++ [out3]) := by
    rw [vis_m3Clean]; unfold DY.Libsignal.Composed.Refinement.encDraws
    simp [inp3, out3, tRnd, randTerm]
  refine ⟨rfl, rfl, trivial, trivial,
    by rw [htr3]; exact (m3Clean_props 64 0).2.1,
    ⟨out3M2Raw, rfl⟩,
    by rw [htr3, hw3], inp3, [], [out3], hvis3, ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_⟩
    dsimp only [inp3, List.map, ev3_m2]
    rw [pt3M2Raw_eq, show tRnd 47 32 = randTerm 47 32 from rfl,
        gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2]
  · exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), List.nil_prefix, List.Forall₂.nil⟩
  · dsimp only [OutputsMatch, ev3_m2]; rw [out3M2Raw_eq]
    refine ⟨out3, rfl, rfl, encMsg3Pure 64 0, rfl, ?_⟩
    rw [out3M2_split_eq.1, b4.cOut3.1]

theorem explains_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g₀ ss₀ vis₀ [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2]) :
    Explains iw.1 r S gClean (ssClean4 64 0) (visClean4 64 0)
      [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] := by
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hFits hex.1
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  refine ⟨hgc, ghostWF_clean4 64 0,
    modelRunWF_clean4 ha hbob hopk 64 0 (Or.inr (Or.inr rfl)) (Or.inl rfl), ?_⟩
  unfold DY.Libsignal.Composed.Refinement.MatchesEvents ssClean4
  have hnb1 : DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev1_m2 =
      some (none, 7#32, 9#32) := rfl
  have hnb2 : DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev2_m2 =
      some (none, 7#32, 9#32) := rfl
  have hnil : MatchesEventsAt iw.1 r S gClean
      (DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev3_m2)
      ((m3Clean 0).next (m2Clean.next ((m1Clean 64).next ((m0Of false).next (setupTrace r)))))
      [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have h3 := matchesEvents_run1 (runMatches_clean3_real hFits hSpqr hkpk) hnil
  rw [List.append_nil, ← hnb2] at h3
  have h2 := matchesEvents_run1 (runMatches_clean2_real hFits hSpqr hkpk) h3
  rw [← hnb1] at h2
  have h1 := matchesEvents_run1 (runMatches_clean1_real hFits hSpqr hkpk) h2
  rw [← ev0_nextBundleIds] at h1
  simpa [visClean4, visClean3, visClean2, List.append_assoc] using
    matchesEvents_run1 (runMatches_clean0_real hFits hSpqr hgc hkpk) h1

theorem not_readCollisionCli_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r) :
    ¬ ReadCollisionCli iw.1 r S gClean (ssClean4 64 0)
      [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] := by
  let interp := iw.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have hwf := hFits.1.1.1
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  have ho6 : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hFits.1.1.2.2.2.2.2.2.2.2.2.2.1
  have hksec : r.kyberSecB = setup.kyberSec := hFits.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, _, hss, _, _, _, hstep⟩
  dsimp only [ssClean4] at hss
  rcases ss₁ with _ | ⟨s₀, _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, ss₁⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨hm, _⟩; subst hm
    dsimp [m0Of, StepReadsCollisionOn] at hstep
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨_, hm, _⟩; subst hm
    dsimp [m1Clean, StepReadsCollisionOn] at hstep
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨rfl, rfl, rfl, _⟩
    dsimp only [m2Clean, StepReadsCollisionOn] at hstep
    rcases hstep with ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
    change (runTrace r (ssClean2 64)).getMessageSentAt 26 = some ct at hget_ct
    rw [runTrace_ssClean2 ha hbob hopk] at hget_ct
    have hs26 := getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.2
    change (t6Clean 64).getMessageSentAt 26 = some ct at hget_ct
    rw [hs26] at hget_ct; injection hget_ct with hct_eq; subst hct_eq
    have h6_eq : r.pqpkPubTerm = DY.PQKem.kemPk (randTerm 16 64) := b1_setupPublic_6 r hwf.1
    have hxct : o1Pure.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 := by
      rw [h6_eq]; rfl
    have he_gam : gamma interp S gClean (randTerm 23 32) = ent0Bytes := by
      rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.1]
    exact not_kyberMismatchOn_of_kemEncap_bounded hReal hxct
      (by rw [ho6]; exact kyber_lengths_7003.1)
      (by rw [hksec]; exact kyber_lengths_7003.2.1)
      (by rw [he_gam]; exact kyber_lengths_7003.2.2.1)
      (by rw [ho6, he_gam]; exact kyber_encaps_7003)
      (by rw [hksec]; exact kyber_decaps_7003)
      hkm
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨_, _, _, hm, _⟩; subst hm
    dsimp [m3Clean, StepReadsCollisionOn] at hstep
  · have hlen := congrArg List.length hss
    simp at hlen

/-! ## 3. `tMut4M2Pure` Representation, `¬ ReselectCollisionOn`, and `¬ RecvCollisionOn` -/

theorem tMut4M2Pure_mem_recvReps_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    tMut4M2Pure 64 0 ∈ recvRepresentationsOn iw.1 S gClean (t8Clean 64 0) body4M2Bytes := by
  have b4 := mkCall4Bundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk
  have h53 : (t8Clean 64 0).getMessageSentAt 53 = some (encMsg3Pure 64 0) := by
    have hls := lastSent_t7Clean_t8Clean 64 0
    unfold lastSent at hls
    rw [t8Clean_length, if_pos' (by rw [t7Clean_length]; omega)] at hls
    exact hls
  have hk3 : (encMsg3Pure 64 0).AttackerKnows (t8Clean 64 0) :=
    getMessageSentAt_attackerKnows h53
  have hsp := DY.Concat.attacker_knows_split (encMsg3Pure 64 0)
    (encSig3Pure 64 0).wire.length (t8Clean 64 0) hk3
  rw [show encMsg3Pure 64 0 = DY.Concat.concat (encSig3Pure 64 0).wire
      (encSig3Pure 64 0).mac from rfl, DY.Concat.split_concat] at hsp
  have hargs := DY.TrWire.attacker_knows_trWireMsg_args 4 (dhPk dhsBPure) 0 0
    (encSig3Pure 64 0).ciphertext (pqMsg3Pure 64 0) DY.TrWire.canonicalVariation
    (t8Clean 64 0) hsp.1
  have hkw4 : (wire4MutPure 64 0).AttackerKnows (t8Clean 64 0) :=
    DY.TrWire.attacker_knows_trWireMsg 4 (dhPk dhsBPure) 0 0
      (encSig3Pure 64 0).ciphertext (pqMsg3Pure 64 0) ev4Variation
      (t8Clean 64 0) hargs.1 hargs.2.1 hargs.2.2
  have hknow : (tMut4M2Pure 64 0).AttackerKnows (t8Clean 64 0) :=
    DY.Concat.attacker_knows_concat _ _ _ hkw4 hsp.2
  refine ⟨hknow, b4.cTMut4.1, by rw [parseTrSignalMsg_tMut4M2Pure]; rfl, ?_⟩
  intro msg hparse
  rw [parseTrSignalMsg_tMut4M2Pure] at hparse
  injection hparse with hparse; subst hparse
  refine ⟨by dsimp only [msgMut4Pure]; rw [b4.cWire4Mut.1, in4M2_split_eq.2.2.1],
    by dsimp only [msgMut4Pure]; rw [b4.cMac3.1, in4M2_split_eq.2.2.2.1],
    spqrHeaded_computeMac _ _ _ _, ?_⟩
  intro m hm
  have hc := checkWhisper4M2_eq
  unfold checkWhisper4M2 at hc
  rw [hm] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hct, hrk⟩, hpq⟩, hcnt⟩, _⟩, hver⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [msgMut4Pure]; rw [b4.cCt3.1, hct]
  · dsimp only [msgMut4Pure]; rw [b4.cPk5.1, hrk]
  · dsimp only [msgMut4Pure]; rw [b4.cPqMsg3.1, hpq]
  · rw [hcnt]; rfl
  · rw [hver]; rfl

private theorem storedRatchetKeys_of_noSkippedKeys {r : ProtocolSetup} {tr : ExecTrace}
    (hno : NoSkippedKeys tr) (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

theorem not_reselectCollisionOn_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    ¬ ReselectCollisionOn iw.1 r S gClean (t8Clean 64 0) (visClean4 64 0)
      [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] (tMut4M2Pure 64 0) := by
  have b4 := mkCall4Bundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  rintro ⟨msg, hparse, rk, hrk, hgamEq, _, _⟩
  rw [parseTrSignalMsg_tMut4M2Pure] at hparse; injection hparse with hparse; subst hparse
  rw [storedRatchetKeys_of_noSkippedKeys (noSkippedKeys_t8Clean 64 0)] at hrk
  have hav : availableStates r (t8Clean 64 0) =
      [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
    unfold availableStates; rw [storedStates_t8Clean ha hbob hopk]; rfl
  rw [hav] at hrk
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_eq, List.cons_append,
    List.nil_append, List.append_nil, List.map,
    stA0Pure, stA1Pure, stB1Pure, stB2Pure, cB'Pure, encSt, ratchetState, cBPure, aliceSt, o1Pure,
    TRState.toDRState, List.mem_cons, List.not_mem_nil, or_false] at hrk
  have hmrk : msgMut4Pure.ratchetKey = dhPk dhsBPure := rfl
  rw [hmrk] at hgamEq
  rcases hrk with rfl | rfl | rfl | rfl
  · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
  · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
  · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
  · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)

private theorem x25519LowOrder_dhPk (sk : DY.Bytes) : x25519LowOrder (dhPk sk) = false := by
  have hv1 : ((dhPk sk).view? DY.X25519.Variant.SubF) = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv2 : ((dhPk sk).view? DY.Literal.Literal.SubF) = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  simp only [x25519LowOrder, DY.X25519.normalizeX25519Key, hv1,
    DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hv2]

private theorem whisperTrials_of_noSkippedKeys {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {msg : TRSignalMsg}
    (hno : NoSkippedKeys tr) (hver : msg.version = messageVersion) :
    whisperTrials interp r S g tr msg =
      (availableStates r tr).flatMap fun st =>
        let own := ownKeys r tr st msg
        let chains :=
          (st.toDRState.recv.filter fun c =>
            decide (gamma interp S g c.ratchetKey = gamma interp S g msg.ratchetKey)) ++
          match recvChainFor st.toDRState msg.ratchetKey with
          | some (c, true) => [c]
          | _ => []
        chains.map fun c =>
          match consumeMessageKey c msg.counter with
          | none =>
            { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
              ownSalts := [], seed? := none }
          | some (seed, c') =>
            { peerIk := st.peerIk, myIk := st.myIk,
              extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
              ownSalts := own, seed? := some seed } := by
  unfold whisperTrials
  rw [if_pos' hver]
  dsimp only
  congr 1; funext st
  refine (List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)).trans ?_
  · rcases he : tr.getEventAt TREvent i with _ | e
    · rfl
    · cases e with
      | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
      | _ => rfl
  · congr 2
    unfold recvChainFor DY.Libsignal.TripleRatchet.recvHalfStep
    cases findRecvChain st.recv msg.ratchetKey <;> cases x25519LowOrder msg.ratchetKey <;> rfl

private theorem trialOfState_ratchet_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {msg : TRSignalMsg}
    (st : TRState) (c : RecvChain) (sk : DY.Bytes)
    (hmrk : msg.ratchetKey = dhPk dhsBPure) (hmcnt : msg.counter = 0)
    (hrecv : st.toDRState.recv = [c]) (hcrk : c.ratchetKey = dhPk sk)
    (hgam_ne : gamma interp S g (dhPk sk) ≠ gamma interp S g (dhPk dhsBPure)) :
    let ck := (createChain st.rk (dhPk dhsBPure) st.dhs).2
    (((st.toDRState.recv.filter fun c =>
        decide (gamma interp S g c.ratchetKey = gamma interp S g msg.ratchetKey)) ++
      match recvChainFor st.toDRState msg.ratchetKey with
      | some (c, true) => [c]
      | _ => []).map fun c =>
        (match consumeMessageKey c msg.counter with
        | none =>
          { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
            ownSalts := [], seed? := none }
        | some (seed, c') =>
          { peerIk := st.peerIk, myIk := st.myIk,
            extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
            ownSalts := ownKeys r tr st msg, seed? := some seed } : TrialCtx)) =
    [({ peerIk := st.peerIk, myIk := st.myIk,
        extra := [ck, (kdfCk ck).1],
        ownSalts := ownKeys r tr st msg, seed? := some (kdfCk ck).2 } : TrialCtx)] := by
  intro ck
  have hpk_ne : dhPk sk ≠ dhPk dhsBPure := fun h => hgam_ne (congrArg _ h)
  have hdec_ne : decide (gamma interp S g (dhPk sk) = gamma interp S g (dhPk dhsBPure)) = false :=
    decide_eq_false hgam_ne
  have hbeq_ne : (dhPk sk == dhPk dhsBPure) = false := beq_eq_false_iff_ne.mpr hpk_ne
  rw [hmrk, hmcnt]
  dsimp only [TRState.toDRState, recvChainFor, findRecvChain] at hrecv ⊢
  rw [hrecv]
  dsimp only [List.find?, List.filter]
  rw [hcrk, hdec_ne, hbeq_ne, x25519LowOrder_dhPk]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map]
  rfl

theorem whisperTrials_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    let tr := t8Clean 64 0
    whisperTrials iw.1 r S gClean tr msgMut4Pure =
      [ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
          extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
          ownSalts := ownKeys r tr stA0Pure msgMut4Pure,
          seed? := some (kdfCk (stB1Pure 64).cks).2 },
        { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
          extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
          ownSalts := ownKeys r tr (stA1Pure 64) msgMut4Pure,
          seed? := some (kdfCk (stB1Pure 64).cks).2 },
        { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
          extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
          ownSalts := ownKeys r tr (stB1Pure 64) msgMut4Pure,
          seed? := some (kdfCk ckBB0Pure).2 },
        { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
          extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
          ownSalts := ownKeys r tr (stB2Pure 64 0) msgMut4Pure,
          seed? := some (kdfCk ckBB0Pure).2 } ] := by
  intro tr; dsimp only [tr]
  have b4 := mkCall4Bundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  rw [whisperTrials_of_noSkippedKeys (noSkippedKeys_t8Clean 64 0) rfl]
  have hav : availableStates r (t8Clean 64 0) =
      [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
    unfold availableStates; rw [storedStates_t8Clean ha hbob hopk]; rfl
  have hne25 : gamma iw.1 S gClean (dhPk (tRnd 10 32)) ≠ gamma iw.1 S gClean (dhPk dhsBPure) := by
    rw [b4.hb.cPk2.1, b4.cPk5.1]; decide +kernel
  have hne45 : gamma iw.1 S gClean (dhPk (tRnd 24 32)) ≠ gamma iw.1 S gClean (dhPk dhsBPure) := by
    rw [b4.hb.cPk4.1, b4.cPk5.1]; decide +kernel
  have htA0 := trialOfState_ratchet_real (interp := iw.1) (r := r) (S := S) (g := gClean)
    (tr := t8Clean 64 0) (msg := msgMut4Pure) stA0Pure _ (tRnd 10 32) rfl rfl rfl rfl hne25
  have htA1 := trialOfState_ratchet_real (interp := iw.1) (r := r) (S := S) (g := gClean)
    (tr := t8Clean 64 0) (msg := msgMut4Pure) (stA1Pure 64) _ (tRnd 10 32) rfl rfl rfl rfl hne25
  have htB1 := trialOfState_ratchet_real (interp := iw.1) (r := r) (S := S) (g := gClean)
    (tr := t8Clean 64 0) (msg := msgMut4Pure) (stB1Pure 64) (cB'Pure 64) (tRnd 24 32) rfl rfl rfl rfl hne45
  have htB2 := trialOfState_ratchet_real (interp := iw.1) (r := r) (S := S) (g := gClean)
    (tr := t8Clean 64 0) (msg := msgMut4Pure) (stB2Pure 64 0) (cB'Pure 64) (tRnd 24 32) rfl rfl rfl rfl hne45
  have hck_ab : (createChain stA0Pure.rk (dhPk dhsBPure) (tRnd 24 32)).2 = (stB1Pure 64).cks := by
    rw [stB1Pure_cks_eq, createChain_comm stA0Pure.rk dhsBPure (tRnd 24 32)]
  rw [hav]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [htA0, htA1, htB1, htB2]
  simp only [List.cons_append, List.nil_append]
  have hdhs0 : stA0Pure.dhs = tRnd 24 32 := rfl
  have hdhs1 : (stA1Pure 64).dhs = tRnd 24 32 := rfl
  have hrk1 : (stA1Pure 64).rk = stA0Pure.rk := rfl
  have hrkB2 : (stB2Pure 64 0).rk = (stB1Pure 64).rk := rfl
  have hdhsB1 : (stB1Pure 64).dhs = dhsBPure := rfl
  have hdhsB2 : (stB2Pure 64 0).dhs = dhsBPure := rfl
  rw [hdhs0, hdhs1, hrk1, hck_ab, hrkB2, hdhsB1, hdhsB2]
  rfl

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps
