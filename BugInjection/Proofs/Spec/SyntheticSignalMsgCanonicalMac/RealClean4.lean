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
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4Steps -- proof-setup: allow-public-import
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

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4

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
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps (
  aiTerms4 ckBB0Pure covers_dedup covers_trial_group explains_clean4_real listCovers_dedup
  mkCall4Bundle msgMut4Pure not_readCollisionCli_clean4_real not_reselectCollisionOn_clean4_real
  parseTrSignalMsg_tMut4M2Pure tMut4M2Pure_mem_recvReps_real whisperTrials_clean4_real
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
private theorem symDec_symEnc_mem {k' iv' k iv m x : DY.Bytes}
    (hx : x ∈ (DY.SymEnc.symDec k' iv' (DY.SymEnc.symEnc k iv m)).toList) : x = m := by
  dsimp [DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symEnc] at hx
  erw [DY.BytesView.view_pack] at hx
  dsimp only at hx
  split at hx
  · simp only [Option.toList_some, List.mem_singleton] at hx; exact hx
  · simp at hx

theorem not_recvCollisionOn_clean4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    ¬ RecvCollisionOn iw.1 r S gClean (t8Clean 64 0) (visClean4 64 0)
      [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] (tMut4M2Pure 64 0) := by
  let interp := iw.1
  have hc : ExternContractsHoldCli interp := hFits.1.2.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  let pts := [tRnd 31 32, tRnd 47 32]
  let sf := shapeFnOf interp S gClean aiTerms4
  let b4 := mkCall4Bundle hc hReal hSpqr hkpk
  unfold RecvCollisionOn; dsimp only
  rw [parseTrSignalMsg_tMut4M2Pure]; dsimp only
  rw [whisperTrials_clean4_real hFits hSpqr hkpk]
  rintro (hmemo | hmacCol)
  · -- 1. `¬ MemoCollisionOn` via `noCandCollisionHsBool`
    have hlen24 : aiTerms24.length = 47 := rfl
    have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
        k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1) := by
      intro k hk _
      unfold sf shapeFnOf aiTerms4
      rw [Nat.add_sub_cancel, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    have hcPt1 : CoversTerm interp S gClean (pts ++ []) sf pt1M2Bytes [ptCand 8 pt1M2Bytes] (tRnd 31 32) :=
      covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
        (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
        (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide)))
        (fun _ => List.mem_cons_self)
    have hcPt3 : CoversTerm interp S gClean (pts ++ []) sf pt3M2Bytes [ptCand 11 pt3M2Bytes] (tRnd 47 32) :=
      covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
        (tag := 11) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.2.2
        (fun _ => shape_tRnd_eq (by decide) (hget24 10 (by decide) (by decide)))
        (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
    -- `newCs`: covers `tMut4M2Pure 64 0` + all 4 `trialTerms` lists
    let newCs : List CandEntry :=
      b4.csTMut4 ++ b4.csCksB0 ++ b4.csCksB1 ++ b4.csCkBB0 ++ b4.csCksBB1 ++
      b4.csCk3 ++ b4.csMk3 ++ b4.csIv3 ++ b4.csMac4K3A ++ [ptCand 11 pt3M2Bytes] ++ b4.csTrialsOther
    have hnew_cov : ListCovers (pts ++ []) sf newCs
        (((tMut4M2Pure 64 0) ::
          ([ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
               extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
               ownSalts := ownKeys r (t8Clean 64 0) stA0Pure msgMut4Pure,
               seed? := some (kdfCk (stB1Pure 64).cks).2 },
             { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
               extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
               ownSalts := ownKeys r (t8Clean 64 0) (stA1Pure 64) msgMut4Pure,
               seed? := some (kdfCk (stB1Pure 64).cks).2 },
             { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
               extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
               ownSalts := ownKeys r (t8Clean 64 0) (stB1Pure 64) msgMut4Pure,
               seed? := some (kdfCk ckBB0Pure).2 },
             { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
               extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
               ownSalts := ownKeys r (t8Clean 64 0) (stB2Pure 64 0) msgMut4Pure,
               seed? := some (kdfCk ckBB0Pure).2 } ] : List TrialCtx).flatMap
            (trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure)).flatMap
          fun t => (gamma' interp S gClean t).memo) := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      have hsub_other : ∀ c ∈ b4.csTrialsOther, c ∈ newCs := fun _ hc => by simp [newCs, hc]
      have hpt3_sub : ∀ y ∈ (gamma' interp S gClean (tRnd 47 32)).memo,
          ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c y :=
        fun y hy => listCovers_subset
          (fun c hc => by rw [List.mem_singleton.mp hc]; simp [newCs]) hcPt3.2 y hy
      rcases List.mem_cons.mp ht with rfl | ht_trials
      · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cTMut4.2 x hxt
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ht_trials
        have htrialAB : ∀ {own : List DY.Bytes}
            (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
              { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
                extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
                ownSalts := own, seed? := some (kdfCk (stB1Pure 64).cks).2 }),
            ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := by
          intro _ h
          dsimp only [trialTerms, msgMut4Pure] at h
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h
          rcases h with rfl | rfl |
            rfl | rfl | rfl | rfl | hdec0 |
            rfl | rfl | rfl | rfl | hdec1 |
            rfl | rfl | rfl | rfl | hdec2
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB0.2 x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksB1.2 x hxt
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · rw [symDec_symEnc_mem hdec0] at hxt; exact hpt3_sub x hxt
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · rw [symDec_symEnc_mem hdec1] at hxt; exact hpt3_sub x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCk3.2 x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMk3.2 x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cIv3.2 x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cMac4K3A.2 x hxt
          · rw [symDec_symEnc_mem hdec2] at hxt; exact hpt3_sub x hxt
        have htrialBB : ∀ {own : List DY.Bytes}
            (_ : t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
              { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
                extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
                ownSalts := own, seed? := some (kdfCk ckBB0Pure).2 }),
            ∃ c ∈ newCs, EntryCovered (pts ++ []) sf c x := by
          intro _ h
          dsimp only [trialTerms, msgMut4Pure] at h
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at h
          rcases h with rfl | rfl |
            rfl | rfl | rfl | rfl | hdec0 |
            rfl | rfl | rfl | rfl | hdec1 |
            rfl | rfl | rfl | rfl | hdec2
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCkBB0.2 x hxt
          · exact listCovers_subset (fun _ hc => by simp [newCs, hc]) b4.cCksBB1.2 x hxt
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · rw [symDec_symEnc_mem hdec0] at hxt; exact hpt3_sub x hxt
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · rw [symDec_symEnc_mem hdec1] at hxt; exact hpt3_sub x hxt
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · exact listCovers_subset hsub_other b4.cTrialsOther x (List.mem_flatMap.mpr ⟨_, by simp, hxt⟩)
          · rw [symDec_symEnc_mem hdec2] at hxt; exact hpt3_sub x hxt
        rcases List.mem_append.mp ht_trials with htA0 | ht_r1
        · exact htrialAB htA0
        · rcases List.mem_append.mp ht_r1 with htA1 | ht_r2
          · exact htrialAB htA1
          · rcases List.mem_append.mp ht_r2 with htB1 | htB2
            · exact htrialBB htB1
            · exact htrialBB htB2
    -- `storedSecrets (t8Clean 64 0)` cover
    have hr0_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 0 (by decide) (by decide)))
      (fun h => Bool.noConfusion h)
    have hr5_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 1 (by decide) (by decide)))
      (fun h => Bool.noConfusion h)
    have hr10_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 2 (by decide) (by decide)))
      (fun h => Bool.noConfusion h)
    have hr16_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1
      (fun _ => shape_tRnd_eq (by decide) (hget24 3 (by decide) (by decide)))
      (fun h => Bool.noConfusion h)
    have hc_alice_str : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by
      simp [String.toUTF8_eq_toByteArray]; decide
    have hc_bob_str : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by
      simp [String.toUTF8_eq_toByteArray]; decide
    have hsec0 := covers_pqSecret (pts := pts ++ [])
      (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
      [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] setup.aliceId _ hc_alice_str (by decide) hr0_c
    have hsec1 := covers_pqSecret (pts := pts ++ [])
      (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
      [0x62#8, 0x6f#8, 0x62#8] setup.bobId _ hc_bob_str (by decide) hr5_c
    have hsec2 := covers_pqSecret (pts := pts ++ [])
      (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
      [0x62#8, 0x6f#8, 0x62#8] setup.spk _ hc_bob_str (by decide) hr10_c
    have hsec3 := covers_pqSecret (pts := pts ++ [])
      (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)
      [0x62#8, 0x6f#8, 0x62#8] (fillFresh 16 64) _ hc_bob_str (by decide) hr16_c
    have hsecs_cov :=
      listCovers_flatMap_cons hsec0 <| listCovers_flatMap_cons hsec1 <|
      listCovers_flatMap_cons hsec2 <| listCovers_flatMap_cons hsec3 <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    -- `trStateProxyRoots` and `stateAnchorPair` for `[stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0]`
    have hcSidA : CoversTerm interp S gClean (pts ++ []) sf (compPubOfIdx 4 ++ rk0Bytes) _ stA0Pure.sid :=
      covers_concat (pts := pts ++ []) (covers_pts_nil b4.hb.cPk4) (covers_pts_nil b4.hb.cRk0) rfl
    have hcSidB1 := (stB1Pure_sid_eq (cl₁ := 64)).symm ▸ hcSidA
    have hcSidB2 := hcSidB1
    have hcCB'_ck := (cB'Pure_chainKey_eq 64).symm ▸ covers_pts_nil b4.hb.cCksA1
    let cAInit : RecvChain :=
      { ratchetKey := dhPk (tRnd 10 32), chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }
    obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1
      (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInit rfl rfl
    obtain ⟨htailB, uB, huB_mem, huB_gam⟩ := covers_recvTailTerm_1_2
      (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) (cB'Pure 64) rfl rfl
    have hstA0_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "alice" stA0Pure cAInit
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) rfl
      (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cRk1)
      (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA0) hcSidA
      (covers_pts_nil b4.hb.cStA0Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
    have hstA1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "alice" (stA1Pure 64) cAInit
      (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) rfl
      (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cRk1)
      (covers_pts_nil b4.hb.cDhsA) (covers_pts_nil b4.hb.cCksA1) hcSidA
      (covers_pts_nil b4.hb.cStA1Spqr) (covers_pts_nil b4.hb.cPk2) (covers_pts_nil b4.hb.cCk0) htailA
    have hstB1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "bob" (stB1Pure 64) (cB'Pure 64)
      (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
      (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
      (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB0) hcSidB1
      (covers_pts_nil b4.cStB1Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
    have hstB2_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf)
      "bob" (stB2Pure 64 0) (cB'Pure 64)
      (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) rfl
      (covers_pts_nil b4.hb.cIk1s) (covers_pts_nil b4.hb.cIk0s) (covers_pts_nil b4.cRk2)
      (covers_pts_nil b4.cDhsB) (covers_pts_nil b4.cCksB1) hcSidB2
      (covers_pts_nil b4.cStB2Spqr) (covers_pts_nil b4.hb.cPk4) hcCB'_ck htailB
    have hsends_cov := listCovers_dedup <|
      listCovers_flatMap_cons (covers_pts_nil b4.hb.cEk) <|
      listCovers_flatMap_cons (covers_pts_nil b4.hb.cCtKem) <|
      listCovers_flatMap_cons (covers_dedup (covers_pts_nil b4.hb.cOut1)) <|
      listCovers_flatMap_cons (covers_pts_nil b4.cOut3) <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hsts_cov := listCovers_of_eq
      (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
            ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
            List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap
          fun t => (gamma' interp S gClean t).memo)
      (listCovers_append (listCovers_dedup hstA0_cov)
        (listCovers_append (listCovers_dedup hstA1_cov)
          (listCovers_append (listCovers_dedup hstB1_cov) (listCovers_dedup hstB2_cov))))
      (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
    have hpts_cov :=
      listCovers_flatMap_cons hcPt1 <| listCovers_flatMap_cons hcPt3 <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hproxy_cov := listCovers_of_eq
      (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64, encMsg3Pure 64 0] ++
          ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩,
            ⟨"bob", stB1Pure 64⟩, ⟨"bob", stB2Pure 64 0⟩] :
            List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
          ([DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ : DY.PersistentLocalState.LocalState PQXDHState)]) ++
          [tRnd 31 32, tRnd 47 32]).flatMap fun t => (gamma' interp S gClean t).memo))
      (listCovers_append
        (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov) hpts_cov)
      (by simp only [List.flatMap_append])
    let anchorSfxs4 : List HwBytes :=
      u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8])) ++
      u32SmallBytesList.map (fun u => Defs.cksA1Bytes ++ (u ++ [1#8, 1#8, 0#8]))
    have hancA : gamma interp S gClean cAInit.chainKey ++ gamma interp S gClean (recvTailTerm cAInit) ∈
        anchorSfxs4 := by
      rw [b4.hb.cCk0.1, huA_gam]
      exact List.mem_append_left _ (List.mem_map_of_mem huA_mem)
    have hancB : gamma interp S gClean (cB'Pure 64).chainKey ++
        gamma interp S gClean (recvTailTerm (cB'Pure 64)) ∈ anchorSfxs4 := by
      rw [hcCB'_ck.1, huB_gam]
      exact List.mem_append_right _ (List.mem_map_of_mem huB_mem)
    refine not_memoCollisionOn_of_candHsBool
      (storedStates_t8Clean ha hbob hopk 64 0)
      (sendTerms_visClean4 64 0)
      (storedSecrets_t8Clean 64 0)
      (plaintextTerms_visClean4 64 0)
      (listCovers_dedup hnew_cov)
      (listCovers_dedup hproxy_cov)
      (fun ls hls => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl | rfl
        · exact hancA
        · exact hancA
        · exact hancB
        · exact hancB)
      ?_ hmemo
    dsimp only [newCs, anchorSfxs4, b4, mkCall4Bundle, mkHandshakeBundle,
      covers_trial_group, covers_msgKeys,
      prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes, ivBlockZ1Bytes, macZ1Bytes,
      setup, compPubOfIdx, bytesOf, dhsBId, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes,
      kyberSs0Bytes, rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, Defs.cksA0Bytes, seedA0Bytes,
      Defs.cksA1Bytes, salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes,
      wire1M2Bytes, mac1M2Bytes, Defs.msg1M2Bytes, pt1M2Bytes, coins1Bytes, coins2Bytes,
      rk2Bytes, cksB0Bytes, cksB1Bytes, seedB0Bytes, salt3Bytes, encKey3Bytes, macKey3Bytes,
      iv3Bytes, pqMsg3Bytes, ct3M2Bytes, wire3M2Bytes, mac3M2Bytes, body3M2Bytes, wire4M2Bytes,
      body4M2Bytes, pt3M2Bytes]
    simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
    decide +kernel
  · -- 2. `¬ MacTagForgeryOrCollision` via `not_macTagForgeryOrCollision_of_ne`
    refine not_macTagForgeryOrCollision_of_ne (fun ctx hctx seed hseed k hk => ?_) hmacCol
    have hav : availableStates r (t8Clean 64 0) =
        [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
      unfold availableStates; rw [storedStates_t8Clean ha hbob hopk]; rfl
    have hownA : ∀ st : TRState, st.initiator = true →
        ownKeys r (t8Clean 64 0) st msgMut4Pure =
          [ ({ st := stA0Pure.spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
            ({ st := (stA1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
      intro st hinit; unfold ownKeys; rw [hav, hinit]; rfl
    have hownB : ∀ st : TRState, st.initiator = false →
        ownKeys r (t8Clean 64 0) st msgMut4Pure =
          [ ({ st := (stB1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
            ({ st := (stB2Pure 64 0).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
      intro st hinit; unfold ownKeys; rw [hav, hinit]; rfl
    have hkA0 : gamma interp S gClean
        (({ st := stA0Pure.spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes ownKeyA0Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr
            (by rw [b4.hb.cStA0Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.1),
          b4.hb.cStA0Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.1]
    have hkA1 : gamma interp S gClean
        (({ st := (stA1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes salt3Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr
            (by rw [b4.hb.cStA1Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.1),
          b4.hb.cStA1Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.1]
    have hkB1 : gamma interp S gClean
        (({ st := (stB1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes ownKeyB1Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr
            (by rw [b4.cStB1Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.2.1),
          b4.cStB1Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.2.1]
    have hkB2 : gamma interp S gClean
        (({ st := (stB2Pure 64 0).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes ownKeyB2Bytes := by
      rw [gamma_spqrRecvKey_real interp gClean hSpqr
            (by rw [b4.cStB2Spqr.1, b4.cPqMsg3.1]; exact call4_ownKeys_facts.2.2.2.1),
          b4.cStB2Spqr.1, b4.cPqMsg3.1, call4_ownKeys_facts.2.2.2.2.2.2.2]
    have hseedBB0_gam : gamma interp S gClean (kdfCk ckBB0Pure).2 = seedBB0Bytes := by
      have hcB1 : gamma interp S gClean (litByte 1) = [1#8] := gamma_litByte_eq interp S gClean 1
      change gamma interp S gClean (hmac ckBB0Pure (litByte 1)) = seedBB0Bytes
      rw [gamma_hmac_real S gClean hReal, b4.cCkBB0.1, hcB1, ratchet_bb_facts_real.2.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
    rcases hctx with rfl | rfl | rfl | rfl
    · injection hseed with hs; subst hs
      rw [hownA stA0Pure rfl] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [gamma_computeMac_trMsgKeys_real S gClean hReal, b4.cSeedB0.1, b4.hb.cIk1s.1,
          b4.hb.cIk0s.1, show msgMut4Pure.wire = wire4MutPure 64 0 from rfl, b4.cWire4Mut.1,
          show msgMut4Pure.mac = (encSig3Pure 64 0).mac from rfl, b4.cMac3.1]
      rcases hk with rfl | rfl
      · rw [hkA0]; exact call4_mac_mismatches.2.1
      · rw [hkA1]; exact call4_mac_mismatches.1
    · injection hseed with hs; subst hs
      rw [hownA (stA1Pure 64) rfl] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [gamma_computeMac_trMsgKeys_real S gClean hReal, b4.cSeedB0.1, b4.hb.cIk1s.1,
          b4.hb.cIk0s.1, show msgMut4Pure.wire = wire4MutPure 64 0 from rfl, b4.cWire4Mut.1,
          show msgMut4Pure.mac = (encSig3Pure 64 0).mac from rfl, b4.cMac3.1]
      rcases hk with rfl | rfl
      · rw [hkA0]; exact call4_mac_mismatches.2.1
      · rw [hkA1]; exact call4_mac_mismatches.1
    · injection hseed with hs; subst hs
      rw [hownB (stB1Pure 64) rfl] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [gamma_computeMac_trMsgKeys_real S gClean hReal, hseedBB0_gam, b4.hb.cIk0s.1,
          b4.hb.cIk1s.1, show msgMut4Pure.wire = wire4MutPure 64 0 from rfl, b4.cWire4Mut.1,
          show msgMut4Pure.mac = (encSig3Pure 64 0).mac from rfl, b4.cMac3.1]
      rcases hk with rfl | rfl
      · rw [hkB1]; exact call4_mac_mismatches.2.2.2.1
      · rw [hkB2]; exact call4_mac_mismatches.2.2.2.2
    · injection hseed with hs; subst hs
      rw [hownB (stB2Pure 64 0) rfl] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [gamma_computeMac_trMsgKeys_real S gClean hReal, hseedBB0_gam, b4.hb.cIk0s.1,
          b4.hb.cIk1s.1, show msgMut4Pure.wire = wire4MutPure 64 0 from rfl, b4.cWire4Mut.1,
          show msgMut4Pure.mac = (encSig3Pure 64 0).mac from rfl, b4.cMac3.1]
      rcases hk with rfl | rfl
      · rw [hkB1]; exact call4_mac_mismatches.2.2.2.1
      · rw [hkB2]; exact call4_mac_mismatches.2.2.2.2

/-! ## 4. Main Call-4 Non-Collision Theorem (`not_nextEventCollides_ev4_real`) -/

theorem not_nextEventCollides_ev4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2]) :
    ¬ NextEventCollides iw.1 r S g ss vis
        [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] ev4_m2 := by
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hFits hex.1
  have ha : r.alice = "alice" := hFits.2.2.1
  have hbob : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1
  have hin : ev4_m2.input = wireWhisperTag :: body4M2Bytes := in4M2Raw_eq.trans in4M2_split_eq.1
  refine not_nextEventCollides_accepted_recv rfl hin (fun _ => ?_) (fun p hp => ?_)
  · exact not_signalMsgAcceptedOnlyViaCollision_of_no_explains
      (explains_clean4_real hFits hSpqr hex)
      (not_readCollisionCli_clean4_real hFits)
      (by rw [runTrace_ssClean4 ha hbob hopk]; exact tMut4M2Pure_mem_recvReps_real hFits hSpqr hkpk)
      (fun _ _ _ hExp5 => not_explains_real hFits hExp5)
      (by rw [runTrace_ssClean4 ha hbob hopk, honestSaltsOf_ssClean4 ha hbob hopk]
          exact not_recvCollisionOn_clean4_real hFits hSpqr hkpk)
      (by rw [runTrace_ssClean4 ha hbob hopk, honestSaltsOf_ssClean4 ha hbob hopk]
          exact not_reselectCollisionOn_clean4_real hFits hSpqr hkpk)
  · rw [← in4M2_split_eq.1, in4M2_split_eq.2.2.2.2.2] at hp
    cases hp

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4
