/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesShiftOk
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesSend
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrials
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# `NoDhFlip`-Free `MemoCollisionOnKeygen`, `BobStart`, and `RecvCollision` Refutations

Refutes `BobSessionStartCollidesOrImplicitRejectsOnKeygen` (Call 3) and `RecvCollisionOnKeygen`
(all `k ∈ whisperOrReplayIndices`) uniformly for `EvictedChainSkippedKey` using
`ShiftLiftGamma.gamma'_memo_shiftTerm` (handling M3 flipped `dhPk` entries directly inside
`dagBytesReal`, bypassing the opaque `DY.instOrdBytes` in `NoDhFlip`) together with the 6720-node
real DAG disjointness certificates from `NodesCerts`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesMemoCol

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol)
open DY.Libsignal.Refinement (x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState consumeMessageKey createChain findRecvChain kdfCk messageVersion
   parseTrSignalMsg recvChainFor skippedSeeds)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Ghost GhostAndSemMatchSetup MemoCollisionOn
   OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup RecvCollisionOn Step VisEntry
   assumedInjective availableStates bobTrials clamp concretizeRandom gRandom gamma gamma'
   honestSaltsOf node ofByteArray parsePreKeyWire plaintextTerms prefixTerms principalTerms
   pubBytes randTerm runTrace setupTrace storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches MemoCollisionOnKeygen RealPrimsMatchKg RecvCollisionOnKeygen
   assumedInjectiveKg bobTrialsKeygen honestSaltsOfKeygen keygenLrKyberSeed plaintextTermsKg
   prefixTermsKeygen principalTermsKeygen realOpaqueSem runTraceN setupTraceN storedStatesN
   trialTermsKg whisperTrialsKeygen)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (keygenSetup setup)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
  (allDhTs ev_extraLeaves_dag_disjoint ev_extraLeaves_self_ok)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend
  (evictedCompFitsReal_of_pinned)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk
  (ShiftOkEv allStates24_anchor_ends0100 allStates24_trStateProxyRoots_shiftOk bobCtx3Local
   bobTrials_at_3_or_nil_local cleanPreKeyRep_at_3_shift_props cleanRecvTerm_whisper_shift_props
   noPostPqSt_ssClean_3 noPostPqSt_ssClean_whisper visClean_sends_and_pts_shiftOk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (dhPk_rnd_ne encSig parse_encMsg rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (dhsA o1 stA0)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_eq alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_append_eq
   concatPrefixes_cons concatPrefixes_nil recvChain_serialize_eq recvList_serialize_cons
   recvList_serialize_nil serialize_local_pqxdh_eq_bridge serialize_local_tr_eq_bridge
   slowBytes_serialize_eq slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_random)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_literalToBytes gamma_concat gamma_dhPk_real gamma_randTerm_nz
   interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagOp dagSize)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
  (dag_no_collision_real dag_nodes_ok_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (bobTrials_eq_r0_real cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real honestSaltsOf_eq_r0_real
   runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
  (skippedStoredEvents)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allSalts13 allStates24 bobSkipEntry cleanSendMsg pqKey0 pqKey1 pqKeyOf stA1c stA2c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_3 summary_at_whisperOrReplay whisperTrials_eq_of_skipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (recvDhsTs recvSkId sendPtBytes_len_lt8 sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials (allSeedTuples)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (createChain_dhPk isDhPkOp isRandOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
  (forall₂_mem_left meta0 stateMetas)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2 (whisperMsgMeta)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB
  (lookupNewChain newChainCheck)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse (ev3_full_fields)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
  (explains_ssClean_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (clsReal gamma_spqrInit_a2b_real not_initState_sendStOf realSpqrSemantics_of_match stA0SpqrBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
  (SafeMemoReal TermAtReal safeMemoReal_lit_short safeMemoReal_plaintext safeMemoReal_spqrInit
   safeMemoReal_trialTerms)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (CleanGhostPinnedReal HandshakeAtReal SafeEntry2Real SafeMemo2Real SendStepOutReal
   dag_no_ai_0100_real gClean_pinned_real handshake_termAt_real pqSecrets_safeMemo_real
   safeMemo2_trState_of_dr_real safeMemoReal_of_seedTrialOk safeMemoReal_toSafeMemo2Real
   send_step_at_real termAtReal_concat_b termAtReal_dhPk_b termAtReal_dh_b termAtReal_dh_symm_b
   termAtReal_kdf_b termAtReal_lit_b termAtReal_rand_b termAtReal_strLit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (WhisperPrefixBundleReal getD_take_of_lt_real nSendsClean prefix_safe_at_whisper_real
   visClean_eq_r0_real visClean_pts_and_sends)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (not_bobStartCollides_clean_real not_recvCollisionOn_clean_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem cliSetupMatchesRealPinned_of_keygen extraDelta
   gamma'_patchInterpForKeygen patchInterpForKeygen patchInterpForKeygen_of_ne
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (assumedInjectiveKg_concat assumedInjectiveKg_lit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (gamma'_shape_of_transparent mapRandIdx_dhPk shiftGhost shiftIdx shiftTRSignalMsg shiftTerm
   transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (MemoShiftMem gamma'_memo_shiftTerm gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_parseTrSignalMsg shiftLocalTR shiftStep shiftVisEntry
   shiftTraceRel_storedStates)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep StepsNetSafe assumedInjectiveKg_shiftTerm shiftTerm_parseTrSignalMsg_of_macLenOk
   strictShiftSafe_parseTrSignalMsg strictShiftSafe_to_shiftSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (gamma'_memo_shiftTerm_noFlip shiftExtraLeavesKg stateAnchorPair_shiftLocalTR
   storedSecretsKg_decomp trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (bobTrialsKeygen_eq_map_shift not_kyberMismatchOnKeygen_of_shift
   not_macTagForgeryOrCollisionKg_of_shift shiftPreKeyRep shift_context_of_explains
   trialTermsKg_eq_map_shift whisperTrialsKeygen_eq_map_shift)

/-! ## 1. All 16 `allDhTs` Public Keys Live in `dagBytesReal` (for M3 Flipped `dhPk` Entries) -/

private def dhPkDagTable : List (Nat × Nat × Nat) :=
  [(0, 21, 27), (5, 22, 28), (10, 23, 29), (22, 65, 68), (24, 67, 69)] ++
  (List.range 11).map fun m => (recvDhsTs m, recvSkId m, recvSkId m + 1)

private theorem dhPkDagTable_ok :
    dhPkDagTable.all (fun e =>
      decide (e.2.1 < dagSize) && isRandOp (dagOp e.2.1) e.1 32 &&
      decide ((dagBytesReal e.2.1).length = 32) &&
      decide (e.2.2 < dagSize) && isDhPkOp (dagOp e.2.2) e.2.1 &&
      (dagOp e.2.2).isAI) = true := by
  decide +kernel

private theorem dhPkDagEntry_of_mem {ts : Nat} (hts : ts ∈ allDhTs)
    {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    (hpinned : CleanGhostPinnedReal interp' S0 g0) :
    ∃ sk_id pk_id,
      (ts, sk_id, pk_id) ∈ dhPkDagTable ∧ g0.σ ts 32 = dagBytesReal sk_id := by
  simp only [allDhTs, List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨21, 27, by decide, hpinned.base.sig0⟩
  · exact ⟨22, 28, by decide, hpinned.base.sig5⟩
  · exact ⟨23, 29, by decide, hpinned.base.sig10⟩
  · exact ⟨65, 68, by decide, hpinned.base.sig22⟩
  · exact ⟨67, 69, by decide, hpinned.base.sig24⟩
  · exact ⟨recvSkId 0, recvSkId 0 + 1, by decide, hpinned.recv_dhs 0 (by decide)⟩
  · exact ⟨recvSkId 1, recvSkId 1 + 1, by decide, hpinned.recv_dhs 1 (by decide)⟩
  · exact ⟨recvSkId 2, recvSkId 2 + 1, by decide, hpinned.recv_dhs 2 (by decide)⟩
  · exact ⟨recvSkId 3, recvSkId 3 + 1, by decide, hpinned.recv_dhs 3 (by decide)⟩
  · exact ⟨recvSkId 4, recvSkId 4 + 1, by decide, hpinned.recv_dhs 4 (by decide)⟩
  · exact ⟨recvSkId 5, recvSkId 5 + 1, by decide, hpinned.recv_dhs 5 (by decide)⟩
  · exact ⟨recvSkId 6, recvSkId 6 + 1, by decide, hpinned.recv_dhs 6 (by decide)⟩
  · exact ⟨recvSkId 7, recvSkId 7 + 1, by decide, hpinned.recv_dhs 7 (by decide)⟩
  · exact ⟨recvSkId 8, recvSkId 8 + 1, by decide, hpinned.recv_dhs 8 (by decide)⟩
  · exact ⟨recvSkId 9, recvSkId 9 + 1, by decide, hpinned.recv_dhs 9 (by decide)⟩
  · exact ⟨recvSkId 10, recvSkId 10 + 1, by decide, hpinned.recv_dhs 10 (by decide)⟩

private theorem allDhTs_dhPk_dag {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {ts : Nat}
    (hReal : RealPrimsMatch (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hpinned : CleanGhostPinnedReal
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) S0 g0)
    (hts : ts ∈ allDhTs) :
    ∃ pk_id, pk_id < dagSize ∧
      dhPk (randTerm ts 32) = dagShape dagOp dagSize pk_id ∧
      pubBytes interp (gamma interp S0 g0 (randTerm ts 32)) = dagBytesReal pk_id ∧
      (dagOp pk_id).isAI = true := by
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  obtain ⟨sk_id, pk_id, hmem, hsig⟩ := dhPkDagEntry_of_mem hts hpinned
  have hchk := List.all_eq_true.mp dhPkDagTable_ok (ts, sk_id, pk_id) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hsk_lt, hsk_op⟩, hsk_len32⟩, hpk_lt⟩, hpk_op⟩, hpk_ai⟩ := hchk
  have t_sk : TermAtReal dagSize dagOp dagBytesReal interp' S0 g0 [] (randTerm ts 32) sk_id :=
    termAtReal_rand_b hsig (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hsk_lt, hsk_op⟩)
  have t_pk : TermAtReal dagSize dagOp dagBytesReal interp' S0 g0 [] (dhPk (randTerm ts 32)) pk_id :=
    termAtReal_dhPk_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpk_lt, hpk_op⟩) t_sk
  have hsh : dhPk (randTerm ts 32) = dagShape dagOp dagSize pk_id := by
    rw [← t_pk.2.2.1]
    exact (gamma'_shape_of_transparent interp' S0 g0
      (transparent_dhPk.mpr ((transparent_randTerm ts 32).mpr (by decide)))).symm
  have hsk_gam_eq : gamma interp S0 g0 (randTerm ts 32) = gamma interp' S0 g0 (randTerm ts 32) :=
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB) S0 g0
        (randTerm ts 32)).symm
  have hsk_len : (gamma interp' S0 g0 (randTerm ts 32)).length = 32 := by
    rw [t_sk.gamma_eq]; exact hsk_len32
  have hpub : pubBytes interp (gamma interp S0 g0 (randTerm ts 32)) = dagBytesReal pk_id := by
    rw [hsk_gam_eq]
    unfold pubBytes
    have hne : x25519PublicKeySymbol ≠ kyberDecapsSymbol := by decide
    have hpt := patchInterpForKeygen_of_ne (interp := interp) (w := setup)
      (seedB := keygenLrKyberSeed keygenSetup.coinsB) hne
      [clamp (gamma interp' S0 g0 (randTerm ts 32))]
    change (interp x25519PublicKeySymbol [clamp (gamma interp' S0 g0 (randTerm ts 32))]).getD [] = _
    rw [← hpt]
    change (interp' x25519PublicKeySymbol [clamp (gamma interp' S0 g0 (randTerm ts 32))]).getD [] = _
    rw [interp_x25519Pub_real hReal hsk_len, ← gamma_dhPk_real S0 g0 hReal hsk_len]
    exact t_pk.gamma_eq
  exact ⟨pk_id, hpk_lt, hsh, hpub, hpk_ai⟩

/-! ## 2. Serialization Memo Helpers (`trStateProxyRoots` and Extra `PQXDHState` Leaves) -/

private theorem memo_concatPrefixes_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List Bytes) (tail : Bytes) (y : Bytes × Bytes × HwBytes),
      ((∃ p ∈ ps, y ∈ (gamma' interp S g p).memo) ∨ y ∈ (gamma' interp S g tail).memo) →
      y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo
  | [], _, _, h => by
    rw [concatPrefixes_nil]
    rcases h with ⟨_, hm, _⟩ | hy
    · cases hm
    · exact hy
  | p :: ps, tail, y, h => by
    rw [concatPrefixes_cons, gamma'_concat]
    simp only [node, List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    right
    rcases h with ⟨q, hq, hy⟩ | hy
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hy
      · exact Or.inr (memo_concatPrefixes_sub_local interp S g ps tail y (Or.inl ⟨q, hq', hy⟩))
    · exact Or.inr (memo_concatPrefixes_sub_local interp S g ps tail y (Or.inr hy))

private theorem memo_recvList_empty_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) (y : Bytes × Bytes × HwBytes),
      y ∈ (gamma' interp S g (_root_.Comparse.BytesLike.empty : Bytes)).memo →
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hy => by rw [recvList_serialize_nil]; exact hy
  | _ :: cs, y, hy => by
    rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub_local interp S g _ _ y
      (Or.inr (memo_recvList_empty_sub_local interp S g cs y hy))

private theorem memo_recvList_mem_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {c : RecvChain}, c ∈ cs →
      ∀ {r : Bytes},
        r ∈ [c.ratchetKey, c.chainKey] ++
            (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
            (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx →
        ∀ y ∈ (gamma' interp S g r).memo,
        y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
          (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, hc, _, _, _, _ => by cases hc
  | _ :: cs, c, hc, r, hr, y, hy => by
    rw [recvList_serialize_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine memo_concatPrefixes_sub_local interp S g _ _ y (Or.inl ⟨r, ?_, hy⟩)
      rw [recvChain_serialize_eq, slowBytes_serialize_eq, slowBytes_serialize_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto
    · exact memo_concatPrefixes_sub_local interp S g _ _ y
        (Or.inr (memo_recvList_mem_sub_local interp S g cs hc' hr y hy))

private theorem memo_recvList_getLast_tail_sub_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (cs : List RecvChain) {cLast : RecvChain}, cs.getLast? = some cLast →
      ∀ y ∈ (gamma' interp S g (recvTailTerm cLast)).memo,
      y ∈ (gamma' interp S g ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs)).memo
  | [], _, h, _, _ => by cases h
  | [c], cLast, h, y, hy => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    rw [recvList_serialize_cons, recvList_serialize_nil, recvChain_serialize_eq]
    have hsplit : _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.ratchetKey ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.chainKey ++
            ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
              (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize c.rIdx)))
        (DY.Literal.literalToBytes .empty) =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.ratchetKey ++
         (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize c.chainKey)
        (recvTailTerm c) := by
      rw [← List.append_assoc, ← concatPrefixes_append_eq]; rfl
    rw [hsplit]
    exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inr hy)
  | _ :: d :: ds, cLast, h, y, hy => by
    rw [List.getLast?_cons_cons] at h
    rw [recvList_serialize_cons]
    exact memo_concatPrefixes_sub_local interp S g _ _ y
      (Or.inr (memo_recvList_getLast_tail_sub_local interp S g (d :: ds) h y hy))

private theorem safeMemo2_trStateProxyRoots_of_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hser_sm : SafeMemo2Real interp S g pts (DY.Comparse.serialize ls))
    {r : Bytes} (hr : r ∈ trStateProxyRoots ls) :
    SafeMemo2Real interp S g pts r := by
  intro y hy
  have hbool : ∀ (b : Bool),
      r ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b →
      SafeEntry2Real pts y := by
    intro b hb
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hb; subst hb
    rw [gamma'_literalToBytes] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy
    refine Or.inr (Or.inl ⟨ai_lit_eq ba, Or.inl ?_⟩)
    simp only [ofByteArray, List.length_map, Array.length_toList]
    change ba.size < 8; omega
  have hser := serialize_local_tr_eq_bridge ls
  have hsub_head : ∀ {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize ls.participant ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize ls.state.peer ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.myIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.peerIk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.rk ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.dhs ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.cks ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize ls.state.ns ++
          ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize ls.state.pn ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.sid ++
          ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize ls.state.initiator ++
          ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize ls.state.rIdx ++
          (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize ls.state.spqr))))))))))) →
      y ∈ (gamma' interp S g p).memo →
      SafeEntry2Real pts y := fun {p} hp hyp =>
    hser_sm y (by rw [hser]; exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inl ⟨p, hp, hyp⟩))
  have hsub_tail : y ∈ (gamma' interp S g
      ((_root_.Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize ls.state.recv)).memo →
      SafeEntry2Real pts y := fun hyp =>
    hser_sm y (by rw [hser]; exact memo_concatPrefixes_sub_local interp S g _ _ y (Or.inr hyp))
  have hsb : ∀ b : Bytes, b ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowBytes (Bytes := Bytes)).serialize b := by
    intro b; rw [slowBytes_serialize_eq]; simp
  unfold trStateProxyRoots at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hr
  rcases hr with ((((((((((hbt | hbf) | hp1) | hp2) |
      (rfl | rfl | rfl | rfl | rfl)) | hns) | hpn) | rfl) | hridx) |
      (rfl | rfl | rfl | rfl)) | ⟨c, hc, hrc⟩)
  · exact hbool true hbt
  · exact hbool false hbf
  · exact hsub_head (by simp [hp1]) hy
  · exact hsub_head (by simp [hp2]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hns]) hy
  · exact hsub_head (by simp [hpn]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_head (by simp [hridx]) hy
  · exact hsub_head (by simp [hsb]) hy
  · exact hsub_tail (memo_recvList_empty_sub_local interp S g ls.state.recv y hy)
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact hsub_head (by simp [hsb]) hy
    | some cLast =>
      rw [hlast] at hy
      exact hsub_tail (memo_recvList_mem_sub_local interp S g ls.state.recv
        (List.mem_of_getLast? hlast) (by simp) y hy)
  · unfold stateAnchorPair at hy
    cases hlast : ls.state.recv.getLast? with
    | none => rw [hlast] at hy; exact hsub_tail (memo_recvList_empty_sub_local interp S g ls.state.recv y hy)
    | some cLast =>
      rw [hlast] at hy
      exact hsub_tail (memo_recvList_getLast_tail_sub_local interp S g ls.state.recv hlast y hy)
  · exact hsub_tail (memo_recvList_mem_sub_local interp S g ls.state.recv hc (by simp; tauto) y hy)

private theorem concatPrefixes_memo_lt8_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ (ps : List Bytes) (tail : Bytes),
      (∀ p ∈ ps, ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8) →
      ∀ x ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        x ∈ (gamma' interp S g tail).memo ∨
        (assumedInjectiveKg x.1 = false ∧
          List.IsSuffix (gamma interp S g tail) x.2.2 ∧
          (gamma interp S g tail).length < x.2.2.length) ∨
        (assumedInjectiveKg x.1 = false ∧ x.2.2.length < 8)
  | [], _, _, x, hx => by rw [concatPrefixes_nil] at hx; exact Or.inl hx
  | p :: ps, tail, hps, x, hx => by
    rw [concatPrefixes_cons, gamma'_concat] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    obtain ⟨v, hp_eq, hv_pos, hv_lt8⟩ := hps p List.mem_cons_self
    have hps_tail := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hsuf_tail : ∀ (qs : List Bytes),
        List.IsSuffix (gamma interp S g tail) (gamma interp S g (_root_.Comparse.concatPrefixes qs tail)) := by
      intro qs
      induction qs with
      | nil => rw [concatPrefixes_nil]
      | cons q qs' ihq =>
        rw [concatPrefixes_cons, gamma_concat]
        exact ihq.trans (List.suffix_append _ _)
    rcases hx with rfl | hxp | hxt
    · refine Or.inr (Or.inl ⟨assumedInjectiveKg_concat _ _,
        (hsuf_tail ps).trans (List.suffix_append _ _), ?_⟩)
      have hp_len : 0 < (gamma' interp S g p).bytes.length := by
        rw [hp_eq, gamma'_literalToBytes]
        simp only [node, ofByteArray, List.length_map, Array.length_toList]; exact hv_pos
      have hsuf_le := (hsuf_tail ps).length_le
      rw [List.length_append]
      change (gamma interp S g tail).length <
        (gamma' interp S g p).bytes.length +
          (gamma interp S g (_root_.Comparse.concatPrefixes ps tail)).length
      omega
    · rw [hp_eq, gamma'_literalToBytes] at hxp
      simp only [node, List.flatMap_nil, List.mem_singleton] at hxp; subst hxp
      refine Or.inr (Or.inr ⟨assumedInjectiveKg_lit { lit := v }, ?_⟩)
      simp only [ofByteArray, List.length_map, Array.length_toList]; exact hv_lt8
    · exact concatPrefixes_memo_lt8_local interp S g ps tail hps_tail x hxt

private theorem serialize_pqxdh_memo_lt8_local (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : Bytes × Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' interp S g ls.state.sk).memo ∨
    (assumedInjectiveKg x.1 = false ∧
      List.IsSuffix (gamma interp S g ls.state.sk) x.2.2 ∧
      (gamma interp S g ls.state.sk).length < x.2.2.length) ∨
    (assumedInjectiveKg x.1 = false ∧ x.2.2.length < 8) := by
  have hbool : ∀ (b : Bool) {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b →
      ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8 := by
    intro b p hp
    obtain ⟨ba, hsz, hser⟩ := bool_serialize_singleton b
    rw [hser, List.mem_singleton] at hp; exact ⟨ba, hp, by omega, by omega⟩
  have hnat : ∀ (n : Nat) {p : Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      ∃ v : ByteArray, p = DY.Literal.literalToBytes v ∧ 0 < v.size ∧ v.size < 8 := by
    intro n; induction n with
    | zero => intro p hp; rw [slowNat_serialize_zero] at hp; exact hbool false hp
    | succ n ih =>
      intro p hp; rw [slowNat_serialize_succ] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hbool true h1
      · exact ih h2
  rw [serialize_local_pqxdh_eq_bridge] at hx
  refine concatPrefixes_memo_lt8_local interp S g _ ls.state.sk (fun p hp => ?_) x hx
  rw [slowString_serialize_eq] at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (hn | rfl) | (hb1 | hb2)
  · exact hnat _ hn
  · refine ⟨ls.participant.toUTF8, rfl, ?_, ?_⟩
    · rcases hpart with h | h <;> rw [h]
      · have := alice_utf8_sizes.2; omega
      · have := bob_utf8_sizes.2; omega
    · rcases hpart with h | h <;> rw [h]
      · have := alice_utf8_sizes.2; omega
      · have := bob_utf8_sizes.2; omega
  · exact hbool _ hb1
  · exact hbool _ hb2

/-! ## 3. Direct `NoDhFlip`-Free `MemoCollisionOnKeygen` Refutation -/

private def ShiftSafeEntry (pts0 : List Bytes) (z : Bytes × Bytes × HwBytes) : Prop :=
  (∃ u0, z.1 = shiftTerm 22 12 u0 ∧ u0 ∈ pts0 ∧ z.2.2.length < 8) ∨
  (assumedInjectiveKg z.1 = false ∧ (z.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ z.2.2)) ∨
  (∃ id, id < dagSize ∧ z.2.1 = shiftTerm 22 12 (dagShape dagOp dagSize id) ∧
    z.2.2 = dagBytesReal id ∧ (assumedInjectiveKg z.1 = true → (dagOp id).isAI = true)) ∨
  (∃ ts sz bs, (ts, sz, bs) ∈ shiftExtraLeavesKg keygenSetup false ∧
    z = (randTerm ts sz, randTerm ts sz, bs)) ∨
  (assumedInjectiveKg z.1 = false ∧
    ∃ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 <:+ z.2.2 ∧ e.2.2.length < z.2.2.length)

private theorem shiftSafeEntry_of_legacy {pts0 : List Bytes} {y : Bytes × Bytes × HwBytes}
    (hy : SafeEntry2Real pts0 y) :
    ShiftSafeEntry pts0 (shiftTerm 22 12 y.1, shiftTerm 22 12 y.2.1, y.2.2) := by
  rcases hy with ⟨hpt, hlt⟩ | ⟨hnai, hni⟩ | ⟨id, hid, hsh, hb, hai⟩
  · exact Or.inl ⟨y.1, rfl, hpt, hlt⟩
  · refine Or.inr (Or.inl ⟨?_, hni⟩)
    rw [assumedInjectiveKg_shiftTerm]; exact hnai
  · refine Or.inr (Or.inr (Or.inl ⟨id, hid, congrArg (shiftTerm 22 12) hsh, hb, fun h => ?_⟩))
    rw [assumedInjectiveKg_shiftTerm] at h; exact hai h

private theorem filter_vis_flatMap_shift_local (k : DY.Libsignal.Composed.Refinement.VisEventKind)
    (vis0 : List VisEntry) :
    ((vis0.map (shiftVisEntry 22 12)).filter (·.kind == k)).flatMap (·.terms) =
      ((vis0.filter (·.kind == k)).flatMap (·.terms)).map (shiftTerm 22 12) := by
  induction vis0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.filter_cons, shiftVisEntry]
    by_cases hv : (v.kind == k) = true <;> simp [hv, ih]

private theorem not_memoCollisionOnKeygen_evicted
    {interp : ExternInterpretation}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry} {newTerms0 : List Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup)
      (bridgeSem interp keygenSetup) g0)
    (hpref0 : setupTrace
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup) ≤ tr0)
    (hprefN : setupTraceN keygenSetup ≤ trN)
    (hr : ShiftTraceRel 22 12 tr0 trN)
    (hNoPost : ∀ i, 22 ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hReal : RealPrimsMatch (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)))
    (hpinned : CleanGhostPinnedReal
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
      (bridgeSem interp keygenSetup) g0)
    (hAnc : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup) tr0,
      [0x01#8, 0x00#8] <:+
        gamma (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 (stateAnchorPair ls).1 ++
        gamma (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
          (bridgeSem interp keygenSetup) g0 (stateAnchorPair ls).2)
    (hOkNew : ∀ t ∈ newTerms0, ShiftOkEv t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftOkEv t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftOkEv r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, ShiftOkEv t)
    (hPref : ∀ t ∈ prefixTerms
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup)
      tr0 vis0,
      SafeMemo2Real (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
        (bridgeSem interp keygenSetup) g0 (plaintextTerms vis0) t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemo2Real (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
        (bridgeSem interp keygenSetup) g0 (plaintextTerms vis0) t) :
    ¬ MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 g0) (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry 22 12)) (newTerms0.map (shiftTerm 22 12)) [] := by
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  let r0c := compRecordsReal interp' setup
  let S0 := bridgeSem interp keygenSetup
  let SN := realOpaqueSem interp
  let gN := shiftGhost keygenSetup 22 12 g0
  let pts0 := plaintextTerms vis0
  have hA : keygenSetup.alice = "alice" := hcompat.1
  have hB : keygenSetup.bob = "bob" := hcompat.2.1
  have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
  have hnB : keygenSetup.nB = if setup.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hNeR : r0c.alice ≠ r0c.bob := by simp [r0c, compRecordsReal]
  have hr0_rnd := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0c hNeR
  have h11 : g0.σ 11 64 = fillFresh 11 64 := by
    have := hgs0.1 (11, 64) (by rw [hr0_rnd]; simp [r0c, compRecordsReal])
    simpa [r0c, compRecordsReal, Symbolic.BugInjection.PQXDHSpqrSetup.fresh] using this
  have h16 : g0.σ 16 64 = fillFresh 16 64 := by
    have := hgs0.1 (16, 64) (by rw [hr0_rnd]; simp [r0c, compRecordsReal])
    simpa [r0c, compRecordsReal, Symbolic.BugInjection.PQXDHSpqrSetup.fresh] using this
  have h17 : g0.σ 17 64 = fillFresh 17 64 := by
    have := hgs0.1 (17, 64) (by rw [hr0_rnd]; simp [r0c, compRecordsReal])
    simpa [r0c, compRecordsReal, Symbolic.BugInjection.PQXDHSpqrSetup.fresh] using this
  have h16_in : (16, 64, keygenLrKyberSeed keygenSetup.coinsB) ∈ shiftExtraLeavesKg keygenSetup false := by
    simp [shiftExtraLeavesKg]
  have hmemo_patch : ∀ u, (gamma' interp S0 g0 u).memo = (gamma' interp' S0 g0 u).memo := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.memo
      (gamma'_patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB) S0 g0 u).symm
  have hgamma_patch : ∀ u, gamma interp S0 g0 u = gamma interp' S0 g0 u := fun u =>
    congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
      (gamma'_patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB) S0 g0 u).symm
  have hshift_gamma : ∀ t0, ShiftOkEv t0 → gamma interp SN gN (shiftTerm 22 12 t0) = gamma interp' S0 g0 t0 := by
    intro t0 hok
    rw [← hgamma_patch t0]
    exact gamma_shiftTerm hc.1 (by decide) h11 h16 h17 hok.1
      (strictShiftSafe_to_shiftSafe hok.2.2.1 interp keygenSetup g0)
  have hshift_safe : ∀ t0, ShiftOkEv t0 → SafeMemo2Real interp' S0 g0 pts0 t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm 22 12 t0)).memo, ShiftSafeEntry pts0 z := by
    intro t0 hok hsm z hz
    rcases gamma'_memo_shiftTerm hc.1 (by decide) h11 h16 h17 hok.1 hok.2.1
        (strictShiftSafe_to_shiftSafe hok.2.2.1 interp keygenSetup g0) hok.2.2.2.1 z hz with
        ⟨y, hy, rfl, _, _⟩ | hz16 | ⟨b, hb_mem, rfl, _, _, _⟩
    · exact shiftSafeEntry_of_legacy (hsm y (hmemo_patch t0 ▸ hy))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed keygenSetup.coinsB, h16_in, hz16⟩)))
    · obtain ⟨ts, hts, rfl⟩ := hok.2.2.2.2 b hb_mem
      obtain ⟨pk_id, hpk_lt, hpk_sh, hpk_pub, hpk_ai⟩ := allDhTs_dhPk_dag hReal hpinned hts
      refine Or.inr (Or.inr (Or.inl ⟨pk_id, hpk_lt, ?_, hpk_pub, fun _ => hpk_ai⟩))
      rw [← hpk_sh]
      exact (mapRandIdx_dhPk (shiftIdx 22 12) (randTerm ts 32)).symm
  have hsendsN := filter_vis_flatMap_shift_local .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry 22 12)) = pts0.map (shiftTerm 22 12) :=
    filter_vis_flatMap_shift_local .pt vis0
  have hstsN : storedStatesN keygenSetup trN = (storedStates r0c tr0).map (shiftLocalTR 22 12) :=
    shiftTraceRel_storedStates keygenSetup r0c hA hB hNeR hnA hnB hr
  have hAiLen : ∀ {id : Nat}, id < dagSize → (dagOp id).isAI = true →
      8 ≤ (dagBytesReal id).length := by
    intro id hid hai
    have hn := dag_nodes_ok_real id hid
    unfold dagNodeOkReal at hn
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.2.1
  obtain ⟨hExSelf, hExPair⟩ := ev_extraLeaves_self_ok
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  rw [hptsN, List.append_nil] at hpt₁ hpt₂
  have hs₁ : ShiftSafeEntry pts0 x₁ := by
    obtain ⟨t₁N, ht₁N, hmx₁⟩ := List.mem_flatMap.mp hx₁
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp ht₁N
    exact hshift_safe t₁ (hOkNew t₁ ht₁) (hNew t₁ ht₁) x₁ hmx₁
  have hs₂ : ShiftSafeEntry pts0 x₂ := by
    rcases List.mem_append.mp hx₂ with hx₂_pref | hx₂_new
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_pref
      dsimp only [prefixTermsKeygen, principalTermsKeygen] at ht₂N
      rw [hsendsN, hstsN, hptsN] at ht₂N
      simp only [List.mem_append, List.mem_map] at ht₂N
      rcases ht₂N with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
      · exact hshift_safe t₂ (hOkSends t₂ hsend)
          (hPref t₂ (by simp [prefixTerms, principalTerms, hsend])) x₂ hmx₂
      · rcases serialize_localTR_memo interp SN gN (shiftLocalTR 22 12 ls) hmx₂ with
            ⟨rN, hrN, hmrN⟩ | ⟨hnai, hsuf⟩
        · rw [trStateProxyRoots_shiftLocalTR] at hrN
          obtain ⟨r0p, hr0p, rfl⟩ := List.mem_map.mp hrN
          have hser_sm : SafeMemo2Real interp' S0 g0 pts0 (DY.Comparse.serialize ls) :=
            hPref (DY.Comparse.serialize ls) (by
              simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩)))
          exact hshift_safe r0p (hOkSts ls hls r0p hr0p)
            (safeMemo2_trStateProxyRoots_of_serialize hser_sm hr0p) x₂ hmrN
        · rw [stateAnchorPair_shiftLocalTR] at hsuf
          have ha1_mem : (stateAnchorPair ls).1 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          have ha2_mem : (stateAnchorPair ls).2 ∈ trStateProxyRoots ls := by
            unfold trStateProxyRoots; simp
          rw [hshift_gamma _ (hOkSts ls hls _ ha1_mem),
              hshift_gamma _ (hOkSts ls hls _ ha2_mem)] at hsuf
          exact Or.inr (Or.inl ⟨hnai, Or.inr (List.IsSuffix.trans (hAnc ls hls) hsuf)⟩)
      · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
            ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
        · rcases gamma'_memo_shiftTerm_noFlip hc.1 (by decide) h11 h16 h17 hok_t0.1 hok_t0.2.1
              hok_t0.2.2.1 (strictShiftSafe_to_shiftSafe hok_t0.2.2.2.1 interp keygenSetup g0)
              hok_t0.2.2.2.2 x₂ hmx₂ with ⟨y, hy, rfl, _, _⟩ | hz16
          · exact shiftSafeEntry_of_legacy
              (hPref t0 (by simp [prefixTerms, principalTerms, ht0_sec]) y (hmemo_patch t0 ▸ hy))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨16, 64, keygenLrKyberSeed keygenSetup.coinsB, h16_in, hz16⟩)))
        · rcases serialize_pqxdh_memo_lt8_local interp SN gN ls hpart hmx₂ with
              hmxsk | ⟨hnai, hsuf, hlt⟩ | ⟨hnai, hlt8⟩
          · rw [hsk_eq] at hmxsk
            have hgr := ms_pack_random interp SN gN ⟨ts, sz⟩
            change gamma' interp SN gN (randTerm ts sz) = _ at hgr
            rw [hgr] at hmxsk
            dsimp only [gRandom, concretizeRandom] at hmxsk
            simp only [hsz, ↓reduceIte, node, List.flatMap_nil, List.mem_singleton] at hmxsk
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ts, sz, gN.σ ts sz, hmem_ex, hmxsk⟩)))
          · have hγsk : gamma interp SN gN ls.state.sk = gN.σ ts sz := by
              rw [hsk_eq, gamma_randTerm_nz interp SN gN hsz]
            rw [hγsk] at hsuf hlt
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnai, (ts, sz, gN.σ ts sz), hmem_ex, hsuf, hlt⟩)))
          · exact Or.inr (Or.inl ⟨hnai, Or.inl hlt8⟩)
      · exact hshift_safe t₂ (hOkPts t₂ hpt) (hPref t₂ (by simp only [prefixTerms, List.mem_append]; exact Or.inr hpt)) x₂ hmx₂
    · obtain ⟨t₂N, ht₂N, hmx₂⟩ := List.mem_flatMap.mp hx₂_new
      obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht₂N
      exact hshift_safe t₂ (hOkNew t₂ ht₂) (hNew t₂ ht₂) x₂ hmx₂
  -- Exhaustive case split on `ShiftSafeEntry` for `(x₁, x₂)`:
  rcases hs₁ with ⟨u₁, hu₁_eq, hu₁_pt, hlt₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩ |
      ⟨ts₁, sz₁, bs₁, he₁, rfl⟩ | ⟨hnai₁, e₁, he₁, hsuf₁, hlt₁⟩
  · -- x₁ is (P)
    have hx₁_in : x₁.1 ∈ pts0.map (shiftTerm 22 12) := hu₁_eq ▸ List.mem_map_of_mem hu₁_pt
    obtain ⟨hnot₂, hai₂_t, _⟩ := hpt₁ hx₁_in
    rcases hs₂ with ⟨u₂, hu₂_eq, hu₂_pt, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ |
        ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hnai₂, _⟩
    · exact hnot₂ (hu₂_eq ▸ List.mem_map_of_mem hu₂_pt)
    · rw [hnai₂] at hai₂_t; cases hai₂_t
    · have h8 := hAiLen hid₂ (hai₂ hai₂_t); rw [hbytes, hb₂] at hlt₁; omega
    · have h8 := (hExSelf (ts₂, sz₂, bs₂) he₂).1; dsimp only at h8 hbytes; rw [hbytes] at hlt₁; omega
    · rw [hnai₂] at hai₂_t; cases hai₂_t
  · -- x₁ is (NI)
    rcases hs₂ with ⟨u₂, hu₂_eq, hu₂_pt, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ |
        ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hnai₂, _⟩
    · have := (hpt₂ (hu₂_eq ▸ List.mem_map_of_mem hu₂_pt)).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h
      · rw [hnai₁] at h; cases h
      · rw [hnai₂] at h; cases h
    · have hai₂' : (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁
      · have h8 := hAiLen hid₂ hai₂'; rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁; exact dag_no_ai_0100_real hid₂ hai₂' hsfx₁
    · obtain ⟨h8, hno0100⟩ := hExSelf (ts₂, sz₂, bs₂) he₂
      dsimp only at h8 hno0100 hbytes
      rcases hni₁ with hlt₁ | hsfx₁
      · rw [hbytes] at hlt₁; omega
      · exact hno0100 (hbytes ▸ hsfx₁)
    · rcases hinj with h | h
      · rw [hnai₁] at h; cases h
      · rw [hnai₂] at h; cases h
  · -- x₁ is (DAG)
    rcases hs₂ with ⟨u₂, hu₂_eq, hu₂_pt, hlt₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩ |
        ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hnai₂, e₂, he₂, hsuf₂, _⟩
    · have h8 := hAiLen hid₁ (hai₁ (hpt₂ (hu₂_eq ▸ List.mem_map_of_mem hu₂_pt)).2.1)
      rw [← hbytes, hb₁] at hlt₂; omega
    · have hai₁' : (dagOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases hni₂ with hlt₂ | hsfx₂
      · have h8 := hAiLen hid₁ hai₁'; rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂; exact dag_no_ai_0100_real hid₁ hai₁' hsfx₂
    · have hor : (dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := dag_no_collision_real id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq; exact hne_sh (hsh₁.trans hsh₂.symm)
    · dsimp only at hbytes
      exact (ev_extraLeaves_dag_disjoint hid₁ (ts₂, sz₂, bs₂) he₂).1 (hbytes.symm.trans hb₁)
    · have hai₁' : (dagOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rw [← hbytes, hb₁] at hsuf₂
      exact (ev_extraLeaves_dag_disjoint hid₁ e₂ he₂).2 hai₁' hsuf₂
  · -- x₁ is (EX)
    rcases hs₂ with ⟨u₂, _, _, hlt₂⟩ | ⟨_, hni₂⟩ | ⟨id₂, hid₂, _, hb₂, _⟩ |
        ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨_, e₂, he₂, hsuf₂, hlt₂⟩
    · have h8 := (hExSelf (ts₁, sz₁, bs₁) he₁).1; dsimp only at h8 hbytes; rw [← hbytes] at hlt₂; omega
    · obtain ⟨h8, hno0100⟩ := hExSelf (ts₁, sz₁, bs₁) he₁
      dsimp only at h8 hno0100 hbytes
      rcases hni₂ with hlt₂ | hsfx₂
      · rw [← hbytes] at hlt₂; omega
      · exact hno0100 (hbytes.symm ▸ hsfx₂)
    · dsimp only at hbytes
      exact (ev_extraLeaves_dag_disjoint hid₂ (ts₁, sz₁, bs₁) he₁).1 (hbytes.trans hb₂)
    · dsimp only at hbytes hne_sh
      obtain ⟨rfl, rfl, _⟩ := hExPair (ts₁, sz₁, bs₁) he₁ (ts₂, sz₂, bs₂) he₂ (by rw [hbytes])
      exact hne_sh rfl
    · dsimp only at hbytes
      rw [← hbytes] at hsuf₂ hlt₂
      obtain ⟨_, _, heq_bs⟩ := hExPair (ts₁, sz₁, bs₁) he₁ e₂ he₂ hsuf₂
      dsimp only at heq_bs; rw [heq_bs] at hlt₂; omega
  · -- x₁ is (EX_SUF)
    rcases hs₂ with ⟨u₂, hu₂_eq, hu₂_pt, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩ |
        ⟨ts₂, sz₂, bs₂, he₂, rfl⟩ | ⟨hnai₂, _⟩
    · have := (hpt₂ (hu₂_eq ▸ List.mem_map_of_mem hu₂_pt)).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h
      · rw [hnai₁] at h; cases h
      · rw [hnai₂] at h; cases h
    · have hai₂' : (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rw [hbytes, hb₂] at hsuf₁
      exact (ev_extraLeaves_dag_disjoint hid₂ e₁ he₁).2 hai₂' hsuf₁
    · dsimp only at hbytes
      rw [hbytes] at hsuf₁ hlt₁
      obtain ⟨_, _, heq_bs⟩ := hExPair (ts₂, sz₂, bs₂) he₂ e₁ he₁ hsuf₁
      dsimp only at heq_bs; rw [heq_bs] at hlt₁; omega
    · rcases hinj with h | h
      · rw [hnai₁] at h; cases h
      · rw [hnai₂] at h; cases h

/-! ## 4. `SafeMemo2Real` Prefix/New Builders & Exported Non-Collision Theorems -/

private theorem safeMemo2_alice_init_state_local
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {st : TRState}
    (hh : HandshakeAtReal interp S g pts)
    (hpart_peer : st.peer = "bob")
    (hcore_eq : st.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk (rnd 0 32)) ∧
                st.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk (rnd 5 32)) ∧
                st.rk = stA0.rk ∧
                st.dhs = dhsA ∧
                st.sid = stA0.sid)
    (hrecv_eq : st.recv = [
      { ratchetKey := dhPk (rnd 10 32)
        chainKey := Symbolic.Proofs.Tests.Shared.Composed.HonestSession.keys1.ck
        index := 0
        rIdx := 1 }])
    (hspqr : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts st.spqr)
    (hcks : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts st.cks) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"alice", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  refine safeMemo2_trState_of_dr_real (ls₀ := ⟨"alice", st⟩)
    (cLast :=
      { ratchetKey := dhPk (rnd 10 32)
        chainKey := Symbolic.Proofs.Tests.Shared.Composed.HonestSession.keys1.ck
        index := 0
        rIdx := 1 })
    rfl rfl (Or.inl rfl) (Or.inr hpart_peer) hspqr ?_ ?_ ?_ (by decide)
  · intro u hu
    dsimp only at hu
    rw [hcore_eq.1, hcore_eq.2.1, hcore_eq.2.2.1, hcore_eq.2.2.2.1, hcore_eq.2.2.2.2] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hh.ik0s.safeMemo
    · exact hh.ik1s.safeMemo
    · exact hh.stA0_rk.safeMemo
    · exact hh.t_dhsA.safeMemo
    · exact hcks
    · exact hh.stA0_sid.safeMemo
  · intro c hc
    dsimp only at hc
    rw [hrecv_eq, List.mem_singleton] at hc; subst hc
    exact ⟨hh.pk2.safeMemo, hh.ck_init.safeMemo⟩
  · dsimp only; rw [hrecv_eq]; rfl

theorem not_bobStartCollides_clean3_keygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {pKg p0 : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup)
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup) clsReal))
    (hClean : ∀ s ∈ ssClean clsReal cleanSpqrIdxs 3, IsCleanShiftStep s)
    (hNetSafe : StepsNetSafe (ssClean clsReal cleanSpqrIdxs 3))
    (hp0 : parsePreKeyWire (ev 3).input = some p0)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hpkKg : pKg.preKeyId = none) (hpk0 : p0.preKeyId = none)
    (hbk : pKg.baseKey = p0.baseKey)
    (hct : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner) :
    let rC := compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
      keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean rC clsReal))
      (runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12)))
      ((visClean rC clsReal 3).map (shiftVisEntry 22 12))
      (honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12)))
      pKg (shiftPreKeyRep 22 12 (cleanPreKeyRep rC clsReal cleanSpqrIdxs)) := by
  dsimp only
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  let rC := compRecordsReal interp' setup
  let S0 := bridgeSem interp keygenSetup
  let g := gClean rC clsReal
  let tr0 := runTrace rC (ssClean clsReal cleanSpqrIdxs 3)
  let trN := runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12))
  let vis0 := visClean rC clsReal 3
  let salts0 := honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs 3)
  let x0 := cleanPreKeyRep rC clsReal cleanSpqrIdxs
  let msg1 := encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hSpqrMatch := realSpqrMatch_bridgeSem interp keygenSetup
  have hSpqr : RealSpqrSemantics S0 := realSpqrSemantics_of_match hSpqrMatch
  have hex0 := explains_ssClean_real hfit0 hSpqrMatch hCompatClean (m := 3) (by decide)
  obtain ⟨hr, _, hsalts_eq, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNetSafe hex0
  have hL0 : baseLen setup.withOpk = 22 := rfl
  have hD0 : extraDelta setup.withOpk = 12 := rfl
  rw [hL0, hD0] at hr hsalts_eq
  obtain ⟨hek_ok, hct_ok, hmsg_ok, hp_msg, hmac_ok, hOkNew, hctxs_ok⟩ :=
    cleanPreKeyRep_at_3_shift_props hfit0 hpk0
  obtain ⟨hOkSends, hOkPts⟩ := visClean_sends_and_pts_shiftOk hfit0 (k := 3) (by decide)
  have hNoBob0 := not_bobStartCollides_clean_real hfit0 hSpqrMatch hCompatClean hp0
  have hA : keygenSetup.alice = "alice" := hcompat.1
  have hB : keygenSetup.bob = "bob" := hcompat.2.1
  have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
  have hnB : keygenSetup.nB = if setup.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 22 12 hp_msg hmac_ok
  have hm_dh := dhNormalized_parseTrSignalMsg hmsg_ok.1 hp_msg
  have hm_s := strictShiftSafe_parseTrSignalMsg hp_msg hmsg_ok.2.2.1
  have hbt := bobTrialsKeygen_eq_map_shift (interp' := interp') (msg0 := msg1)
    hA hB hnA hnB hr hkpk (Or.inl ⟨hpkKg, hpk0⟩) (congrArg (List.take 33) hbk) hinner hct_ok.1
  rw [hL0, hD0] at hbt
  have hnew_eq :
      [(shiftPreKeyRep 22 12 x0).ek, (shiftPreKeyRep 22 12 x0).ct, (shiftPreKeyRep 22 12 x0).msg] ++
        (bobTrialsKeygen keygenSetup trN pKg (shiftPreKeyRep 22 12 x0) (shiftTRSignalMsg 22 12 msg1)).flatMap
          (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg1)) =
      ([x0.ek, x0.ct, x0.msg] ++ (bobTrials rC tr0 p0 x0 msg1).flatMap (trialTerms salts0 msg1)).map
        (shiftTerm 22 12) := by
    dsimp only [trN, x0, tr0, rC, interp']
    rw [hbt, List.map_append, List.flatMap_map, List.map_flatMap]
    simp only [shiftPreKeyRep, List.map_cons, List.map_nil]
    refine congrArg (List.append _) (List.flatMap_congr fun ctx0 hctx0 => ?_)
    exact trialTermsKg_eq_map_shift 22 12 (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hm_dh.2.2.2.1
  rw [hsalts_eq]
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen
  dsimp only [shiftPreKeyRep]
  rw [hpN]
  unfold BobSessionStartCollidesOrImplicitRejectsOn at hNoBob0
  rw [hp_msg] at hNoBob0
  rintro (hKyberKg | hMemoKg | hMacKg)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hCompatClean
      hkpk hct hct_ok.1 hct_ok.2.2.1 (fun h => hNoBob0 (Or.inl h)) hKyberKg
  · change MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry 22 12))
        ([(shiftPreKeyRep 22 12 x0).ek, (shiftPreKeyRep 22 12 x0).ct, (shiftPreKeyRep 22 12 x0).msg] ++
          (bobTrialsKeygen keygenSetup trN pKg (shiftPreKeyRep 22 12 x0) (shiftTRSignalMsg 22 12 msg1)).flatMap
            (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg1))) [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    have hpinned := gClean_pinned_real hfit0 hCompatClean
    obtain ⟨hst_sum, hsec_sum, hsalts_sum, hrep_eq⟩ := summary_at_3 clsReal cleanSpqrIdxs
    have hrep_r : cleanPreKeyRep rC clsReal cleanSpqrIdxs = ⟨o1.ek, o1.ct, cleanSendMsg clsReal 1⟩ :=
      (cleanPreKeyRep_eq_r0_real hfit0 clsReal cleanSpqrIdxs).trans hrep_eq
    have htr_eq : runTrace rC (ssClean clsReal cleanSpqrIdxs 3) = runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) :=
      runTrace_eq_r0_real hfit0 _
    have hsalts_r0 : honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs 3) = honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3) :=
      honestSaltsOf_eq_r0_real hfit0 _
    have hst_r : storedStates rC tr0 = (allStates24 clsReal).take 3 := by
      unfold storedStates; dsimp only [tr0]; rw [htr_eq, setupTrace_eq_r0_real hfit0]; exact hst_sum
    have hvis_eq := visClean_eq_r0_real hfit0 clsReal 3
    obtain ⟨hvis_pts0, hvis_sends0⟩ := visClean_pts_and_sends 3 (by decide)
    set pts := plaintextTerms vis0
    have hpts_eq : pts = [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32] := by
      change plaintextTerms (visClean rC clsReal 3) = _; rw [hvis_eq, hvis_pts0]; rfl
    have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by rw [hpts_eq]; simp
    have hpt1_mem : randTerm (sendPtTs 1) 32 ∈ pts := by rw [hpts_eq]; simp
    have hh := handshake_termAt_real (pts := pts) hfit0.1.2.1 hfit0.1.2.2 hpinned.base
    have hspqr0 : SafeMemoReal dagSize dagOp dagBytesReal interp' S0 g pts stA0.spqr :=
      safeMemoReal_spqrInit hh.pqr.safeMemo (safeMemoReal_lit_short (by decide))
    have hspqr0_bs : gamma interp' S0 g stA0.spqr = stA0SpqrBytes :=
      gamma_spqrInit_a2b_real interp' g hSpqr hh.pqr.gamma_eq
    have hs0 : SendStepOutReal interp' S0 g pts stA0 0 :=
      send_step_at_real hfit0.1.2.2 hSpqr hpinned (by decide) hpt0_mem rfl hspqr0 hspqr0_bs
        ⟨fun _ => ⟨rfl, hh.pqr.gamma_eq⟩, fun h => absurd h (by decide)⟩
        hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
    have hs1 : SendStepOutReal interp' S0 g pts (stA1c clsReal) 1 :=
      send_step_at_real hfit0.1.2.2 hSpqr hpinned (by decide) hpt1_mem rfl hs0.spqr_sm hs0.spqr_bytes
        ⟨fun h => absurd h (by decide), fun _ => not_initState_sendStOf _ _ _⟩
        hh.pk4 hh.ik0s hh.ik1s hs0.cks_next rfl rfl
    refine not_memoCollisionOnKeygen_evicted hc hcompat hCompatClean hpref0 hprefN hr
      (noPostPqSt_ssClean_3 hfit0) hfit0.1.2.2 hpinned
      (fun ls hls => allStates24_anchor_ends0100 (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkNew hOkSends
      (fun ls hls => allStates24_trStateProxyRoots_shiftOk (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkPts ?_ ?_ hMemoKg
    · intro t ht
      unfold prefixTerms principalTerms at ht
      simp only [List.mem_append] at ht
      rcases ht with ((hsend | hstate) | hsec) | hpt
      · rw [hvis_eq] at hsend
        rcases hvis_sends0 t hsend with rfl | rfl | ⟨j, hj, rfl⟩
        · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
        · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
        · rcases (show j = 0 ∨ j = 1 by dsimp [nSendsClean] at hj; omega) with rfl | rfl
          · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
          · exact safeMemoReal_toSafeMemo2Real hs1.wmac.safeMemo
      · rw [hst_r] at hstate
        have htake3 : (allStates24 clsReal).take 3 =
            [⟨"alice", stA0⟩, ⟨"alice", stA1c clsReal⟩, ⟨"alice", stA2c clsReal⟩] := rfl
        rw [htake3] at hstate
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
        rcases hstate with rfl | rfl | rfl
        · exact safeMemo2_alice_init_state_local hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            hspqr0 hh.stA0_cks.safeMemo
        · exact safeMemo2_alice_init_state_local hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            hs0.spqr_sm hs0.cks_next.safeMemo
        · exact safeMemo2_alice_init_state_local hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
            hs1.spqr_sm hs1.cks_next.safeMemo
      · rw [htr_eq, hsec_sum] at hsec
        exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemo_real hh t hsec)
      · have hpt' : t ∈ [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32] := by
          rw [← hpts_eq]; exact hpt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt'
        rcases hpt' with rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
            (by rw [hpinned.send_pt 0 (by decide)]; exact sendPtBytes_len_lt8 (by decide)))
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt1_mem
            (by rw [hpinned.send_pt 1 (by decide)]; exact sendPtBytes_len_lt8 (by decide)))
    · intro t ht
      rw [hrep_r, bobTrials_eq_r0_real hfit0, htr_eq, hsalts_r0] at ht
      have hbt3 := bobTrials_at_3_or_nil_local clsReal (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3)) p0 hpk0
      have ht_full : t ∈ [o1.ek, o1.ct, cleanSendMsg clsReal 1] ++
          ([bobCtx3Local clsReal p0]).flatMap (trialTerms (honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3)) msg1) := by
        rcases hbt3 with hbt' | hbt' <;> rw [hbt'] at ht
        · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
        · exact ht
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.flatMap_cons, List.flatMap_nil] at ht_full
      rcases ht_full with (rfl | rfl | rfl) | htrial
      · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hs1.wmac.safeMemo
      · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hfit0.1.2.2
          (salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3)) (ctx := bobCtx3Local clsReal p0)
          (nSalts := 3) (seed_id := 124) (pIk_id := 30) (mIk_id := 31) (wire_id := 133)
          (by decide) ?_ ?_ hs1.ct.safeMemo hh.ik0s hh.ik1s hs1.wire ?_ t htrial)
        · intro salt hsalt
          rw [hsalts_sum] at hsalt
          have hs3 : (allSalts13 clsReal).take 3 =
              [DY.Spqr.zeroKey, pqKey0 clsReal, pqKey1 clsReal] := rfl
          rw [hs3] at hsalt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl | rfl
          · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
          · exact ⟨100, by decide, hs0.pqKey⟩
          · exact ⟨120, by decide, hs1.pqKey⟩
        · intro u hu
          dsimp only [bobCtx3Local] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hh.rk_init.safeMemo
          · exact hh.ck_init.safeMemo
          · exact hh.pqr.safeMemo
          · exact hh.stA0_cks.safeMemo
          · exact hs1.cks_next.safeMemo
          · exact hs0.seed.safeMemo
        · intro seed hseed
          dsimp only [bobCtx3Local] at hseed; cases hseed; exact hs1.seed
  · change DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp
        (realOpaqueSem interp) (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN)
        (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg1)
        (bobTrialsKeygen keygenSetup trN pKg (shiftPreKeyRep 22 12 x0) (shiftTRSignalMsg 22 12 msg1)) at hMacKg
    dsimp only [trN, x0] at hMacKg
    rw [hbt] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hCompatClean hr hm_dh.1 hm_s.1 hm_dh.2.1 hm_s.2.1
      hsalts_ok hctxs_ok (fun h => hNoBob0 (Or.inr (Or.inr h))) hMacKg

private theorem stateMetas_chains_pk_ai_chk :
    stateMetas.all (fun m =>
      m.chains.all (fun cm => decide (cm.pk_id < dagSize) && (dagOp cm.pk_id).isAI)) = true := by
  decide +kernel

private theorem exist_chains_idx_or_ne_chk :
    whisperOrReplayIndices.all (fun k =>
      let j := if k = 24 then 0 else (k - 5) / 2 + 2
      (List.range k).all (fun i =>
        (stateMetas.getD i meta0).chains.all (fun cm =>
          decide (cm.pk_id ≠ (getSendRow j).pk_id) || decide ((0 : UInt32) < cm.index)))) = true := by
  decide

private theorem alice_chains_ts_ne_24_chk :
    stateMetas.all (fun m => m.isBob || m.chains.all (fun cm => decide (cm.ts ≠ 24))) = true := by
  decide

private theorem pk69_only_at_24_chk :
    whisperOrReplayIndices.all (fun k =>
      decide ((getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).pk_id ≠ 69) ||
        decide (k = 24)) = true := by
  decide

private theorem sendRows_pk_lt_chk :
    (List.range 12).all (fun j => decide ((getSendRow j).pk_id < dagSize)) = true := by
  decide

private theorem pk69_ai_chk : 69 < dagSize ∧ (dagOp 69).isAI = true :=
  ⟨by decide, by decide +kernel⟩

private theorem skip24_seedTuple_mem_chk : (13, 104, 30, 31, 113) ∈ allSeedTuples := by
  decide

private theorem all_new_chains_ok_chk :
    whisperOrReplayIndices.all (fun k =>
      (List.range k).all (fun i => newChainCheck k i)) = true := by
  decide +kernel

private theorem getD_mem_of_lt_chk {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, i + 1, d, hi =>
    List.mem_cons_of_mem _ (getD_mem_of_lt_chk xs i d (Nat.lt_of_succ_lt_succ hi))

private theorem exists_idx_of_mem_chk {α : Type} {x : α} {l : List α} (d : α) (hx : x ∈ l) :
    ∃ i < l.length, l.getD i d = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, hget⟩ := ih hrest
      exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩

private theorem forall₂_mem_right_chk {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private theorem consumeMessageKey_zero_of_pos_chk {c : RecvChain} (h : (0 : UInt32) < c.index) :
    consumeMessageKey c 0 = none := by
  unfold consumeMessageKey; simp only [h, ↓reduceIte]

private theorem consumeMessageKey_zero_zero_chk {c : RecvChain} (h0 : c.index = 0) :
    consumeMessageKey c 0 =
      some ((kdfCk c.chainKey).2, { c with chainKey := (kdfCk c.chainKey).1, index := 1 }) := by
  unfold consumeMessageKey; rw [h0]
  have h1 : ¬ ((0 : UInt32) < 0) := by decide
  have h3 : ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) := by decide
  simp only [h1, h3, ↓reduceIte, Nat.sub_self]; rfl

private theorem skippedSeeds_zero_zero_chk {c : RecvChain} (h0 : c.index = 0) :
    skippedSeeds c 0 = [] := by
  unfold skippedSeeds; rw [h0]; rfl

private theorem termAtReal_pk69_chk {k : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    (hk : k ∈ whisperOrReplayIndices)
    (wb : WhisperPrefixBundleReal k interp S g vis) :
    TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) (dhPk dhsA) 69 := by
  have hk_pos : 0 < k := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have htk_len : (stateMetas.take k).length = k := by
    rw [List.length_take, show stateMetas.length = 24 from rfl]; have := wb.hk_le; omega
  have sw0 := wb.hstates.2.2.2 0 (by omega)
  have hm0 : (stateMetas.take k).getD 0 meta0 = meta0 := by cases k with | zero => omega | succ _ => rfl
  rw [hm0] at sw0
  have hdhsA_eq : dhsA = rnd meta0.dhs_ts 32 := rfl
  rw [hdhsA_eq, ← sw0.hdhs_eq]; exact sw0.t_pk

theorem not_recvCollisionOnKeygen_clean {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup} {k : Nat}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup
      (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB))
      (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup)
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup) clsReal))
    (hClean : ∀ s ∈ ssClean clsReal cleanSpqrIdxs k, IsCleanShiftStep s)
    (hNetSafe : StepsNetSafe (ssClean clsReal cleanSpqrIdxs k))
    (hk : k ∈ whisperOrReplayIndices) :
    let rC := compRecordsReal (patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)) setup
    ¬ RecvCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean rC clsReal))
      (runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      ((visClean rC clsReal k).map (shiftVisEntry 22 12))
      (honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      (shiftTerm 22 12 (cleanRecvTerm rC clsReal cleanSpqrIdxs k)) := by
  dsimp only
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  let rC := compRecordsReal interp' setup
  let S0 := bridgeSem interp keygenSetup
  let g := gClean rC clsReal
  let tr0 := runTrace rC (ssClean clsReal cleanSpqrIdxs k)
  let trN := runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12))
  let vis0 := visClean rC clsReal k
  let salts0 := honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs k)
  let t0 := cleanRecvTerm rC clsReal cleanSpqrIdxs k
  have hk24 : k ≤ 24 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hSpqrMatch := realSpqrMatch_bridgeSem interp keygenSetup
  have hex0 := explains_ssClean_real hfit0 hSpqrMatch hCompatClean hk24
  obtain ⟨hr, hts, hsalts_eq, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNetSafe hex0
  have hL0 : baseLen setup.withOpk = 22 := rfl
  have hD0 : extraDelta setup.withOpk = 12 := rfl
  obtain ⟨msg0, ht0_ok, hp0, hmac_ok, hOkNew, hctxs_ok⟩ :=
    cleanRecvTerm_whisper_shift_props (S := S0) (g := g) hfit0 hk
  obtain ⟨hOkSends, hOkPts⟩ := visClean_sends_and_pts_shiftOk hfit0 hk24
  have hNoRecv0 := not_recvCollisionOn_clean_real hfit0 hSpqrMatch hk hCompatClean
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 22 12 hp0 hmac_ok
  have hmsg_dh := dhNormalized_parseTrSignalMsg ht0_ok.1 hp0
  have hmsg_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_ok.2.2.1
  have htr := whisperTrialsKeygen_eq_map_shift hc hcompat hCompatClean hr hts
    hmsg_dh.2.2.1 hmsg_s.2.2.1
  rw [hL0] at hts
  rw [hL0, hD0] at hr hsalts_eq htr
  have hnew_eq :
      shiftTerm 22 12 t0 ::
        (whisperTrialsKeygen interp keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 22 12 g)
          trN (shiftTRSignalMsg 22 12 msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg0)) =
      (t0 :: (whisperTrials interp' rC S0 g tr0 msg0).flatMap (trialTerms salts0 msg0)).map
        (shiftTerm 22 12) := by
    dsimp only [g, trN, tr0, rC, interp']
    rw [htr, List.flatMap_map, List.map_cons, List.map_flatMap]
    refine congrArg (List.cons _) (List.flatMap_congr fun ctx0 hctx0 => ?_)
    exact trialTermsKg_eq_map_shift 22 12 (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hmsg_dh.2.2.2.1
  rw [hsalts_eq]
  unfold RecvCollisionOnKeygen
  rw [hpN]
  unfold RecvCollisionOn at hNoRecv0
  rw [hp0] at hNoRecv0
  rintro (hMemoKg | hMacKg)
  · change MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry 22 12))
        (shiftTerm 22 12 t0 ::
          (whisperTrialsKeygen interp keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 22 12 g)
            trN (shiftTRSignalMsg 22 12 msg0)).flatMap
            (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg0))) [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    have hpinned := gClean_pinned_real hfit0 hCompatClean
    have wb := prefix_safe_at_whisper_real hfit0 hSpqrMatch hk hCompatClean
    obtain ⟨sSt, hrecv_eq, _, hsSt_dhs, hsSt_ns, hout⟩ := wb.sender
    set j := if k = 24 then 0 else (k - 5) / 2 + 2
    set tr := runTrace r0 (ssClean clsReal cleanSpqrIdxs k)
    set salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k)
    set msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    have htr_eq : runTrace rC (ssClean clsReal cleanSpqrIdxs k) = tr := runTrace_eq_r0_real hfit0 _
    have hsalts_r0 : honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs k) = salts := honestSaltsOf_eq_r0_real hfit0 _
    have ht0_eq : cleanRecvTerm rC clsReal cleanSpqrIdxs k = cleanRecvTerm r0 clsReal cleanSpqrIdxs k :=
      cleanRecvTerm_eq_r0_real hfit0 _ _ _
    have hmsg_eq : msg0 = msg := by
      have hp0' := hp0
      rw [ht0_eq, hrecv_eq] at hp0'
      unfold Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace.sendMsgOf at hp0'
      rw [parse_encMsg] at hp0'
      injection hp0' with hm; exact hm.symm
    have hst_r : storedStates rC tr0 = (allStates24 clsReal).take k := by
      unfold storedStates; dsimp only [tr0]; rw [htr_eq, setupTrace_eq_r0_real hfit0]
      exact (summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).1
    have hpref_eq : prefixTerms rC tr0 vis0 = prefixTerms r0 tr vis0 := by
      unfold prefixTerms principalTerms storedStates; dsimp only [tr0]
      rw [htr_eq, setupTrace_eq_r0_real hfit0]
    refine not_memoCollisionOnKeygen_evicted hc hcompat hCompatClean hpref0 hprefN hr
      (noPostPqSt_ssClean_whisper hfit0 hk) hfit0.1.2.2 hpinned
      (fun ls hls => allStates24_anchor_ends0100 (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkNew hOkSends
      (fun ls hls => allStates24_trStateProxyRoots_shiftOk (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkPts (fun t ht => wb.hPref t (hpref_eq ▸ ht)) ?_ hMemoKg
    intro t ht
    rw [hmsg_eq] at ht
    have htr_w : whisperTrials interp' rC S0 g (runTrace rC (ssClean clsReal cleanSpqrIdxs k)) msg =
        whisperTrials interp' r0 S0 g tr msg := by
      unfold whisperTrials DY.Libsignal.Composed.Refinement.ownKeys availableStates storedStates
      rw [htr_eq, setupTrace_eq_r0_real hfit0]
    rw [ht0_eq, htr_w, hsalts_r0] at ht
    rcases List.mem_cons.mp ht with rfl | hflat
    · rw [(summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).2.2.2.2]
      exact safeMemoReal_toSafeMemo2Real hout.wmac.safeMemo
    · obtain ⟨ctx, hctx, ht_trial⟩ := List.mem_flatMap.mp hflat
      refine safeMemoReal_toSafeMemo2Real ?_
      rw [whisperTrials_eq_of_skipped] at hctx
      have hver : msg.version = messageVersion := rfl
      simp only [hver, ↓reduceIte] at hctx
      obtain ⟨st, hst_avail, hctx_st⟩ := List.mem_flatMap.mp hctx
      unfold availableStates at hst_avail
      obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_avail
      obtain ⟨i, hi_l, hls_get⟩ := exists_idx_of_mem_chk ⟨"alice", stA0⟩ hls_mem
      have htk_len : (stateMetas.take k).length = k := by
        rw [List.length_take, show stateMetas.length = 24 from rfl]; have := wb.hk_le; omega
      have hi_tk : i < (stateMetas.take k).length := wb.hstates.1 ▸ hi_l
      have hi : i < k := htk_len ▸ hi_tk
      have hi24 : i < 24 := Nat.lt_of_lt_of_le hi wb.hk_le
      have sw := wb.hstates.2.2.2 i hi_tk
      rw [hls_get, getD_take_of_lt_real k stateMetas i meta0 hi] at sw
      have hm_mem : stateMetas.getD i meta0 ∈ stateMetas :=
        getD_mem_of_lt_chk stateMetas i meta0 (by rw [show stateMetas.length = 24 from rfl]; exact hi24)
      have hrpk_lt : (getSendRow j).pk_id < dagSize :=
        of_decide_eq_true (List.all_eq_true.mp sendRows_pk_lt_chk j (List.mem_range.mpr wb.hj_lt))
      have t_mpk : TermAtReal dagSize dagOp dagBytesReal interp' S0 g (plaintextTerms vis0) msg.ratchetKey
          (getSendRow j).pk_id := by
        show TermAtReal _ _ _ _ _ _ _ (dhPk sSt.dhs) (getSendRow j).pk_id
        rw [hsSt_dhs]; exact wb.t_msg_pk
      rw [List.map_append] at hctx_st
      rcases List.mem_append.mp hctx_st with hchains | hskip_c
      · rcases List.mem_append.mp hchains with hexist | hnew
        · obtain ⟨c, hc_filt, hctx_eq⟩ := List.mem_map.mp hexist
          obtain ⟨hc_mem, hgamma_dec⟩ := List.mem_filter.mp hc_filt
          have hgamma_eq : gamma interp' S0 g c.ratchetKey = gamma interp' S0 g msg.ratchetKey :=
            of_decide_eq_true hgamma_dec
          have hc_mem0 := (congrArg DY.Libsignal.TripleRatchet.DRState.recv sw.hdr) ▸ hc_mem
          obtain ⟨cm, hcm_mem, hcr⟩ := forall₂_mem_left sw.hchains hc_mem0
          have hcm_ai_both :=
            List.all_eq_true.mp (List.all_eq_true.mp stateMetas_chains_pk_ai_chk _ hm_mem) cm hcm_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm_ai_both
          have hex_chk := List.all_eq_true.mp
            (List.all_eq_true.mp (List.all_eq_true.mp exist_chains_idx_or_ne_chk k hk)
              i (List.mem_range.mpr hi)) cm hcm_mem
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hex_chk
          rcases hex_chk with hne | hpos
          · have hbytes_eq : dagBytesReal cm.pk_id = dagBytesReal (getSendRow j).pk_id :=
              hcr.2.2.2.1.gamma_eq.symm.trans (hgamma_eq.trans t_mpk.gamma_eq)
            exact absurd (dag_no_collision_real cm.pk_id hcm_ai_both.1 (getSendRow j).pk_id hrpk_lt
              (Or.inl hcm_ai_both.2) hbytes_eq) hne
          · have hcmk : consumeMessageKey c msg.counter = none := by
              change consumeMessageKey c sSt.ns = none
              rw [hsSt_ns]; exact consumeMessageKey_zero_of_pos_chk (hcr.2.1 ▸ hpos)
            rw [hcmk] at hctx_eq; subst hctx_eq
            refine safeMemoReal_trialTerms ?_ hout.ct.safeMemo (fun _ hs => by cases hs) t ht_trial
            intro u hu; rw [List.mem_singleton] at hu; subst hu; exact hcr.2.2.2.2.safeMemo
        · set pts := plaintextTerms vis0
          set m := stateMetas.getD i meta0
          set msg_ts := (whisperMsgMeta k).1
          set msg_sk := (whisperMsgMeta k).2
          obtain ⟨c, hc_mem, hctx_eq⟩ := List.mem_map.mp hnew
          have hmsg_rk : msg.ratchetKey = dhPk (rnd msg_ts 32) := by
            change dhPk sSt.dhs = dhPk (rnd msg_ts 32); rw [hsSt_dhs]
          have hmsg_ctr : msg.counter = 0 := hsSt_ns
          rw [sw.hdr, hmsg_rk] at hc_mem
          unfold recvChainFor at hc_mem
          set ls₀ := ((allStates24
            Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend.cls0).take k).getD i
            ⟨"alice", stA0⟩
          have ⟨hfind_none, hc_def⟩ :
              findRecvChain ls₀.state.recv (dhPk (rnd msg_ts 32)) = none ∧
              c = { ratchetKey := dhPk (rnd msg_ts 32),
                    chainKey := (createChain ls₀.state.rk (dhPk (rnd msg_ts 32)) ls₀.state.dhs).2,
                    index := 0, rIdx := ls₀.state.rIdx + 2 } := by
            cases hfind : findRecvChain ls₀.state.recv (dhPk (rnd msg_ts 32)) with
            | some _ => rw [hfind] at hc_mem; cases hc_mem
            | none =>
              rw [hfind] at hc_mem; dsimp only at hc_mem
              cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder (dhPk (rnd msg_ts 32)) with
              | true => rw [hlo] at hc_mem; cases hc_mem
              | false =>
                rw [hlo] at hc_mem
                simp only [Bool.false_eq_true, ↓reduceIte] at hc_mem
                rw [List.mem_singleton] at hc_mem; exact ⟨rfl, hc_mem⟩
          have hany_false : m.chains.any (fun cm => decide (cm.ts = msg_ts)) = false := by
            rw [Bool.eq_false_iff]; intro hany
            obtain ⟨cm, hcm_mem, hts_dec⟩ := List.any_eq_true.mp hany
            have hts_eq : cm.ts = msg_ts := of_decide_eq_true hts_dec
            obtain ⟨c₀, hc₀_mem, hcr⟩ := forall₂_mem_right_chk sw.hchains hcm_mem
            have hrk_eq : c₀.ratchetKey = dhPk (rnd msg_ts 32) := hts_eq ▸ hcr.1
            unfold findRecvChain at hfind_none
            have hneq := List.find?_eq_none.mp hfind_none c₀ hc₀_mem
            rw [hrk_eq, beq_self_eq_true] at hneq; exact hneq rfl
          have hchk := List.all_eq_true.mp
            (List.all_eq_true.mp all_new_chains_ok_chk k hk) i (List.mem_range.mpr hi)
          unfold newChainCheck at hchk
          change (m.chains.any (fun cm => decide (cm.ts = msg_ts)) || _) = true at hchk
          rw [hany_false, Bool.false_or] at hchk
          rcases hlk : lookupNewChain m.rk_id m.sk_id msg_sk with
            ⟨sym, dh_id, prk_id, rk2_id, c2_id, cks_id, nck_id, seed_id⟩
          rw [hlk] at hchk; dsimp only at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨⟨⟨⟨⟨⟨⟨hdh_chk, hprk_lt, hprk_op⟩, hrk2_lt, hrk2_op⟩, hc2_lt, hc2_op⟩,
            hcks_lt, hcks_op⟩, hseed_lt, hseed_op⟩, hnck_lt, hnck_op⟩, htup_dec⟩ := hchk
          have htup := of_decide_eq_true htup_dec
          have tsk_st := sw.hdhs_eq ▸ sw.t_dhs
          have tpk_st := sw.hdhs_eq ▸ sw.t_pk
          have tdh : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts
              (DY.DiffieHellman.dh (dhPk (rnd msg_ts 32)) (rnd m.dhs_ts 32)) dh_id := by
            cases sym
            · exact termAtReal_dh_b hfit0.1.2.1 hfit0.1.2.2 hdh_chk wb.t_msg_sk wb.t_msg_pk tsk_st tpk_st
            · exact termAtReal_dh_symm_b hfit0.1.2.1 hfit0.1.2.2 hdh_chk tsk_st tpk_st wb.t_msg_sk wb.t_msg_pk
          have tb01 : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts
              (DY.Libsignal.TripleRatchet.litByte 1) 2 := termAtReal_lit_b (id := 2) (by decide +kernel)
          have tb02 : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts
              (DY.Libsignal.TripleRatchet.litByte 2) 3 := termAtReal_lit_b (id := 3) (by decide +kernel)
          have twrlbl : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts
              (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") 10 :=
            termAtReal_strLit (by decide) (by decide +kernel)
          have twri1 := termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01
          have twri2 := termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02
          have tprk := termAtReal_kdf_b hfit0.1.2.2 (Bool.and_eq_true_iff.mpr ⟨hprk_lt, hprk_op⟩) sw.t_rk tdh
          have trk2 := termAtReal_kdf_b hfit0.1.2.2 (Bool.and_eq_true_iff.mpr ⟨hrk2_lt, hrk2_op⟩) tprk twri1
          have tc2 := termAtReal_concat_b (Bool.and_eq_true_iff.mpr ⟨hc2_lt, hc2_op⟩) trk2 twri2
          have tcks := termAtReal_kdf_b hfit0.1.2.2 (Bool.and_eq_true_iff.mpr ⟨hcks_lt, hcks_op⟩) tprk tc2
          have t_cck : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts c.chainKey cks_id := by
            rw [hc_def]; dsimp only
            rw [sw.hdhs_eq, createChain_dhPk _ (rnd msg_ts 32) (rnd m.dhs_ts 32)]
            exact tcks
          have t_seed := termAtReal_kdf_b hfit0.1.2.2 (Bool.and_eq_true_iff.mpr ⟨hseed_lt, hseed_op⟩) t_cck tb01
          have t_nck := termAtReal_kdf_b hfit0.1.2.2 (Bool.and_eq_true_iff.mpr ⟨hnck_lt, hnck_op⟩) t_cck tb02
          have hc_idx : c.index = 0 := by rw [hc_def]
          rw [hmsg_ctr, consumeMessageKey_zero_zero_chk hc_idx, skippedSeeds_zero_zero_chk hc_idx] at hctx_eq
          dsimp only at hctx_eq; subst hctx_eq
          have tpIk : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts ls.state.peerIk
              (if m.isBob then 30 else 31) := by rw [congrArg (·.peerIk) sw.hdr]; exact sw.t_peerIk
          have tmIk : TermAtReal dagSize dagOp dagBytesReal interp' S0 g pts ls.state.myIk
              (if m.isBob then 31 else 30) := by rw [congrArg (·.myIk) sw.hdr]; exact sw.t_myIk
          refine safeMemoReal_of_seedTrialOk hfit0.1.2.2 htup wb.hsalts ?_ hout.ct.safeMemo
            tpIk tmIk hout.wire ?_ t ht_trial
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact t_cck.safeMemo
            · rcases List.mem_cons.mp hu' with rfl | hnil
              · exact t_nck.safeMemo
              · cases hnil
          · intro _ hseed; cases hseed; exact t_seed
      · change ctx ∈ (skippedStoredEvents tr).filterMap _ at hskip_c
        rw [wb.hskip] at hskip_c
        obtain ⟨entry, hentry, hsome⟩ := List.mem_filterMap.mp hskip_c
        rw [List.mem_singleton] at hentry; subst hentry
        unfold bobSkipEntry at hsome; dsimp only at hsome
        split at hsome
        · next hcond =>
          obtain ⟨hfind_some, hgamma69, _⟩ := hcond
          injection hsome with hctx_sk
          have t_pk69 := termAtReal_pk69_chk hk wb
          have hbytes69 : dagBytesReal 69 = dagBytesReal (getSendRow j).pk_id :=
            t_pk69.gamma_eq.symm.trans (hgamma69.trans t_mpk.gamma_eq)
          have hid69 : 69 = (getSendRow j).pk_id :=
            dag_no_collision_real 69 pk69_ai_chk.1 (getSendRow j).pk_id hrpk_lt
              (Or.inl pk69_ai_chk.2) hbytes69
          have hk24_or := List.all_eq_true.mp pk69_only_at_24_chk k hk
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hk24_or
          have hk24' : k = 24 := hk24_or.resolve_left (not_not.mpr hid69.symm)
          unfold findRecvChain at hfind_some
          obtain ⟨c, hfind_eq⟩ := Option.isSome_iff_exists.mp hfind_some
          have hc_mem0 := (congrArg DY.Libsignal.TripleRatchet.DRState.recv sw.hdr) ▸ List.mem_of_find?_eq_some hfind_eq
          have hc_pk : c.ratchetKey = dhPk dhsA :=
            beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == dhPk dhsA) hfind_eq)
          obtain ⟨cm, hcm_mem, hcr⟩ := forall₂_mem_left sw.hchains hc_mem0
          have halice_chk := List.all_eq_true.mp alice_chains_ts_ne_24_chk _ hm_mem
          simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at halice_chk
          have hbob : (stateMetas.getD i meta0).isBob = true := by
            rcases halice_chk with hb | hts_ne
            · exact hb
            · exact absurd (hcr.1.symm.trans hc_pk) (dhPk_rnd_ne (hts_ne cm hcm_mem))
          have tp : TermAtReal dagSize dagOp dagBytesReal interp' S0 g (plaintextTerms vis0) ls.state.peerIk 30 := by
            rw [congrArg (·.peerIk) sw.hdr]; have tp0 := sw.t_peerIk; rw [hbob] at tp0; exact tp0
          have tm : TermAtReal dagSize dagOp dagBytesReal interp' S0 g (plaintextTerms vis0) ls.state.myIk 31 := by
            rw [congrArg (·.myIk) sw.hdr]; have tm0 := sw.t_myIk; rw [hbob] at tm0; exact tm0
          have hj0 : j = 0 := by simp [j, hk24']
          have hwid : (getSendRow j).wire_id = 113 := by rw [hj0]; rfl
          subst hctx_sk
          refine safeMemoReal_of_seedTrialOk hfit0.1.2.2
            (salts := salts) (msg := msg)
            (nSalts := 13) (seed_id := 104) (pIk_id := 30) (mIk_id := 31) (wire_id := 113)
            skip24_seedTuple_mem_chk ?_ (fun _ hu => by cases hu) hout.ct.safeMemo tp tm
            (hwid ▸ hout.wire) ?_ t ht_trial
          · intro salt hsalt
            obtain ⟨s_id, hs_mem, ht_s⟩ := wb.hsalts salt hsalt
            rw [show (if k = 24 then 13 else (k - 5) / 2 + 4) = 13 by simp [hk24']] at hs_mem
            exact ⟨s_id, hs_mem, ht_s⟩
          · intro seed hseed; dsimp only at hseed; cases hseed; exact wb.t_seedB0
        · nomatch hsome
  · rw [htr] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hCompatClean hr hmsg_dh.1 hmsg_s.1
      hmsg_dh.2.1 hmsg_s.2.1 hsalts_ok hctxs_ok (fun h => hNoRecv0 (Or.inr h)) hMacKg

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesMemoCol
