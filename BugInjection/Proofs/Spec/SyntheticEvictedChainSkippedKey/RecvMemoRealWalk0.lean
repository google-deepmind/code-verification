/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe

/-!
# Real-Primitive Handshake, Send-Step, and `SafeMemo2Real` DAG Walk

Provides boolean `TermAtReal` builders, proves `CleanGhostPinnedReal` directly on `gClean r clsReal`
(eliminating outer `Explains` peeling under `RealSpqrMatch S`), establishes `HandshakeAtReal`,
`pqSecrets_safeMemo_real`, and `send_step_at_real`, and lifts `SafeMemoReal` to `SafeMemo2Real`
for serialized `TRState` snapshots (`safeMemo2_trState_of_dr_real`) and `¬ MemoCollisionOn`
(`not_memoCollisionOn_of_safeMemo2_real`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemEncap kemPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (PQXDHState discontinuity pqxdhIkm pqxdhKdf pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain hmac kdfCk kdfRk lit litByte
   messageVersion parseTrSignalMsg trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup TrialCtx
   VisEntry assumedInjective gamma gamma' litOf plaintextTerms prefixTerms randTerm secretBytes
   setupPublic setupRandomsAt trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape fillFresh hexBytes)
open Symbolic.BugInjection.Proofs.Common443.Census443Memo (MemoOK bytes_rec_gAll)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy (setupPublic_6)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma'_concat gamma_concat)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encMsg encSig parse_encMsg rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (dhsA ikA ikB keys1 o1 pqskB spkB stA0)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux (pqSecretsList)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq alice_utf8_sizes bob_utf8_sizes bool_serialize_singleton concatPrefixes_append_eq
   concatPrefixes_cons concatPrefixes_nil serialize_local_pqxdh_eq_bridge slowNat_serialize_succ
   slowNat_serialize_zero slowString_serialize_eq uint32_serialize_singleton)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev hexBytes_ofList hexDigit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0 w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagBytes dagOp dagSize honestSaltIds wmkInfo1Id wmkInfo2Id wmkInfo3Id)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
  (dag_no_collision_real dag_nodes_ok_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (r_alice_eq_real r_bob_eq_real r_withOpk_eq_real setupPublic_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
  (SafeMemoReal TermAtReal randTerm_eq_dagShape_real safeMemoReal_kemPk safeMemoReal_lit_short
   safeMemoReal_spqrSend safeMemoReal_trialTerms termAtReal_computeMac termAtReal_concat
   termAtReal_dh termAtReal_dhPk termAtReal_dh_symm termAtReal_kdf termAtReal_kemEncap
   termAtReal_lit termAtReal_of_opaque termAtReal_rand termAtReal_symEncPt termAtReal_trMsgKeys
   termAtReal_trWire)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrialsData0 (TrialRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (allSeedTuples all_seed_entries_ok isConcatOp isKdfOp isLitOp isTrunc8Op seedEntryOk
   trialRowMatches)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (aliceBobAddrBytes recvDhsTs recvSkId sendC64Id sendPtBytes sendPtBytes_len_lt8 sendPtTs
   sendWmacId serializeAddresses_alice_bob_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv
  (ev1_preKeySend_facts ev2_preKeySend_facts ev_recv_facts ev_whisperSend_facts)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (cleanSendMsg hrConfig pqKeyOf pqMsgOf sendMsgOf sendStOf stA1c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (agree_dhPk checkDhRand createChain_dhPk isDhOp isDhPkOp isKemEncapOp isKemSSOp isRandOp
   isSymEncPtOp isTrWireOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend
  (all_send_rows_ok getSendRow sendRowOk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe (endsWith0100)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
  (gClean gClean_addr_m1 gClean_addr_m2 gClean_addr_whisper gClean_sigma_22 gClean_sigma_23
   gClean_sigma_24 gClean_sigma_31 gClean_sigma_32 gClean_sigma_38 gClean_sigma_39 gClean_sigma_45
   gClean_sigma_lt22 gClean_sigma_whisper_coins gClean_sigma_whisper_dhs gClean_sigma_whisper_pt)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse (ev0_coins_facts)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (authKeyReal clsReal gamma_sendStep_spqr_real sendCoinsReal sendSpqrStateBytes
   spqrSendStateHybrid spqrSend_shapes_real)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Boolean `TermAtReal` Builders and Trial Combinators -/

private theorem kdf_of_isKdfOp {op : DagOp} {a b : Nat} (h : isKdfOp op a b = true) :
    op = .kdf a b := by
  cases op <;> simp [isKdfOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl

private theorem concat_of_isConcatOp {op : DagOp} {l r : Nat} (h : isConcatOp op l r = true) :
    op = .concat l r := by
  cases op <;> simp [isConcatOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl

private theorem trunc8_of_isTrunc8Op {op : DagOp} {a : Nat} (h : isTrunc8Op op a = true) :
    op = .trunc8 a := by
  cases op <;> simp [isTrunc8Op] at h; subst h; rfl

private theorem lit_of_isLitOp {op : DagOp} {v : HwBytes} (h : isLitOp op v = true) :
    op = .lit v := by
  cases op <;> simp [isLitOp] at h; subst h; rfl

theorem termAtReal_lit_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {ba : ByteArray} {id : Nat}
    (hok : (decide (id < dagSize) &&
      isLitOp (dagOp id) (DY.Libsignal.Composed.Refinement.ofByteArray ba)) = true) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (DY.Literal.literalToBytes ba) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_lit dag_nodes_ok_real hok.1 (lit_of_isLitOp hok.2)

theorem termAtReal_strLit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {s : String} {id : Nat} (hid : id < dagSize)
    (hop : isLitOp (dagOp id)
      (DY.Libsignal.Composed.Refinement.ofByteArray s.toList.utf8Encode) = true) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit s) id := by
  have hs : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  exact termAtReal_lit dag_nodes_ok_real hid (by rw [hs]; exact lit_of_isLitOp hop)

theorem termAtReal_rand_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {ts len id : Nat} (hsig : g.σ ts len = dagBytesReal id)
    (hok : (decide (id < dagSize) && isRandOp (dagOp id) ts len) = true) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts len) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  cases h : dagOp id <;> simp [isRandOp, h] at hop
  obtain ⟨rfl, rfl⟩ := hop
  exact termAtReal_rand dag_nodes_ok_real hid h hsig

theorem termAtReal_concat_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} {a b : Bytes} {la rb id : Nat}
    (hok : (decide (id < dagSize) && isConcatOp (dagOp id) la rb) = true)
    (ha : TermAtReal dagSize dagOp dagBytesReal interp S g pts a la)
    (hb : TermAtReal dagSize dagOp dagBytesReal interp S g pts b rb) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (DY.Concat.concat a b) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_concat dag_nodes_ok_real hok.1 (concat_of_isConcatOp hok.2) ha hb

theorem termAtReal_dhPk_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} (hReal : RealPrimsMatch interp) {sk : Bytes} {s id : Nat}
    (hok : (decide (id < dagSize) && isDhPkOp (dagOp id) s) = true)
    (hs : TermAtReal dagSize dagOp dagBytesReal interp S g pts sk s) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk sk) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hid, hop⟩ := hok
  cases h : dagOp id <;> simp [isDhPkOp, h] at hop
  subst hop
  exact termAtReal_dhPk hReal dag_nodes_ok_real hid h hs

private theorem unpack_checkDhRand_local {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true) :
    id < dagSize ∧ s1 < dagSize ∧ s2 < dagSize ∧
    dagOp id = .dh pk1 s2 ∧ dagOp pk1 = .dhPk s1 ∧ dagOp pk2 = .dhPk s2 ∧
    dagOp s1 = .rand ts1 32 ∧ dagOp s2 = .rand ts2 32 := by
  unfold checkDhRand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hid, hs1⟩, hs2⟩, hd⟩, hpk1⟩, hpk2⟩, hr1⟩, hr2⟩ := hok
  have hd' : dagOp id = .dh pk1 s2 := by
    cases h : dagOp id <;> simp [isDhOp, h] at hd; obtain ⟨rfl, rfl⟩ := hd; rfl
  have hpk1' : dagOp pk1 = .dhPk s1 := by
    cases h : dagOp pk1 <;> simp [isDhPkOp, h] at hpk1; subst hpk1; rfl
  have hpk2' : dagOp pk2 = .dhPk s2 := by
    cases h : dagOp pk2 <;> simp [isDhPkOp, h] at hpk2; subst hpk2; rfl
  have hr1' : dagOp s1 = .rand ts1 32 := by
    cases h : dagOp s1 <;> simp [isRandOp, h] at hr1; obtain ⟨rfl, rfl⟩ := hr1; rfl
  have hr2' : dagOp s2 = .rand ts2 32 := by
    cases h : dagOp s2 <;> simp [isRandOp, h] at hr2; obtain ⟨rfl, rfl⟩ := hr2; rfl
  exact ⟨hid, hs1, hs2, hd', hpk1', hpk2', hr1', hr2'⟩

theorem termAtReal_dh_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts1 32) s1)
    (hp1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts1 32)) pk1)
    (hs2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts2 32) s2)
    (hp2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_local hok
  exact termAtReal_dh hc hReal dag_nodes_ok_real hid hd hpk1 hpk2
    (randTerm_eq_dagShape_real dag_nodes_ok_real hs1_lt hr1)
    (randTerm_eq_dagShape_real dag_nodes_ok_real hs2_lt hr2)
    hs1 hp1 hs2 hp2

theorem termAtReal_dh_symm_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {s1 pk1 s2 pk2 id ts1 ts2 : Nat}
    (hok : checkDhRand s1 pk1 s2 pk2 id ts1 ts2 = true)
    (hs1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts1 32) s1)
    (hp1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts1 32)) pk1)
    (hs2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd ts2 32) s2)
    (hp2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.DiffieHellman.dh (dhPk (rnd ts2 32)) (rnd ts1 32)) id := by
  obtain ⟨hid, hs1_lt, hs2_lt, hd, hpk1, hpk2, hr1, hr2⟩ := unpack_checkDhRand_local hok
  exact termAtReal_dh_symm hc hReal dag_nodes_ok_real hid hd hpk1 hpk2
    (randTerm_eq_dagShape_real dag_nodes_ok_real hs1_lt hr1)
    (randTerm_eq_dagShape_real dag_nodes_ok_real hs2_lt hr2)
    hs1 hp1 hs2 hp2

theorem termAtReal_kdf_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List Bytes} (hReal : RealPrimsMatch interp) {salt ikm : Bytes} {s i id : Nat}
    (hok : (decide (id < dagSize) && isKdfOp (dagOp id) s i) = true)
    (hs : TermAtReal dagSize dagOp dagBytesReal interp S g pts salt s)
    (hi : TermAtReal dagSize dagOp dagBytesReal interp S g pts ikm i) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (DY.KdfExtract.kdfExtract salt ikm) id := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact termAtReal_kdf hReal dag_nodes_ok_real hok.1 (kdf_of_isKdfOp hok.2) hs hi

theorem termAtReal_kemEncap_b {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {pk e : Bytes} {p_id e_id id1 id2 : Nat}
    (hok : (decide (id1 < dagSize) && isKemEncapOp (dagOp id1) p_id e_id &&
            decide (id2 < dagSize) && isKemSSOp (dagOp id2) p_id e_id) = true)
    (hp : TermAtReal dagSize dagOp dagBytesReal interp S g pts pk p_id)
    (he : TermAtReal dagSize dagOp dagBytesReal interp S g pts e e_id) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (kemEncap pk e).1 id1 ∧
      TermAtReal dagSize dagOp dagBytesReal interp S g pts (kemEncap pk e).2 id2 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hid1, hop1⟩, hid2⟩, hop2⟩ := hok
  have hop1' : dagOp id1 = .kemEncap p_id e_id := by
    cases h : dagOp id1 <;> simp [isKemEncapOp, h] at hop1; obtain ⟨rfl, rfl⟩ := hop1; rfl
  have hop2' : dagOp id2 = .kemSS p_id e_id := by
    cases h : dagOp id2 <;> simp [isKemSSOp, h] at hop2; obtain ⟨rfl, rfl⟩ := hop2; rfl
  exact termAtReal_kemEncap hReal dag_nodes_ok_real hid1 hop1' hid2 hop2' hp he

theorem wmkInfo_termAt_real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1)) wmkInfo1Id ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)) wmkInfo2Id ∧
    TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)) wmkInfo3Id := by
  have hl : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "WhisperMessageKeys") 11 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have hb1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  have hb2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 2) 3 :=
    termAtReal_lit_b (by decide +kernel)
  have hb3 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 3) 4 :=
    termAtReal_lit_b (by decide +kernel)
  exact ⟨termAtReal_concat_b (by decide +kernel) hl hb1,
         termAtReal_concat_b (by decide +kernel) hl hb2,
         termAtReal_concat_b (by decide +kernel) hl hb3⟩

theorem safeMemoReal_of_trialRowMatches {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {salt seed pIk mIk wire : Bytes} {salt_id seed_id pIk_id mIk_id wire_id : Nat}
    {row : TrialRow}
    (hrow : trialRowMatches salt_id seed_id pIk_id mIk_id wire_id row = true)
    (hsalt : TermAtReal dagSize dagOp dagBytesReal interp S g pts salt salt_id)
    (hseed : TermAtReal dagSize dagOp dagBytesReal interp S g pts seed seed_id)
    (hpIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts pIk pIk_id)
    (hmIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts mIk mIk_id)
    (hwire : TermAtReal dagSize dagOp dagBytesReal interp S g pts wire wire_id) :
    SafeMemoReal dagSize dagOp dagBytesReal interp S g pts (trMsgKeys salt seed).cipherKey ∧
    SafeMemoReal dagSize dagOp dagBytesReal interp S g pts (trMsgKeys salt seed).macKey ∧
    SafeMemoReal dagSize dagOp dagBytesReal interp S g pts (trMsgKeys salt seed).iv ∧
    SafeMemoReal dagSize dagOp dagBytesReal interp S g pts
      (computeMac (trMsgKeys salt seed).macKey pIk mIk wire) := by
  unfold trialRowMatches at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩,
    hprk_lt⟩, hprk_op⟩, hck_lt⟩, hck_op⟩, hc2_lt⟩, hc2_op⟩, hmk_lt⟩, hmk_op⟩,
    hc3_lt⟩, hc3_op⟩, hiv_lt⟩, hiv_op⟩, hmiR_lt⟩, hmiR_op⟩, hmi_lt⟩, hmi_op⟩,
    hfmac_lt⟩, hfmac_op⟩, hmac_lt⟩, hmac_op⟩ := hrow
  obtain ⟨hi1, hi2, hi3⟩ := wmkInfo_termAt_real interp S g pts
  obtain ⟨tck, tmk, tiv⟩ := termAtReal_trMsgKeys hReal dag_nodes_ok_real hi1 hi2 hi3
    ⟨hprk_lt, kdf_of_isKdfOp hprk_op⟩ ⟨hck_lt, kdf_of_isKdfOp hck_op⟩
    ⟨hc2_lt, concat_of_isConcatOp hc2_op⟩ ⟨hmk_lt, kdf_of_isKdfOp hmk_op⟩
    ⟨hc3_lt, concat_of_isConcatOp hc3_op⟩ ⟨hiv_lt, kdf_of_isKdfOp hiv_op⟩ hsalt hseed
  have tmac := termAtReal_computeMac hReal dag_nodes_ok_real
    ⟨hmiR_lt, concat_of_isConcatOp hmiR_op⟩ ⟨hmi_lt, concat_of_isConcatOp hmi_op⟩
    ⟨hfmac_lt, kdf_of_isKdfOp hfmac_op⟩ ⟨hmac_lt, trunc8_of_isTrunc8Op hmac_op⟩
    tmk hpIk hmIk hwire
  exact ⟨tck.safeMemo, tmk.safeMemo, tiv.safeMemo, tmac.safeMemo⟩

theorem safeMemoReal_of_seedTrialOk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hReal : RealPrimsMatch interp)
    {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    {nSalts seed_id pIk_id mIk_id wire_id : Nat}
    (htup : (nSalts, seed_id, pIk_id, mIk_id, wire_id) ∈ allSeedTuples)
    (hsalts : ∀ salt ∈ salts, ∃ s_id ∈ honestSaltIds.take nSalts,
      TermAtReal dagSize dagOp dagBytesReal interp S g pts salt s_id)
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal dagSize dagOp dagBytesReal interp S g pts t)
    (hct : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts msg.ciphertext)
    (hpIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts ctx.peerIk pIk_id)
    (hmIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts ctx.myIk mIk_id)
    (hwire : TermAtReal dagSize dagOp dagBytesReal interp S g pts msg.wire wire_id)
    (hseed : ∀ seed, ctx.seed? = some seed →
      TermAtReal dagSize dagOp dagBytesReal interp S g pts seed seed_id) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal dagSize dagOp dagBytesReal interp S g pts t := by
  unfold allSeedTuples at htup
  obtain ⟨⟨n', sd', p', m', w', ris⟩, hent, heq⟩ := List.mem_map.mp htup
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hok := all_seed_entries_ok _ hent
  unfold seedEntryOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hmap, hall⟩ := hok
  refine safeMemoReal_trialTerms hextra hct (fun seed hs salt hsalt_mem => ?_)
  obtain ⟨s_id, hs_mem, tsalt⟩ := hsalts salt hsalt_mem
  rw [← hmap] at hs_mem
  obtain ⟨ri, hri_mem, rfl⟩ := List.mem_map.mp hs_mem
  have hrow := List.all_eq_true.mp hall ri hri_mem
  exact safeMemoReal_of_trialRowMatches hReal hrow tsalt (hseed seed hs) hpIk hmIk hwire

/-! ## 2. Direct Pinning of `gClean r clsReal` -/

/-- Setup and Call 0 randomness and Kyber public-key equations on `(interp, S, g)`. -/
structure SetupAndCall0PinnedReal (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) : Prop where
  sig0  : g.σ 0 32 = dagBytesReal 21
  sig5  : g.σ 5 32 = dagBytesReal 22
  sig10 : g.σ 10 32 = dagBytesReal 23
  sig16 : g.σ 16 64 = dagBytesReal 25
  sig22 : g.σ 22 32 = dagBytesReal 65
  sig23 : g.σ 23 32 = dagBytesReal 66
  sig24 : g.σ 24 32 = dagBytesReal 67
  pqpk  : gamma interp S g (kemPk pqskB) = dagBytesReal 71

/-- Full randomness and address equations of `gClean r clsReal` across all 24 clean calls. -/
structure CleanGhostPinnedReal (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) : Prop where
  base : SetupAndCall0PinnedReal interp S g
  send_pt : ∀ j < 12, g.σ (sendPtTs j) 32 = sendPtBytes j
  send_c64 : ∀ j < 12, g.σ (sendPtTs j + 1) 64 = dagBytesReal (sendC64Id j)
  send_addr : ∀ j < 12, ∀ pm, parseTrSignalMsg (cleanSendMsg clsReal j) = some pm →
    g.addr pm.wire = (if j < 2 then aliceBobAddrBytes else [])
  recv_dhs : ∀ m < 11, g.σ (recvDhsTs m) 32 = dagBytesReal (recvSkId m)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def ev0CoinsCharsLocal : List Char := nfe_chars_of_hex (ev 0).coins
private def ev0CoinsFastLocal : HwBytes := hexBytes.go hexDigit ev0CoinsCharsLocal

private theorem ev0Coins_eq_local : (ev 0).coins = ev0CoinsFastLocal := by
  have h1 : (ev 0).coins = hexBytes (nfe_str_of_hex (ev 0).coins) := rfl
  have h2 : (nfe_str_of_hex (ev 0).coins) = String.ofList ev0CoinsCharsLocal := rfl
  rw [h1, h2, hexBytes_ofList]; rfl

private theorem pinned_dagBytes_eq_real :
    (w0.aliceId == dagBytesReal 21) &&
    (w0.bobId == dagBytesReal 22) &&
    (w0.spk == dagBytesReal 23) &&
    (fillFresh 16 64 == dagBytesReal 25) &&
    (w0.kyberPk == dagBytesReal 71) &&
    (ev0CoinsFastLocal.take 32 == dagBytesReal 65) &&
    ((ev0CoinsFastLocal.drop 160).take 32 == dagBytesReal 67) &&
    decide ((dagBytesReal 66).length = 32) &&
    ((List.range 32).all fun j => (dagBytesReal 66)[j]? == ev0CoinsFastLocal[32 + 4 * j]?) &&
    ((List.range 12).all fun j =>
      (dagBytes (sendC64Id j) == dagBytesReal (sendC64Id j)) &&
      (dagBytes (sendWmacId j) == dagBytesReal (sendWmacId j))) &&
    ((List.range 11).all fun m =>
      dagBytes (recvSkId m) == dagBytesReal (recvSkId m)) &&
    (dagBytes 68 == dagBytesReal 68) &&
    (dagBytes 73 == dagBytesReal 73) = true := by
  decide +kernel

theorem dagBytesReal_sendWmac_eq {j : Nat} (hj : j < 12) :
    dagBytesReal (sendWmacId j) = dagBytes (sendWmacId j) := by
  have hc := pinned_dagBytes_eq_real
  simp only [Bool.and_eq_true] at hc
  have hj_ok := List.all_eq_true.mp hc.1.1.1.2 j (List.mem_range.mpr hj)
  exact (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hj_ok).2).symm

theorem dagBytesReal_ek_ct_eq :
    dagBytesReal 68 = dagBytes 68 ∧ dagBytesReal 73 = dagBytes 73 := by
  have hc := pinned_dagBytes_eq_real
  simp only [Bool.and_eq_true] at hc
  exact ⟨(beq_iff_eq.mp hc.1.2).symm, (beq_iff_eq.mp hc.2).symm⟩

private theorem hr_sender_dhs_ts :
    ∀ h < 10, ∃ tsSend, tsSend ≠ 24 ∧ (hrConfig clsReal h).2.2.1.dhs = rnd tsSend 32 := by
  intro h hh
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨45, by decide, rfl⟩
  · exact ⟨62, by decide, rfl⟩
  · exact ⟨76, by decide, rfl⟩
  · exact ⟨90, by decide, rfl⟩
  · exact ⟨104, by decide, rfl⟩
  · exact ⟨118, by decide, rfl⟩
  · exact ⟨132, by decide, rfl⟩
  · exact ⟨146, by decide, rfl⟩
  · exact ⟨160, by decide, rfl⟩
  · exact ⟨174, by decide, rfl⟩

theorem gClean_pinned_real {interp : ExternInterpretation} {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal iw r)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    CleanGhostPinnedReal interp S (gClean r clsReal) := by
  have hc := pinned_dagBytes_eq_real
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h21, h22⟩, h23⟩, h25⟩, h71⟩, hc65⟩, hc67⟩, hlen66⟩, hall66⟩, hc_send⟩,
    hc_recv⟩, _⟩, _⟩ := hc
  have hopk : r.withOpk = false := r_withOpk_eq_real hfit
  have hNe : r.alice ≠ r.bob := by rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  have hrands : setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe, hopk]; rfl
  have hsec_fresh : ∀ (k : Nat) (p : Nat × Nat), (setupRandomsAt r)[k]? = some p →
      secretBytes r k = r.fresh p.1 p.2 := by
    intro k p hk; unfold secretBytes; rw [hk]; rfl
  have hs0 : secretBytes r 0 = w0.aliceId := hfit.1.1.2.2.2.2.2.2.1
  have hs1 : secretBytes r 1 = w0.bobId := hfit.1.1.2.2.2.2.2.2.2.1
  have hs2 : secretBytes r 2 = w0.spk := hfit.1.1.2.2.2.2.2.2.2.2.1
  have hs4 : secretBytes r 4 = fillFresh 16 64 := hfit.2.2.2.2.1
  have hopq6 : r.opaqueBytes (setupPublic r 6) = w0.kyberPk :=
    hfit.1.1.2.2.2.2.2.2.2.2.2.2.1
  have hsig0 : (gClean r clsReal).σ 0 32 = dagBytesReal 21 := by
    rw [gClean_sigma_lt22 r clsReal (by decide),
        ← hsec_fresh 0 (0, 32) (by rw [hrands]; rfl), hs0, h21]
  have hsig5 : (gClean r clsReal).σ 5 32 = dagBytesReal 22 := by
    rw [gClean_sigma_lt22 r clsReal (by decide),
        ← hsec_fresh 1 (5, 32) (by rw [hrands]; rfl), hs1, h22]
  have hsig10 : (gClean r clsReal).σ 10 32 = dagBytesReal 23 := by
    rw [gClean_sigma_lt22 r clsReal (by decide),
        ← hsec_fresh 2 (10, 32) (by rw [hrands]; rfl), hs2, h23]
  have hsig16 : (gClean r clsReal).σ 16 64 = dagBytesReal 25 := by
    rw [gClean_sigma_lt22 r clsReal (by decide),
        ← hsec_fresh 4 (16, 64) (by rw [hrands]; rfl), hs4, h25]
  have hsig22 : (gClean r clsReal).σ 22 32 = dagBytesReal 65 := by
    rw [gClean_sigma_22]; unfold DY.Libsignal.Composed.Refinement.slice
    rw [List.drop_zero, ev0Coins_eq_local, hc65]
  have hsig24 : (gClean r clsReal).σ 24 32 = dagBytesReal 67 := by
    rw [gClean_sigma_24]; unfold DY.Libsignal.Composed.Refinement.slice
    rw [ev0Coins_eq_local, hc67]
  have hsig23 : (gClean r clsReal).σ 23 32 = dagBytesReal 66 := by
    rw [gClean_sigma_23]
    obtain ⟨_, _, _, hent_len, _, hent_at⟩ := ev0_coins_facts
    apply List.ext_getElem?
    intro idx
    by_cases hidx : idx < 32
    · have hk := beq_iff_eq.mp (List.all_eq_true.mp hall66 idx (List.mem_range.mpr hidx))
      have hd_head : ((ev 0).coins.drop (32 + 4 * idx)).head? = ev0CoinsFastLocal[32 + 4 * idx]? := by
        rw [ev0Coins_eq_local, List.head?_drop]
      rw [hent_at idx hidx, hd_head, ← hk]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hpqpk : gamma interp S (gClean r clsReal) (kemPk pqskB) = dagBytesReal 71 := by
    have hpub6 : setupPublic r 6 = kemPk pqskB := by
      rw [setupPublic_eq_r0_real hfit]
      exact setupPublic_6 (r := r0) (by decide)
    have h6 : gamma interp S (gClean r clsReal) (setupPublic r 6) =
        r.opaqueBytes (setupPublic r 6) :=
      hCompat.2.1 r.pqpkPubTerm (by simp)
    rw [← hpub6, h6, hopq6, h71]
  refine ⟨⟨hsig0, hsig5, hsig10, hsig16, hsig22, hsig23, hsig24, hpqpk⟩, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [show sendPtTs 0 = 31 from rfl, gClean_sigma_31]
      exact ev1_preKeySend_facts.2.2.2.2.1
    · by_cases hj1 : j = 1
      · subst hj1; rw [show sendPtTs 1 = 38 from rfl, gClean_sigma_38]
        exact ev2_preKeySend_facts.2.2.2.2.1
      · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 2 + h := ⟨j - 2, by omega, by omega⟩
        have hts : sendPtTs (2 + h) = 55 + 14 * h := by
          unfold sendPtTs; simp [show 2 + h ≠ 1 by omega]
        rw [hts, gClean_sigma_whisper_pt r clsReal hh]
        exact (ev_whisperSend_facts hh).2.2.2.2.1
  · intro j hj
    have hc64_eq := ((Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp hc_send j (List.mem_range.mpr hj))).1
    have hc64_eq' : dagBytes (sendC64Id j) = dagBytesReal (sendC64Id j) := beq_iff_eq.mp hc64_eq
    by_cases hj0 : j = 0
    · subst hj0; rw [show sendPtTs 0 + 1 = 32 from rfl, gClean_sigma_32]
      exact ev1_preKeySend_facts.2.2.2.2.2.2.1.trans hc64_eq'
    · by_cases hj1 : j = 1
      · subst hj1; rw [show sendPtTs 1 + 1 = 39 from rfl, gClean_sigma_39]
        exact ev2_preKeySend_facts.2.2.2.2.2.2.1.trans hc64_eq'
      · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 2 + h := ⟨j - 2, by omega, by omega⟩
        have hts : sendPtTs (2 + h) + 1 = 55 + 14 * h + 1 := by
          unfold sendPtTs; simp [show 2 + h ≠ 1 by omega]
        rw [hts, gClean_sigma_whisper_coins r clsReal hh]
        exact (ev_whisperSend_facts hh).2.2.2.2.2.2.1.trans hc64_eq'
  · intro j hj pm hpm
    by_cases hj0 : j = 0
    · subst hj0
      have hc0 : cleanSendMsg clsReal 0 = sendMsgOf stA0 (clsReal 0) 31 := rfl
      rw [hc0, sendMsgOf, parse_encMsg] at hpm
      injection hpm with hpm; subst hpm
      simp only [show (0 : Nat) < 2 by decide, ↓reduceIte]
      exact (gClean_addr_m1 r clsReal).trans serializeAddresses_alice_bob_eq
    · by_cases hj1 : j = 1
      · subst hj1
        have hc1 : cleanSendMsg clsReal 1 = sendMsgOf (stA1c clsReal) (clsReal 1) 38 := rfl
        rw [hc1, sendMsgOf, parse_encMsg] at hpm
        injection hpm with hpm; subst hpm
        simp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
        exact (gClean_addr_m2 r clsReal).trans serializeAddresses_alice_bob_eq
      · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 2 + h := ⟨j - 2, by omega, by omega⟩
        have hlt2 : ¬ (2 + h < 2) := by omega
        simp only [hlt2, ↓reduceIte]
        obtain ⟨tsSend, hne24, hdhs⟩ := hr_sender_dhs_ts h hh
        have hc_hr : cleanSendMsg clsReal (2 + h) =
            sendMsgOf (hrConfig clsReal h).2.2.1 (clsReal (2 + h)) (55 + 14 * h) := by
          unfold cleanSendMsg
          simp only [show 2 + h ≠ 0 by omega, show 2 + h ≠ 1 by omega, ↓reduceIte,
            show 2 + h - 2 = h by omega]
        rw [hc_hr, sendMsgOf, parse_encMsg] at hpm
        injection hpm with hpm; subst hpm
        exact gClean_addr_whisper r clsReal hdhs hne24
  · intro m hm
    have hsk_eq := beq_iff_eq.mp (List.all_eq_true.mp hc_recv m (List.mem_range.mpr hm))
    by_cases hm0 : m = 0
    · subst hm0; rw [show recvDhsTs 0 = 45 from rfl, gClean_sigma_45]
      exact (ev_recv_facts (m := 0) (by decide)).2.1.trans hsk_eq
    · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, m = 1 + h := ⟨m - 1, by omega, by omega⟩
      have hts : recvDhsTs (1 + h) = 55 + 14 * h + 7 := by
        unfold recvDhsTs; simp; omega
      rw [hts, gClean_sigma_whisper_dhs r clsReal hh]
      have hrf := (ev_recv_facts (m := 1 + h) (by omega)).2.1
      rw [show 3 + 2 * (1 + h) = 5 + 2 * h by omega] at hrf
      exact hrf.trans hsk_eq

/-! ## 3. Handshake and `pqSecretsList` `TermAtReal` / `SafeMemoReal` -/

structure HandshakeAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) : Prop where
  t_ikA : TermAtReal dagSize dagOp dagBytesReal interp S g pts ikA 21
  t_ikB : TermAtReal dagSize dagOp dagBytesReal interp S g pts ikB 22
  t_spkB : TermAtReal dagSize dagOp dagBytesReal interp S g pts spkB 23
  t_pqskB : TermAtReal dagSize dagOp dagBytesReal interp S g pts pqskB 25
  t_r22 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd 22 32) 65
  t_r23 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd 23 32) 66
  t_dhsA : TermAtReal dagSize dagOp dagBytesReal interp S g pts dhsA 67
  pk0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk ikA) 27
  pk1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk ikB) 28
  pk2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk spkB) 29
  ek : TermAtReal dagSize dagOp dagBytesReal interp S g pts o1.ek 68
  pk4 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk dhsA) 69
  ik0s : TermAtReal dagSize dagOp dagBytesReal interp S g pts (serializedIk (dhPk ikA)) 30
  ik1s : TermAtReal dagSize dagOp dagBytesReal interp S g pts (serializedIk (dhPk ikB)) 31
  ct : TermAtReal dagSize dagOp dagBytesReal interp S g pts o1.ct 73
  rk_init : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.rk 83
  ck_init : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.ck 85
  pqr : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.pqr 87
  stA0_rk : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.rk 93
  stA0_cks : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.cks 95
  stA0_sid : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.sid 88

theorem termAtReal_kemPk_pqskB {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hb : SetupAndCall0PinnedReal interp S g) :
    TermAtReal dagSize dagOp dagBytesReal interp S g pts (kemPk pqskB) 71 := by
  have hpqsk : TermAtReal dagSize dagOp dagBytesReal interp S g pts pqskB 25 :=
    termAtReal_rand_b hb.sig16 (by decide +kernel)
  have hsh : (gamma' interp S g (kemPk pqskB)).shape = litOf (dagBytesReal 71) := by
    have hg : gamma interp S g (kemPk pqskB) = dagBytesReal 71 := hb.pqpk
    unfold gamma at hg
    unfold gamma' at hg ⊢
    dsimp only [DY.PQKem.kemPk, DY.PQKem.instCanPQKemBytes] at hg ⊢
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hg ⊢
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk,
      DY.Libsignal.Composed.Refinement.opaqueNode] at hg ⊢
    rw [hg]
  have hop71 : dagOp 71 = .lit (dagBytesReal 71) := by
    have h : isLitOp (dagOp 71) (dagBytesReal 71) = true := by decide +kernel
    exact lit_of_isLitOp h
  exact termAtReal_of_opaque dag_nodes_ok_real (by decide) hop71 hb.pqpk hsh
    (safeMemoReal_kemPk hpqsk.safeMemo)

theorem handshake_termAt_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hb : SetupAndCall0PinnedReal interp S g) :
    HandshakeAtReal interp S g pts := by
  have tikA : TermAtReal dagSize dagOp dagBytesReal interp S g pts ikA 21 :=
    termAtReal_rand_b hb.sig0 (by decide +kernel)
  have tikB : TermAtReal dagSize dagOp dagBytesReal interp S g pts ikB 22 :=
    termAtReal_rand_b hb.sig5 (by decide +kernel)
  have tspkB : TermAtReal dagSize dagOp dagBytesReal interp S g pts spkB 23 :=
    termAtReal_rand_b hb.sig10 (by decide +kernel)
  have tpqskB : TermAtReal dagSize dagOp dagBytesReal interp S g pts pqskB 25 :=
    termAtReal_rand_b hb.sig16 (by decide +kernel)
  have tr22 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd 22 32) 65 :=
    termAtReal_rand_b hb.sig22 (by decide +kernel)
  have tr23 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd 23 32) 66 :=
    termAtReal_rand_b hb.sig23 (by decide +kernel)
  have tdhsA : TermAtReal dagSize dagOp dagBytesReal interp S g pts dhsA 67 :=
    termAtReal_rand_b hb.sig24 (by decide +kernel)
  have tpk0 := termAtReal_dhPk_b hReal (id := 27) (by decide +kernel) tikA
  have tpk1 := termAtReal_dhPk_b hReal (id := 28) (by decide +kernel) tikB
  have tpk2 := termAtReal_dhPk_b hReal (id := 29) (by decide +kernel) tspkB
  have hek_eq : o1.ek = dhPk (rnd 22 32) := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length]; rfl
  have tek : TermAtReal dagSize dagOp dagBytesReal interp S g pts o1.ek 68 := by
    rw [hek_eq]; exact termAtReal_dhPk_b hReal (id := 68) (by decide +kernel) tr22
  have tpk4 := termAtReal_dhPk_b hReal (id := 69) (by decide +kernel) tdhsA
  have tb05 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 5) 5 :=
    termAtReal_lit_b (by decide +kernel)
  have tik0s := termAtReal_concat_b (id := 30) (by decide +kernel) tb05 tpk0
  have tik1s := termAtReal_concat_b (id := 31) (by decide +kernel) tb05 tpk1
  have tpqpk := termAtReal_kemPk_pqskB (pts := pts) hb
  have hkem := termAtReal_kemEncap_b hReal (id1 := 73) (id2 := 74) (by decide +kernel) tpqpk tr23
  have hct_eq : o1.ct = (kemEncap (kemPk pqskB) (rnd 23 32)).1 := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length]; rfl
  have tct : TermAtReal dagSize dagOp dagBytesReal interp S g pts o1.ct 73 := hct_eq ▸ hkem.1
  have tss := hkem.2
  have hkeys_eq : keys1 = pqxdhKdf (pqxdhIkm
      (DY.DiffieHellman.dh (dhPk spkB) ikA)
      (DY.DiffieHellman.dh (dhPk ikB) (rnd 22 32))
      (DY.DiffieHellman.dh (dhPk spkB) (rnd 22 32))
      none (kemEncap (kemPk pqskB) (rnd 23 32)).2) := by
    dsimp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length]
    dsimp only [Option.map]
    rw [agree_dhPk, agree_dhPk, agree_dhPk]; rfl
  have tdh02 := termAtReal_dh_symm_b hc hReal (id := 75) (by decide +kernel) tikA tpk0 tspkB tpk2
  have tdh13 := termAtReal_dh_b hc hReal (id := 76) (by decide +kernel) tikB tpk1 tr22 (hek_eq ▸ tek)
  have tdh23 := termAtReal_dh_b hc hReal (id := 77) (by decide +kernel) tspkB tpk2 tr22 (hek_eq ▸ tek)
  have tc3 := termAtReal_concat_b (id := 78) (by decide +kernel) tdh23 tss
  have tc2 := termAtReal_concat_b (id := 79) (by decide +kernel) tdh13 tc3
  have tc1 := termAtReal_concat_b (id := 80) (by decide +kernel) tdh02 tc2
  have tdisc : TermAtReal dagSize dagOp dagBytesReal interp S g pts discontinuity 7 :=
    termAtReal_lit_b (by decide +kernel)
  have tikm := termAtReal_concat_b (id := 81) (by decide +kernel) tdisc tc1
  have tz32 : TermAtReal dagSize dagOp dagBytesReal interp S g pts zeroSalt 8 :=
    termAtReal_lit_b (by decide +kernel)
  have tb01 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 2) 3 :=
    termAtReal_lit_b (by decide +kernel)
  have tb03 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 3) 4 :=
    termAtReal_lit_b (by decide +kernel)
  have tpqlbl : TermAtReal dagSize dagOp dagBytesReal interp S g pts pqxdhLabel 12 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have tpqi1 := termAtReal_concat_b (id := 18) (by decide +kernel) tpqlbl tb01
  have tpqi2 := termAtReal_concat_b (id := 19) (by decide +kernel) tpqlbl tb02
  have tpqi3 := termAtReal_concat_b (id := 20) (by decide +kernel) tpqlbl tb03
  have tprk := termAtReal_kdf_b hReal (id := 82) (by decide +kernel) tz32 tikm
  have trk0 := termAtReal_kdf_b hReal (id := 83) (by decide +kernel) tprk tpqi1
  have ti2_pq := termAtReal_concat_b (id := 84) (by decide +kernel) trk0 tpqi2
  have tck0 := termAtReal_kdf_b hReal (id := 85) (by decide +kernel) tprk ti2_pq
  have ti3_pq := termAtReal_concat_b (id := 86) (by decide +kernel) tck0 tpqi3
  have tpqr0 := termAtReal_kdf_b hReal (id := 87) (by decide +kernel) tprk ti3_pq
  have trk_k1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.rk 83 := hkeys_eq ▸ trk0
  have tck_k1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.ck 85 := hkeys_eq ▸ tck0
  have tpqr_k1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts keys1.pqr 87 := hkeys_eq ▸ tpqr0
  have twrlbl : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "WhisperRatchet") 10 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have twri1 := termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01
  have twri2 := termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02
  have tdh24 := termAtReal_dh_b hc hReal (id := 91) (by decide +kernel) tspkB tpk2 tdhsA tpk4
  have tprkA := termAtReal_kdf_b hReal (id := 92) (by decide +kernel) trk_k1 tdh24
  have trkA := termAtReal_kdf_b hReal (id := 93) (by decide +kernel) tprkA twri1
  have ti2A := termAtReal_concat_b (id := 94) (by decide +kernel) trkA twri2
  have tcksA := termAtReal_kdf_b hReal (id := 95) (by decide +kernel) tprkA ti2A
  have hstA0_cc : createChain keys1.rk o1.spk dhsA =
      kdfRk keys1.rk (DY.DiffieHellman.dh (dhPk spkB) dhsA) :=
    createChain_dhPk keys1.rk spkB dhsA
  have trk_stA0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.rk 93 := by
    change TermAtReal dagSize dagOp dagBytesReal interp S g pts (createChain keys1.rk o1.spk dhsA).1 93
    rw [hstA0_cc]; exact trkA
  have tcks_stA0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.cks 95 := by
    change TermAtReal dagSize dagOp dagBytesReal interp S g pts (createChain keys1.rk o1.spk dhsA).2 95
    rw [hstA0_cc]; exact tcksA
  have tsid_stA0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts stA0.sid 88 :=
    termAtReal_concat_b (id := 88) (by decide +kernel) tpk4 trk_k1
  exact ⟨tikA, tikB, tspkB, tpqskB, tr22, tr23, tdhsA, tpk0, tpk1, tpk2, tek, tpk4,
    tik0s, tik1s, tct, trk_k1, tck_k1, tpqr_k1, trk_stA0, tcks_stA0, tsid_stA0⟩

private theorem bool_ser_false_local :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false =
      [litByte 0] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head false
  exact heq

private theorem bool_ser_true_local :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true =
      [litByte 1] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head true
  exact heq

theorem pqSecrets_safeMemo_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} (hh : HandshakeAtReal interp S g pts) :
    ∀ t ∈ pqSecretsList, SafeMemoReal dagSize dagOp dagBytesReal interp S g pts t := by
  have tb00 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 0) 1 :=
    termAtReal_lit_b (by decide +kernel)
  have tb01 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  have talice : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "alice") 33 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have tbob : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "bob") 43 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have ta : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikA }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) 42 := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, alice_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false_local,
      bool_ser_true_local, List.cons_append, List.nil_append, concatPrefixes_cons,
      concatPrefixes_nil]
    exact termAtReal_concat_b (id := 42) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 41) (by decide +kernel) tb01
        (termAtReal_concat_b (id := 40) (by decide +kernel) tb01
          (termAtReal_concat_b (id := 39) (by decide +kernel) tb01
            (termAtReal_concat_b (id := 38) (by decide +kernel) tb01
              (termAtReal_concat_b (id := 37) (by decide +kernel) tb00
                (termAtReal_concat_b (id := 36) (by decide +kernel) talice
                  (termAtReal_concat_b (id := 35) (by decide +kernel) tb00
                    (termAtReal_concat_b (id := 34) (by decide +kernel) tb00 hh.t_ikA))))))))
  have tb1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) 50 := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false_local,
      bool_ser_true_local, List.cons_append, List.nil_append, concatPrefixes_cons,
      concatPrefixes_nil]
    exact termAtReal_concat_b (id := 50) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 49) (by decide +kernel) tb01
        (termAtReal_concat_b (id := 48) (by decide +kernel) tb01
          (termAtReal_concat_b (id := 47) (by decide +kernel) tb00
            (termAtReal_concat_b (id := 46) (by decide +kernel) tbob
              (termAtReal_concat_b (id := 45) (by decide +kernel) tb00
                (termAtReal_concat_b (id := 44) (by decide +kernel) tb00 hh.t_ikB))))))
  have tb2 : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) 57 := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false_local,
      bool_ser_true_local, List.cons_append, List.nil_append, concatPrefixes_cons,
      concatPrefixes_nil]
    exact termAtReal_concat_b (id := 57) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 56) (by decide +kernel) tb01
        (termAtReal_concat_b (id := 55) (by decide +kernel) tb01
          (termAtReal_concat_b (id := 54) (by decide +kernel) tb00
            (termAtReal_concat_b (id := 53) (by decide +kernel) tbob
              (termAtReal_concat_b (id := 52) (by decide +kernel) tb00
                (termAtReal_concat_b (id := 51) (by decide +kernel) tb01 hh.t_spkB))))))
  have tb3 : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskB }⟩ :
        DY.PersistentLocalState.LocalState PQXDHState)) 64 := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false_local,
      bool_ser_true_local, List.cons_append, List.nil_append, concatPrefixes_cons,
      concatPrefixes_nil]
    exact termAtReal_concat_b (id := 64) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 63) (by decide +kernel) tb01
        (termAtReal_concat_b (id := 62) (by decide +kernel) tb01
          (termAtReal_concat_b (id := 61) (by decide +kernel) tb00
            (termAtReal_concat_b (id := 60) (by decide +kernel) tbob
              (termAtReal_concat_b (id := 59) (by decide +kernel) tb01
                (termAtReal_concat_b (id := 58) (by decide +kernel) tb00 hh.t_pqskB))))))
  intro t ht
  simp only [pqSecretsList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ta.safeMemo
  · exact tb1.safeMemo
  · exact tb2.safeMemo
  · exact tb3.safeMemo

/-! ## 4. Forward Single-Step Send `TermAtReal` under `RealSpqrSemantics` -/

structure SendStepOutReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) (st : TRState) (j : Nat) : Prop where
  spqr_sm : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts
    (sendStOf st (clsReal j) (sendPtTs j)).spqr
  spqr_bytes : gamma interp S g (sendStOf st (clsReal j) (sendPtTs j)).spqr =
    spqrSendStateHybrid (sendSpqrStateBytes j) (sendCoinsReal j)
  pqKey : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (pqKeyOf st (clsReal j) (sendPtTs j)) (getSendRow j).salt_id
  pqMsg : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (pqMsgOf st (clsReal j) (sendPtTs j)) (getSendRow j).pq_id
  cks_next : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (sendStOf st (clsReal j) (sendPtTs j)).cks (getSendRow j).nck_id
  seed : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (kdfCk st.cks).2 (getSendRow j).seed_id
  ct : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (encSig st (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)).ciphertext
    (getSendRow j).ct_id
  wire : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (encSig st (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)).wire
    (getSendRow j).wire_id
  mac : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (encSig st (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)).mac
    (getSendRow j).mac_id
  wmac : TermAtReal dagSize dagOp dagBytesReal interp S g pts
    (cleanSendMsg clsReal j) (sendWmacId j)

private theorem sendRows_salt_pq_lit_real :
    ((List.range 12).all fun j =>
      let r := getSendRow j
      isLitOp (dagOp r.salt_id) (dagBytesReal r.salt_id) &&
      isLitOp (dagOp r.pq_id) (dagBytesReal r.pq_id)) = true := by
  decide +kernel

theorem send_step_at_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {j : Nat} {st : TRState}
    (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : CleanGhostPinnedReal interp S g)
    (hj12 : j < 12)
    (hpt_mem : randTerm (sendPtTs j) 32 ∈ pts)
    (hclean : cleanSendMsg clsReal j = sendMsgOf st (clsReal j) (sendPtTs j))
    (hspqr : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts st.spqr)
    (hspqr_bs : gamma interp S g st.spqr = sendSpqrStateBytes j)
    (hspqr_init : (j = 0 → st.spqr = DY.Spqr.spqrInit keys1.pqr DY.Libsignal.TripleRatchet.spqrA2B ∧
                           gamma interp S g keys1.pqr = authKeyReal) ∧
                  (0 < j → st.spqr.view? DY.Spqr.InitState.SubF = none))
    (tpk : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk st.dhs) (getSendRow j).pk_id)
    (tmyIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts st.myIk (getSendRow j).myIk_id)
    (tpeerIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts st.peerIk (getSendRow j).peerIk_id)
    (tcks : TermAtReal dagSize dagOp dagBytesReal interp S g pts st.cks (getSendRow j).old_cks_id)
    (hns : st.ns = (getSendRow j).ctr)
    (hpn : st.pn = (getSendRow j).prev) :
    SendStepOutReal interp S g pts st j := by
  have hrow := List.all_eq_true.mp all_send_rows_ok j (List.mem_range.mpr hj12)
  set r := getSendRow j
  unfold sendRowOk at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩,
    hseed_lt⟩, hnck_lt⟩, hsalt_lt⟩, hpq_lt⟩, hprk_lt⟩, hckey_lt⟩, hc2_lt⟩,
    hmkey_lt⟩, hc3_lt⟩, hiv_lt⟩, hct_lt⟩, hwire_lt⟩, hmir_lt⟩, hmi_lt⟩,
    hfmac_lt⟩, hmac_lt⟩, hwmac_lt⟩,
    hseed_op⟩, hnck_op⟩, _⟩, _⟩, _⟩, hprk_op⟩, hckey_op⟩, hc2_op⟩,
    hmkey_op⟩, hc3_op⟩, hiv_op⟩, hct_op⟩, hwire_op⟩, hmir_op⟩, hmi_op⟩, hfmac_op⟩,
    hmac_op⟩, hwmac_op⟩, _⟩, _⟩, _⟩ := hrow
  have hcok : (decide (sendC64Id j < dagSize) &&
      isRandOp (dagOp (sendC64Id j)) (sendPtTs j + 1) 64) = true := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have tcoins : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (rnd (sendPtTs j + 1) (clsReal j)) (sendC64Id j) :=
    termAtReal_rand_b (pts := pts) (hp.send_c64 j hj12) hcok
  obtain ⟨hspqr_next, hpqKey_sm, hpqMsg_sm⟩ := safeMemoReal_spqrSend hspqr tcoins.safeMemo
  obtain ⟨hspqr_bs_next, hpqKey_bs, hpqMsg_bs⟩ :=
    gamma_sendStep_spqr_real interp g hSpqr hj12 hspqr_bs tcoins.gamma_eq hspqr_init
  obtain ⟨hpqKey_sh, hpqMsg_sh⟩ :=
    spqrSend_shapes_real interp S g st.spqr (rnd (sendPtTs j + 1) (clsReal j))
  have hsp_lit := List.all_eq_true.mp sendRows_salt_pq_lit_real j (List.mem_range.mpr hj12)
  simp only [Bool.and_eq_true] at hsp_lit
  have tpqKey : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (pqKeyOf st (clsReal j) (sendPtTs j)) r.salt_id :=
    termAtReal_of_opaque dag_nodes_ok_real hsalt_lt (lit_of_isLitOp hsp_lit.1)
      hpqKey_bs (hpqKey_sh.trans (congrArg litOf hpqKey_bs)) hpqKey_sm
  have tpqMsg : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (pqMsgOf st (clsReal j) (sendPtTs j)) r.pq_id :=
    termAtReal_of_opaque dag_nodes_ok_real hpq_lt (lit_of_isLitOp hsp_lit.2)
      hpqMsg_bs (hpqMsg_sh.trans (congrArg litOf hpqMsg_bs)) hpqMsg_sm
  have tb01 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 2) 3 :=
    termAtReal_lit_b (by decide +kernel)
  have tseed : TermAtReal dagSize dagOp dagBytesReal interp S g pts (kdfCk st.cks).2 r.seed_id := by
    change TermAtReal dagSize dagOp dagBytesReal interp S g pts (hmac st.cks (litByte 1)) r.seed_id
    exact termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hseed_lt, hseed_op⟩)
      tcks tb01
  have tnck : TermAtReal dagSize dagOp dagBytesReal interp S g pts (kdfCk st.cks).1 r.nck_id := by
    change TermAtReal dagSize dagOp dagBytesReal interp S g pts (hmac st.cks (litByte 2)) r.nck_id
    exact termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnck_lt, hnck_op⟩)
      tcks tb02
  obtain ⟨hi1, hi2, hi3⟩ := wmkInfo_termAt_real interp S g pts
  obtain ⟨tck, tmk, tiv⟩ := termAtReal_trMsgKeys hReal dag_nodes_ok_real hi1 hi2 hi3
    ⟨hprk_lt, kdf_of_isKdfOp hprk_op⟩ ⟨hckey_lt, kdf_of_isKdfOp hckey_op⟩
    ⟨hc2_lt, concat_of_isConcatOp hc2_op⟩ ⟨hmkey_lt, kdf_of_isKdfOp hmkey_op⟩
    ⟨hc3_lt, concat_of_isConcatOp hc3_op⟩ ⟨hiv_lt, kdf_of_isKdfOp hiv_op⟩ tpqKey tseed
  have hse_op : ∀ {x c i t : Nat} {p : HwBytes},
      isSymEncPtOp (dagOp x) c i t p = true → dagOp x = .symEncPt c i t p := by
    intro x c i t p h; cases hd : dagOp x <;> simp [isSymEncPtOp, hd] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl
  have htw_op : ∀ {x rk ct pq : Nat} {v : UInt8} {c p : UInt32} {ad : HwBytes},
      isTrWireOp (dagOp x) v rk c p ct pq ad = true → dagOp x = .trWire v rk c p ct pq ad := by
    intro x rk ct pq v c p ad h; cases hd : dagOp x <;> simp [isTrWireOp, hd] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h; rfl
  have tct := termAtReal_symEncPt hReal dag_nodes_ok_real hct_lt (hse_op hct_op) tck tiv hpt_mem
    (hp.send_pt j hj12) (sendPtBytes_len_lt8 hj12)
  have hparse : parseTrSignalMsg (cleanSendMsg clsReal j) =
      some (encSig st (rnd (sendPtTs j + 1) (clsReal j))
        (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)) := by
    rw [hclean]; exact parse_encMsg _ _ _ _
  have haddr := hp.send_addr j hj12 _ hparse
  have twire : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (encSig st (rnd (sendPtTs j + 1) (clsReal j))
        (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)).wire
      r.wire_id := by
    dsimp only [encSig]
    exact termAtReal_trWire dag_nodes_ok_real hwire_lt
      (by rw [hns, hpn]; exact htw_op hwire_op) tpk tct tpqMsg haddr
  have tmac : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (encSig st (rnd (sendPtTs j + 1) (clsReal j))
        (pqKeyOf st (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)).mac
      r.mac_id :=
    termAtReal_computeMac hReal dag_nodes_ok_real
      ⟨hmir_lt, concat_of_isConcatOp hmir_op⟩ ⟨hmi_lt, concat_of_isConcatOp hmi_op⟩
      ⟨hfmac_lt, kdf_of_isKdfOp hfmac_op⟩ ⟨hmac_lt, trunc8_of_isTrunc8Op hmac_op⟩
      tmk tmyIk tpeerIk twire
  have twmac : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (cleanSendMsg clsReal j) (sendWmacId j) := by
    rw [hclean]; unfold sendMsgOf encMsg
    exact termAtReal_concat dag_nodes_ok_real hwmac_lt (concat_of_isConcatOp hwmac_op) twire tmac
  exact ⟨hspqr_next, hspqr_bs_next, tpqKey, tpqMsg, tnck, tseed, tct, twire, tmac, twmac⟩

/-! ## 5. `SafeMemo2Real` and `¬ MemoCollisionOn` under Real Primitives -/

@[expose] def SafeEntry2Real (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ id < dagSize, x.2.1 = dagShape dagOp dagSize id ∧ x.2.2 = dagBytesReal id ∧
    (assumedInjective x.1 = true → (dagOp id).isAI = true))

@[expose] def SafeMemo2Real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) (b : Bytes) : Prop :=
  MemoOK interp S g (SafeEntry2Real pts) b

theorem safeMemoReal_toSafeMemo2Real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {b : Bytes}
    (h : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts b) :
    SafeMemo2Real interp S g pts b := by
  intro x hx
  rcases h x hx with hpt | ⟨hnai, hlt | ⟨_, hd⟩⟩ | hdag
  · exact Or.inl hpt
  · exact Or.inr (Or.inl ⟨hnai, Or.inl hlt⟩)
  · refine Or.inr (Or.inl ⟨hnai, Or.inr ⟨x.2.2.take (x.2.2.length - 2), ?_⟩⟩)
    rw [← hd, List.take_append_drop]
  · exact Or.inr (Or.inr hdag)

private theorem no_ai_0100_real_0 :
    (List.range 1680).all (fun i =>
      let id := i; !(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
  decide +kernel
private theorem no_ai_0100_real_1 :
    (List.range 1680).all (fun i =>
      let id := 1680 + i; !(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
  decide +kernel
private theorem no_ai_0100_real_2 :
    (List.range 1680).all (fun i =>
      let id := 3360 + i; !(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
  decide +kernel
private theorem no_ai_0100_real_3 :
    (List.range 1680).all (fun i =>
      let id := 5040 + i; !(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
  decide +kernel

theorem dag_no_ai_0100_real {id : Nat} (hid : id < dagSize) (hai : (dagOp id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ dagBytesReal id) := by
  have hsz : dagSize = 6720 := rfl
  have hok : (!(dagOp id).isAI || !endsWith0100 (dagBytesReal id)) = true := by
    by_cases h1 : id < 1680
    · exact List.all_eq_true.mp no_ai_0100_real_0 id (List.mem_range.mpr h1)
    · by_cases h2 : id < 3360
      · have := List.all_eq_true.mp no_ai_0100_real_1 (id - 1680) (List.mem_range.mpr (by omega))
        simpa [Nat.add_sub_of_le (by omega : 1680 ≤ id)] using this
      · by_cases h3 : id < 5040
        · have := List.all_eq_true.mp no_ai_0100_real_2 (id - 3360) (List.mem_range.mpr (by omega))
          simpa [Nat.add_sub_of_le (by omega : 3360 ≤ id)] using this
        · have := List.all_eq_true.mp no_ai_0100_real_3 (id - 5040) (List.mem_range.mpr (by omega))
          simpa [Nat.add_sub_of_le (by omega : 5040 ≤ id)] using this
  rw [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hok
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ (dagBytesReal id).length := by
    rw [← heq, List.length_append]; simp
  have hd : (dagBytesReal id).drop ((dagBytesReal id).length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq]
    have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
      rw [List.length_append]; simp
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
      List.nil_append, Nat.sub_self, List.drop_zero]
  unfold endsWith0100 at hok
  simp [h2, hd] at hok

theorem not_memoCollisionOn_of_safeMemo2_real
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List Bytes}
    (hPref : ∀ t ∈ prefixTerms r0 tr vis,
      SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemo2Real interp S g (plaintextTerms vis ++ newPts) t) :
    ¬ MemoCollisionOn interp r0 S g known tr vis newTerms newPts := by
  rintro ⟨x₁, hx₁_raw, x₂, hx₂_raw, hsh, hinj, hpt₁, hpt₂, hbytes⟩
  set pts := plaintextTerms vis ++ newPts
  have hs₁ : SafeEntry2Real pts x₁ := by
    obtain ⟨t₁, ht₁, hmx₁⟩ := List.mem_flatMap.mp hx₁_raw
    exact hNew t₁ ht₁ x₁ hmx₁
  have hs₂ : SafeEntry2Real pts x₂ := by
    rcases List.mem_append.mp hx₂_raw with hx₂_p | hx₂_n
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_p
      exact hPref t₂ ht₂ x₂ hmx₂
    · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_n
      exact hNew t₂ ht₂ x₂ hmx₂
  have hAiLen : ∀ {id : Nat}, id < dagSize → (dagOp id).isAI = true →
      8 ≤ (dagBytesReal id).length := by
    intro id hid hai
    have hn := dag_nodes_ok_real id hid
    unfold dagNodeOkReal at hn
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.2.1
  rcases hs₁ with ⟨hm₁, hlen₁⟩ | ⟨hnai₁, hni₁⟩ | ⟨id₁, hid₁, hsh₁, hb₁, hai₁⟩
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · exact (hpt₁ hm₁).1 hm₂
    · have := (hpt₁ hm₁).2.1; rw [hnai₂] at this; cases this
    · have h8 := hAiLen hid₂ (hai₂ (hpt₁ hm₁).2.1)
      rw [hbytes, hb₂] at hlen₁; omega
  · rcases hs₂ with ⟨hm₂, _⟩ | ⟨hnai₂, _⟩ | ⟨id₂, hid₂, _, hb₂, hai₂⟩
    · have := (hpt₂ hm₂).2.1; rw [hnai₁] at this; cases this
    · rcases hinj with h | h <;> simp_all
    · have hai₂' : (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · rw [hnai₁] at h; cases h
        · exact hai₂ h
      rcases hni₁ with hlt₁ | hsfx₁
      · have h8 := hAiLen hid₂ hai₂'
        rw [hbytes, hb₂] at hlt₁; omega
      · rw [hbytes, hb₂] at hsfx₁
        exact dag_no_ai_0100_real hid₂ hai₂' hsfx₁
  · rcases hs₂ with ⟨hm₂, hlen₂⟩ | ⟨hnai₂, hni₂⟩ | ⟨id₂, hid₂, hsh₂, hb₂, hai₂⟩
    · have h8 := hAiLen hid₁ (hai₁ (hpt₂ hm₂).2.1)
      rw [← hbytes, hb₁] at hlen₂; omega
    · have hai₁' : (dagOp id₁).isAI = true := by
        rcases hinj with h | h
        · exact hai₁ h
        · rw [hnai₂] at h; cases h
      rcases hni₂ with hlt₂ | hsfx₂
      · have h8 := hAiLen hid₁ hai₁'
        rw [← hbytes, hb₁] at hlt₂; omega
      · rw [← hbytes, hb₁] at hsfx₂
        exact dag_no_ai_0100_real hid₁ hai₁' hsfx₂
    · have hor : (dagOp id₁).isAI = true ∨ (dagOp id₂).isAI = true := by
        rcases hinj with h | h
        · exact Or.inl (hai₁ h)
        · exact Or.inr (hai₂ h)
      have hideq := dag_no_collision_real id₁ hid₁ id₂ hid₂ hor (hb₁.symm.trans (hbytes.trans hb₂))
      subst hideq
      exact hsh (hsh₁.trans hsh₂.symm)

private theorem safeMemoReal_bool_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} (b : Bool) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize b,
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := bool_serialize_singleton b
  rw [heq]
  intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact safeMemoReal_lit_short (by omega)

private theorem safeMemoReal_slowNat_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    ∀ (n : Nat) (u : Bytes),
      u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize n →
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts u
  | 0, u, hu => by
    rw [slowNat_serialize_zero] at hu
    exact safeMemoReal_bool_serialize false u hu
  | n + 1, u, hu => by
    rw [slowNat_serialize_succ, List.mem_append] at hu
    rcases hu with hu | hu
    · exact safeMemoReal_bool_serialize true u hu
    · exact safeMemoReal_slowNat_serialize n u hu

private theorem safeMemoReal_slowString_party {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {p : String} (hp : p = "alice" ∨ p = "bob") :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := Bytes)).serialize p,
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts u := by
  rw [slowString_serialize_eq]
  intro u hu
  rw [List.mem_append] at hu
  rcases hu with hu | hu
  · exact safeMemoReal_slowNat_serialize p.utf8ByteSize u hu
  · rw [List.mem_singleton] at hu; subst hu
    rcases hp with rfl | rfl
    · exact safeMemoReal_lit_short (by rw [alice_utf8_sizes.2]; omega)
    · exact safeMemoReal_lit_short (by rw [bob_utf8_sizes.2]; omega)

private theorem safeMemoReal_uint32_serialize {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} (x : UInt32) :
    ∀ u ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize x,
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts u := by
  obtain ⟨ba, hsz, heq⟩ := uint32_serialize_singleton x
  rw [heq]
  intro u hu; rw [List.mem_singleton] at hu; subst hu
  exact safeMemoReal_lit_short (by omega)

private theorem memo_concat_cases_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {a b : Bytes} {x : Bytes × Bytes × HwBytes}
    (hx : x ∈ (gamma' interp S g (DY.Concat.concat a b)).memo) :
    (x.1 = DY.Concat.concat a b ∧ x.2.2 = gamma interp S g a ++ gamma interp S g b) ∨
    x ∈ (gamma' interp S g a).memo ∨
    x ∈ (gamma' interp S g b).memo := by
  rw [gamma'_concat] at hx
  dsimp only [DY.Libsignal.Composed.Refinement.node] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl hxa)
  · exact Or.inr (Or.inr hxb)

private theorem safeMemo2Real_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes} :
    ∀ (ps : List Bytes) {s : Bytes},
      (∀ p ∈ ps, SafeMemo2Real interp S g pts p) →
      SafeMemo2Real interp S g pts s →
      [0x01#8, 0x00#8] <:+ gamma interp S g s →
      SafeMemo2Real interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
        [0x01#8, 0x00#8] <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s)
  | [], s, _, hs, hsfx => by
    rw [concatPrefixes_nil]
    exact ⟨hs, hsfx⟩
  | p :: ps, s, hps, hs, hsfx => by
    rw [concatPrefixes_cons]
    obtain ⟨ih_sm, pfx, hpfx⟩ := safeMemo2Real_concatPrefixes_suffix ps
      (fun q hq => hps q (List.mem_cons_of_mem p hq)) hs hsfx
    have hsfx_new :
        [0x01#8, 0x00#8] <:+
          gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s)) := by
      rw [gamma_concat]
      exact ⟨gamma interp S g p ++ pfx, by rw [List.append_assoc, hpfx]⟩
    refine ⟨?_, hsfx_new⟩
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxp | hxr
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat]
      exact hsfx_new
    · exact hps p List.mem_cons_self x hxp
    · exact ih_sm x hxr

private theorem slowNat_pos_split_local :
    ∀ (r : Nat),
      ∃ mid : List Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := Bytes)).serialize (r + 1) =
          mid ++ [litByte 1, litByte 0]
  | 0 =>
    ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero,
      bool_ser_true_local, bool_ser_false_local]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split_local r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

private theorem safeMemo2Real_recvTail {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes} {c : RecvChain} (hr : 1 ≤ c.rIdx) :
    SafeMemo2Real interp S g pts (recvTailTerm c) ∧
      [0x01#8, 0x00#8] <:+ gamma interp S g (recvTailTerm c) := by
  have hr_eq : c.rIdx = (c.rIdx - 1) + 1 := by omega
  obtain ⟨mid, hmid⟩ := slowNat_pos_split_local (c.rIdx - 1)
  have temp : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (_root_.Comparse.BytesLike.empty : Bytes) 0 := by
    change TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.Literal.literalToBytes ByteArray.empty) 0
    exact termAtReal_lit_b (by decide +kernel)
  have tb0 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 0) 1 :=
    termAtReal_lit_b (by decide +kernel)
  have tb1 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 :=
    termAtReal_lit_b (by decide +kernel)
  set s0 := DY.Concat.concat (litByte 0) _root_.Comparse.BytesLike.empty
  set s1 := DY.Concat.concat (litByte 1) s0
  have hs0_g : gamma interp S g s0 = [0x00#8] := by
    dsimp only [s0]; rw [gamma_concat, tb0.gamma_eq, temp.gamma_eq]; rfl
  have hs0_sm : SafeMemo2Real interp S g pts s0 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inl ?_⟩)
      rw [hx2, ← gamma_concat, hs0_g]; decide
    · exact safeMemoReal_toSafeMemo2Real tb0.safeMemo x hxa
    · exact safeMemoReal_toSafeMemo2Real temp.safeMemo x hxb
  have hs1_g : gamma interp S g s1 = [0x01#8, 0x00#8] := by
    dsimp only [s1]; rw [gamma_concat, tb1.gamma_eq, hs0_g]; rfl
  have hs1_sfx : [0x01#8, 0x00#8] <:+ gamma interp S g s1 :=
    ⟨[], by rw [List.nil_append, hs1_g]⟩
  have hs1_sm : SafeMemo2Real interp S g pts s1 := by
    intro x hx
    rcases memo_concat_cases_real hx with ⟨hx1, hx2⟩ | hxa | hxb
    · refine Or.inr (Or.inl ⟨by rw [hx1]; exact ai_concat_eq _ _, Or.inr ?_⟩)
      rw [hx2, ← gamma_concat]; exact hs1_sfx
    · exact safeMemoReal_toSafeMemo2Real tb1.safeMemo x hxa
    · exact hs0_sm x hxb
  have htail_eq : recvTailTerm c =
      _root_.Comparse.concatPrefixes
        ((_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := Bytes)).serialize c.index ++
          mid) s1 := by
    unfold recvTailTerm
    rw [hr_eq, hmid, ← List.append_assoc, ← concatPrefixes_append_eq]
    simp only [concatPrefixes_cons, concatPrefixes_nil, s1, s0]
  rw [htail_eq]
  refine safeMemo2Real_concatPrefixes_suffix _ (fun u hu => ?_) hs1_sm hs1_sfx
  rcases List.mem_append.mp hu with hu32 | hmid_u
  · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize c.index u hu32)
  · have hsn : u ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat
        (Bytes := Bytes)).serialize c.rIdx := by
      rw [hr_eq, hmid]
      exact List.mem_append_left _ hmid_u
    exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize c.rIdx u hsn)

private theorem mem_of_getLast?_local {α : Type} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [_], a, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: _ :: _, _, h => List.mem_cons_of_mem x (mem_of_getLast?_local h)

theorem safeMemo2_trState_of_dr_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List Bytes}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts c.ratchetKey ∧
      SafeMemoReal dagSize dagOp dagBytesReal interp S g pts c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemo2Real interp S g pts (DY.Comparse.serialize ls) := by
  have hrecv_eq : ls.state.recv = ls₀.state.recv := congrArg (·.recv) hdr
  have hanchor : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair
    rw [hrecv_eq, hlast]
  obtain ⟨htail_sm2, pfx_tail, htail_sfx⟩ :=
    safeMemo2Real_recvTail (interp := interp) (S := S) (g := g) (pts := pts) hrIdx
  have hck_sm : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts cLast.chainKey :=
    (hrecv cLast (mem_of_getLast?_local hlast)).2
  intro x hx
  rcases serialize_localTR_memo interp S g ls hx with ⟨u, hu, hmx⟩ | ⟨hnai, pfx_sp, hsp⟩
  · have hu_sm2 : SafeMemo2Real interp S g pts u := by
      unfold trStateProxyRoots at hu
      rw [hanchor, hpart] at hu
      dsimp only at hu
      have hpeer : ls.state.peer = ls₀.state.peer := congrArg (·.peer) hdr
      have hmyIk : ls.state.myIk = ls₀.state.myIk := congrArg (·.myIk) hdr
      have hpeerIk : ls.state.peerIk = ls₀.state.peerIk := congrArg (·.peerIk) hdr
      have hrk : ls.state.rk = ls₀.state.rk := congrArg (·.rk) hdr
      have hdhs : ls.state.dhs = ls₀.state.dhs := congrArg (·.dhs) hdr
      have hcks : ls.state.cks = ls₀.state.cks := congrArg (·.cks) hdr
      have hsid : ls.state.sid = ls₀.state.sid := congrArg (·.sid) hdr
      rw [hpeer, hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hrecv_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap] at hu
      rcases hu with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_bool_serialize true u h1)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_bool_serialize false u h2)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowString_party hp_party u h3)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowString_party hp_peer u h4)
      · rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
          exact safeMemoReal_toSafeMemo2Real (hcore _ (by simp))
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize ls.state.ns u h6)
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize ls.state.pn u h7)
      · subst h8; exact safeMemoReal_toSafeMemo2Real (hcore _ (by simp))
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize ls.state.rIdx u h9)
      · rcases h10 with rfl | rfl | rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real hspqr
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_lit_short (ba := ByteArray.empty) (by decide))
        · exact safeMemoReal_toSafeMemo2Real hck_sm
        · exact htail_sm2
      · obtain ⟨c, hc_mem, hc_u⟩ := h11
        rcases hc_u with ((rfl | rfl) | hidx) | hridx
        · exact safeMemoReal_toSafeMemo2Real (hrecv c hc_mem).1
        · exact safeMemoReal_toSafeMemo2Real (hrecv c hc_mem).2
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_uint32_serialize c.index u hidx)
        · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_slowNat_serialize c.rIdx u hridx)
    exact hu_sm2 x hmx
  · rw [hanchor] at hsp
    dsimp only at hsp
    refine Or.inr (Or.inl ⟨hnai,
      Or.inr ⟨pfx_sp ++ gamma interp S g cLast.chainKey ++ pfx_tail, ?_⟩⟩)
    rw [List.append_assoc, List.append_assoc, htail_sfx, hsp]

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
