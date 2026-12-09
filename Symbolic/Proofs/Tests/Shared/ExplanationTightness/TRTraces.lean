/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.ALaCarte.DecidableEq
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

public section

set_option autoImplicit false

open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (TestTracePredicates mkTestTracePredicates FSQueryP PCSQueryP fsQuery_iff_test pcsQuery_iff_test)

/-!
# Triple Ratchet Forward-Secrecy Tightness Traces

Constructs six reachable witness traces (`trCK`, `trCK2`, `trRKPost`, `trRKP2`, `trDC`, `trMK`)
built on `HonestSession.lean` together with reachability, compromise-reduction, `saltDepth`, and
attacker-knowledge lemmas for Triple Ratchet forward-secrecy and post-compromise-security
specification-tightness tests.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRTraces

open Symbolic.Proofs.DyWP.ComposedWP (at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev_false evIdxOf_eq_nil_of_le evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? isCurrentSnapshot_append_self isCurrentSnapshot_append_st_ne messageSentAt_of_at?)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (ak_chain_ck_comm ak_chain_rk ak_dhPk ak_hmac
  ak_lit ak_net ak_seed exposeCks_reach exposeDhs_reach exposeRk_reach exposeSkipped_reach
  isAnyTRExposure mem_trEvIdx not_tr_logged trEvIdx)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (cB cB' coins0 coins1 coins2 dhsA dhsA2
  dhsB1 evIdx ikA ikB isCompromise key0 key1 key2 keys1 m0 m1 m2 mem_evIdx noCompromise_idx
  noCompromise_of_evIdx o1 pqm0 pqm1 pqm2 pqskB seedA1 seedB0 seedB1 seedB1_eq spkB stA0 stA1 stA2
  stA3' stA4 stB0' stB00 stB1 stB2 stB3 t1 t1_eq t1_length t2 t2_eq t2_length t3 t3_eq t3_length t4
  t4_eq t4_length t5 t5_length t5_stA0_at t6 t6_length t6_reach t7 t7_length t7_reach t8 t8_length
  t8_reach t8_stB1_at t9 t9_length t10 t10_length t10_reach t11 t11_length t11_reach t11_stA4_at
  wTr wTr_le_facts)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_not_init)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs
  Runs.messageDecrypt_noRatchet Runs.messageEncrypt StP StT aliceSt aliceTr aliceTrOpt
  createChain_comm dec_ok encMsg encSig encSt encTr encTr_le encTr_len encTr_mk_at encTr_msg_at
  encTr_pq_at encTr_pq_pre encTr_st_at evIdxOf_encTr_pq exposeCksTr exposeDhsTr exposeRkTr
  exposeSkippedTr expose_le expose_len expose_net_at genPQPrekeyTr genSignedPrekeyTr
  isCurrentSnapshot_encTr_ne isCurrentSnapshot_encTr_self mac_ok messageDecrypt_reachable
  messageEncrypt_reachable notInit_recv parse_encMsg ratchetState reach_of_runs recvKey recvSt
  registerIdentityTr rnd runs_cast skipTr skipTr_one)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (ExposedKey IsChainRoot
  compromised_iff_exposedKey_of_noCompromise exposedKey_append_expose exposedKey_encTr
  isChainRoot_createChain_snd not_exposedKey_of_trEvIdx saltDepth)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.KdfExtract DY.Concat DY.Literal
open DY.Libsignal DY.Libsignal.Composed DY.Libsignal.TripleRatchet DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys pqxdhKdf pqxdhIkm pqxdhLabel agree
  AliceHandshakeWasCompromised BobHandshakeWasCompromised NoCompromise HandshakeKeysAt HandshakeWasCompromisedAt)

/-! ## Key-derivation and wire-header knowledge helpers -/

theorem knows_encMsg_ratchetKey {tr : ExecTrace} {st : TRState} {coins pq m : Bytes}
    {i : Nat} (h : tr.MessageSentAt (encMsg st coins pq m) i) :
    (dhPk st.dhs).AttackerKnows tr := by
  have henc := Trace.MessageSentAt_implies_AttackerKnows _ _ _ h
  let keys := trMsgKeys pq (kdfCk st.cks).2
  let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2
  have hsp := Concat.attacker_knows_split (Concat.concat wire (computeMac keys.macKey st.myIk st.peerIk wire)) wire.length tr henc
  rw [Concat.split_concat] at hsp
  exact (DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr hsp.1).1

theorem ak_kdfCk_fst {tr : ExecTrace} {ck : Bytes} (hck : ck.AttackerKnows tr) :
    (kdfCk ck).1.AttackerKnows tr := ak_hmac hck (ak_lit _)

/-! ## Private Trace Shorthands -/

private theorem t7_le_t8 : t7 ≤ t8 := by dsimp only [t8]; dy_le
private theorem t8_le_t9 : t8 ≤ t9 := by dsimp only [t9]; dy_le
private theorem t10_le_t11 : t10 ≤ t11 := by dsimp only [t11]; dy_le
private theorem t8_le_t11 : t8 ≤ t11 := Trace.le_trans _ _ _ t8_le_t9 (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) t10_le_t11)
private theorem t7_le_t11 : t7 ≤ t11 := Trace.le_trans _ _ _ t7_le_t8 t8_le_t11
private theorem t6_le_t11 : t6 ≤ t11 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) t7_le_t11
private theorem t5_le_t10 : t5 ≤ t10 := Trace.le_trans _ _ _ wTr_le_facts.1 (Trace.le_trans _ _ _ t8_le_t9 (encTr_le _ _ _ _ _))
private theorem t6_stA0_at : t6.at? 30 = some (StT "alice" stA0) := at?_mono (encTr_le _ _ _ _ _) t5_stA0_at
private theorem t7_stA0_at : t7.at? 30 = some (StT "alice" stA0) := at?_mono (encTr_le _ _ _ _ _) t6_stA0_at
private theorem t10_stA0_at : t10.at? 30 = some (StT "alice" stA0) := at?_mono t5_le_t10 t5_stA0_at
private theorem t11_stA0_at : t11.at? 30 = some (StT "alice" stA0) := at?_mono t10_le_t11 t10_stA0_at
private theorem t7_stA2_at : t7.at? 43 = some (StT "alice" stA2) := encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length])
private theorem t8_stA2_at : t8.at? 43 = some (StT "alice" stA2) := at?_mono t7_le_t8 t7_stA2_at
private theorem t10_stB3_at : t10.at? 63 = some (StT "bob" stB3) := encTr_st_at t9 "bob" 57 stB2 stB3 key2 (by rw [t9_length]; rfl) (by rw [t9_length])
private theorem t6_mkA0_at : t6.EventLoggedAt (TREvent.MessageKey (stA0.sessionInfo "alice") .sender (kdfCk stA0.cks).2 key0 0 1 30) 35 :=
  eventLoggedAt_of_at? (encTr_mk_at t5 "alice" 30 stA0 key0 _ rfl (by rw [t5_length]))
private theorem t7_mkA1_at : t7.EventLoggedAt (TREvent.MessageKey (stA1.sessionInfo "alice") .sender (kdfCk stA1.cks).2 key1 1 1 36) 42 :=
  eventLoggedAt_of_at? (encTr_mk_at t6 "alice" 36 stA1 key1 _ rfl (by rw [t6_length]))
private theorem t10_mkB0_at : t10.EventLoggedAt (TREvent.MessageKey (stB2.sessionInfo "bob") .sender (kdfCk stB2.cks).2 key2 0 2 57) 62 :=
  eventLoggedAt_of_at? (encTr_mk_at t9 "bob" 57 stB2 key2 _ rfl (by rw [t9_length]))
private theorem t10_msg2_at : t10.at? 64 = some (NetE (encMsg stB2 coins2 key2 m2)) :=
  encTr_msg_at t9 "bob" 57 stB2 coins2 key2 m2 (by rw [t9_length]) (by rw [t9_length]) (by rw [t9_length])

private theorem evIdx_t11_comp : evIdx t11 isCompromise = [] :=
  evIdxOf_eq_nil_of_le wTr_le_facts.2.2.2.2.2.2.2.1 noCompromise_idx

private theorem evIdxOf_encTr_tr_false (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes)
    (p : TREvent → Bool) (hs : ∀ a b c d e, p (.Sent a b c d e) = false)
    (hm : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false) :
    evIdxOf TREvent (encTr tr me stH st pq) p = evIdxOf TREvent tr p := by
  dsimp only [encTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hm _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hs _ _ _ _ _)]; dy_ev_peel

private theorem evIdxOf_t8_tr (p : TREvent → Bool)
    (h1 : ∀ a b c d, p (.InitSession a b c d) = false) (h2 : ∀ a b c d e, p (.Sent a b c d e) = false)
    (h3 : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false) (h4 : ∀ a b c d, p (.DHRatchet a b c d) = false)
    (h5 : ∀ a b c, p (.HonestDH a b c) = false) (h6 : ∀ a b c d e, p (.Received a b c d e) = false)
    (h7 : ∀ a c d g, p (.MessageKey a .receiver c d 0 2 g) = false) : evIdxOf TREvent t8 p = [] := by
  dsimp only [t8]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h7 _ _ _ _), evIdxOf_append_ev_false _ _ _ (h6 _ _ _ _ _)]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h5 _ _ _), evIdxOf_append_ev_false _ _ _ (h4 _ _ _ _)]; dy_ev_peel
  dsimp only [t7, t6]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ h2 h3, evIdxOf_encTr_tr_false _ _ _ _ _ _ h2 h3]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h1 _ _ _ _)]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil _ _

private theorem trEvIdx_t11_noExp : trEvIdx t11 isAnyTRExposure = [] := by
  change evIdxOf TREvent t11 isAnyTRExposure = []
  dsimp only [t11]; dy_ev_peel; dsimp only [t10]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  dsimp only [t9]; dy_ev_peel
  exact evIdxOf_t8_tr _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

private theorem runs_enc {tr : ExecTrace} {me : Participant} {stH pqH ret : Nat} {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st)) (hne : st.ns ≠ u32Max)
    (hpq : (Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1 = pq)
    (hpqH : tr.length + 2 = pqH) (hret : tr.length + 6 = ret) :
    Runs (TripleRatchet.messageEncrypt me stH 32 pqH) tr ret (encTr tr me stH st pq) :=
  runs_cast (Runs.messageEncrypt hst hne (encTr_pq_pre tr st pq hpq hpqH)) hret rfl

/-! ## Witness trace `trCK` -/

@[expose] def trCK : ExecTrace := exposeCksTr t6 "alice" stA0
abbrev mkA0 : Bytes := (kdfCk stA0.cks).2
@[simp] theorem saltDepth_mkA0 : saltDepth mkA0 = 5 := by change saltDepth (kdfCk stA0.cks).2 = 5; simp
theorem trCK_reach : trCK.Reachable reachability := exposeCks_reach t6_reach (stH := 30) t6_stA0_at
theorem trCK_noCompromise : NoCompromise trCK :=
  noCompromise_of_evIdx (by change evIdxOf PQXDHEvent _ _ = _; dsimp only [trCK, exposeCksTr]; dy_ev_peel; exact evIdxOf_eq_nil_of_le t6_le_t11 evIdx_t11_comp)
theorem not_exposedKey_t6 {k : Bytes} : ¬ ExposedKey t6 k := not_exposedKey_of_trEvIdx (evIdxOf_eq_nil_of_le t6_le_t11 trEvIdx_t11_noExp)
theorem trCK_compromised {k : Bytes} (h : (mkTestTracePredicates trCK).Compromised k) : k = stA0.cks :=
  (exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trCK_noCompromise).mp h)).elim (fun h6 => False.elim (not_exposedKey_t6 h6)) id
theorem trCK_messageKey : (mkTestTracePredicates trCK).MessageKey mkA0 :=
  ⟨key0, stA0.sessionInfo "alice", .sender, 0, 1, 30, ⟨35, eventLoggedAt_mono (expose_le _ _ _) t6_mkA0_at⟩⟩
theorem trCK_knows : (mkTestTracePredicates trCK).AttackerKnows mkA0 :=
  ⟨key0, ⟨stA0.sessionInfo "alice", .sender, 0, 1, 30, ⟨35, eventLoggedAt_mono (expose_le _ _ _) t6_mkA0_at⟩⟩,
   .inl (ak_seed (ak_net (expose_net_at t6 _ stA0.cks (by rw [t6_length]))))⟩

/-! ## Witness trace `trCK2` -/

@[expose] def trCK2 : ExecTrace := exposeCksTr t7 "alice" stA0
abbrev mkA1 : Bytes := (kdfCk stA1.cks).2
@[simp] theorem saltDepth_mkA1 : saltDepth mkA1 = 6 := by change saltDepth (kdfCk stA1.cks).2 = 6; simp
theorem trCK2_reach : trCK2.Reachable reachability := exposeCks_reach t7_reach (stH := 30) t7_stA0_at
theorem trCK2_noCompromise : NoCompromise trCK2 :=
  noCompromise_of_evIdx (by change evIdxOf PQXDHEvent _ _ = _; dsimp only [trCK2, exposeCksTr]; dy_ev_peel; exact evIdxOf_eq_nil_of_le t7_le_t11 evIdx_t11_comp)
theorem not_exposedKey_t7 {k : Bytes} : ¬ ExposedKey t7 k := not_exposedKey_of_trEvIdx (evIdxOf_eq_nil_of_le t7_le_t11 trEvIdx_t11_noExp)
theorem trCK2_compromised {k : Bytes} (h : (mkTestTracePredicates trCK2).Compromised k) : k = stA0.cks :=
  (exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trCK2_noCompromise).mp h)).elim (fun h7 => False.elim (not_exposedKey_t7 h7)) id
theorem trCK2_messageKey : (mkTestTracePredicates trCK2).MessageKey mkA1 :=
  ⟨key1, stA1.sessionInfo "alice", .sender, 1, 1, 36, ⟨42, eventLoggedAt_mono (expose_le _ _ _) t7_mkA1_at⟩⟩
theorem trCK2_knows : (mkTestTracePredicates trCK2).AttackerKnows mkA1 :=
  ⟨key1, ⟨stA1.sessionInfo "alice", .sender, 1, 1, 36, ⟨42, eventLoggedAt_mono (expose_le _ _ _) t7_mkA1_at⟩⟩,
   .inl (ak_seed (ak_kdfCk_fst (ak_net (expose_net_at t7 _ stA0.cks (by rw [t7_length])))))⟩

/-! ## Witness trace `trRKPost` -/

@[expose] def tRKP1 : ExecTrace := exposeRkTr t10 "alice" stA0
@[expose] def trRKPost : ExecTrace := exposeDhsTr tRKP1 "alice" stA0
abbrev mkB0 : Bytes := (kdfCk stB2.cks).2
@[simp] theorem saltDepth_mkB0 : saltDepth mkB0 = 7 := by change saltDepth (kdfCk stB2.cks).2 = 7; simp
theorem stB2_cks_eq : stB2.cks = (createChain stA0.rk (dhPk dhsA) dhsB1).2 := by
  show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2 =
    (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsA) dhsB1).2
  rw [createChain_comm keys1.rk dhsA spkB]
theorem trRKPost_reach : trRKPost.Reachable reachability :=
  exposeDhs_reach (exposeRk_reach t10_reach (stH := 30) t10_stA0_at) (stH := 30) (at?_mono (expose_le _ _ _) t10_stA0_at)
theorem trRKPost_noCompromise : NoCompromise trRKPost :=
  noCompromise_of_evIdx (by change evIdxOf PQXDHEvent _ _ = _; dsimp only [trRKPost, tRKP1, exposeDhsTr, exposeRkTr]; dy_ev_peel; exact evIdxOf_eq_nil_of_le t10_le_t11 evIdx_t11_comp)
theorem not_exposedKey_t10 {k : Bytes} : ¬ ExposedKey t10 k := not_exposedKey_of_trEvIdx (evIdxOf_eq_nil_of_le t10_le_t11 trEvIdx_t11_noExp)
theorem trRKPost_compromised {k : Bytes} (h : (mkTestTracePredicates trRKPost).Compromised k) : k = stA0.rk ∨ k = dhsA := by
  rcases exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trRKPost_noCompromise).mp h) with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t10 h0)
    · exact .inl rfl
  · exact .inr rfl
theorem trRKPost_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRKPost).Compromised k) : saltDepth k ≤ 4 := by
  rcases trRKPost_compromised h with rfl | rfl <;> simp
theorem trRKPost_messageKey : (mkTestTracePredicates trRKPost).MessageKey mkB0 :=
  ⟨key2, stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) t10_mkB0_at⟩⟩
theorem trRKPost_knows_mkB0 : mkB0.AttackerKnows trRKPost := by
  have hrk : stA0.rk.AttackerKnows trRKPost := ak_net (at?_mono (expose_le tRKP1 (EvT _) (NetE _)) (expose_net_at t10 (EvT _) stA0.rk rfl))
  have hsk : dhsA.AttackerKnows trRKPost := ak_net (expose_net_at tRKP1 _ dhsA rfl)
  have hpk : (dhPk dhsB1).AttackerKnows trRKPost := knows_encMsg_ratchetKey (messageSentAt_of_at? (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) t10_msg2_at))
  exact ak_seed (stB2_cks_eq ▸ ak_chain_ck_comm hrk hpk hsk)
theorem trRKPost_knows : (mkTestTracePredicates trRKPost).AttackerKnows mkB0 :=
  ⟨key2, ⟨stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) t10_mkB0_at⟩⟩, .inl trRKPost_knows_mkB0⟩

/-! ## Witness trace `trRKP2` -/

abbrev mRKP2 : Bytes := rnd 65 32
abbrev coinsRKP2 : Bytes := rnd 66 32
@[expose] def keyRKP2 : Bytes := (Spqr.spqrSend stB3.spqr coinsRKP2).2.1
@[expose] def tRKP2_0 : ExecTrace := encTr t10 "bob" 63 stB3 keyRKP2
@[expose] def tRKP2_1 : ExecTrace := exposeRkTr tRKP2_0 "alice" stA0
@[expose] def trRKP2 : ExecTrace := exposeDhsTr tRKP2_1 "alice" stA0
abbrev mkB1 : Bytes := (kdfCk stB3.cks).2
@[simp] theorem saltDepth_mkB1 : saltDepth mkB1 = 8 := by change saltDepth (kdfCk stB3.cks).2 = 8; simp
theorem isChainRoot_stB2_cks : IsChainRoot stB2.cks := stB2_cks_eq ▸ isChainRoot_createChain_snd _ _ _
theorem tRKP2_0_runs : Runs (TripleRatchet.messageEncrypt "bob" 63 32 67) t10 71 tRKP2_0 :=
  runs_enc t10_stB3_at (by decide) (by rw [t10_length]; rfl) (by rw [t10_length]) (by rw [t10_length])
theorem tRKP2_0_reach : tRKP2_0.Reachable reachability :=
  reach_of_runs tRKP2_0_runs (messageEncrypt_reachable t10_reach (isCurrentSnapshot_encTr_self t9 "bob" 57 stB2 key2 (by rw [t9_length])))
theorem trRKP2_reach : trRKP2.Reachable reachability :=
  have hst0 := at?_mono (encTr_le _ _ _ _ _) t10_stA0_at
  exposeDhs_reach (exposeRk_reach tRKP2_0_reach (stH := 30) hst0) (stH := 30) (at?_mono (expose_le _ _ _) hst0)
theorem trRKP2_noCompromise : NoCompromise trRKP2 :=
  noCompromise_of_evIdx (by change evIdxOf PQXDHEvent _ _ = _; dsimp only [trRKP2, tRKP2_1, exposeDhsTr, exposeRkTr]; dy_ev_peel; dsimp only [tRKP2_0]; rw [evIdxOf_encTr_pq]; exact evIdxOf_eq_nil_of_le t10_le_t11 evIdx_t11_comp)
theorem trRKP2_compromised {k : Bytes} (h : (mkTestTracePredicates trRKP2).Compromised k) : k = stA0.rk ∨ k = dhsA := by
  rcases exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trRKP2_noCompromise).mp h) with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t10 (exposedKey_encTr h0))
    · exact .inl rfl
  · exact .inr rfl
theorem trRKP2_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRKP2).Compromised k) : saltDepth k ≤ 4 := by
  rcases trRKP2_compromised h with rfl | rfl <;> simp
theorem trRKP2_messageKey : (mkTestTracePredicates trRKP2).MessageKey mkB1 :=
  ⟨keyRKP2, stB3.sessionInfo "bob", .sender, 1, 2, 63, ⟨69, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) (eventLoggedAt_of_at? (encTr_mk_at t10 "bob" 63 stB3 keyRKP2 _ rfl (by rw [t10_length])))⟩⟩
theorem trRKP2_knows_mkB1 : mkB1.AttackerKnows trRKP2 := by
  have hrk : stA0.rk.AttackerKnows trRKP2 := ak_net (at?_mono (expose_le tRKP2_1 (EvT _) (NetE _)) (expose_net_at tRKP2_0 (EvT _) stA0.rk rfl))
  have hsk : dhsA.AttackerKnows trRKP2 := ak_net (expose_net_at tRKP2_1 _ dhsA rfl)
  have hpk : (dhPk dhsB1).AttackerKnows trRKP2 := knows_encMsg_ratchetKey (messageSentAt_of_at? (at?_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))) t10_msg2_at))
  exact ak_seed (ak_kdfCk_fst (stB2_cks_eq ▸ ak_chain_ck_comm hrk hpk hsk))
theorem trRKP2_knows : (mkTestTracePredicates trRKP2).AttackerKnows mkB1 :=
  ⟨keyRKP2, ⟨stB3.sessionInfo "bob", .sender, 1, 2, 63, ⟨69, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) (eventLoggedAt_of_at? (encTr_mk_at t10 "bob" 63 stB3 keyRKP2 _ rfl (by rw [t10_length])))⟩⟩, .inl trRKP2_knows_mkB1⟩

/-! ## Witness trace `trDC` -/

abbrev mDC : Bytes := rnd 72 32
abbrev coinsDC : Bytes := rnd 73 32
@[expose] def keyDC : Bytes := (Spqr.spqrSend stA4.spqr coinsDC).2.1
@[expose] def tDC0 : ExecTrace := encTr t11 "alice" 71 stA4 keyDC
@[expose] def tDC1 : ExecTrace := exposeRkTr tDC0 "alice" stA0
@[expose] def tDC2 : ExecTrace := exposeDhsTr tDC1 "alice" stA0
@[expose] def trDC : ExecTrace := exposeDhsTr tDC2 "bob" stB1
abbrev mkDC : Bytes := (kdfCk stA4.cks).2
@[simp] theorem saltDepth_mkDC : saltDepth mkDC = 9 := by change saltDepth (kdfCk stA4.cks).2 = 9; simp
theorem stA4_cks_eq : stA4.cks = (createChain (createChain stA0.rk (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).2 := rfl
theorem tDC0_runs : Runs (TripleRatchet.messageEncrypt "alice" 71 32 74) t11 78 tDC0 :=
  runs_enc t11_stA4_at (by decide) (by rw [t11_length]; rfl) (by rw [t11_length]) (by rw [t11_length])
theorem tDC0_reach : tDC0.Reachable reachability :=
  reach_of_runs tDC0_runs (messageEncrypt_reachable t11_reach (by dsimp only [t11]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t10_length])))
theorem trDC_reach : trDC.Reachable reachability :=
  have hstA0 := at?_mono (encTr_le _ _ _ _ _) t11_stA0_at
  have hstB1 := at?_mono (Trace.le_trans _ _ _ t8_le_t11 (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)))) t8_stB1_at
  exposeDhs_reach (exposeDhs_reach (exposeRk_reach tDC0_reach (stH := 30) hstA0) (stH := 30) (at?_mono (expose_le _ _ _) hstA0)) (stH := 53) hstB1
theorem trDC_noCompromise : NoCompromise trDC :=
  noCompromise_of_evIdx (by change evIdxOf PQXDHEvent _ _ = _; dsimp only [trDC, tDC2, tDC1, exposeDhsTr, exposeRkTr]; dy_ev_peel; dsimp only [tDC0]; rw [evIdxOf_encTr_pq]; exact evIdx_t11_comp)
theorem not_exposedKey_t11 {k : Bytes} : ¬ ExposedKey t11 k := not_exposedKey_of_trEvIdx trEvIdx_t11_noExp
theorem trDC_compromised {k : Bytes} (h : (mkTestTracePredicates trDC).Compromised k) : k = stA0.rk ∨ k = dhsA ∨ k = dhsB1 := by
  rcases exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trDC_noCompromise).mp h) with h2 | rfl
  · rcases exposedKey_append_expose h2 with h1 | rfl
    · rcases exposedKey_append_expose h1 with h0 | rfl
      · exact False.elim (not_exposedKey_t11 (exposedKey_encTr h0))
      · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
theorem trDC_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trDC).Compromised k) : saltDepth k ≤ 4 := by
  rcases trDC_compromised h with rfl | rfl | rfl <;> simp
theorem trDC_messageKey : (mkTestTracePredicates trDC).MessageKey mkDC :=
  ⟨keyDC, stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨76, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))) (eventLoggedAt_of_at? (encTr_mk_at t11 "alice" 71 stA4 keyDC _ rfl (by rw [t11_length])))⟩⟩
theorem trDC_knows_mkDC : mkDC.AttackerKnows trDC := by
  have hle : tDC0 ≤ trDC := Trace.le_trans _ _ _ (expose_le _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))
  have hrk0 : stA0.rk.AttackerKnows trDC := ak_net (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) (expose_net_at tDC0 _ stA0.rk rfl))
  have hdhsA : dhsA.AttackerKnows trDC := ak_net (at?_mono (expose_le _ _ _) (expose_net_at tDC1 _ dhsA rfl))
  have hdhsB1 : dhsB1.AttackerKnows trDC := ak_net (expose_net_at tDC2 _ dhsB1 rfl)
  have hpkA2 := knows_encMsg_ratchetKey (messageSentAt_of_at? (at?_mono hle (encTr_msg_at t11 "alice" 71 stA4 coinsDC keyDC mDC (by rw [t11_length]) (by rw [t11_length]) (by rw [t11_length]))))
  exact ak_seed (ak_chain_ck_comm (ak_chain_rk hrk0 (ak_dhPk hdhsB1) hdhsA) hpkA2 hdhsB1)
theorem trDC_knows : (mkTestTracePredicates trDC).AttackerKnows mkDC :=
  ⟨keyDC, ⟨stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨76, eventLoggedAt_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))) (eventLoggedAt_of_at? (encTr_mk_at t11 "alice" 71 stA4 keyDC _ rfl (by rw [t11_length])))⟩⟩, .inl trDC_knows_mkDC⟩

/-! ## Witness trace `trMK` -/

@[expose] def isRecvKeyAt (n : UInt32) : TREvent → Bool
  | .MessageKey _ .receiver _ _ n' _ _ => n' == n
  | _ => false

theorem not_receiverKeyUsedB_of_trEvIdx {tr : ExecTrace} {s : SessionInfo} {seed : Bytes} {n : UInt32} {r : Nat}
    (hidx : trEvIdx tr (isRecvKeyAt n) = []) : (!TripleRatchet.receiverKeyUsedB tr s seed n r) = true := by
  suffices h : TripleRatchet.receiverKeyUsedB tr s seed n r = false by simp [h]
  unfold TripleRatchet.receiverKeyUsedB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false]
  intro i _; cases hi : (tr.at? i : Option (ProtocolEvent.ExecEntryT TREvent)) with
  | none => simp
  | some e =>
    rcases e with ⟨ev⟩; cases ev with
    | MessageKey s' dir seed' pq' n' r' pa' => cases dir with
      | receiver => simp only [decide_eq_true_eq]; rintro ⟨rfl, rfl, rfl, rfl⟩; exact not_tr_logged hidx (by simp [isRecvKeyAt]) ⟨i, eventLoggedAt_of_at? hi⟩
      | sender => simp
    | _ => simp

abbrev mMK : Bytes := rnd 54 32
abbrev coinsMK : Bytes := rnd 55 32
@[expose] def keyMK : Bytes := (Spqr.spqrSend stA2.spqr coinsMK).2.1
@[expose] def pqmMK : Bytes := (Spqr.spqrSend stA2.spqr coinsMK).2.2
@[expose] def tMK1 : ExecTrace := encTr t8 "alice" 43 stA2 keyMK
@[expose] def cBMK : RecvChain := { cB' with chainKey := (kdfCk (kdfCk cB'.chainKey).1).1, index := 3 }
@[expose] def seedMK2 : Bytes := (kdfCk (kdfCk cB'.chainKey).1).2
@[expose] def stB2_mk : TRState := { stB1 with recv := [cBMK], spqr := recvSt stB1.spqr pqmMK }

theorem recv_tMK2 : Spqr.spqrRecv stB1.spqr pqmMK 2 = some (stB2_mk.spqr, recvKey stB1.spqr pqmMK) :=
  spqrRecv_not_init _ _ _ (notInit_recv _ _) (bytesToLiteral_spqrSendMsg _ _)

@[expose] def tMK2 : ExecTrace :=
  let tr0 := tMK1.append (NetE (recvKey stB1.spqr pqmMK))
  let trS := tr0.append (EvT (.SkippedKeyStored (stB1.sessionInfo "bob") (dhPk dhsA) 1 seedB1 2 53))
  ((trS.append (EvT (.Received "bob" "alice" (dhPk dhsA) 2 mMK))).append
    (EvT (.MessageKey (stB1.sessionInfo "bob") .receiver seedMK2 keyMK 2 2 53))).append (StT "bob" stB2_mk)

theorem seedMK2_eq : (kdfCk stA2.cks).2 = seedMK2 := by
  show (kdfCk (kdfCk (kdfCk (createChain keys1.rk (dhPk spkB) dhsA).2).1).1).2 =
    (kdfCk (kdfCk (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).1).1).2
  rw [createChain_comm keys1.rk dhsA spkB]

theorem tMK1_runs : Runs (TripleRatchet.messageEncrypt "alice" 43 32 56) t8 60 tMK1 :=
  runs_enc t8_stA2_at (by decide) (by rw [t8_length]; rfl) (by rw [t8_length]) (by rw [t8_length])

theorem tMK2_runs : Runs (TripleRatchet.messageDecrypt "bob" 53 60 56 2) tMK1 65 tMK2 := by
  have hset : setRecvChain stB1.recv cBMK = [cBMK] := by simp [setRecvChain, stB1, cBMK, cB']
  exact runs_cast (Runs.messageDecrypt_noRatchet (st := stB1) (msg := encSig stA2 coinsMK keyMK mMK)
    (t := encMsg stA2 coinsMK keyMK mMK) (c := cB') (c' := cBMK) (pq := keyMK) (seed := seedMK2) (m := mMK)
    (at?_mono (encTr_le _ _ _ _ _) t8_stB1_at)
    (encTr_msg_at t8 "alice" 43 stA2 coinsMK keyMK mMK (by rw [t8_length]) (by rw [t8_length]) (by rw [t8_length]))
    (parse_encMsg _ _ _ _) rfl (by simp [findRecvChain, stB1, encSig, stA2, stA1, encSt, stA0, aliceSt, cB', cB, ratchetState])
    rfl recv_tMK2 (at?_mono (Trace.append_le _ _) (encTr_pq_at t8 "alice" 43 stA2 keyMK keyMK (by rw [t8_length]; rfl) (by rw [t8_length])))
    (mac_ok seedMK2_eq rfl rfl) (dec_ok seedMK2_eq) (stOut := stB2_mk) (by rw [hset]; rfl))
    (by rw [skipTr_one _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t8_length])
    (by rw [skipTr_one _ _ _ _ _ _ rfl]; rfl)

@[expose] def trMK : ExecTrace := exposeSkippedTr tMK2 (stB1.sessionInfo "bob") seedB1 1 2

theorem tMK1_reach : tMK1.Reachable reachability :=
  reach_of_runs tMK1_runs (messageEncrypt_reachable t8_reach (by
    have hcur7 := isCurrentSnapshot_encTr_self t6 "alice" 36 stA1 key1 (by rw [t6_length])
    dsimp only [t8]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) t7_stA2_at) rfl ?_; dy_cur_non_st hcur7))

theorem tMK2_reach : tMK2.Reachable reachability :=
  reach_of_runs tMK2_runs (messageDecrypt_reachable tMK1_reach
    (isCurrentSnapshot_encTr_ne t8_stB1_at rfl (by dsimp only [t8]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t7_length]))))

theorem trMK_reach : trMK.Reachable reachability :=
  exposeSkipped_reach tMK2_reach (skH := 62) (by dsimp only [tMK2, tMK1]; dy_at [t8_length])
    (not_receiverKeyUsedB_of_trEvIdx (by
      change evIdxOf TREvent _ _ = _; dsimp only [tMK2]; dy_ev_peel; dsimp only [tMK1]
      rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
      exact evIdxOf_t8_tr _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)))

theorem trMK_noCompromise : NoCompromise trMK :=
  noCompromise_of_evIdx (by
    change evIdxOf PQXDHEvent _ _ = _; dsimp only [trMK, exposeSkippedTr, tMK2]; dy_ev_peel
    dsimp only [tMK1]; rw [evIdxOf_encTr_pq]; exact evIdxOf_eq_nil_of_le t8_le_t11 evIdx_t11_comp)

theorem not_exposedKey_tMK2 {k : Bytes} : ¬ ExposedKey tMK2 k :=
  not_exposedKey_of_trEvIdx (by
    change evIdxOf TREvent _ _ = _; dsimp only [tMK2]; dy_ev_peel; dsimp only [tMK1]
    rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
    exact evIdxOf_eq_nil_of_le t8_le_t11 trEvIdx_t11_noExp)

theorem trMK_compromised {k : Bytes} (h : (mkTestTracePredicates trMK).Compromised k) : k = mkA1 :=
  (exposedKey_append_expose ((compromised_iff_exposedKey_of_noCompromise trMK_noCompromise).mp h)).elim (fun h2 => False.elim (not_exposedKey_tMK2 h2)) (fun h => h ▸ seedB1_eq.symm)

private theorem t7_le_tMK2 : t7 ≤ tMK2 := Trace.le_trans _ _ _ t7_le_t8 (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dsimp only [tMK2]; dy_le))
theorem trMK_messageKey : (mkTestTracePredicates trMK).MessageKey mkA1 :=
  ⟨key1, stA1.sessionInfo "alice", .sender, 1, 1, 36, ⟨42, eventLoggedAt_mono (Trace.le_trans _ _ _ t7_le_tMK2 (expose_le _ _ _)) t7_mkA1_at⟩⟩
theorem trMK_knows_mkA1 : mkA1.AttackerKnows trMK := by
  show (kdfCk stA1.cks).2.AttackerKnows trMK; rw [seedB1_eq]; exact ak_net (expose_net_at tMK2 _ seedB1 rfl)
theorem trMK_knows : (mkTestTracePredicates trMK).AttackerKnows mkA1 :=
  ⟨key1, ⟨stA1.sessionInfo "alice", .sender, 1, 1, 36, ⟨42, eventLoggedAt_mono (Trace.le_trans _ _ _ t7_le_tMK2 (expose_le _ _ _)) t7_mkA1_at⟩⟩, .inl trMK_knows_mkA1⟩

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRTraces
