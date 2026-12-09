/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Init.Data.String.Defs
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
# Triple Ratchet Post-Compromise Security Tightness Traces

Constructs eight reachable witness traces (`trCK`, `trCK2`, `trMK`, `trRKPre`, `trRKPost`,
`trRKP2`, `trDC`, `trRP`) together with compromise-reduction, `saltDepth`, and attacker-knowledge
lemmas for Triple Ratchet post-compromise security specification-tightness tests.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces

open Symbolic.Proofs.DyWP.ComposedWP (PQXDHEntry at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev_false evIdxOf_nil eventLoggedAt_append_other eventLoggedAt_mono eventLoggedAt_of_at? isCurrentSnapshot_append_self isCurrentSnapshot_append_st_ne x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (ak_chain_ck ak_chain_ck_comm
  ak_chain_rk_comm ak_hmac ak_lit ak_net ak_seed exposeCks_reach exposeDhs_reach exposeRk_reach
  exposeSkipped_reach isAnyTRExposure not_tr_logged trEvIdx trEvIdx_t4)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (cA0 cB cB' cB'' cB2 cB2' coins0 coins1
  coins2 coins3 dhsA dhsA2 dhsB1 dhsB2 ikA ikB key0 key1 key2 key3 keys1 m0 m1 m2 m3 o1 pqm0 pqm1
  pqm2 pqm3 pqskB recv15 seedA1 seedB0 seedB1 seedB3 seedB3_eq spkB stA0 stA1 stA2 stA3' stA4 stA5
  stB00 stB0' stB1 stB2 stB3 stB4' stB5 t1 t2 t3 t4 t4_eq t5 t5_length t5_stA0_at t6 t6_length t7
  t7_length t8 t8_length t8_stB1_at t9 t9_length t10 t10_length t10_reach t11 t11_length
  t11_noCompromise t11_reach t11_stA4_at t1_eq t2_eq t3_eq wTr_le_facts)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_not_init)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs
  Runs.messageDecrypt_ratchet Runs.messageEncrypt StP StT aliceSt aliceTr aliceTrOpt bobSt0
  createChain_comm dec_ok dhPk_rnd_ne encMsg encSig encSt encTr encTr_le encTr_len encTr_mk_at
  encTr_msg_at encTr_pq_at encTr_pq_pre encTr_st_at exposeCksTr exposeDhsTr exposeRkTr
  exposeSkippedTr expose_le expose_len expose_net_at genPQPrekeyTr genSignedPrekeyTr
  isCurrentSnapshot_encTr_ne isCurrentSnapshot_encTr_self mac_ok messageDecrypt_reachable
  messageEncrypt_reachable notInit notInit_send parse_encMsg ratchetState reach_of_runs recvKey
  recvSt registerIdentityTr rnd runs_cast skipTr skipTr_one skipTr_zero)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (ExposedKey IsChainRoot TREntry
  at?_append_cases at?_append_of_lt compromised_iff_exposedKey_of_noCompromise
  eq_of_rootDescends_keys1_rk eq_or_rootDescends_of_createChain_fst eventLogged_append_ev
  eventLogged_append_other exposedKey_append_ev_nonExpose exposedKey_append_expose
  exposedKey_append_other exposedKey_encTr isChainRoot_createChain_snd kdfCk_snd_inj
  not_chainKeyAt_eq_of_root not_exposedKey_of_trEvIdx saltDepth saltDepth_createChain_snd
  saltDepth_kdfCk_snd saltDepth_keys1_rk saltDepth_rnd saltDepth_stA0_rk saltDepth_stA4_cks
  saltDepth_stA4_rk saltDepth_stB1_rk)
open DY DY.Comparse DY.DiffieHellman DY.KdfExtract DY.Concat DY.Literal DY.SymEnc DY.Trunc
open DY.X25519 DY.Spqr DY.TrWire DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys pqxdhKdf pqxdhIkm pqxdhLabel agree NoCompromise)

/-! ## Key-schedule and ancestry identities -/

theorem stB1_rk_eq : stB1.rk = (createChain stA0.rk (dhPk dhsA) dhsB1).1 := by
  show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 =
    (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsA) dhsB1).1
  rw [createChain_comm keys1.rk dhsA spkB]

theorem stB1_cks_eq : stB1.cks = (createChain stA0.rk (dhPk dhsA) dhsB1).2 := by
  show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2 =
    (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsA) dhsB1).2
  rw [createChain_comm keys1.rk dhsA spkB]

theorem stB2_cks_eq : stB2.cks = (createChain stA0.rk (dhPk dhsA) dhsB1).2 := stB1_cks_eq

theorem stA4_rk_eq : stA4.rk = (createChain stB1.rk (dhPk dhsB1) dhsA2).1 := by
  show (createChain (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).1 =
    (createChain (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 (dhPk dhsB1) dhsA2).1
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsB1 dhsA]

theorem stA4_cks_eq : stA4.cks = (createChain stB1.rk (dhPk dhsB1) dhsA2).2 := by
  show (createChain (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).2 =
    (createChain (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 (dhPk dhsB1) dhsA2).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsB1 dhsA]

theorem stB5_cks_eq : stB5.cks = (createChain stA4.rk (dhPk dhsA2) dhsB2).2 := by
  show (createChain (createChain (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 (dhPk dhsA2) dhsB1).1 (dhPk dhsA2) dhsB2).2 =
    (createChain (createChain (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).1 (dhPk dhsA2) dhsB2).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsB1 dhsA, createChain_comm _ dhsA2 dhsB1]

@[simp] theorem saltDepth_stA5_cks : saltDepth stA5.cks = 9 := by change saltDepth (kdfCk stA4.cks).1 = 9; simp
@[simp] theorem saltDepth_stB5_cks : saltDepth stB5.cks = 10 := by rw [stB5_cks_eq, saltDepth_createChain_snd, saltDepth_stA4_rk]

theorem rootDescends_stA0_rk {rk : Bytes} (h : RootDescends rk stA0.rk) : rk = stA0.rk ∨ rk = keys1.rk :=
  (eq_or_rootDescends_of_createChain_fst h).elim .inl (fun h' => .inr (eq_of_rootDescends_keys1_rk h'))

theorem saltDepth_of_rootDescends_stA0_rk {rk : Bytes} (h : RootDescends rk stA0.rk) :
    saltDepth rk = 4 ∨ saltDepth rk = 2 :=
  (rootDescends_stA0_rk h).elim (fun h => h ▸ .inl saltDepth_stA0_rk) (fun h => h ▸ .inr saltDepth_keys1_rk)

theorem knows_encMsg_ratchetKey {tr : ExecTrace} {st : TRState} {coins pq m : Bytes}
    {i : Nat} (h : tr.at? i = some (NetE (encMsg st coins pq m))) :
    (dhPk st.dhs).AttackerKnows tr := by
  have henc := ak_net h
  let keys := trMsgKeys pq (kdfCk st.cks).2
  let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2
  have hsp := Concat.attacker_knows_split (Concat.concat wire (computeMac keys.macKey st.myIk st.peerIk wire)) wire.length tr henc
  rw [Concat.split_concat] at hsp
  exact (DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr hsp.1).1

/-! ### Private Trace Shorthands -/

private theorem t8_le_t9 : t8 ≤ t9 := by dsimp only [t9]; dy_le
private theorem t9_le_t10 : t9 ≤ t10 := encTr_le _ _ _ _ _
private theorem t8_le_t10 : t8 ≤ t10 := Trace.le_trans _ _ _ t8_le_t9 t9_le_t10
private theorem t10_le_t11 : t10 ≤ t11 := by dsimp only [t11]; dy_le
private theorem t5_le_t10 : t5 ≤ t10 := Trace.le_trans _ _ _ wTr_le_facts.1 t8_le_t10
private theorem t7_le_t10 : t7 ≤ t10 := Trace.le_trans _ _ _ (by dsimp only [t8]; dy_le) t8_le_t10
private theorem t10_stA0_at : t10.at? 30 = some (StT "alice" stA0) := at?_mono t5_le_t10 t5_stA0_at
private theorem t11_stA0_at : t11.at? 30 = some (StT "alice" stA0) := at?_mono t10_le_t11 t10_stA0_at
private theorem t10_stB1_at : t10.at? 53 = some (StT "bob" stB1) := at?_mono t8_le_t10 t8_stB1_at
private theorem t11_stB1_at : t11.at? 53 = some (StT "bob" stB1) := at?_mono t10_le_t11 t10_stB1_at
private theorem t10_stB2_at : t10.at? 57 = some (StT "bob" stB2) := at?_mono t9_le_t10 (by dsimp only [t9]; dy_at [t8_length])
private theorem t10_stB3_at : t10.at? 63 = some (StT "bob" stB3) := encTr_st_at t9 "bob" 57 stB2 stB3 key2 (by rw [t9_length]; rfl) (by rw [t9_length])
private theorem t10_stA2_at : t10.at? 43 = some (StT "alice" stA2) := at?_mono t7_le_t10 (encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length]))
private theorem t10_mkB0_at : t10.at? 62 = some (EvT (.MessageKey (stB2.sessionInfo "bob") .sender (kdfCk stB2.cks).2 key2 0 2 57)) := encTr_mk_at t9 "bob" 57 stB2 key2 _ rfl (by rw [t9_length])
private theorem t10_msg2_at : t10.at? 64 = some (NetE (encMsg stB2 coins2 key2 m2)) := encTr_msg_at t9 "bob" 57 stB2 coins2 key2 m2 (by rw [t9_length]) (by rw [t9_length]) (by rw [t9_length])
private theorem t11_msg2_at : t11.at? 64 = some (NetE (encMsg stB2 coins2 key2 m2)) := at?_mono t10_le_t11 t10_msg2_at
private theorem t10_cur_63 : TripleRatchet.isCurrentSnapshot t10 63 = true := isCurrentSnapshot_encTr_self t9 "bob" 57 stB2 key2 (by rw [t9_length])
private theorem t11_cur_71 : TripleRatchet.isCurrentSnapshot t11 71 = true := by dsimp only [t11]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t10_length])
private theorem t10_cur_43 : TripleRatchet.isCurrentSnapshot t10 43 = true := by
  have h7 : TripleRatchet.isCurrentSnapshot t7 43 = true := isCurrentSnapshot_encTr_self t6 "alice" 36 stA1 key1 (by rw [t6_length])
  have s7 : t7.at? 43 = some (StT "alice" stA2) := encTr_st_at t6 "alice" 36 stA1 stA2 key1 (by rw [t6_length]; rfl) (by rw [t6_length])
  have h8 : TripleRatchet.isCurrentSnapshot t8 43 = true := by dsimp only [t8]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) s7) (by decide) ?_; dy_cur_non_st h7
  have h9 : TripleRatchet.isCurrentSnapshot t9 43 = true := by dsimp only [t9]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) (at?_mono (by dsimp only [t8]; dy_le) s7)) (by decide) ?_; dy_cur_non_st h8
  exact isCurrentSnapshot_encTr_ne (at?_mono (Trace.le_trans _ _ _ (by dsimp only [t8]; dy_le) t8_le_t9) s7) (by decide) h9

private theorem noCompromise_append_non_pq {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (h : NoCompromise tr) : NoCompromise (tr.append e) :=
  ⟨fun u k ⟨i, hi⟩ => h.1 u k ⟨i, eventLoggedAt_append_other hnone hi⟩,
   fun u k ⟨i, hi⟩ => h.2.1 u k ⟨i, eventLoggedAt_append_other hnone hi⟩,
   fun u k ⟨i, hi⟩ => h.2.2.1 u k ⟨i, eventLoggedAt_append_other hnone hi⟩,
   fun u k ⟨i, hi⟩ => h.2.2.2.1 u k ⟨i, eventLoggedAt_append_other hnone hi⟩,
   fun ⟨i, hi⟩ => h.2.2.2.2.1 ⟨i, eventLoggedAt_append_other hnone hi⟩,
   fun ⟨i, hi⟩ => h.2.2.2.2.2 ⟨i, eventLoggedAt_append_other hnone hi⟩⟩

private theorem noCompromise_encTr {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState} {pq : Bytes}
    (h : NoCompromise tr) : NoCompromise (encTr tr me stH st pq) := by
  dsimp only [encTr]; repeat (first | exact h | refine noCompromise_append_non_pq rfl ?_)

local macro "dy_nc" h:term : tactic =>
  `(tactic| repeat (first | exact $h | refine noCompromise_append_non_pq rfl ?_))

private theorem t10_noCompromise : NoCompromise t10 :=
  ⟨fun u k ⟨i, hi⟩ => t11_noCompromise.1 u k ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩,
   fun u k ⟨i, hi⟩ => t11_noCompromise.2.1 u k ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩,
   fun u k ⟨i, hi⟩ => t11_noCompromise.2.2.1 u k ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩,
   fun u k ⟨i, hi⟩ => t11_noCompromise.2.2.2.1 u k ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩,
   fun ⟨i, hi⟩ => t11_noCompromise.2.2.2.2.1 ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩,
   fun ⟨i, hi⟩ => t11_noCompromise.2.2.2.2.2 ⟨i, eventLoggedAt_mono t10_le_t11 hi⟩⟩

private theorem evIdxOf_encTr_tr_false (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes)
    (p : TREvent → Bool) (hs : ∀ a b c d e, p (.Sent a b c d e) = false)
    (hm : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false) :
    evIdxOf TREvent (encTr tr me stH st pq) p = evIdxOf TREvent tr p := by
  dsimp only [encTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hm _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hs _ _ _ _ _)]; dy_ev_peel

private theorem evIdxOf_t10_tr (p : TREvent → Bool) (h1 : ∀ a b c d, p (.InitSession a b c d) = false)
    (h2 : ∀ a b c d e, p (.Sent a b c d e) = false) (h3 : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false)
    (h4 : ∀ a b c d, p (.DHRatchet a b c d) = false) (h5 : ∀ a b c, p (.HonestDH a b c) = false)
    (h6 : ∀ a b c d e, p (.Received a b c d e) = false)
    (h7 : ∀ a c d e g, p (.MessageKey a .receiver c d e 2 g) = false) :
    evIdxOf TREvent t10 p = [] := by
  dsimp only [t10]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ h2 h3]
  dsimp only [t9]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h7 _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (h6 _ _ _ _ _)]; dy_ev_peel
  dsimp only [t8]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h7 _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (h6 _ _ _ _ _)]
  dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h5 _ _ _), evIdxOf_append_ev_false _ _ _ (h4 _ _ _ _)]; dy_ev_peel
  dsimp only [t7, t6]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ h2 h3, evIdxOf_encTr_tr_false _ _ _ _ _ _ h2 h3]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel; rw [evIdxOf_append_ev_false _ _ _ (h1 _ _ _ _)]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil _ _

theorem not_exposedKey_t10 {k : Bytes} : ¬ ExposedKey t10 k :=
  not_exposedKey_of_trEvIdx (evIdxOf_t10_tr isAnyTRExposure (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl))

theorem not_exposedKey_t11 {k : Bytes} : ¬ ExposedKey t11 k :=
  not_exposedKey_of_trEvIdx (by
    change evIdxOf TREvent t11 isAnyTRExposure = []; dsimp only [t11]; dy_ev_peel
    exact evIdxOf_t10_tr _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl))

/-! ## Witness trace `trCK` -/

abbrev mkB0 : Bytes := (kdfCk stB2.cks).2
@[simp] theorem saltDepth_mkB0 : saltDepth mkB0 = 7 := by change saltDepth (kdfCk stB2.cks).2 = 7; simp
@[expose] def trCK : ExecTrace := exposeCksTr t10 "bob" stB2
private theorem t10_le_trCK : t10 ≤ trCK := expose_le _ _ _
private theorem trCK_len : trCK.length = 67 := by dsimp only [trCK, exposeCksTr]; rw [expose_len, t10_length]
private theorem trCK_cks_at : trCK.at? 66 = some (NetE stB2.cks) := expose_net_at t10 _ stB2.cks (by rw [t10_length])
theorem trCK_reach : trCK.Reachable reachability := exposeCks_reach (stH := 57) t10_reach t10_stB2_at
theorem trCK_compromised {k : Bytes} (h : (mkTestTracePredicates trCK).Compromised k) : k = stB2.cks := by
  have hexp := (compromised_iff_exposedKey_of_noCompromise (noCompromise_append_non_pq rfl (noCompromise_append_non_pq rfl t10_noCompromise))).mp h
  rcases exposedKey_append_expose hexp with h0 | rfl
  · exact False.elim (not_exposedKey_t10 h0)
  · rfl
theorem trCK_messageKey : (mkTestTracePredicates trCK).MessageKey mkB0 := ⟨key2, stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trCK t10_mkB0_at)⟩⟩
theorem trCK_knows : (mkTestTracePredicates trCK).AttackerKnows mkB0 := ⟨key2, ⟨stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trCK t10_mkB0_at)⟩⟩, .inl (ak_seed (ak_net trCK_cks_at))⟩
theorem trCK_honestDH_dhsB1 : (mkTestTracePredicates trCK).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t10_le_trCK t10_stB1_at, rfl⟩
theorem trCK_honestDH_dhsA : (mkTestTracePredicates trCK).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t10_le_trCK t10_stA0_at, rfl⟩

/-! ## Witness trace `trCK2` -/

abbrev coinsCK2 : Bytes := rnd 68 32
@[expose] def pqCK2 : Bytes := (Spqr.spqrSend stB3.spqr coinsCK2).2.1
@[expose] def trCK2 : ExecTrace := encTr trCK "bob" 63 stB3 pqCK2
abbrev mkB1 : Bytes := (kdfCk stB3.cks).2
@[simp] theorem saltDepth_mkB1 : saltDepth mkB1 = 8 := by change saltDepth (kdfCk stB3.cks).2 = 8; simp
private theorem t10_le_trCK2 : t10 ≤ trCK2 := Trace.le_trans _ _ _ t10_le_trCK (encTr_le _ _ _ _ _)

theorem trCK2_reach : trCK2.Reachable reachability :=
  reach_of_runs (Runs.messageEncrypt (tr := trCK) (stH := 63) (pqH := 69) (st := stB3) (pq := pqCK2)
    (at?_mono t10_le_trCK t10_stB3_at) (by decide) (encTr_pq_pre trCK stB3 pqCK2 (by rw [trCK_len]; rfl) (by rw [trCK_len])))
    (messageEncrypt_reachable trCK_reach (by dsimp only [trCK, exposeCksTr]; dy_cur_non_st t10_cur_63))

theorem trCK2_compromised {k : Bytes} (h : (mkTestTracePredicates trCK2).Compromised k) : k = stB2.cks := by
  have hexp := (compromised_iff_exposedKey_of_noCompromise (noCompromise_encTr (noCompromise_append_non_pq rfl (noCompromise_append_non_pq rfl t10_noCompromise)))).mp h
  rcases exposedKey_append_expose (exposedKey_encTr hexp) with h0 | rfl
  · exact False.elim (not_exposedKey_t10 h0)
  · rfl

private theorem trCK2_mkB1_at : trCK2.at? 71 = some (EvT (.MessageKey (stB3.sessionInfo "bob") .sender mkB1 pqCK2 1 2 63)) :=
  encTr_mk_at trCK "bob" 63 stB3 pqCK2 mkB1 rfl (by rw [trCK_len])
theorem trCK2_messageKey : (mkTestTracePredicates trCK2).MessageKey mkB1 := ⟨pqCK2, stB3.sessionInfo "bob", .sender, 1, 2, 63, ⟨71, eventLoggedAt_of_at? trCK2_mkB1_at⟩⟩
theorem trCK2_knows : (mkTestTracePredicates trCK2).AttackerKnows mkB1 :=
  ⟨pqCK2, ⟨stB3.sessionInfo "bob", .sender, 1, 2, 63, ⟨71, eventLoggedAt_of_at? trCK2_mkB1_at⟩⟩,
   .inl (ak_seed (ak_hmac (ak_net (at?_mono (encTr_le _ _ _ _ _) trCK_cks_at)) (ak_lit _)))⟩
theorem trCK2_honestDH_dhsB1 : (mkTestTracePredicates trCK2).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t10_le_trCK2 t10_stB1_at, rfl⟩
theorem trCK2_honestDH_dhsA : (mkTestTracePredicates trCK2).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t10_le_trCK2 t10_stA0_at, rfl⟩

/-! ## Witness trace `trMK` -/

abbrev mMK1 : Bytes := rnd 65 32
abbrev coinsMK1 : Bytes := rnd 66 32
@[expose] def pqMK1 : Bytes := (Spqr.spqrSend stB3.spqr coinsMK1).2.1
@[expose] def pqmMK1 : Bytes := (Spqr.spqrSend stB3.spqr coinsMK1).2.2
@[expose] def tMK1 : ExecTrace := encTr t10 "bob" 63 stB3 pqMK1
private theorem tMK1_len : tMK1.length = 72 := by dsimp only [tMK1]; rw [encTr_len, t10_length]
abbrev dhsA_mk : Bytes := rnd 72 32
@[expose] def stA_mk' : TRState := (ratchetState stA2 (dhPk dhsB1) dhsA_mk).1
@[expose] def cA_mk : RecvChain := (ratchetState stA2 (dhPk dhsB1) dhsA_mk).2
def cA_mk' : RecvChain := { cA_mk with chainKey := (kdfCk (chainKeyAt cA_mk.chainKey 1)).1, index := 2 }
@[expose] def stA_mk : TRState := { stA_mk' with recv := [cA0, cA_mk'], spqr := recvSt stA2.spqr pqmMK1 }
@[expose] def seedA_mk1 : Bytes := (kdfCk (chainKeyAt cA_mk.chainKey 1)).2
@[expose] def seedA_mk0 : Bytes := (kdfCk cA_mk.chainKey).2

theorem seedA_mk0_eq_mkB0 : seedA_mk0 = mkB0 := by
  show (kdfCk (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).2).2 =
    (kdfCk (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsB1 dhsA]

theorem seedA_mk1_eq_mkB1 : (kdfCk stB3.cks).2 = seedA_mk1 := by
  show (kdfCk (kdfCk (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2).1).2 =
    (kdfCk (kdfCk (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1) dhsA).2).1).2
  rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsA dhsB1]

theorem recv_tMK2 : Spqr.spqrRecv stA_mk'.spqr pqmMK1 2 = some (stA_mk.spqr, recvKey stA2.spqr pqmMK1) :=
  spqrRecv_not_init _ _ _ (notInit_send stA1.spqr coins1) (bytesToLiteral_spqrSendMsg stB3.spqr coinsMK1)

@[expose] def tMK2 : ExecTrace :=
  let tr1 := (((tMK1.append (RndE 32)).append (NetE (recvKey stA2.spqr pqmMK1))).append
    (EvT (.DHRatchet "alice" "bob" (dhPk dhsB1) (dhPk dhsA_mk)))).append
    (EvT (.HonestDH (stA_mk'.sessionInfo "alice") dhsA_mk 1))
  let trS := skipTr tr1 (stA_mk'.sessionInfo "alice") (dhPk dhsB1) cA_mk 43 1
  ((trS.append (EvT (.Received "alice" "bob" (dhPk dhsB1) 1 mMK1))).append
    (EvT (.MessageKey (stA_mk'.sessionInfo "alice") .receiver seedA_mk1 pqMK1 1 3 43))).append (StT "alice" stA_mk)

private theorem tMK2_eq : tMK2 = ((((((((tMK1.append (RndE 32)).append (NetE (recvKey stA2.spqr pqmMK1))).append
        (EvT (.DHRatchet "alice" "bob" (dhPk dhsB1) (dhPk dhsA_mk)))).append
        (EvT (.HonestDH (stA_mk'.sessionInfo "alice") dhsA_mk 1))).append
        (EvT (.SkippedKeyStored (stA_mk'.sessionInfo "alice") (dhPk dhsB1) 0 seedA_mk0 3 43))).append
        (EvT (.Received "alice" "bob" (dhPk dhsB1) 1 mMK1))).append
        (EvT (.MessageKey (stA_mk'.sessionInfo "alice") .receiver seedA_mk1 pqMK1 1 3 43))).append
        (StT "alice" stA_mk)) := by dsimp only [tMK2]; rw [skipTr_one _ _ _ _ _ _ rfl]; rfl

private theorem tMK2_len : tMK2.length = 80 := by rw [tMK2_eq]; simp only [dylean_trace_simps, tMK1_len]
private theorem t10_le_tMK2 : t10 ≤ tMK2 := by rw [tMK2_eq]; exact Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (by dy_le)

theorem tMK2_runs : Runs (TripleRatchet.messageDecrypt "alice" 43 71 67 2) tMK1 79 tMK2 := by
  have hne : dhPk spkB ≠ dhPk dhsB1 := dhPk_rnd_ne (by decide)
  have ho1 : o1.spk = dhPk spkB := rfl
  have hset : setRecvChain stA_mk'.recv cA_mk' = [cA0, cA_mk'] := by
    simp [setRecvChain, stA_mk', ratchetState, cA_mk', cA_mk, stA2, stA1, encSt, stA0, aliceSt, cA0, ho1, hne, maxReceiverChains]
  have hfind : findRecvChain stA2.recv (dhPk dhsB1) = none := by simp [findRecvChain, stA2, stA1, encSt, stA0, aliceSt, ho1, hne]
  exact runs_cast (Runs.messageDecrypt_ratchet (st := stA2) (st' := stA_mk') (c := cA_mk) (c' := cA_mk')
    (msg := encSig stB3 coinsMK1 pqMK1 mMK1) (t := encMsg stB3 coinsMK1 pqMK1 mMK1) (pq := pqMK1) (seed := seedA_mk1) (m := mMK1)
    (at?_mono (encTr_le _ _ _ _ _) t10_stA2_at) (encTr_msg_at t10 "bob" 63 stB3 coinsMK1 pqMK1 mMK1 (by rw [t10_length]) (by rw [t10_length]) (by rw [t10_length]))
    (parse_encMsg _ _ _ _) rfl hfind (x25519LowOrder_dhPk dhsB1) (by simp only [dylean_trace_simps, t10_length]; rfl) rfl recv_tMK2
    (at?_mono (expose_le _ _ _) (encTr_pq_at t10 "bob" 63 stB3 pqMK1 pqMK1 (by rw [t10_length]; rfl) (by rw [t10_length])))
    (mac_ok seedA_mk1_eq_mkB1 rfl rfl) (dec_ok seedA_mk1_eq_mkB1) (stOut := stA_mk) (by rw [hset]; rfl))
    (by rw [skipTr_one _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t10_length])
    (by rfl)

private def isRecvKeyAt (n : UInt32) (r : Nat) : TREvent → Bool
  | .MessageKey _ .receiver _ _ n' r' _ => decide (n' = n ∧ r' = r)
  | _ => false

private theorem receiverKeyUsedB_false_of_trEvIdx {tr : ExecTrace} {s : SessionInfo} {seed : Bytes} {n : UInt32} {r : Nat}
    (hno : trEvIdx tr (isRecvKeyAt n r) = []) : (!TripleRatchet.receiverKeyUsedB tr s seed n r) = true := by
  suffices h : TripleRatchet.receiverKeyUsedB tr s seed n r = false by simp [h]
  unfold TripleRatchet.receiverKeyUsedB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false]
  intro i _; cases hi : (tr.at? i : Option TREntry) with
  | none => simp
  | some e =>
    rcases e with ⟨ev⟩; cases ev with
    | MessageKey s' dir seed' pq' n' r' pa' => cases dir with
      | receiver => simp only [decide_eq_true_eq]; rintro ⟨rfl, rfl, rfl, rfl⟩; exact not_tr_logged hno (by simp [isRecvKeyAt]) ⟨i, eventLoggedAt_of_at? hi⟩
      | sender => simp
    | _ => simp

@[expose] def trMK : ExecTrace := exposeSkippedTr tMK2 (stA_mk'.sessionInfo "alice") seedA_mk0 0 3

theorem trMK_reach : trMK.Reachable reachability := by
  have r1 := reach_of_runs (Runs.messageEncrypt (tr := t10) (stH := 63) (pqH := 67) (st := stB3) (pq := pqMK1)
    t10_stB3_at (by decide) (encTr_pq_pre t10 stB3 pqMK1 (by rw [t10_length]; rfl) (by rw [t10_length])))
    (messageEncrypt_reachable t10_reach t10_cur_63)
  have r2 := reach_of_runs tMK2_runs (messageDecrypt_reachable r1 (isCurrentSnapshot_encTr_ne t10_stA2_at (by decide) t10_cur_43))
  have hno03 : trEvIdx tMK2 (isRecvKeyAt 0 3) = [] := by
    change evIdxOf TREvent _ _ = _; rw [tMK2_eq]; dy_ev_peel
    dsimp only [tMK1]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
    exact evIdxOf_t10_tr _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => by simp [isRecvKeyAt])
  exact exposeSkipped_reach (skH := 76) r2 (by rw [tMK2_eq]; dy_at [tMK1_len]) (receiverKeyUsedB_false_of_trEvIdx hno03)

theorem not_exposedKey_tMK2 {k : Bytes} : ¬ ExposedKey tMK2 k :=
  not_exposedKey_of_trEvIdx (by
    change evIdxOf TREvent _ _ = _; rw [tMK2_eq]; dy_ev_peel
    dsimp only [tMK1]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
    exact evIdxOf_t10_tr _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl))

theorem trMK_compromised {k : Bytes} (h : (mkTestTracePredicates trMK).Compromised k) : k = mkB0 := by
  have hnc_mk2 : NoCompromise tMK2 := by rw [tMK2_eq]; dy_nc (noCompromise_encTr t10_noCompromise)
  have hexp := (compromised_iff_exposedKey_of_noCompromise (noCompromise_append_non_pq rfl (noCompromise_append_non_pq rfl hnc_mk2))).mp h
  rcases exposedKey_append_expose hexp with h0 | rfl
  · exact False.elim (not_exposedKey_tMK2 h0)
  · exact seedA_mk0_eq_mkB0

private theorem t10_le_trMK : t10 ≤ trMK := Trace.le_trans _ _ _ t10_le_tMK2 (expose_le _ _ _)
theorem trMK_messageKey : (mkTestTracePredicates trMK).MessageKey mkB0 := ⟨key2, stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trMK t10_mkB0_at)⟩⟩
theorem trMK_knows : (mkTestTracePredicates trMK).AttackerKnows mkB0 :=
  ⟨key2, ⟨stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trMK t10_mkB0_at)⟩⟩,
   .inl (seedA_mk0_eq_mkB0 ▸ ak_net (expose_net_at tMK2 _ seedA_mk0 (by rw [tMK2_len])))⟩
theorem trMK_honestDH_dhsB1 : (mkTestTracePredicates trMK).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t10_le_trMK t10_stB1_at, rfl⟩
theorem trMK_honestDH_dhsA : (mkTestTracePredicates trMK).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t10_le_trMK t10_stA0_at, rfl⟩

/-! ## Witness trace `trRKPre` -/

@[expose] def trRKPre1 : ExecTrace := exposeRkTr t10 "alice" stA0
@[expose] def trRKPre : ExecTrace := exposeDhsTr trRKPre1 "alice" stA0
private theorem t10_le_trRKPre : t10 ≤ trRKPre := Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)
theorem trRKPre_reach : trRKPre.Reachable reachability :=
  exposeDhs_reach (stH := 30) (exposeRk_reach (stH := 30) t10_reach t10_stA0_at) (at?_mono (expose_le _ _ _) t10_stA0_at)
theorem trRKPre_compromised {k : Bytes} (h : (mkTestTracePredicates trRKPre).Compromised k) : k = stA0.rk ∨ k = dhsA := by
  have hexp := (compromised_iff_exposedKey_of_noCompromise (by dsimp only [trRKPre, exposeDhsTr, trRKPre1, exposeRkTr]; dy_nc t10_noCompromise)).mp h
  rcases exposedKey_append_expose hexp with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t10 h0)
    · exact .inl rfl
  · exact .inr rfl
theorem trRKPre_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRKPre).Compromised k) : saltDepth k = 4 ∨ saltDepth k = 0 :=
  (trRKPre_compromised h).elim (fun h => h ▸ .inl saltDepth_stA0_rk) (fun h => h ▸ .inr (saltDepth_rnd 24 32))
theorem trRKPre_messageKey : (mkTestTracePredicates trRKPre).MessageKey mkB0 := ⟨key2, stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trRKPre t10_mkB0_at)⟩⟩
theorem trRKPre_knows : (mkTestTracePredicates trRKPre).AttackerKnows mkB0 := by
  have hrk : stA0.rk.AttackerKnows trRKPre := ak_net (at?_mono (expose_le _ _ _) (expose_net_at t10 _ stA0.rk (by rw [t10_length])))
  have hdhsA : dhsA.AttackerKnows trRKPre := ak_net (expose_net_at trRKPre1 _ dhsA rfl)
  have hpkB1 := knows_encMsg_ratchetKey (i := 64) (at?_mono t10_le_trRKPre t10_msg2_at)
  exact ⟨key2, ⟨stB2.sessionInfo "bob", .sender, 0, 2, 57, ⟨62, eventLoggedAt_of_at? (at?_mono t10_le_trRKPre t10_mkB0_at)⟩⟩,
    .inl (ak_seed (stB2_cks_eq ▸ ak_chain_ck_comm hrk hpkB1 hdhsA))⟩
theorem trRKPre_honestDH_dhsB1 : (mkTestTracePredicates trRKPre).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t10_le_trRKPre t10_stB1_at, rfl⟩
theorem trRKPre_honestDH_dhsA : (mkTestTracePredicates trRKPre).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t10_le_trRKPre t10_stA0_at, rfl⟩

/-! ## Witness trace `trRKPost` -/

@[expose] def trRKPost1 : ExecTrace := exposeRkTr t11 "bob" stB1
@[expose] def trRKPost2 : ExecTrace := exposeDhsTr trRKPost1 "bob" stB1
@[expose] def trRKPost : ExecTrace := encTr trRKPost2 "alice" 71 stA4 key3
private theorem trRKPost2_len : trRKPost2.length = 76 := by dsimp only [trRKPost2, trRKPost1, exposeDhsTr, exposeRkTr]; rw [expose_len, expose_len, t11_length]
private theorem trRKPost_len : trRKPost.length = 83 := by dsimp only [trRKPost]; rw [encTr_len, trRKPost2_len]
private theorem t11_le_trRKPost2 : t11 ≤ trRKPost2 := Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)
private theorem t11_le_trRKPost : t11 ≤ trRKPost := Trace.le_trans _ _ _ t11_le_trRKPost2 (encTr_le _ _ _ _ _)
abbrev mkA4_0 : Bytes := (kdfCk stA4.cks).2
@[simp] theorem saltDepth_mkA4_0 : saltDepth mkA4_0 = 9 := by change saltDepth (kdfCk stA4.cks).2 = 9; simp

theorem trRKPost_reach : trRKPost.Reachable reachability :=
  have r2 := exposeDhs_reach (stH := 53) (exposeRk_reach (stH := 53) t11_reach t11_stB1_at) (at?_mono (expose_le _ _ _) t11_stB1_at)
  reach_of_runs (Runs.messageEncrypt (tr := trRKPost2) (stH := 71) (pqH := 78) (st := stA4) (pq := key3)
    (at?_mono t11_le_trRKPost2 t11_stA4_at) (by decide) (encTr_pq_pre trRKPost2 stA4 key3 (by rw [trRKPost2_len]; rfl) (by rw [trRKPost2_len])))
    (messageEncrypt_reachable r2 (by dsimp only [trRKPost2, exposeDhsTr, trRKPost1, exposeRkTr]; dy_cur_non_st t11_cur_71))

private theorem trRKPost_noCompromise : NoCompromise trRKPost :=
  noCompromise_encTr (by dsimp only [trRKPost2, exposeDhsTr, trRKPost1, exposeRkTr]; dy_nc t11_noCompromise)

theorem trRKPost_compromised {k : Bytes} (h : (mkTestTracePredicates trRKPost).Compromised k) : k = stB1.rk ∨ k = dhsB1 := by
  rcases exposedKey_append_expose (exposedKey_encTr ((compromised_iff_exposedKey_of_noCompromise trRKPost_noCompromise).mp h)) with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t11 h0)
    · exact .inl rfl
  · exact .inr rfl

theorem trRKPost_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRKPost).Compromised k) : saltDepth k = 6 ∨ saltDepth k = 0 :=
  (trRKPost_compromised h).elim (fun h => h ▸ .inl saltDepth_stB1_rk) (fun h => h ▸ .inr (saltDepth_rnd 45 32))

private theorem trRKPost_mkA4_0_at : trRKPost.at? 80 = some (EvT (.MessageKey (stA4.sessionInfo "alice") .sender mkA4_0 key3 0 3 71)) :=
  encTr_mk_at trRKPost2 "alice" 71 stA4 key3 mkA4_0 rfl (by rw [trRKPost2_len])
private theorem trRKPost_rk73_at : trRKPost.at? 73 = some (NetE stB1.rk) :=
  at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (encTr_le _ _ _ _ _)) (expose_net_at t11 _ stB1.rk (by rw [t11_length]))
private theorem trRKPost_dhs75_at : trRKPost.at? 75 = some (NetE dhsB1) :=
  at?_mono (encTr_le _ _ _ _ _) (expose_net_at trRKPost1 _ dhsB1 (by dsimp only [trRKPost1, exposeRkTr]; rw [expose_len, t11_length]))
private theorem trRKPost_msg82_at : trRKPost.at? 82 = some (NetE (encMsg stA4 coins3 key3 m3)) :=
  encTr_msg_at trRKPost2 "alice" 71 stA4 coins3 key3 m3 (by rw [trRKPost2_len]) (by rw [trRKPost2_len]) (by rw [trRKPost2_len])

theorem trRKPost_messageKey : (mkTestTracePredicates trRKPost).MessageKey mkA4_0 := ⟨key3, stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨80, eventLoggedAt_of_at? trRKPost_mkA4_0_at⟩⟩
theorem trRKPost_knows_cks : stA4.cks.AttackerKnows trRKPost :=
  stA4_cks_eq ▸ ak_chain_ck_comm (ak_net trRKPost_rk73_at) (knows_encMsg_ratchetKey trRKPost_msg82_at) (ak_net trRKPost_dhs75_at)
theorem trRKPost_knows : (mkTestTracePredicates trRKPost).AttackerKnows mkA4_0 :=
  ⟨key3, ⟨stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨80, eventLoggedAt_of_at? trRKPost_mkA4_0_at⟩⟩, .inl (ak_seed trRKPost_knows_cks)⟩
theorem trRKPost_honestDH_dhsB1 : (mkTestTracePredicates trRKPost).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t11_le_trRKPost t11_stB1_at, rfl⟩
theorem trRKPost_honestDH_dhsA : (mkTestTracePredicates trRKPost).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t11_le_trRKPost t11_stA0_at, rfl⟩

/-! ## Witness trace `trRKP2` -/

abbrev coinsRKP2 : Bytes := rnd 84 32
@[expose] def pqRKP2 : Bytes := (Spqr.spqrSend stA5.spqr coinsRKP2).2.1
@[expose] def trRKP2 : ExecTrace := encTr trRKPost "alice" 81 stA5 pqRKP2
abbrev mkA4_1 : Bytes := (kdfCk stA5.cks).2
@[simp] theorem saltDepth_mkA4_1 : saltDepth mkA4_1 = 10 := by change saltDepth (kdfCk stA5.cks).2 = 10; simp
private theorem t11_le_trRKP2 : t11 ≤ trRKP2 := Trace.le_trans _ _ _ t11_le_trRKPost (encTr_le _ _ _ _ _)

theorem trRKP2_reach : trRKP2.Reachable reachability :=
  reach_of_runs (Runs.messageEncrypt (tr := trRKPost) (stH := 81) (pqH := 85) (st := stA5) (pq := pqRKP2)
    (encTr_st_at trRKPost2 "alice" 71 stA4 stA5 key3 (by rw [trRKPost2_len]; rfl) (by rw [trRKPost2_len])) (by decide)
    (encTr_pq_pre trRKPost stA5 pqRKP2 (by rw [trRKPost_len]; rfl) (by rw [trRKPost_len])))
    (messageEncrypt_reachable trRKPost_reach (isCurrentSnapshot_encTr_self trRKPost2 "alice" 71 stA4 key3 (by rw [trRKPost2_len])))

theorem trRKP2_compromised {k : Bytes} (h : (mkTestTracePredicates trRKP2).Compromised k) : k = stB1.rk ∨ k = dhsB1 := by
  rcases exposedKey_append_expose (exposedKey_encTr (exposedKey_encTr ((compromised_iff_exposedKey_of_noCompromise (noCompromise_encTr trRKPost_noCompromise)).mp h))) with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t11 h0)
    · exact .inl rfl
  · exact .inr rfl
theorem trRKP2_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRKP2).Compromised k) : saltDepth k = 6 ∨ saltDepth k = 0 :=
  (trRKP2_compromised h).elim (fun h => h ▸ .inl saltDepth_stB1_rk) (fun h => h ▸ .inr (saltDepth_rnd 45 32))
private theorem trRKP2_mkA4_1_at : trRKP2.at? 87 = some (EvT (.MessageKey (stA5.sessionInfo "alice") .sender mkA4_1 pqRKP2 1 3 81)) :=
  encTr_mk_at trRKPost "alice" 81 stA5 pqRKP2 mkA4_1 rfl (by rw [trRKPost_len])
theorem trRKP2_messageKey : (mkTestTracePredicates trRKP2).MessageKey mkA4_1 := ⟨pqRKP2, stA5.sessionInfo "alice", .sender, 1, 3, 81, ⟨87, eventLoggedAt_of_at? trRKP2_mkA4_1_at⟩⟩
theorem trRKP2_knows : (mkTestTracePredicates trRKP2).AttackerKnows mkA4_1 :=
  ⟨pqRKP2, ⟨stA5.sessionInfo "alice", .sender, 1, 3, 81, ⟨87, eventLoggedAt_of_at? trRKP2_mkA4_1_at⟩⟩,
   .inl (ak_seed (ak_hmac (stA4_cks_eq ▸ ak_chain_ck_comm (ak_net (at?_mono (encTr_le _ _ _ _ _) trRKPost_rk73_at))
     (knows_encMsg_ratchetKey (at?_mono (encTr_le _ _ _ _ _) trRKPost_msg82_at))
     (ak_net (at?_mono (encTr_le _ _ _ _ _) trRKPost_dhs75_at))) (ak_lit _)))⟩
theorem trRKP2_honestDH_dhsB1 : (mkTestTracePredicates trRKP2).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t11_le_trRKP2 t11_stB1_at, rfl⟩
theorem trRKP2_honestDH_dhsA : (mkTestTracePredicates trRKP2).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t11_le_trRKP2 t11_stA0_at, rfl⟩
theorem isChainRoot_stA4_cks : IsChainRoot stA4.cks := stA4_cks_eq ▸ isChainRoot_createChain_snd _ _ _
theorem trRKP2_not_ck {ck : Bytes} (hDM : DerivesMsgKey ck mkA4_1) (hComp : (mkTestTracePredicates trRKP2).Compromised ck) : False := by
  rcases hDM with ⟨steps, hmk⟩
  have h : chainKeyAt stA4.cks 1 = chainKeyAt ck steps := kdfCk_snd_inj hmk
  have hd := trRKP2_compromised_saltDepth hComp
  exact not_chainKeyAt_eq_of_root isChainRoot_stA4_cks (by rw [saltDepth_stA4_cks]; omega) h

/-! ## Witness trace `trDC` -/

@[expose] def trDC1 : ExecTrace := exposeRkTr t11 "alice" stA0
@[expose] def trDC2 : ExecTrace := exposeDhsTr trDC1 "alice" stA0
@[expose] def trDC3 : ExecTrace := exposeDhsTr trDC2 "alice" stA4
abbrev coinsDC : Bytes := rnd 79 32
@[expose] def pqDC : Bytes := (Spqr.spqrSend stA4.spqr coinsDC).2.1
@[expose] def trDC : ExecTrace := encTr trDC3 "alice" 71 stA4 pqDC
private theorem trDC3_len : trDC3.length = 78 := by dsimp only [trDC3, trDC2, trDC1, exposeDhsTr, exposeRkTr]; rw [expose_len, expose_len, expose_len, t11_length]
private theorem t11_le_trDC2 : t11 ≤ trDC2 := Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)
private theorem t11_le_trDC3 : t11 ≤ trDC3 := Trace.le_trans _ _ _ t11_le_trDC2 (expose_le _ _ _)
private theorem t11_le_trDC : t11 ≤ trDC := Trace.le_trans _ _ _ t11_le_trDC3 (encTr_le _ _ _ _ _)

theorem trDC_reach : trDC.Reachable reachability :=
  have r3 := exposeDhs_reach (stH := 71) (exposeDhs_reach (stH := 30) (exposeRk_reach (stH := 30) t11_reach t11_stA0_at) (at?_mono (expose_le _ _ _) t11_stA0_at)) (at?_mono t11_le_trDC2 t11_stA4_at)
  reach_of_runs (Runs.messageEncrypt (tr := trDC3) (stH := 71) (pqH := 80) (st := stA4) (pq := pqDC)
    (at?_mono t11_le_trDC3 t11_stA4_at) (by decide) (encTr_pq_pre trDC3 stA4 pqDC (by rw [trDC3_len]; rfl) (by rw [trDC3_len])))
    (messageEncrypt_reachable r3 (by dsimp only [trDC3, exposeDhsTr, trDC2, trDC1, exposeRkTr]; dy_cur_non_st t11_cur_71))

theorem trDC_compromised {k : Bytes} (h : (mkTestTracePredicates trDC).Compromised k) : k = stA0.rk ∨ k = dhsA ∨ k = dhsA2 := by
  have hnc : NoCompromise trDC := noCompromise_encTr (by dsimp only [trDC3, exposeDhsTr, trDC2, trDC1, exposeRkTr]; dy_nc t11_noCompromise)
  rcases exposedKey_append_expose (exposedKey_encTr ((compromised_iff_exposedKey_of_noCompromise hnc).mp h)) with h2 | rfl
  · rcases exposedKey_append_expose h2 with h1 | rfl
    · rcases exposedKey_append_expose h1 with h0 | rfl
      · exact False.elim (not_exposedKey_t11 h0)
      · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem trDC_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trDC).Compromised k) : saltDepth k = 4 ∨ saltDepth k = 0 := by
  rcases trDC_compromised h with rfl | rfl | rfl
  · exact .inl saltDepth_stA0_rk
  · exact .inr (saltDepth_rnd 24 32)
  · exact .inr (saltDepth_rnd 65 32)

private theorem trDC_mkA4_0_at : trDC.at? 82 = some (EvT (.MessageKey (stA4.sessionInfo "alice") .sender mkA4_0 pqDC 0 3 71)) :=
  encTr_mk_at trDC3 "alice" 71 stA4 pqDC mkA4_0 rfl (by rw [trDC3_len])
theorem trDC_messageKey : (mkTestTracePredicates trDC).MessageKey mkA4_0 := ⟨pqDC, stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨82, eventLoggedAt_of_at? trDC_mkA4_0_at⟩⟩
theorem trDC_knows : (mkTestTracePredicates trDC).AttackerKnows mkA4_0 := by
  have hrkA0 : stA0.rk.AttackerKnows trDC := ak_net (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (Trace.le_trans _ _ _ (expose_le _ _ _) (encTr_le _ _ _ _ _))) (expose_net_at t11 _ stA0.rk rfl))
  have hdhsA : dhsA.AttackerKnows trDC := ak_net (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (encTr_le _ _ _ _ _)) (expose_net_at trDC1 _ dhsA rfl))
  have hdhsA2 : dhsA2.AttackerKnows trDC := ak_net (at?_mono (encTr_le _ _ _ _ _) (expose_net_at trDC2 _ dhsA2 rfl))
  have hpkB1 := knows_encMsg_ratchetKey (i := 64) (at?_mono t11_le_trDC t11_msg2_at)
  exact ⟨pqDC, ⟨stA4.sessionInfo "alice", .sender, 0, 3, 71, ⟨82, eventLoggedAt_of_at? trDC_mkA4_0_at⟩⟩,
    .inl (ak_seed (stA4_cks_eq ▸ ak_chain_ck (stB1_rk_eq ▸ ak_chain_rk_comm hrkA0 hpkB1 hdhsA) hpkB1 hdhsA2))⟩
theorem trDC_honestDH_dhsA2 : (mkTestTracePredicates trDC).HonestDH dhsA2 := .inr ⟨"alice", stA4, 71, at?_mono t11_le_trDC t11_stA4_at, rfl⟩
theorem trDC_honestDH_dhsB1 : (mkTestTracePredicates trDC).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t11_le_trDC t11_stB1_at, rfl⟩

/-! ## Witness trace `trRP` -/

def trRP1 : ExecTrace := exposeRkTr t11 "alice" stA4
def trRP2 : ExecTrace := exposeDhsTr trRP1 "alice" stA4
def trRP3 : ExecTrace := encTr trRP2 "alice" 71 stA4 key3
private theorem trRP2_len : trRP2.length = 76 := by dsimp only [trRP2, trRP1, exposeDhsTr, exposeRkTr]; rw [expose_len, expose_len, t11_length]
private theorem trRP3_len : trRP3.length = 83 := by dsimp only [trRP3]; rw [encTr_len, trRP2_len]
private theorem t11_le_trRP2 : t11 ≤ trRP2 := Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)
private theorem t11_le_trRP3 : t11 ≤ trRP3 := Trace.le_trans _ _ _ t11_le_trRP2 (encTr_le _ _ _ _ _)

def trRP4 : ExecTrace :=
  let tr1 := (((trRP3.append (RndE 32)).append (NetE (recvKey stB3.spqr pqm3))).append
    (EvT (.DHRatchet "bob" "alice" (dhPk dhsA2) (dhPk dhsB2)))).append
    (EvT (.HonestDH (stB4'.sessionInfo "bob") dhsB2 2))
  ((tr1.append (EvT (.Received "bob" "alice" (dhPk dhsA2) 0 m3))).append
    (EvT (.MessageKey (stB4'.sessionInfo "bob") .receiver seedB3 key3 0 4 63))).append (StT "bob" stB5)

private theorem trRP4_len : trRP4.length = 90 := by dsimp only [trRP4]; simp only [dylean_trace_simps, trRP3_len]
private theorem trRP3_le_trRP4 : trRP3 ≤ trRP4 := by dsimp only [trRP4]; dy_le

theorem trRP4_runs : Runs (TripleRatchet.messageDecrypt "bob" 63 82 78 3) trRP3 89 trRP4 := by
  have hne : dhPk dhsA ≠ dhPk dhsA2 := dhPk_rnd_ne (by decide)
  have hset : setRecvChain stB4'.recv cB2' = [cB'', cB2'] := by
    simp [setRecvChain, stB4', ratchetState, cB2', cB2, stB3, encSt, stB2, cB'', cB', cB, stB00, bobSt0, encSig, stA0, aliceSt, hne, maxReceiverChains]
  have hfind : findRecvChain stB3.recv (dhPk dhsA2) = none := by
    simp [findRecvChain, stB3, encSt, stB2, cB'', cB', cB, stB00, bobSt0, ratchetState, encSig, stA0, aliceSt, hne]
  exact runs_cast (Runs.messageDecrypt_ratchet (st := stB3) (st' := stB4') (c := cB2) (c' := cB2')
    (msg := encSig stA4 coins3 key3 m3) (t := encMsg stA4 coins3 key3 m3) (pq := key3) (seed := seedB3) (m := m3)
    (at?_mono (Trace.le_trans _ _ _ t10_le_t11 t11_le_trRP3) t10_stB3_at)
    (encTr_msg_at trRP2 "alice" 71 stA4 coins3 key3 m3 (by rw [trRP2_len]) (by rw [trRP2_len]) (by rw [trRP2_len]))
    (parse_encMsg _ _ _ _) rfl hfind (x25519LowOrder_dhPk dhsA2) (by rw [trRP3_len]; rfl) rfl recv15
    (at?_mono (expose_le _ _ _) (encTr_pq_at trRP2 "alice" 71 stA4 key3 key3 (by rw [trRP2_len]; rfl) (by rw [trRP2_len])))
    (mac_ok seedB3_eq rfl rfl) (dec_ok seedB3_eq) (stOut := stB5) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, trRP3_len])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

abbrev mRP : Bytes := rnd 90 32
abbrev coinsRP : Bytes := rnd 91 32
def pqRP : Bytes := (Spqr.spqrSend stB5.spqr coinsRP).2.1
def trRP : ExecTrace := encTr trRP4 "bob" 89 stB5 pqRP
abbrev mkB5_0 : Bytes := (kdfCk stB5.cks).2
@[simp] theorem saltDepth_mkB5_0 : saltDepth mkB5_0 = 11 := by rw [saltDepth_kdfCk_snd, saltDepth_stB5_cks]
private theorem t11_le_trRP : t11 ≤ trRP := Trace.le_trans _ _ _ (Trace.le_trans _ _ _ t11_le_trRP3 trRP3_le_trRP4) (encTr_le _ _ _ _ _)

theorem trRP_reach : trRP.Reachable reachability := by
  have r2 := exposeDhs_reach (stH := 71) (exposeRk_reach (stH := 71) t11_reach t11_stA4_at) (at?_mono (expose_le _ _ _) t11_stA4_at)
  have r3 := reach_of_runs (Runs.messageEncrypt (tr := trRP2) (stH := 71) (pqH := 78) (st := stA4) (pq := key3)
    (at?_mono t11_le_trRP2 t11_stA4_at) (by decide) (encTr_pq_pre trRP2 stA4 key3 (by rw [trRP2_len]; rfl) (by rw [trRP2_len])))
    (messageEncrypt_reachable r2 (by dsimp only [trRP2, exposeDhsTr, trRP1, exposeRkTr]; dy_cur_non_st t11_cur_71))
  have h11 : TripleRatchet.isCurrentSnapshot t11 63 = true := by
    dsimp only [t11]; refine isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) t10_stB3_at) (by decide) ?_; dy_cur_non_st t10_cur_63
  have hcur63 : TripleRatchet.isCurrentSnapshot trRP3 63 = true :=
    isCurrentSnapshot_encTr_ne (at?_mono (Trace.le_trans _ _ _ t10_le_t11 t11_le_trRP2) t10_stB3_at) (by decide)
      (by dsimp only [trRP2, exposeDhsTr, trRP1, exposeRkTr]; dy_cur_non_st h11)
  have r4 := reach_of_runs trRP4_runs (messageDecrypt_reachable r3 hcur63)
  exact reach_of_runs (Runs.messageEncrypt (tr := trRP4) (stH := 89) (pqH := 92) (st := stB5) (pq := pqRP)
    (by dsimp only [trRP4]; dy_at [trRP3_len]) (by decide) (encTr_pq_pre trRP4 stB5 pqRP (by rw [trRP4_len]; rfl) (by rw [trRP4_len])))
    (messageEncrypt_reachable r4 (by dsimp only [trRP4]; exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, trRP3_len])))

theorem trRP_compromised {k : Bytes} (h : (mkTestTracePredicates trRP).Compromised k) : k = stA4.rk ∨ k = dhsA2 := by
  have hnc_rp3 : NoCompromise trRP3 := noCompromise_encTr (by dsimp only [trRP2, exposeDhsTr, trRP1, exposeRkTr]; dy_nc t11_noCompromise)
  have hnc_rp4 : NoCompromise trRP4 := by dsimp only [trRP4]; dy_nc hnc_rp3
  have hexp := exposedKey_encTr ((compromised_iff_exposedKey_of_noCompromise (noCompromise_encTr hnc_rp4)).mp h)
  dsimp only [trRP4] at hexp
  have hexp := exposedKey_encTr (exposedKey_append_other (exposedKey_append_other (exposedKey_append_ev_nonExpose rfl (exposedKey_append_ev_nonExpose rfl (exposedKey_append_ev_nonExpose rfl (exposedKey_append_ev_nonExpose rfl (exposedKey_append_other hexp)))))))
  rcases exposedKey_append_expose hexp with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_t11 h0)
    · exact .inl rfl
  · exact .inr rfl

theorem trRP_compromised_saltDepth {k : Bytes} (h : (mkTestTracePredicates trRP).Compromised k) : saltDepth k = 8 ∨ saltDepth k = 0 :=
  (trRP_compromised h).elim (fun h => h ▸ .inl saltDepth_stA4_rk) (fun h => h ▸ .inr (saltDepth_rnd 65 32))
private theorem trRP_mkB5_0_at : trRP.at? 94 = some (EvT (.MessageKey (stB5.sessionInfo "bob") .sender mkB5_0 pqRP 0 4 89)) :=
  encTr_mk_at trRP4 "bob" 89 stB5 pqRP mkB5_0 rfl (by rw [trRP4_len])
theorem trRP_messageKey : (mkTestTracePredicates trRP).MessageKey mkB5_0 := ⟨pqRP, stB5.sessionInfo "bob", .sender, 0, 4, 89, ⟨94, eventLoggedAt_of_at? trRP_mkB5_0_at⟩⟩
theorem trRP_knows : (mkTestTracePredicates trRP).AttackerKnows mkB5_0 := by
  have hrkA4 : stA4.rk.AttackerKnows trRP := ak_net (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (Trace.le_trans _ _ _ trRP3_le_trRP4 (encTr_le _ _ _ _ _)))) (expose_net_at t11 _ stA4.rk rfl))
  have hdhsA2 : dhsA2.AttackerKnows trRP := ak_net (at?_mono (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (Trace.le_trans _ _ _ trRP3_le_trRP4 (encTr_le _ _ _ _ _))) (expose_net_at trRP1 _ dhsA2 rfl))
  have hpkB2 := knows_encMsg_ratchetKey (i := 96) (encTr_msg_at trRP4 "bob" 89 stB5 coinsRP pqRP mRP (by rw [trRP4_len]) (by rw [trRP4_len]) (by rw [trRP4_len]))
  exact ⟨pqRP, ⟨stB5.sessionInfo "bob", .sender, 0, 4, 89, ⟨94, eventLoggedAt_of_at? trRP_mkB5_0_at⟩⟩,
    .inl (ak_seed (stB5_cks_eq ▸ ak_chain_ck_comm hrkA4 hpkB2 hdhsA2))⟩
theorem trRP_honestDH_dhsB1 : (mkTestTracePredicates trRP).HonestDH dhsB1 := .inr ⟨"bob", stB1, 53, at?_mono t11_le_trRP t11_stB1_at, rfl⟩
theorem trRP_honestDH_dhsA : (mkTestTracePredicates trRP).HonestDH dhsA := .inr ⟨"alice", stA0, 30, at?_mono t11_le_trRP t11_stA0_at, rfl⟩

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces
