/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.LateAcceptTrace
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

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces

open Symbolic.Proofs.DyWP.ComposedWP (Preserves PreservesWith append2_snd_at at?_append_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev evIdxOf_append_ev_false evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? getLocalState_tr_fst getLocalState_tr_snd isCanonicalKey_dhPk isCurrentSnapshot_append_non_st isCurrentSnapshot_append_self le_append2 le_append_of_le logEvent_fst logEvent_snd logSkippedKeys_isSome preservesWith_aliceHandshake preservesWith_bobHandshake reachable_ind_standard someEventB_of_at? trStateStoredAt_append_other trStateStoredAt_append_same x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (advCoins advDhsA advForgedBobKeys advIkA
  advIkB advPlain advPqSk advSetup advSpkB advSpkSk ak_aliceAgreement_block_of_responderSecrets
  ak_chain_ck ak_chain_ck_comm ak_concat ak_dhPk ak_encMsg ak_lit ak_net ak_seed ak_spqrInit
  breakDHTr breakDHTr_reach compIkTr exposeCkr_reach exposeCks_reach exposeDhs_reach exposeRk_reach
  exposeSkipped_reach forgedBobStartTr forgedBundlePrefix forgedPreKeyPrefix forgedPreKeyStage2
  forgedSpqrKey forgedSpqrMsg invertDH_reach_sk invertTr isAnyTRExposure isBrokenDH isBrokenKEM
  isCompIK isCompOPK isCompPQ isCompSPK mem_trEvIdx not_loggedBefore_of_singleton not_tr_logged
  sendAttacker_reach stFakeMsg0 trEvIdx trIKA trIKA_knows_block trIKA_pre trIKB trIKB_knows_block
  trIKB_out trIKB_pre trIKB_reach)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (cA0 cB cB' cB'' coins0 coins1 coins2 dhsA
  dhsB1 evIdx evIdx_t4_false ikA ikB isCompromise key0 key1 key2 keys1 kh1 m0 m1 m2 mem_evIdx
  not_logged o1 pqm1 pqskB seedB0 seedB0_eq seedB1 seedB1_eq spkB stA0 stA1 stA2 stB0' stB00 stB1
  stB2 stB3 t1 t10 t10_length t10_reach t2 t3 t4 t4_eq t4_facts t4_ikA_at t4_ikB_at t4_length t5
  t5_aliceDone_at t5_length t5_reach t5_stA0_at t6 t6_length t6_reach t7 t7_length t7_reach t8
  t8_length t9 t9_length t1_eq t2_eq t3_eq wTr_le_facts)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_pos spqrRecv_init_zero
  spqrRecv_not_init)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.bobStart
  Runs.genPQPrekey Runs.genSignedPrekey Runs.messageDecrypt_noRatchet Runs.messageDecrypt_ratchet
  Runs.messageEncrypt Runs.registerIdentity StP StT aliceOut aliceOutOpt aliceSt aliceTr
  aliceTrOpt aliceTrOpt_le aliceTr_ct_at aliceTr_done_at aliceTr_ek_at bobAgreement_honest bobOut
  bobOutOpt bobSt0 bobStart_reachable createChain_comm dec_ok dhPk_rnd_ne encMsg encSig encSt encTr
  encTr_le encTr_len encTr_mk_at encTr_msg_at encTr_pq_at encTr_pq_pre encTr_st_at
  evIdxOf_aliceTrOpt_false evIdxOf_encTr_pq exposeCkrTr exposeCksTr exposeDhsTr exposeRkTr
  exposeSkippedTr expose_ev_at expose_le expose_len expose_net_at genPQPrekeyTr genSignedPrekeyTr
  isCurrentSnapshot_encTr_self mac_ok messageDecrypt_reachable messageEncrypt_reachable notInit_send
  parse_encMsg ratchetState reach_of_runs recvKey recvSt registerIdentityTr rnd runs_cast skipTr
  skipTr_one skipTr_zero)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (ExposedKey IsChainRoot TREntry
  at?_append_cases at?_append_of_lt chainKeyAt_add chainKeyAt_root_inj
  chainKeyAt_succ_eq_kdfCk_fst createChain_fst_inj createChain_snd_inj eventLogged_append_ev
  eventLogged_append_other exposedKey_append_expose isChainRoot_createChain_snd
  isChainRoot_pqxdhKdf_ck kdfCk_snd_inj not_chainKeyAt_eq_of_root not_exposedKey_of_trEvIdx
  pqxdhKdf_ck_ne_createChain_snd pqxdhKdf_rk_ne_createChain_fst proj_inj saltDepth
  saltDepth_chainKeyAt saltDepth_kdfCk_snd saltDepth_rnd)

/-!
# Shared Witness Traces and Invariants for `Compromised` Tightness

Constructs concrete reachable witness traces for the `Compromised` explanation-tightness suite
(`trCK`, `trCKr`, `trMK`, `trRK`, `trHrcRk`, `trHrcCk`, `trIKA`, and `trBDH`), together with their
attacker-knowledge and event-inventory proofs. Also establishes reachable-trace invariants showing
that every `TREvent.HonestDH` secret is stored in some `TRState` snapshot and that DH ratchet
secrets cannot excuse a logged `MessageKey` seed in `FSQuery`.
-/

section

open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.KdfExtract
open DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet (RecvChain SessionInfo KeyComponent KeyDir
  kdfRk createChain kdfCk chainKeyAt DerivesMsgKey RootDescends DerivesChain
  hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 lit litByte zeroSalt
  trMsgKeys trHonestWireMsg computeMac messageVersion
  maxReceiverChains maxForwardJumps receiverKeyUsedB anyEventOnTrace
  x25519LowOrder findRecvChain setRecvChain recvChainFor consumeMessageKey
  TRState TREvent TRSignalMsg spqrA2B spqrB2A
  receiveSignalMsg ensureReceiverChain dhRatchetStep verifyMacAndDecrypt
  logSkippedKeys logMessageKeyAndStore traceLength guardTrace
  messageEncrypt messageEncryptAbort messageDecrypt messageDecryptSkipped
  exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles serializedIk AliceHandshakeOut BobHandshakeOut aliceAgreement bobAgreement
  pqxdhKdf pqxdhIkm pqxdhLabel agree AliceHandshakeWasCompromised BobHandshakeWasCompromised
  NoCompromise HandshakeKeysAt HandshakeWasCompromisedAt IsHandshakeBlock LoggedBefore
  SessionStateExposed)

/-! ## Shared Helpers and Computable Event Filters -/

theorem knows_encMsg_ratchetKey {tr : ExecTrace} {st : TRState} {coins pq m : Bytes}
    {i : Nat} (h : tr.at? i = some (NetE (encMsg st coins pq m))) :
    (dhPk st.dhs).AttackerKnows tr := by
  have henc := ak_net h
  let keys := trMsgKeys pq (kdfCk st.cks).2
  let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
    (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2
  let mac := computeMac keys.macKey st.myIk st.peerIk wire
  change (Concat.concat wire mac).AttackerKnows tr at henc
  have hsp := Concat.attacker_knows_split (Concat.concat wire mac) wire.length tr henc
  rw [Concat.split_concat] at hsp
  exact (DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr hsp.1).1

theorem not_fsQuery_of_no_compromised {P : TestTracePredicates} {mk : Bytes}
    (hmk : P.MessageKey mk) (hknow : P.AttackerKnows mk) (hno : ∀ k, ¬ P.Compromised k) : ¬ FSQueryP P := by
  intro hfs
  rcases hfs mk hmk hknow with h | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact hno _ h

theorem fsQuery_mono_compromised {P₁ P₂ : TestTracePredicates} (hmk : ∀ k, P₂.MessageKey k → P₁.MessageKey k)
    (hknow : ∀ k, P₂.AttackerKnows k → P₁.AttackerKnows k) (hcomp : ∀ k, P₁.Compromised k → P₂.Compromised k)
    (hfs : FSQueryP P₁) : FSQueryP P₂ := by
  intro mk hm hk
  rcases hfs mk (hmk mk hm) (hknow mk hk) with hc | ⟨ck, hd, hc⟩ | ⟨rk, ck, hdc, hd, hc⟩
  · exact .inl (hcomp mk hc)
  · exact .inr (.inl ⟨ck, hd, hcomp ck hc⟩)
  · exact .inr (.inr ⟨rk, ck, hdc, hd, hcomp rk hc⟩)

theorem pcsQuery_mono_compromised {P₁ P₂ : TestTracePredicates} (hmk : ∀ k, P₂.MessageKey k → P₁.MessageKey k)
    (hknow : ∀ k, P₂.AttackerKnows k → P₁.AttackerKnows k) (hdh : ∀ k, P₂.HonestDH k → P₁.HonestDH k)
    (hcomp : ∀ k, P₁.Compromised k → P₂.Compromised k) (hpcs : PCSQueryP P₁) : PCSQueryP P₂ := by
  intro mk rk_prev ownSk peerSk hm hk hown hpeer hstep
  rcases hpcs mk rk_prev ownSk peerSk (hmk mk hm) (hknow mk hk) (hdh ownSk hown) (hdh peerSk hpeer) hstep with
    hc | ⟨ck, hd, hc⟩ | ⟨rk, ck, hr, hdc, hd, hc⟩ | ⟨⟨rk, hr, hc⟩, hsk⟩
  · exact .inl (hcomp mk hc)
  · exact .inr (.inl ⟨ck, hd, hcomp ck hc⟩)
  · exact .inr (.inr (.inl ⟨rk, ck, hr, hdc, hd, hcomp rk hc⟩))
  · exact .inr (.inr (.inr ⟨⟨rk, hr, hcomp rk hc⟩, hsk.elim (fun h => .inl (hcomp _ h)) (fun h => .inr (hcomp _ h))⟩))

/-! ### Private Trace Shorthands -/

private theorem t4_le_t5 : t4 ≤ t5 := aliceTrOpt_le _ _ _ _ _ _ _ _
private theorem t5_le_t6 : t5 ≤ t6 := encTr_le _ _ _ _ _
private theorem t6_le_t7 : t6 ≤ t7 := encTr_le _ _ _ _ _
private theorem t5_le_t7 : t5 ≤ t7 := Trace.le_trans _ _ _ t5_le_t6 t6_le_t7
private theorem t4_le_t7 : t4 ≤ t7 := Trace.le_trans _ _ _ t4_le_t5 t5_le_t7
private theorem t8_le_t10 : t8 ≤ t10 := Trace.le_trans _ _ _ (by dsimp only [t9]; dy_le) (encTr_le _ _ _ _ _)
private theorem t5_le_t10 : t5 ≤ t10 := Trace.le_trans _ _ _ wTr_le_facts.1 t8_le_t10

private theorem t5_cur_30 : TripleRatchet.isCurrentSnapshot t5 30 = true := by
  dsimp only [t5, aliceTr, aliceTrOpt]
  exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t4_length])

private theorem t6_cur_36 : TripleRatchet.isCurrentSnapshot t6 36 = true :=
  isCurrentSnapshot_encTr_self t5 "alice" 30 stA0 key0 (by rw [t5_length])

private theorem t6_stA1_at : t6.at? 36 = some (StT "alice" stA1) :=
  encTr_st_at t5 "alice" 30 stA0 stA1 key0 (by rw [t5_length]; rfl) (by rw [t5_length])

private theorem t6_mk0_at : t6.at? 35 = some (EvT (.MessageKey (stA0.sessionInfo "alice") .sender (kdfCk stA0.cks).2 key0 0 1 30)) :=
  encTr_mk_at t5 "alice" 30 stA0 key0 (kdfCk stA0.cks).2 rfl (by rw [t5_length])

private theorem t6_msg0_at : t6.at? 37 = some (NetE (encMsg stA0 coins0 key0 m0)) :=
  encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length])

private theorem t7_pq1_at : t7.at? 40 = some (NetE key1) :=
  encTr_pq_at t6 "alice" 36 stA1 key1 key1 (by rw [t6_length]; rfl) (by rw [t6_length])

private theorem t7_msg1_at : t7.at? 44 = some (NetE (encMsg stA1 coins1 key1 m1)) :=
  encTr_msg_at t6 "alice" 36 stA1 coins1 key1 m1 (by rw [t6_length]) (by rw [t6_length]) (by rw [t6_length])

private theorem t8_honestDH_49_at : t8.at? 49 = some (EvT (.HonestDH (stB0'.sessionInfo "bob") dhsB1 0)) := by
  dsimp only [t8]; dy_at [t7_length]

private theorem t10_mkB0_at : t10.at? 62 = some (EvT (.MessageKey (stB2.sessionInfo "bob") .sender (kdfCk stB2.cks).2 key2 0 2 57)) :=
  encTr_mk_at t9 "bob" 57 stB2 key2 (kdfCk stB2.cks).2 rfl (by rw [t9_length])

private theorem t10_msg2_at : t10.at? 64 = some (NetE (encMsg stB2 coins2 key2 m2)) :=
  encTr_msg_at t9 "bob" 57 stB2 coins2 key2 m2 (by rw [t9_length]) (by rw [t9_length]) (by rw [t9_length])

private theorem trIKB_pre_len : trIKB_pre.length = 28 := by
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length]

private theorem trIKB_len : trIKB.length = 37 := by
  dsimp only [trIKB, aliceTr]; simp only [dylean_trace_simps, trIKB_pre_len]

private theorem t4_le_trIKB : t4 ≤ trIKB :=
  Trace.le_trans _ _ _ (by dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_le) (aliceTrOpt_le _ _ _ _ _ _ _ _)

private theorem trIKB_ikB_sk_at : trIKB.at? 23 = some (NetE advIkB) :=
  at?_mono (Trace.le_trans _ _ _ (by dsimp only [trIKB_pre, forgedBundlePrefix]; dy_le) (aliceTrOpt_le _ _ _ _ _ _ _ _))
    (append2_snd_at _ _ _ (by rw [t4_length]))

private theorem trIKB_ek_at : trIKB.at? 31 = some (NetE trIKB_out.ek) :=
  aliceTr_ek_at trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) (by rw [trIKB_pre_len])

private theorem trIKB_ct_at : trIKB.at? 32 = some (NetE trIKB_out.ct) :=
  aliceTr_ct_at trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) (by rw [trIKB_pre_len])

private theorem trIKB_done_at :
    trIKB.at? 33 = some (EvP (.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB)
      (dhPk advSpkSk) (kemPk advPqSk) none trIKB_out.ek trIKB_out.ct trIKB_out.keys)) :=
  aliceTr_done_at trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk) (by rw [trIKB_pre_len])

private theorem trIKB_st_at : trIKB.at? 36 = some (StT "alice" (aliceSt "bob" trIKB_out (rnd 30 32))) := by
  rw [show (30 : Nat) = trIKB_pre.length + 2 by rw [trIKB_pre_len]]
  dsimp only [trIKB, aliceTr, aliceTrOpt]
  exact at?_append_at _ _ (by simp only [dylean_trace_simps, trIKB_pre_len])

private theorem trIKB_cur_36 : TripleRatchet.isCurrentSnapshot trIKB 36 = true := by
  dsimp only [trIKB, aliceTr, aliceTrOpt]
  exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, trIKB_pre_len])

private theorem evIdxOf_encTr_tr_false (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes)
    (p : TREvent → Bool) (hs : ∀ a b c d e, p (.Sent a b c d e) = false)
    (hm : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false) :
    evIdxOf TREvent (encTr tr me stH st pq) p = evIdxOf TREvent tr p := by
  dsimp only [encTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hm _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hs _ _ _ _ _)]; dy_ev_peel

private theorem evIdxOf_t4_tr (p : TREvent → Bool) : evIdxOf TREvent t4 p = [] := by
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; exact evIdxOf_nil _ _

private theorem evIdxOf_t5_tr (p : TREvent → Bool) (h : ∀ a b c d, p (.InitSession a b c d) = false) :
    evIdxOf TREvent t5 p = [] := by
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (h _ _ _ _)]; dy_ev_peel; exact evIdxOf_t4_tr p

@[expose] def isNonCksExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKr .. | .ExposedMK .. => true
  | _ => false

@[expose] def isNonCkrExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedMK .. => true
  | _ => false

@[expose] def isNonMkExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. => true
  | _ => false

@[expose] def isNonRkExposure : TREvent → Bool
  | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. => true
  | _ => false

@[expose] def isAnyAliceDone : PQXDHEvent → Bool
  | .AliceDone .. => true
  | _ => false

@[expose] def isAnyBobDone : PQXDHEvent → Bool
  | .BobDone .. => true
  | _ => false

def isAnyHonestDHEv : TREvent → Bool
  | .HonestDH .. => true
  | _ => false

/-! ## Witness Trace `trCK` -/

@[expose] def trCK1 : ExecTrace := exposeCksTr t5 "alice" stA0
@[expose] def pqCK0 : Bytes := (Spqr.spqrSend stA0.spqr (rnd 34 32)).2.1
@[expose] def trCK : ExecTrace := encTr trCK1 "alice" 30 stA0 pqCK0
abbrev mkA0 : Bytes := (kdfCk stA0.cks).2

theorem trCK_reach : trCK.Reachable reachability := by
  have r1 := exposeCks_reach (stH := 30) t5_reach t5_stA0_at
  have hlen1 : trCK1.length = 33 := by simp only [trCK1, exposeCksTr, expose_len, t5_length]
  exact reach_of_runs (Runs.messageEncrypt (tr := trCK1) (stH := 30) (pqH := 35) (st := stA0) (pq := pqCK0)
      (at?_mono (expose_le _ _ _) t5_stA0_at) (by decide)
      (encTr_pq_pre trCK1 stA0 pqCK0 (by rw [hlen1]; rfl) (by rw [hlen1])))
    (messageEncrypt_reachable r1 (by dsimp only [trCK1, exposeCksTr]; dy_cur_non_st t5_cur_30))

theorem trCK_msgKey : (mkTestTracePredicates trCK).MessageKey mkA0 :=
  ⟨pqCK0, stA0.sessionInfo "alice", .sender, 0, 1, 30, 37,
    eventLoggedAt_of_at? (encTr_mk_at trCK1 "alice" 30 stA0 pqCK0 mkA0 rfl (by simp only [trCK1, exposeCksTr, expose_len, t5_length]))⟩

theorem trCK_knows_mkA0 : mkA0.AttackerKnows trCK :=
  ak_seed (ak_net (i := 32) (at?_mono (encTr_le _ _ _ _ _) (expose_net_at t5 _ stA0.cks (by rw [t5_length]))))

theorem trCK_compromise_indices : evIdx trCK isCompromise = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trCK]; rw [evIdxOf_encTr_pq]
  dsimp only [trCK1, exposeCksTr]; dy_ev_peel
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trCK_nonCks_indices : trEvIdx trCK isNonCksExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trCK]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  dsimp only [trCK1, exposeCksTr]; dy_ev_peel; exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)

/-! ## Forged Message on Alice's Initial Receiving Chain -/

def stFakeCk (ikBPk ikAPk spkSk ck : Bytes) : TRState :=
  { peer := "alice", myIk := serializedIk ikBPk, peerIk := serializedIk ikAPk,
    rk := advPlain, dhs := spkSk, cks := ck, ns := 0, pn := 0,
    sid := advPlain, initiator := false, rIdx := 1, recv := [],
    spqr := Spqr.spqrInit advPlain spqrB2A }

def msgFakeCk (ikBPk ikAPk spkSk ck : Bytes) : Bytes :=
  encMsg (stFakeCk ikBPk ikAPk spkSk ck) advCoins Spqr.zeroKey advPlain

theorem msgFakeCk_knows {tr : ExecTrace} {ikBPk ikAPk spkSk ck : Bytes}
    (hck : ck.AttackerKnows tr) (hspk : (dhPk spkSk).AttackerKnows tr)
    (hikB : ikBPk.AttackerKnows tr) (hikA : ikAPk.AttackerKnows tr) :
    (msgFakeCk ikBPk ikAPk spkSk ck).AttackerKnows tr :=
  ak_encMsg hck hspk (ak_spqrInit (ak_lit _) (ak_lit _))
    (ak_concat (ak_lit _) hikB) (ak_concat (ak_lit _) hikA) (ak_lit _) (ak_lit _) (ak_lit _)

@[expose] def recvInitialCkTr (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes) (stH : Nat)
    (spkSk : Bytes) : ExecTrace :=
  let st := aliceSt "bob" o dhs
  let msg := msgFakeCk o.ikB o.ikA spkSk o.keys.ck
  let sig := encSig (stFakeCk o.ikB o.ikA spkSk o.keys.ck) advCoins Spqr.zeroKey advPlain
  let c : RecvChain := { ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }
  let c' : RecvChain := { c with chainKey := (kdfCk o.keys.ck).1, index := 1 }
  let seed := (kdfCk o.keys.ck).2
  let spqr' := recvSt (Spqr.spqrInit o.keys.pqr spqrA2B) sig.pqRatchet
  let stOut : TRState := { st with recv := [c'], spqr := spqr' }
  let tr0 := (tr.append (NetE msg)).append (NetE Spqr.zeroKey)
  ((tr0.append (EvT (.Received "alice" "bob" (dhPk spkSk) 0 advPlain))).append
    (EvT (.MessageKey (st.sessionInfo "alice") .receiver seed Spqr.zeroKey 0 1 stH))).append
    (StT "alice" stOut)

private theorem recvInitialCkTr_le (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) : tr ≤ recvInitialCkTr tr o dhs stH spkSk := by
  dsimp only [recvInitialCkTr]; dy_le

private theorem recvInitialCkTr_mk_at (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) {n3 : Nat} (h3 : tr.length + 3 = n3) :
    (recvInitialCkTr tr o dhs stH spkSk).at? n3 =
      some (EvT (.MessageKey ((aliceSt "bob" o dhs).sessionInfo "alice") .receiver
        (kdfCk o.keys.ck).2 Spqr.zeroKey 0 1 stH)) := by
  subst h3; dsimp only [recvInitialCkTr]; dy_at []

theorem Runs.recvInitialCk {tr : ExecTrace} {o : AliceHandshakeOut} {dhs : Bytes} {stH : Nat}
    {spkSk : Bytes} (hst : (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck))).at? stH =
      some (StT "alice" (aliceSt "bob" o dhs)))
    (hspkEq : o.spk = dhPk spkSk) (hmsg : (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck))).at? tr.length =
      some (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck)))
    (hpq : ((tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck))).append
      (NetE Spqr.zeroKey)).at? (tr.length + 1) = some (NetE Spqr.zeroKey)) :
    Runs (TripleRatchet.messageDecrypt "alice" stH tr.length (tr.length + 1) 0)
      (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck)))
      (tr.length + 4) (recvInitialCkTr tr o dhs stH spkSk) := by
  let st := aliceSt "bob" o dhs
  let stF := stFakeCk o.ikB o.ikA spkSk o.keys.ck
  let sig := encSig stF advCoins Spqr.zeroKey advPlain
  let c : RecvChain := { ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }
  let c' : RecvChain := { c with chainKey := (kdfCk o.keys.ck).1, index := 1 }
  let spqr' := recvSt (Spqr.spqrInit o.keys.pqr spqrA2B) sig.pqRatchet
  let stOut : TRState := { st with recv := [c'], spqr := spqr' }
  have hfind : findRecvChain st.recv sig.ratchetKey = some c := by
    simp [findRecvChain, st, aliceSt, sig, encSig, stF, stFakeCk, c, hspkEq]
  have hset : setRecvChain st.recv c' = [c'] := by simp [setRecvChain, st, aliceSt, c', c]
  have hrecv : Spqr.spqrRecv st.spqr sig.pqRatchet 0 = some (spqr', Spqr.zeroKey) :=
    spqrRecv_init_zero o.keys.pqr sig.pqRatchet .a2b (bytesToLiteral_spqrSendMsg stF.spqr advCoins)
  exact runs_cast (Runs.messageDecrypt_noRatchet (st := st) (msg := sig)
    (t := msgFakeCk o.ikB o.ikA spkSk o.keys.ck) (c := c) (c' := c')
    (pq := Spqr.zeroKey) (seed := (kdfCk o.keys.ck).2) (m := advPlain)
    hst hmsg (parse_encMsg _ _ _ _) rfl hfind rfl hrecv hpq
    (mac_ok rfl rfl rfl) (dec_ok rfl) (stOut := stOut) (by rw [hset]))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

/-! ### Witness Trace `trCKr` -/

@[expose] def trCKr0 : ExecTrace := exposeCkrTr t5 "alice" stA0 cA0
@[expose] def trCKr : ExecTrace := recvInitialCkTr trCKr0 o1 dhsA 30 spkB
abbrev mkCKr : Bytes := (kdfCk keys1.ck).2

theorem trCKr_reach : trCKr.Reachable reachability := by
  have r0 : trCKr0.Reachable reachability := exposeCkr_reach (stH := 30) (pk := dhPk spkB) t5_reach t5_stA0_at (by simp [findRecvChain, stA0, aliceSt, o1, cA0]; rfl)
  have hle0 : t4 ≤ trCKr0 := Trace.le_trans _ _ _ t4_le_t5 (expose_le _ _ _)
  have r1 := sendAttacker_reach r0 (msgFakeCk_knows (ak_net (i := 32) (expose_net_at t5 _ keys1.ck (by rw [t5_length])))
    (ak_net (i := 14) (at?_mono hle0 t4_facts.2.2.2.2.2.1))
    (ak_net (i := 7) (at?_mono hle0 t4_ikB_at)) (ak_net (i := 2) (at?_mono hle0 t4_ikA_at)))
  exact reach_of_runs (Runs.recvInitialCk (at?_mono (le_append_of_le (expose_le _ _ _) _) t5_stA0_at) rfl
      (at?_append_at trCKr0 _ rfl) (at?_append_at (trCKr0.append _) _ (by simp only [dylean_trace_simps])))
    (messageDecrypt_reachable r1 (by dsimp only [trCKr0, exposeCkrTr]; dy_cur_non_st t5_cur_30))

theorem trCKr_msgKey : (mkTestTracePredicates trCKr).MessageKey mkCKr :=
  ⟨Spqr.zeroKey, stA0.sessionInfo "alice", .receiver, 0, 1, 30, 36,
    eventLoggedAt_of_at? (recvInitialCkTr_mk_at trCKr0 o1 dhsA 30 spkB (by simp only [trCKr0, exposeCkrTr, expose_len, t5_length]))⟩

theorem trCKr_knows_mkCKr : mkCKr.AttackerKnows trCKr :=
  ak_seed (ak_net (i := 32) (at?_mono (recvInitialCkTr_le _ _ _ _ _) (expose_net_at t5 _ keys1.ck (by rw [t5_length]))))

theorem trCKr_compromise_indices : evIdx trCKr isCompromise = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trCKr, recvInitialCkTr, trCKr0, exposeCkrTr]; dy_ev_peel
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trCKr_nonCkr_indices : trEvIdx trCKr isNonCkrExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trCKr, recvInitialCkTr, trCKr0, exposeCkrTr]; dy_ev_peel
  exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)

/-! ## Witness Trace `trMK` -/

def mhMK : PreKeyMsgHandles := { ek := 25, ct := 26, msg := 44 }
def stB00_mk : TRState := bobSt0 "alice" ikB spkB (dhPk ikA) keys1 (encSig stA1 coins1 key1 m1)
@[expose] def stB0'_mk : TRState := (ratchetState stB00_mk (dhPk dhsA) dhsB1).1
@[expose] def cB_mk : RecvChain := (ratchetState stB00_mk (dhPk dhsA) dhsB1).2
def cB'_mk : RecvChain := { cB_mk with chainKey := (kdfCk (chainKeyAt cB_mk.chainKey 1)).1, index := 2 }
@[expose] def keyB_mk : Bytes := Spqr.spqrChainKey keys1.pqr spqrA2B (Spqr.encodeSpqrIndexTerm 2)
@[expose] def stB1_mk : TRState := { stB0'_mk with recv := [cB'_mk], spqr := recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm1 }

theorem recv_tMK8 : Spqr.spqrRecv stB0'_mk.spqr pqm1 2 =
    some (recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm1, keyB_mk) :=
  spqrRecv_init_pos keys1.pqr pqm1 .b2a 2 (by decide) (bytesToLiteral_spqrSendMsg stA1.spqr coins1)

@[expose] def tMK8 : ExecTrace :=
  let tr1 := (t7.append (RndE 32)).append (NetE keyB_mk)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB1)))).append
      (EvT (.HonestDH (stB0'_mk.sessionInfo "bob") dhsB1 0))).append
      (EvC (.HandshakeSession (stB0'_mk.sessionInfo "bob") 47))
  let trS := skipTr tr5 (stB0'_mk.sessionInfo "bob") (dhPk dhsA) cB_mk 54 1
  ((trS.append (EvT (.Received "bob" "alice" (dhPk dhsA) 1 m1))).append
    (EvT (.MessageKey (stB0'_mk.sessionInfo "bob") .receiver seedB1 key1 1 2 54))).append
    (StT "bob" stB1_mk)

theorem tMK8_runs : Runs (Composed.bobStart "bob" "alice" kh1 1 mhMK 40 2) t7 54 tMK8 := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have hset : setRecvChain stB0'_mk.recv cB'_mk = [cB'_mk] := by
    simp [setRecvChain, stB0'_mk, ratchetState, cB'_mk, cB_mk, stB00_mk, bobSt0, maxReceiverChains]
  exact runs_cast (Runs.bobStart (kh := kh1) (mh := mhMK) (keys := keys1)
    (msg := encSig stA1 coins1 key1 m1) (t := encMsg stA1 coins1 key1 m1)
    (st' := stB0'_mk) (c := cB_mk) (c' := cB'_mk) (seed := seedB1) (pq := key1) (m := m1)
    (at?_mono t4_le_t7 hb9) (at?_mono t4_le_t7 hs13) (at?_mono t4_le_t7 hp19) rfl (at?_mono t4_le_t7 ha1)
    (at?_mono t5_le_t7 (aliceTr_ek_at t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (by rw [t4_length]; rfl)))
    (at?_mono t5_le_t7 (aliceTr_ct_at t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (by rw [t4_length]; rfl)))
    (isCanonicalKey_dhPk _) (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    t7_msg1_at (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [t7_length]; rfl) rfl recv_tMK8
    (at?_mono (by dy_le) t7_pq1_at) (mac_ok seedB1_eq rfl rfl) (dec_ok seedB1_eq) (stOut := stB1_mk) (by rw [hset]; rfl))
    (by rw [skipTr_one _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t7_length])
    (by dsimp only [tMK8]; simp only [dylean_trace_simps, t7_length]; rfl)

@[expose] def isReceiverMsgKeyZero : TREvent → Bool
  | .MessageKey _ .receiver _ _ n _ _ => n == 0
  | _ => false

theorem receiverKeyUsedB_false_of_no_messageKey {tr : ExecTrace} {s : SessionInfo}
    {seed : Bytes} {n : UInt32} {r : Nat}
    (hno : ∀ pq pIdx, ¬ tr.EventLogged (TREvent.MessageKey s .receiver seed pq n r pIdx)) :
    receiverKeyUsedB tr s seed n r = false := by
  unfold receiverKeyUsedB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false]
  intro i _; cases hi : (tr.at? i : Option TREntry) with
  | none => simp
  | some e =>
    rcases e with ⟨ev⟩; cases ev with
    | MessageKey s' dir seed' pq' n' r' pa' =>
      cases dir with
      | receiver => simp only [decide_eq_true_eq]; rintro ⟨rfl, rfl, rfl, rfl⟩; exact hno pq' pa' ⟨i, eventLoggedAt_of_at? hi⟩
      | sender => simp
    | _ => simp

@[expose] def trMK : ExecTrace := exposeSkippedTr tMK8 (stB0'_mk.sessionInfo "bob") seedB0 0 2

private theorem tMK8_eq : tMK8 = ((((((((((t7.append (RndE 32)).append (NetE keyB_mk)).append
        (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1))).append
        (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB1)))).append
        (EvT (.HonestDH (stB0'_mk.sessionInfo "bob") dhsB1 0))).append
        (EvC (.HandshakeSession (stB0'_mk.sessionInfo "bob") 47))).append
        (EvT (.SkippedKeyStored (stB0'_mk.sessionInfo "bob") (dhPk dhsA) 0 seedB0 2 54))).append
        (EvT (.Received "bob" "alice" (dhPk dhsA) 1 m1))).append
        (EvT (.MessageKey (stB0'_mk.sessionInfo "bob") .receiver seedB1 key1 1 2 54))).append
        (StT "bob" stB1_mk)) := by
  dsimp only [tMK8]; rw [skipTr_one _ _ _ _ _ _ rfl]; rfl

private theorem tMK8_len : tMK8.length = 55 := by rw [tMK8_eq]; simp only [dylean_trace_simps, t7_length]
private theorem t6_le_tMK8 : t6 ≤ tMK8 := by rw [tMK8_eq]; exact Trace.le_trans _ _ _ t6_le_t7 (by dy_le)

theorem trMK_reach : trMK.Reachable reachability := by
  have r8 := reach_of_runs tMK8_runs (bobStart_reachable t7_reach)
  have hidx0 : trEvIdx tMK8 isReceiverMsgKeyZero = [] := by
    change evIdxOf TREvent _ _ = _; rw [tMK8_eq]; dy_ev_peel
    dsimp only [t7, t6]
    rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl),
        evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
    exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)
  have hunused : (!receiverKeyUsedB tMK8 (stB0'_mk.sessionInfo "bob") seedB0 0 2) = true := by
    rw [receiverKeyUsedB_false_of_no_messageKey (fun _ _ => not_tr_logged hidx0 rfl)]; rfl
  exact exposeSkipped_reach (skH := 51) r8 (by rw [tMK8_eq]; dy_at [t7_length]) hunused

theorem trMK_msgKey : (mkTestTracePredicates trMK).MessageKey seedB0 := by
  rw [← seedB0_eq]
  exact ⟨key0, stA0.sessionInfo "alice", .sender, 0, 1, 30, 35,
    eventLoggedAt_of_at? (at?_mono (Trace.le_trans _ _ _ t6_le_tMK8 (expose_le _ _ _)) t6_mk0_at)⟩

theorem trMK_knows_seedB0 : seedB0.AttackerKnows trMK :=
  ak_net (i := 56) (expose_net_at tMK8 _ seedB0 (by rw [tMK8_len]))

theorem trMK_compromise_indices : evIdx trMK isCompromise = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trMK, exposeSkippedTr]; dy_ev_peel
  rw [tMK8_eq]; dy_ev_peel; dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trMK_nonMk_indices : trEvIdx trMK isNonMkExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trMK, exposeSkippedTr]; dy_ev_peel
  rw [tMK8_eq]; dy_ev_peel; dsimp only [t7, t6]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl),
      evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)

/-! ## Witness Trace `trRK` -/

@[expose] def trRK1 : ExecTrace := exposeRkTr t10 "alice" stA0
@[expose] def trRK : ExecTrace := exposeDhsTr trRK1 "alice" stA0
abbrev mkB0 : Bytes := (kdfCk stB2.cks).2

theorem trRK_reach : trRK.Reachable reachability :=
  have hs10 := at?_mono t5_le_t10 t5_stA0_at
  exposeDhs_reach (stH := 30) (exposeRk_reach (stH := 30) t10_reach hs10) (at?_mono (expose_le _ _ _) hs10)

theorem stB2_cks_eq : stB2.cks = (createChain stA0.rk (dhPk dhsA) dhsB1).2 := by
  show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2 =
    (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsA) dhsB1).2
  rw [createChain_comm keys1.rk dhsA spkB]

theorem trRK_msgKey : (mkTestTracePredicates trRK).MessageKey mkB0 :=
  ⟨key2, stB2.sessionInfo "bob", .sender, 0, 2, 57, 62,
    eventLoggedAt_of_at? (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) t10_mkB0_at)⟩

theorem trRK_knows_mkB0 : mkB0.AttackerKnows trRK := by
  have hrk : stA0.rk.AttackerKnows trRK := ak_net (i := 66) (at?_mono (expose_le _ _ _) (expose_net_at t10 _ stA0.rk (by rw [t10_length])))
  have hdhsA : dhsA.AttackerKnows trRK := ak_net (i := 68) (expose_net_at trRK1 _ dhsA (by simp only [trRK1, exposeRkTr, expose_len, t10_length]))
  have hpkB : (dhPk dhsB1).AttackerKnows trRK := knows_encMsg_ratchetKey (i := 64) (at?_mono (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _)) t10_msg2_at)
  exact ak_seed (stB2_cks_eq ▸ ak_chain_ck_comm hrk hpkB hdhsA)

theorem trRK_honestDH_dhsB1 : (mkTestTracePredicates trRK).HonestDH dhsB1 :=
  .inl ⟨stB0'.sessionInfo "bob", 0, 49,
    eventLoggedAt_of_at? (at?_mono (Trace.le_trans _ _ _ t8_le_t10 (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))) t8_honestDH_49_at)⟩

theorem trRK_honestDH_dhsA : (mkTestTracePredicates trRK).HonestDH dhsA :=
  .inr ⟨"alice", stA0, 30, at?_mono (Trace.le_trans _ _ _ t5_le_t10 (Trace.le_trans _ _ _ (expose_le _ _ _) (expose_le _ _ _))) t5_stA0_at, rfl⟩

theorem trRK_compromise_indices : evIdx trRK isCompromise = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trRK, exposeDhsTr, trRK1, exposeRkTr]; dy_ev_peel
  dsimp only [t10]; rw [evIdxOf_encTr_pq]; dsimp only [t9, t8]; dy_ev_peel
  dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem t10_trExposure_indices : trEvIdx t10 isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [t10]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  dsimp only [t9, t8]; dy_ev_peel; dsimp only [t7, t6]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl),
      evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)

theorem trRK_exposedKey {k : Bytes} (h : ExposedKey trRK k) : k = stA0.rk ∨ k = dhsA := by
  rcases exposedKey_append_expose h with h1 | rfl
  · rcases exposedKey_append_expose h1 with h0 | rfl
    · exact False.elim (not_exposedKey_of_trEvIdx t10_trExposure_indices h0)
    · exact .inl rfl
  · exact .inr rfl

/-! ## Witness Traces for `HandshakeRootCompromised` -/

theorem handshakeKeysAt_of_aliceSingleton {tr : ExecTrace} {idx : Nat}
    {a b : Participant} {ikA ikB spk pqpk ek ct : Bytes} {opk : Option Bytes}
    {keys0 : HandshakeKeys} (halice : evIdx tr isAnyAliceDone = [idx]) (hbob : evIdx tr isAnyBobDone = [])
    (hat : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys0) idx)
    {j : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt tr j keys) :
    j = idx ∧ keys = keys0 := by
  rcases h with ⟨a', b', ikA', ikB', spk', pqpk', opk', ⟨ek', ct', hj⟩ | ⟨ek', ct', hj⟩⟩
  · have hm := mem_evIdx hj (p := isAnyAliceDone) rfl
    rw [halice, List.mem_singleton] at hm; subst hm
    rw [DY.Trace.EventLoggedAt_eq_1] at hj hat; rw [hat] at hj; cases hj; exact ⟨rfl, rfl⟩
  · exact False.elim (not_logged hbob (e := .BobDone ..) rfl ⟨j, hj⟩)

private theorem evIdx_trIKB_nonDone (p : PQXDHEvent → Bool) (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false) (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false)
    (h4 : ∀ u k, p (.CompromisedIK u k) = false)
    (h5 : ∀ a b c d e f g h i j, p (.AliceDone a b c d e f g h i j) = false) :
    evIdxOf PQXDHEvent trIKB p = [] := by
  dsimp only [trIKB, aliceTr]; rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => h5 _ _ _ _ _ _ _ _ _ _)]
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (h4 _ _)]; exact evIdx_t4_false p h1 h2 h3

private theorem evIdx_trIKB_aliceDone : evIdxOf PQXDHEvent trIKB isAnyAliceDone = [33] := by
  dsimp only [trIKB, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isAnyAliceDone _ = true from rfl]; dy_ev_peel
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isAnyAliceDone = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [dylean_trace_simps, t4_length]; rfl

private theorem evIdx_trIKB_trExp : evIdxOf TREvent trIKB isAnyTRExposure = [] := by
  dsimp only [trIKB, aliceTr, aliceTrOpt, trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_ev_peel
  exact evIdxOf_t4_tr _

/-! ### Witness Trace `trHrcRk` -/

abbrev dhsA_ikb : Bytes := rnd 30 32
@[expose] def stA_ikb : TRState := aliceSt "bob" trIKB_out dhsA_ikb
@[expose] def pqHrcRk : Bytes := (Spqr.spqrSend stA_ikb.spqr (rnd 38 32)).2.1
@[expose] def trHrcRk : ExecTrace := encTr trIKB "alice" 36 stA_ikb pqHrcRk
abbrev mkHrcRk : Bytes := (kdfCk stA_ikb.cks).2

theorem trHrcRk_reach : trHrcRk.Reachable reachability :=
  reach_of_runs (Runs.messageEncrypt (tr := trIKB) (stH := 36) (pqH := 39) (st := stA_ikb) (pq := pqHrcRk)
    trIKB_st_at (by decide) (encTr_pq_pre trIKB stA_ikb pqHrcRk (by rw [trIKB_len]; rfl) (by rw [trIKB_len])))
    (messageEncrypt_reachable trIKB_reach trIKB_cur_36)

theorem trHrcRk_msgKey : (mkTestTracePredicates trHrcRk).MessageKey mkHrcRk :=
  ⟨pqHrcRk, stA_ikb.sessionInfo "alice", .sender, 0, 1, 36, 41,
    eventLoggedAt_of_at? (encTr_mk_at trIKB "alice" 36 stA_ikb pqHrcRk mkHrcRk rfl (by rw [trIKB_len]))⟩

theorem trHrcRk_knows_mkHrcRk : mkHrcRk.AttackerKnows trHrcRk := by
  have hle : trIKB ≤ trHrcRk := encTr_le _ _ _ _ _
  have hrk : trIKB_out.keys.rk.AttackerKnows trHrcRk :=
    ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
      (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_trIKB hle) t4_ikA_at))
      (ak_net (at?_mono hle trIKB_ek_at)) (ak_net (at?_mono hle trIKB_ikB_sk_at))
      (ak_lit _) (ak_lit _) trivial (ak_net (at?_mono hle trIKB_ct_at)) (.inl rfl)
  have hpkA := knows_encMsg_ratchetKey (i := 43) (encTr_msg_at trIKB "alice" 36 stA_ikb (rnd 38 32) pqHrcRk (rnd 37 32)
    (by rw [trIKB_len]) (by rw [trIKB_len]) (by rw [trIKB_len]))
  exact ak_seed (ak_chain_ck_comm hrk hpkA (ak_lit _))

theorem trHrcRk_trExposure_indices : trEvIdx trHrcRk isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trHrcRk]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]; exact evIdx_trIKB_trExp
theorem trHrcRk_brokenDH_indices : evIdx trHrcRk isBrokenDH = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcRk]; rw [evIdxOf_encTr_pq]
  exact evIdx_trIKB_nonDone _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trHrcRk_bobDone_indices : evIdx trHrcRk isAnyBobDone = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcRk]; rw [evIdxOf_encTr_pq]
  exact evIdx_trIKB_nonDone _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trHrcRk_aliceDone_indices : evIdx trHrcRk isAnyAliceDone = [33] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcRk]; rw [evIdxOf_encTr_pq]; exact evIdx_trIKB_aliceDone
theorem trHrcRk_aliceDone_at :
    trHrcRk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
      none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 :=
  eventLoggedAt_of_at? (at?_mono (encTr_le _ _ _ _ _) trIKB_done_at)

/-! ### Witness Trace `trHrcCk` -/

def trHrcCk : ExecTrace := recvInitialCkTr trIKB trIKB_out dhsA_ikb 36 advSpkSk
abbrev mkHrcCk : Bytes := (kdfCk trIKB_out.keys.ck).2

theorem trHrcCk_reach : trHrcCk.Reachable reachability := by
  have r1 : (trIKB.append (NetE (msgFakeCk trIKB_out.ikB trIKB_out.ikA advSpkSk trIKB_out.keys.ck))).Reachable reachability :=
    sendAttacker_reach trIKB_reach (msgFakeCk_knows (trIKB_knows_block (.inr (.inl rfl))) (ak_dhPk (ak_lit _))
      (ak_net (at?_mono t4_le_trIKB t4_ikB_at)) (ak_net (at?_mono t4_le_trIKB t4_ikA_at)))
  exact reach_of_runs (Runs.recvInitialCk (at?_mono (Trace.append_le _ _) trIKB_st_at) rfl
      (at?_append_at trIKB _ rfl) (at?_append_at (trIKB.append _) _ (by simp only [dylean_trace_simps])))
    (messageDecrypt_reachable r1 (isCurrentSnapshot_append_non_st _ rfl trIKB_cur_36))

theorem trHrcCk_msgKey : (mkTestTracePredicates trHrcCk).MessageKey mkHrcCk :=
  ⟨Spqr.zeroKey, stA_ikb.sessionInfo "alice", .receiver, 0, 1, 36, 40,
    eventLoggedAt_of_at? (recvInitialCkTr_mk_at trIKB trIKB_out dhsA_ikb 36 advSpkSk (by rw [trIKB_len]))⟩

theorem trHrcCk_knows_mkHrcCk : mkHrcCk.AttackerKnows trHrcCk := by
  have hle : trIKB ≤ trHrcCk := recvInitialCkTr_le _ _ _ _ _
  exact ak_seed (ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
    (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_trIKB hle) t4_ikA_at))
    (ak_net (at?_mono hle trIKB_ek_at)) (ak_net (at?_mono hle trIKB_ikB_sk_at))
    (ak_lit _) (ak_lit _) trivial (ak_net (at?_mono hle trIKB_ct_at)) (.inr (.inl rfl)))

theorem trHrcCk_trExposure_indices : trEvIdx trHrcCk isAnyTRExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trHrcCk, recvInitialCkTr]; dy_ev_peel; exact evIdx_trIKB_trExp
theorem trHrcCk_brokenDH_indices : evIdx trHrcCk isBrokenDH = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcCk, recvInitialCkTr]; dy_ev_peel
  exact evIdx_trIKB_nonDone _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trHrcCk_bobDone_indices : evIdx trHrcCk isAnyBobDone = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcCk, recvInitialCkTr]; dy_ev_peel
  exact evIdx_trIKB_nonDone _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trHrcCk_aliceDone_indices : evIdx trHrcCk isAnyAliceDone = [33] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trHrcCk, recvInitialCkTr]; dy_ev_peel; exact evIdx_trIKB_aliceDone
theorem trHrcCk_aliceDone_at :
    trHrcCk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
      none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 :=
  eventLoggedAt_of_at? (at?_mono (recvInitialCkTr_le _ _ _ _ _) trIKB_done_at)

/-! ### Helper Facts for `trIKA` -/

abbrev stB00_ika : TRState :=
  bobSt0 "alice" advIkB advSpkB (dhPk advIkA) advForgedBobKeys
    (encSig (stFakeMsg0 (dhPk advIkA) (dhPk advIkB) (dhPk advSpkB) advForgedBobKeys)
      advCoins (forgedSpqrKey advForgedBobKeys) advPlain)
abbrev stB0'_ika : TRState := (ratchetState stB00_ika (dhPk advDhsA) (rnd 27 32)).1
abbrev cB_ika : RecvChain := (ratchetState stB00_ika (dhPk advDhsA) (rnd 27 32)).2
abbrev mkIKA : Bytes := (kdfCk cB_ika.chainKey).2

private theorem trIKA_pre_len : trIKA_pre.length = 27 := by
  dsimp only [trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length]

theorem trIKA_msgKey : (mkTestTracePredicates trIKA).MessageKey mkIKA := by
  refine ⟨forgedSpqrKey advForgedBobKeys, stB0'_ika.sessionInfo "bob", .receiver, 0, 2, 35, 34, eventLoggedAt_of_at? ?_⟩
  dsimp only [trIKA, forgedBobStartTr]; simp only [dylean_trace_simps, trIKA_pre_len]; dy_at [trIKA_pre_len]

theorem trIKA_knows_mkIKA : mkIKA.AttackerKnows trIKA :=
  have ht4 : t4 ≤ trIKA := by dsimp only [trIKA, forgedBobStartTr, trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]; dy_le
  ak_seed (ak_chain_ck_comm (trIKA_knows_block (.inl rfl)) (ak_net (at?_mono ht4 t4_facts.2.2.2.2.2.1)) (ak_lit _))

theorem trIKA_brokenDH_indices : evIdx trIKA isBrokenDH = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKA, forgedBobStartTr, trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem trIKA_aliceDone_indices : evIdx trIKA isAnyAliceDone = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKA, forgedBobStartTr, trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
  dy_ev_peel; exact evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-! ## Witness Trace `trBDH` -/

def trBDH1 : ExecTrace := exposeRkTr t6 "alice" stA1
def trBDH2 : ExecTrace := trBDH1.append (NetE (dhPk dhsA))
def trBDH3 : ExecTrace := breakDHTr trBDH2
def trBDH4 : ExecTrace := invertTr trBDH3 dhsA

def stFakeBDH : TRState :=
  { peer := "alice", myIk := serializedIk (dhPk ikB), peerIk := serializedIk (dhPk ikA),
    rk := advPlain, dhs := dhsA, cks := (createChain stA0.rk (dhPk dhsA) dhsA).2,
    ns := 0, pn := 0, sid := advPlain, initiator := false, rIdx := 1, recv := [],
    spqr := Spqr.spqrInit advPlain spqrB2A }

def msgBDH : Bytes := encMsg stFakeBDH advCoins (dhPk ikA) advPlain
@[expose] def sigBDH : TRSignalMsg := encSig stFakeBDH advCoins (dhPk ikA) advPlain
@[expose] def trBDH5 : ExecTrace := trBDH4.append (NetE msgBDH)

abbrev dhsBDH : Bytes := rnd 44 32
@[expose] def stBDH' : TRState := (ratchetState stA1 (dhPk dhsA) dhsBDH).1
@[expose] def cBDH : RecvChain := (ratchetState stA1 (dhPk dhsA) dhsBDH).2
@[expose] def cBDH' : RecvChain := { cBDH with chainKey := (kdfCk cBDH.chainKey).1, index := 1 }
@[expose] def stBDH_out : TRState := { stBDH' with recv := [cA0, cBDH'], spqr := recvSt stA1.spqr sigBDH.pqRatchet }
abbrev mkBDH : Bytes := (kdfCk cBDH.chainKey).2

theorem recvBDH : Spqr.spqrRecv stBDH'.spqr sigBDH.pqRatchet 1 =
    some (stBDH_out.spqr, recvKey stA1.spqr sigBDH.pqRatchet) :=
  spqrRecv_not_init _ _ _ (notInit_send stA0.spqr coins0) (bytesToLiteral_spqrSendMsg stFakeBDH.spqr advCoins)

@[expose] def trBDH : ExecTrace :=
  let tr1 := (((trBDH5.append (RndE 32)).append (NetE (recvKey stA1.spqr sigBDH.pqRatchet))).append
    (EvT (.DHRatchet "alice" "bob" (dhPk dhsA) (dhPk dhsBDH)))).append
    (EvT (.HonestDH (stBDH'.sessionInfo "alice") dhsBDH 1))
  ((tr1.append (EvT (.Received "alice" "bob" (dhPk dhsA) 0 advPlain))).append
    (EvT (.MessageKey (stBDH'.sessionInfo "alice") .receiver mkBDH (dhPk ikA) 0 3 36))).append
    (StT "alice" stBDH_out)

private theorem trBDH1_len : trBDH1.length = 40 := by simp only [trBDH1, exposeRkTr, expose_len, t6_length]
private theorem trBDH4_len : trBDH4.length = 43 := by dsimp only [trBDH4, invertTr, trBDH3, breakDHTr, trBDH2]; simp only [dylean_trace_simps, trBDH1_len]
private theorem trBDH5_len : trBDH5.length = 44 := by dsimp only [trBDH5]; simp only [dylean_trace_simps, trBDH4_len]
private theorem trBDH1_le_trBDH4 : trBDH1 ≤ trBDH4 := by dsimp only [trBDH4, invertTr, trBDH3, breakDHTr, trBDH2]; dy_le
private theorem t6_le_trBDH4 : t6 ≤ trBDH4 := Trace.le_trans _ _ _ (expose_le _ _ _) trBDH1_le_trBDH4
private theorem t6_le_trBDH5 : t6 ≤ trBDH5 := le_append_of_le t6_le_trBDH4 _
private theorem t4_le_trBDH4 : t4 ≤ trBDH4 := Trace.le_trans _ _ _ t4_le_t5 (Trace.le_trans _ _ _ t5_le_t6 t6_le_trBDH4)
private theorem trBDH5_le_trBDH : trBDH5 ≤ trBDH := by dsimp only [trBDH]; dy_le
private theorem trBDH4_le_trBDH : trBDH4 ≤ trBDH := Trace.le_trans _ _ _ (Trace.append_le _ _) trBDH5_le_trBDH
private theorem trBDH1_rk_at : trBDH1.at? 39 = some (NetE stA0.rk) := expose_net_at t6 _ stA1.rk (by rw [t6_length])
private theorem trBDH2_pk_at : trBDH2.at? 40 = some (NetE (dhPk dhsA)) := at?_append_at trBDH1 _ (by rw [trBDH1_len])
private theorem trBDH4_sk_at : trBDH4.at? 42 = some (NetE dhsA) :=
  at?_append_at trBDH3 _ (by dsimp only [trBDH3, breakDHTr, trBDH2]; simp only [dylean_trace_simps, trBDH1_len])

theorem trBDH_runs : Runs (TripleRatchet.messageDecrypt "alice" 36 43 2 1) trBDH5 50 trBDH := by
  have hne : dhPk spkB ≠ dhPk dhsA := dhPk_rnd_ne (by decide)
  have ho1 : o1.spk = dhPk spkB := rfl
  have hset : setRecvChain stBDH'.recv cBDH' = [cA0, cBDH'] := by
    simp [setRecvChain, stBDH', ratchetState, cBDH', cBDH, stA1, encSt, stA0, aliceSt, cA0, ho1, hne, maxReceiverChains]
  have hfind : findRecvChain stA1.recv (dhPk dhsA) = none := by simp [findRecvChain, stA1, encSt, stA0, aliceSt, ho1, hne]
  exact runs_cast (Runs.messageDecrypt_ratchet (st := stA1) (st' := stBDH') (c := cBDH) (c' := cBDH')
    (msg := sigBDH) (t := msgBDH) (pq := dhPk ikA) (seed := mkBDH) (m := advPlain)
    (at?_mono t6_le_trBDH5 t6_stA1_at) (at?_append_at trBDH4 _ (by rw [trBDH4_len]))
    (parse_encMsg _ _ _ _) rfl hfind (x25519LowOrder_dhPk dhsA) (by rw [trBDH5_len]; rfl) rfl recvBDH
    (at?_mono (le_append2 (le_append_of_le t4_le_trBDH4 _) _ _) t4_ikA_at)
    (mac_ok rfl rfl rfl) (dec_ok rfl) (stOut := stBDH_out) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, trBDH5_len])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

theorem trBDH_reach : trBDH.Reachable reachability := by
  have r1 := exposeRk_reach (stH := 36) t6_reach t6_stA1_at
  have r2 := sendAttacker_reach r1 (knows_encMsg_ratchetKey (i := 37) (at?_mono (expose_le _ _ _) t6_msg0_at))
  have r4 := invertDH_reach_sk (pkIdx := 40) (breakDHTr_reach r2) (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) trBDH2_pk_at)
  have h40 : trBDH4.at? 40 = some (NetE (dhPk dhsA)) := at?_mono (by dsimp only [trBDH4, invertTr, trBDH3, breakDHTr]; dy_le) trBDH2_pk_at
  have r5 : trBDH5.Reachable reachability := sendAttacker_reach r4 (ak_encMsg (ak_chain_ck (ak_net (at?_mono trBDH1_le_trBDH4 trBDH1_rk_at)) (ak_net h40) (ak_net trBDH4_sk_at))
    (ak_net h40) (ak_spqrInit (ak_lit _) (ak_lit _)) (ak_concat (ak_lit _) (ak_net (at?_mono t4_le_trBDH4 t4_ikB_at)))
    (ak_concat (ak_lit _) (ak_net (at?_mono t4_le_trBDH4 t4_ikA_at))) (ak_lit _) (ak_net (at?_mono t4_le_trBDH4 t4_ikA_at)) (ak_lit _))
  exact reach_of_runs trBDH_runs (messageDecrypt_reachable r5 (by dsimp only [trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]; dy_cur_non_st t6_cur_36))

theorem trBDH_msgKey : (mkTestTracePredicates trBDH).MessageKey mkBDH :=
  ⟨dhPk ikA, stBDH'.sessionInfo "alice", .receiver, 0, 3, 36, 49, eventLoggedAt_of_at? (by dsimp only [trBDH]; dy_at [trBDH5_len])⟩

theorem trBDH_knows_mkBDH : mkBDH.AttackerKnows trBDH :=
  ak_seed (ak_chain_ck (ak_net (at?_mono (Trace.le_trans _ _ _ trBDH1_le_trBDH4 trBDH4_le_trBDH) trBDH1_rk_at))
    (ak_net (at?_mono (Trace.le_trans _ _ _ (by dsimp only [trBDH4, invertTr, trBDH3, breakDHTr]; dy_le) trBDH4_le_trBDH) trBDH2_pk_at))
    (ak_net (at?_mono trBDH4_le_trBDH trBDH4_sk_at)))

theorem trBDH_honestDH_dhsA : (mkTestTracePredicates trBDH).HonestDH dhsA :=
  .inr ⟨"alice", stA0, 30, at?_mono (Trace.le_trans _ _ _ t5_le_t6 (Trace.le_trans _ _ _ t6_le_trBDH5 trBDH5_le_trBDH)) t5_stA0_at, rfl⟩

private theorem evIdx_trBDH_non (p : PQXDHEvent → Bool) (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false) (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false)
    (h4 : p .BrokenDH = false) (h5 : ∀ a b c d e f g h i j, p (.AliceDone a b c d e f g h i j) = false) :
    evIdx trBDH p = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ h4]; dsimp only [trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_pq]; dsimp only [t5, aliceTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => h5 _ _ _ _ _ _ _ _ _ _)]
  exact evIdx_t4_false p h1 h2 h3

theorem trBDH_aliceDone_indices : evIdx trBDH isAnyAliceDone = [27] := by
  change evIdxOf PQXDHEvent _ _ = _
  dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_pq]; dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isAnyAliceDone _ = true from rfl]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isAnyAliceDone = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [dylean_trace_simps, t4_length]; rfl

theorem trBDH_bobDone_indices : evIdx trBDH isAnyBobDone = [] :=
  evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)

theorem trBDH_brokenDH_indices : evIdx trBDH isBrokenDH = [41] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isBrokenDH _ = true from rfl]
  dsimp only [trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_pq]; dsimp only [t5, aliceTr]
  rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ => rfl)]
  rw [show evIdxOf PQXDHEvent t4 isBrokenDH = [] from evIdx_t4_false _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
  simp only [dylean_trace_simps, t4_length]; rfl

theorem trBDH_compIK_indices : evIdx trBDH isCompIK = [] := evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trBDH_compSPK_indices : evIdx trBDH isCompSPK = [] := evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trBDH_compPQ_indices : evIdx trBDH isCompPQ = [] := evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trBDH_compOPK_indices : evIdx trBDH isCompOPK = [] := evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)
theorem trBDH_brokenKEM_indices : evIdx trBDH isBrokenKEM = [] := evIdx_trBDH_non _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl)

theorem trBDH_aliceDone_at :
    trBDH.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
  eventLoggedAt_mono (Trace.le_trans _ _ _ t5_le_t6 (Trace.le_trans _ _ _ t6_le_trBDH5 trBDH5_le_trBDH)) t5_aliceDone_at

theorem trBDH_not_handshakeExcusedAt {j : Nat} : ¬ HandshakeWasCompromisedAt trBDH j := by
  rintro (⟨a, b, ikA', ikB', spk', pqpk', opk', ek', ct', keys', hj, hexc⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩)
  · obtain ⟨rfl, _⟩ := handshakeKeysAt_of_aliceSingleton trBDH_aliceDone_indices trBDH_bobDone_indices
      trBDH_aliceDone_at ⟨a, b, ikA', ikB', spk', pqpk', opk', .inl ⟨ek', ct', hj⟩⟩
    rcases hexc with ⟨k, hk, _⟩ | ⟨k, hk, hlt | hpq | hkem⟩
    · exact not_logged trBDH_compIK_indices (e := .CompromisedIK b ikB') rfl ⟨k, hk⟩
    · exact not_loggedBefore_of_singleton trBDH_brokenDH_indices (e := .BrokenDH) rfl (by decide) ⟨k, hk, hlt⟩
    · exact not_logged trBDH_compPQ_indices (e := .CompromisedPQSPK b pqpk') rfl hpq
    · exact not_logged trBDH_brokenKEM_indices (e := .BrokenKEM) rfl hkem
  · exact not_logged trBDH_bobDone_indices (e := .BobDone ..) rfl ⟨j, hj⟩

theorem trBDH_nonRk_indices : trEvIdx trBDH isNonRkExposure = [] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]
  dy_ev_peel; dsimp only [t6]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  exact evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)

theorem trBDH_honestDHEv_indices : trEvIdx trBDH isAnyHonestDHEv = [47] := by
  change evIdxOf TREvent _ _ = _; dsimp only [trBDH]; dy_ev_peel
  rw [evIdxOf_append_ev, show isAnyHonestDHEv _ = true from rfl]; dy_ev_peel
  dsimp only [trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  rw [evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)]; simp only [dylean_trace_simps, t5_length]; rfl

theorem trBDH_exposedRK_eq {s : SessionInfo} {k : Bytes} {r : Nat}
    (h : trBDH.EventLogged (TREvent.ExposedRK s k r)) : k = stA0.rk := by
  rcases h with ⟨i, hi⟩
  let isExpRk : TREvent → Bool := fun | .ExposedRK .. => true | _ => false
  have hidx : trEvIdx trBDH isExpRk = [38] := by
    change evIdxOf TREvent _ _ = _; dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]
    dy_ev_peel; rw [evIdxOf_append_ev, show isExpRk (.ExposedRK (stA1.sessionInfo "alice") stA1.rk stA1.rIdx) = true from rfl]
    dsimp only [t6]; rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
    rw [evIdxOf_t5_tr _ (fun _ _ _ _ => rfl)]; simp only [dylean_trace_simps, t5_length]; rfl
  have hm := mem_trEvIdx hi (p := isExpRk) rfl
  rw [hidx, List.mem_singleton] at hm; subst hm
  rw [DY.Trace.EventLoggedAt_eq_1] at hi
  have hat38 : trBDH.at? 38 = some (EvT (.ExposedRK (stA1.sessionInfo "alice") stA1.rk 1)) :=
    at?_mono (Trace.le_trans _ _ _ trBDH1_le_trBDH4 trBDH4_le_trBDH) (expose_ev_at t6 _ _ (by rw [t6_length]))
  rw [hat38] at hi; cases hi; rfl

theorem trBDH_honestDHEv_eq {s : SessionInfo} {d : Bytes} {r : Nat}
    (h : trBDH.EventLogged (TREvent.HonestDH s d r)) : d = dhsBDH := by
  rcases h with ⟨i, hi⟩
  have hm := mem_trEvIdx hi (p := isAnyHonestDHEv) rfl
  rw [trBDH_honestDHEv_indices, List.mem_singleton] at hm; subst hm
  rw [DY.Trace.EventLoggedAt_eq_1] at hi
  have hat47 : trBDH.at? 47 = some (EvT (.HonestDH (stBDH'.sessionInfo "alice") dhsBDH 1)) := by dsimp only [trBDH]; dy_at [trBDH5_len]
  rw [hat47] at hi; cases hi; rfl

/-! ## Reachability Invariants for DH Ratchet Secrets and Key Shapes -/

open DY.Libsignal.PQXDH (aliceHandshake bobHandshake registerIdentity registerCorruptIdentity
  genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK
  compromiseOPK breakDH breakKEM invertDH invertKEM)

inductive ValidRoot : Bytes → Prop
  | pqxdh (ikm : Bytes) : ValidRoot (pqxdhKdf ikm).rk
  | step {rk : Bytes} (pk sk : Bytes) : ValidRoot rk → ValidRoot (createChain rk pk sk).1

inductive ValidChainRoot : Bytes → Prop
  | pqxdh (ikm : Bytes) : ValidChainRoot (pqxdhKdf ikm).ck
  | chain {rk : Bytes} (pk sk : Bytes) : ValidRoot rk → ValidChainRoot (createChain rk pk sk).2

def ValidChain (ck : Bytes) : Prop := ∃ ck₀ n, ValidChainRoot ck₀ ∧ ck = chainKeyAt ck₀ n
def ValidSeed (mk : Bytes) : Prop := ∃ ck, ValidChain ck ∧ mk = (kdfCk ck).2

theorem ValidRoot.saltDepth_ge_two {r : Bytes} (h : ValidRoot r) : 2 ≤ saltDepth r := by cases h <;> simp
theorem ValidRoot.of_createChain_fst {rk pk sk : Bytes} (h : ValidRoot (createChain rk pk sk).1) : ValidRoot rk := by
  generalize heq : (createChain rk pk sk).1 = x at h
  cases h with
  | pqxdh ikm => exact False.elim (pqxdhKdf_rk_ne_createChain_fst ikm rk pk sk heq.symm)
  | step _ _ hrk => exact createChain_fst_inj heq.symm ▸ hrk
theorem ValidRoot.of_rootDescends {a b : Bytes} (hd : RootDescends a b) (hb : ValidRoot b) : ValidRoot a := by
  induction hd with | refl => exact hb | step _ ih => exact ih (ValidRoot.of_createChain_fst hb)
theorem ValidChainRoot.isChainRoot {ck₀ : Bytes} (h : ValidChainRoot ck₀) : IsChainRoot ck₀ := by
  cases h with | pqxdh ikm => exact isChainRoot_pqxdhKdf_ck ikm | chain _ _ _ => exact isChainRoot_createChain_snd _ _ _
theorem ValidChainRoot.saltDepth_ge_two {ck₀ : Bytes} (h : ValidChainRoot ck₀) : 2 ≤ saltDepth ck₀ := by cases h <;> simp
theorem ValidChain.of_root {ck₀ : Bytes} (h : ValidChainRoot ck₀) : ValidChain ck₀ := ⟨ck₀, 0, h, rfl⟩
theorem ValidChain.kdfCk_fst {ck : Bytes} (h : ValidChain ck) : ValidChain (kdfCk ck).1 := by
  rcases h with ⟨ck₀, n, h₀, rfl⟩; exact ⟨ck₀, n + 1, h₀, (chainKeyAt_succ_eq_kdfCk_fst ck₀ n).symm⟩
theorem ValidChain.chainKeyAt {ck : Bytes} (h : ValidChain ck) (m : Nat) : ValidChain (chainKeyAt ck m) := by
  rcases h with ⟨ck₀, n, h₀, rfl⟩; exact ⟨ck₀, n + m, h₀, (chainKeyAt_add ck₀ n m).symm⟩
theorem ValidSeed.of_chain {ck : Bytes} (h : ValidChain ck) : ValidSeed (kdfCk ck).2 := ⟨ck, h, rfl⟩

theorem not_excused_of_validSeed_of_saltDepth_zero {mk d : Bytes} (hmk : ValidSeed mk) (hd : saltDepth d = 0) :
    mk ≠ d ∧ ¬ DerivesMsgKey d mk ∧ ∀ ck, ¬ (DerivesChain d ck ∧ DerivesMsgKey ck mk) := by
  rcases hmk with ⟨ck_m, ⟨ck₀, n, hroot, rfl⟩, rfl⟩
  refine ⟨fun heq => by have hsd := congrArg saltDepth heq; simp only [saltDepth_kdfCk_snd, saltDepth_chainKeyAt, hd] at hsd; omega,
    fun ⟨_, heq⟩ => not_chainKeyAt_eq_of_root hroot.isChainRoot (by have := hroot.saltDepth_ge_two; omega) (kdfCk_snd_inj heq), ?_⟩
  rintro ck ⟨⟨rk', pk, sk, hdesc, rfl⟩, ⟨_, heq⟩⟩
  have hck₀ := (chainKeyAt_root_inj hroot.isChainRoot (isChainRoot_createChain_snd rk' pk sk) (kdfCk_snd_inj heq)).1
  cases hroot with
  | pqxdh ikm => exact pqxdhKdf_ck_ne_createChain_snd ikm rk' pk sk hck₀
  | chain _ _ hrk₀ => have := (ValidRoot.of_rootDescends hdesc ((createChain_snd_inj hck₀) ▸ hrk₀)).saltDepth_ge_two; omega

abbrev TRStEntry : Type := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TRStateStoredAt (p : Participant) (st : TRState) (i : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? i : Option TRStEntry) = some (StT p st)

structure StoredValid (st : TRState) : Prop where
  rkValid : ValidRoot st.rk
  cksValid : ValidChain st.cks
  recvValid : ∀ c ∈ st.recv, ValidChain c.chainKey
  dhsZero : saltDepth st.dhs = 0

structure ShapeInv (tr : ExecTrace) : Prop where
  storedOK : ∀ p st j, TRStateStoredAt p st j tr → StoredValid st
  exposedDHsZero : ∀ s d r, tr.EventLogged (TREvent.ExposedDHs s d r) → saltDepth d = 0
  honestDHZero : ∀ s d r, tr.EventLogged (TREvent.HonestDH s d r) → saltDepth d = 0
  skippedSeedValid : ∀ s pk n seed r src, tr.EventLogged (TREvent.SkippedKeyStored s pk n seed r src) → ValidSeed seed
  msgKeySeedValid : ∀ s dir seed pq n r p, tr.EventLogged (TREvent.MessageKey s dir seed pq n r p) → ValidSeed seed

def HonestDHInv (tr : ExecTrace) : Prop :=
  ∀ s d r, tr.EventLogged (TREvent.HonestDH s d r) → ∃ p st j, TRStateStoredAt p st j tr ∧ st.dhs = d

def HonestDHInvExcept (d₀ : Bytes) (tr : ExecTrace) : Prop :=
  ∀ s d r, tr.EventLogged (TREvent.HonestDH s d r) → d = d₀ ∨ ∃ p st j, TRStateStoredAt p st j tr ∧ st.dhs = d

def CompInv (tr : ExecTrace) : Prop := HonestDHInv tr ∧ ShapeInv tr
def CompInvExcept (d₀ : Bytes) (tr : ExecTrace) : Prop := HonestDHInvExcept d₀ tr ∧ ShapeInv tr

private theorem not_eventLogged_nil {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (ev : Ev) :
    ¬ Trace.nil.EventLogged ev := fun ⟨i, hi⟩ => DY.Trace.nil_length_not_lt i (Trace.EventLoggedAt_implies_i_le_length ev i _ hi)

private theorem CompInv.nil : CompInv Trace.nil :=
  ⟨fun _ _ _ h => False.elim (not_eventLogged_nil _ h),
   ⟨fun _ _ j h => by have hj := Trace.at?_eq_some_implies_length_le (α := ExecTrace.Entry) (EntryT := TRStEntry) Trace.nil j; rw [h] at hj; exact False.elim (DY.Trace.nil_length_not_lt j hj),
    fun _ _ _ h => False.elim (not_eventLogged_nil _ h), fun _ _ _ h => False.elim (not_eventLogged_nil _ h),
    fun _ _ _ _ _ _ h => False.elim (not_eventLogged_nil _ h), fun _ _ _ _ _ _ _ h => False.elim (not_eventLogged_nil _ h)⟩⟩

private theorem ShapeInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : ShapeInv tr) : ShapeInv (tr.append e) :=
  ⟨fun p st j hst => h.storedOK p st j (trStateStoredAt_append_other h2 hst),
   fun s d r hev => h.exposedDHsZero s d r (eventLogged_append_other h1 hev),
   fun s d r hev => h.honestDHZero s d r (eventLogged_append_other h1 hev),
   fun s pk n seed r src hev => h.skippedSeedValid s pk n seed r src (eventLogged_append_other h1 hev),
   fun s dir seed pq n r p hev => h.msgKeySeedValid s dir seed pq n r p (eventLogged_append_other h1 hev)⟩

private theorem CompInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : CompInv tr) : CompInv (tr.append e) :=
  ⟨fun s d r hev => let ⟨p, st, j, hst, hd⟩ := h.1 s d r (eventLogged_append_other h1 hev); ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩,
   h.2.append_other h1 h2⟩

private theorem CompInvExcept.append_other {E : Type} [ExecTraceTypes.Has E] {d₀ : Bytes} {tr : ExecTrace} {e : E}
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : CompInvExcept d₀ tr) : CompInvExcept d₀ (tr.append e) :=
  ⟨fun s d r hev => (h.1 s d r (eventLogged_append_other h1 hev)).elim .inl (fun ⟨p, st, j, hst, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩),
   h.2.append_other h1 h2⟩

private theorem ShapeInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hdhs : ∀ s d r, ev = .ExposedDHs s d r → saltDepth d = 0)
    (hhdh : ∀ s d r, ev = .HonestDH s d r → saltDepth d = 0)
    (hskip : ∀ s pk n seed r src, ev = .SkippedKeyStored s pk n seed r src → ValidSeed seed)
    (hmk : ∀ s dir seed pq n r p, ev = .MessageKey s dir seed pq n r p → ValidSeed seed)
    (h : ShapeInv tr) : ShapeInv (tr.append (EvT ev)) :=
  ⟨fun p st j hst => h.storedOK p st j (trStateStoredAt_append_other rfl hst),
   fun s d r hev => (eventLogged_append_ev hev).elim (h.exposedDHsZero s d r) (hdhs s d r),
   fun s d r hev => (eventLogged_append_ev hev).elim (h.honestDHZero s d r) (hhdh s d r),
   fun s pk n seed r src hev => (eventLogged_append_ev hev).elim (h.skippedSeedValid s pk n seed r src) (hskip s pk n seed r src),
   fun s dir seed pq n r p hev => (eventLogged_append_ev hev).elim (h.msgKeySeedValid s dir seed pq n r p) (hmk s dir seed pq n r p)⟩

private theorem ShapeInv.append_storeTR {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : StoredValid st₀) (h : ShapeInv tr) : ShapeInv (tr.append (StT p₀ st₀)) :=
  ⟨fun p st j hst => (trStateStoredAt_append_same hst).elim (fun ⟨_, hst⟩ => h.storedOK p st j hst) (fun ⟨_, _, rfl⟩ => hst₀),
   fun s d r hev => h.exposedDHsZero s d r (eventLogged_append_other rfl hev),
   fun s d r hev => h.honestDHZero s d r (eventLogged_append_other rfl hev),
   fun s pk n seed r src hev => h.skippedSeedValid s pk n seed r src (eventLogged_append_other rfl hev),
   fun s dir seed pq n r p hev => h.msgKeySeedValid s dir seed pq n r p (eventLogged_append_other rfl hev)⟩

private theorem CompInv.append_tr_nonHonestDH {tr : ExecTrace} {ev : TREvent}
    (hne : ∀ s d r, ev ≠ .HonestDH s d r) (hsh : ShapeInv (tr.append (EvT ev))) (h : CompInv tr) : CompInv (tr.append (EvT ev)) :=
  ⟨fun s d r hev => (eventLogged_append_ev hev).elim
    (fun hev => let ⟨p, st, j, hst, hd⟩ := h.1 s d r hev; ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩) (fun heq => absurd heq (hne s d r)), hsh⟩

private theorem CompInvExcept.append_tr_nonHonestDH {d₀ : Bytes} {tr : ExecTrace} {ev : TREvent}
    (hne : ∀ s d r, ev ≠ .HonestDH s d r) (hsh : ShapeInv (tr.append (EvT ev))) (h : CompInvExcept d₀ tr) : CompInvExcept d₀ (tr.append (EvT ev)) :=
  ⟨fun s d r hev => (eventLogged_append_ev hev).elim
    (fun hev => (h.1 s d r hev).elim .inl (fun ⟨p, st, j, hst, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩)) (fun heq => absurd heq (hne s d r)), hsh⟩

private theorem CompInv.append_storeTR {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : StoredValid st₀) (h : CompInv tr) : CompInv (tr.append (StT p₀ st₀)) :=
  ⟨fun s d r hev => let ⟨p, st, j, hst, hd⟩ := h.1 s d r (eventLogged_append_other rfl hev); ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩,
   h.2.append_storeTR hst₀⟩

private theorem CompInvExcept.resolve_storeTR {d₀ : Bytes} {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : StoredValid st₀) (hdhs : st₀.dhs = d₀) (h : CompInvExcept d₀ tr) : CompInv (tr.append (StT p₀ st₀)) :=
  ⟨fun s d r hev => (h.1 s d r (eventLogged_append_other rfl hev)).elim
    (fun hdeq => hdeq ▸ ⟨p₀, st₀, tr.length, at?_append_at tr (StT p₀ st₀) rfl, hdhs⟩)
    (fun ⟨p, st, j, hst, hd⟩ => ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩),
   h.2.append_storeTR hst₀⟩

private def isShapeInertTR : TREvent → Bool
  | .ExposedDHs .. | .HonestDH .. | .SkippedKeyStored .. | .MessageKey .. => false
  | _ => true

private theorem ShapeInv.append_trEv_inert {tr : ExecTrace} {ev : TREvent} (hi : isShapeInertTR ev = true)
    (h : ShapeInv tr) : ShapeInv (tr.append (EvT ev)) :=
  h.append_trEv (fun _ _ _ he => by subst he; cases hi) (fun _ _ _ he => by subst he; cases hi)
    (fun _ _ _ _ _ _ he => by subst he; cases hi) (fun _ _ _ _ _ _ _ he => by subst he; cases hi)

private theorem preserves_logTR_inert (ev : TREvent) (hi : isShapeInertTR ev = true := by rfl) :
    Preserves CompInv (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by subst he; cases hi) (h.2.append_trEv_inert hi)

private theorem preservesExcept_logTR_inert (d₀ : Bytes) (ev : TREvent) (hi : isShapeInertTR ev = true := by rfl) :
    Preserves (CompInvExcept d₀) (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by subst he; cases hi) (h.2.append_trEv_inert hi)

private theorem preservesWith_genRand_sd (n : Nat) :
    PreservesWith CompInv (fun b : Bytes => saltDepth b = 0) (Random.genRand n) := fun tr hInv => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  exact ⟨hInv.append_other rfl rfl, fun b hb => by cases hb; exact saltDepth_rnd tr.length n⟩

private theorem preserves_logSkippedKeys (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat), ValidChain ck → Preserves CompInv (logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => Preserves.pure ()
  | ck, n, k + 1, hck =>
    Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by cases he)
      (h.2.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ he => by cases he; exact ValidSeed.of_chain hck) (fun _ _ _ _ _ _ _ he => by cases he)))
      fun _ => preserves_logSkippedKeys s pk rIdx src (kdfCk ck).1 (n + 1) k hck.kdfCk_fst

private theorem preservesExcept_logSkippedKeys (d₀ : Bytes) (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat), ValidChain ck → Preserves (CompInvExcept d₀) (logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => Preserves.pure ()
  | ck, n, k + 1, hck =>
    Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by cases he)
      (h.2.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ he => by cases he; exact ValidSeed.of_chain hck) (fun _ _ _ _ _ _ _ he => by cases he)))
      fun _ => preservesExcept_logSkippedKeys d₀ s pk rIdx src (kdfCk ck).1 (n + 1) k hck.kdfCk_fst

private theorem preserves_logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState) (hseed : ValidSeed seed) (hst : StoredValid st) :
    Preserves CompInv (logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by cases he)
    (h.2.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ he => by cases he; exact hseed)))
    fun _ => Preserves.storeLocalState_tr fun _ h => h.append_storeTR hst

private theorem resolve_logMessageKeyAndStore (d₀ : Bytes) (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState)
    (hseed : ValidSeed seed) (hst : StoredValid st) (hdhs : st.dhs = d₀) (tr : ExecTrace) (hInv : CompInvExcept d₀ tr) :
    CompInv ((logMessageKeyAndStore me s dir seed pqSalt n rIdx par st).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  simp only [Traceful.run_bind, logEvent_fst, logEvent_snd, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact (hInv.append_tr_nonHonestDH (fun _ _ _ he => by cases he)
    (hInv.2.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ he => by cases he; exact hseed))).resolve_storeTR hst hdhs

private theorem enter_honestDH (s₀ : SessionInfo) (d₀ : Bytes) (r₀ : Nat) (hd₀ : saltDepth d₀ = 0)
    (tr : ExecTrace) (hInv : CompInv tr) :
    CompInvExcept d₀ ((ProtocolEvent.logEvent (TREvent.HonestDH s₀ d₀ r₀)).run tr).2.val := by
  rw [logEvent_snd]
  exact ⟨fun s d r hev => (eventLogged_append_ev hev).elim
    (fun hev => let ⟨p, st, j, hst, hd⟩ := hInv.1 s d r hev; .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hst, hd⟩)
    (fun heq => by injection heq with _ hd _; exact .inl hd.symm),
    hInv.2.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he; exact hd₀)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ he => by cases he)⟩

private theorem preservesWith_getLocalState_tr (me : Participant) (stH : Nat) :
    PreservesWith CompInv StoredValid (PersistentLocalState.getLocalState me stH : Traceful TRState) := fun tr hInv => by
  rw [getLocalState_tr_fst, getLocalState_tr_snd]
  refine ⟨hInv, fun st h => ?_⟩
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩ <;> rw [he] at h
  · nomatch h
  · dsimp only at h; split at h
    · next hp => subst hp; cases h; exact hInv.2.storedOK p st stH he
    · nomatch h

private theorem preservesWith_getEntry_trEv (h : Nat) :
    PreservesWith CompInv (fun e : TREntry => ∀ s pk n seed r src, e.ev = .SkippedKeyStored s pk n seed r src → ValidSeed seed)
      (DY.getEntry h : Traceful TREntry) := fun tr hInv => by
  simp only [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨hInv, fun e he s pk n seed r src hev => hInv.2.skippedSeedValid s pk n seed r src ⟨h, hev ▸ eventLoggedAt_of_at? he⟩⟩

private theorem preservesWith_ensureReceiverChain (st₀ : TRState) (theirPk : Bytes)
    (h₀ : StoredValid st₀ ∨ (ValidRoot st₀.rk ∧ st₀.recv = [])) :
    PreservesWith CompInv (fun p : TRState × RecvChain × Bool => StoredValid p.1 ∧ ValidChain p.2.1.chainKey)
      (ensureReceiverChain st₀ theirPk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  rcases hrec : recvChainFor st₀.toDRState theirPk with _ | ⟨c, _ | _⟩ <;> dsimp only
  · exact PreservesWith.failure
  · unfold DY.Libsignal.TripleRatchet.recvChainFor at hrec
    rcases hfind : findRecvChain st₀.recv theirPk with _ | c_found
    · rw [hfind] at hrec; by_cases hlo : x25519LowOrder theirPk = true <;> simp only [hlo] at hrec <;> nomatch hrec
    · rw [hfind] at hrec; injection hrec with hp; injection hp with hc _; subst hc
      have hmem := List.mem_of_find?_eq_some hfind
      rcases h₀ with hst₀ | ⟨_, hnil⟩
      · exact PreservesWith.pure (st₀, c_found, false) ⟨hst₀, hst₀.recvValid c_found hmem⟩
      · rw [hnil] at hmem; nomatch hmem
  · have hbase : ValidRoot st₀.rk ∧ ∀ x ∈ st₀.recv, ValidChain x.chainKey :=
      h₀.elim (fun h => ⟨h.rkValid, h.recvValid⟩) (fun ⟨hrk, hnil⟩ => ⟨hrk, fun _ hx => by rw [hnil] at hx; nomatch hx⟩)
    have hdh : PreservesWith CompInv (fun p : TRState × RecvChain => StoredValid p.1 ∧ ValidChain p.2.chainKey) (dhRatchetStep st₀ theirPk) := by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
      refine PreservesWith.bind_preserves (Preserves.guardP _) fun _ => PreservesWith.bind (preservesWith_genRand_sd 32) fun dhs hdhs => ?_
      have hrk1 := ValidRoot.step theirPk st₀.dhs hbase.1
      have hckr := ValidChain.of_root (ValidChainRoot.chain theirPk st₀.dhs hbase.1)
      exact PreservesWith.pure _ ⟨⟨ValidRoot.step theirPk dhs hrk1, ValidChain.of_root (ValidChainRoot.chain theirPk dhs hrk1),
        fun y hy => (List.mem_append.mp (List.mem_of_mem_drop hy)).elim (hbase.2 y) (fun h => by rw [List.mem_singleton] at h; exact h ▸ hckr), hdhs⟩, hckr⟩
    exact PreservesWith.bind hdh fun ⟨st, c'⟩ hp => PreservesWith.pure (st, c', true) hp

private theorem consumeMessageKey_valid {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (hc : ValidChain c.chainKey) (h : consumeMessageKey c counter = some (seed, c')) :
    ValidSeed seed ∧ ValidChain c'.chainKey := by
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at h
  split at h; · nomatch h
  split at h; · nomatch h
  split at h; · nomatch h
  injection h with hp; injection hp with hseed hc'
  have hck := hc.chainKeyAt (counter.toNat - c.index.toNat)
  exact ⟨hseed ▸ ValidSeed.of_chain hck, hc' ▸ hck.kdfCk_fst⟩

private theorem setRecvChain_valid {recv : List RecvChain} {c : RecvChain}
    (hrecv : ∀ x ∈ recv, ValidChain x.chainKey) (hc : ValidChain c.chainKey) :
    ∀ y ∈ setRecvChain recv c, ValidChain y.chainKey := fun y hy => by
  rcases List.mem_map.mp (by rw [setRecvChain] at hy; exact hy) with ⟨x, hx, rfl⟩
  split; exact hc; exact hrecv x hx

private theorem bind_trans {Inv₁ Inv₂ Inv₃ : ExecTrace → Prop} {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : ∀ tr, Inv₁ tr → (x.run tr).1.isSome = true ∧ Inv₂ (x.run tr).2.val)
    (hf : ∀ a tr, Inv₂ tr → Inv₃ ((f a).run tr).2.val) :
    ∀ tr, Inv₁ tr → Inv₃ ((x >>= f).run tr).2.val := fun tr hInv => by
  rw [Traceful.run_bind]; obtain ⟨hs, hm⟩ := hx tr hInv; rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [h] at hs; cases hs
  · rw [h] at hm; exact hf a trMid hm

private theorem preserves_bobStart_afterOpk (b a : Participant) (o : BobHandshakeOut)
    (st : TRState) (hst : StoredValid st) (msg : TRSignalMsg) (c c' : RecvChain)
    (hc : ValidChain c.chainKey) (hc' : ValidChain c'.chainKey) (ratcheted : Bool)
    (seed pqSalt m : Bytes) (hseed : ValidSeed seed) (spqr' : Bytes) :
    Preserves CompInv (do
      let doneIdx ← traceLength
      ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
      if ratcheted then
        ProtocolEvent.logEvent (TREvent.DHRatchet b st.peer msg.ratchetKey (DiffieHellman.dhPk st.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
      ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
      let skipped := msg.counter.toNat - c.index.toNat
      let childIdx := (← traceLength) + skipped + 2
      logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
        { st with recv := setRecvChain st.recv c', spqr := spqr' }) := by
  have hst' : StoredValid { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
    ⟨hst.rkValid, hst.cksValid, setRecvChain_valid hst.recvValid hc', hst.dhsZero⟩
  refine Preserves.bind Preserves.traceLength fun _ => Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl) fun _ => ?_
  cases ratcheted <;> dsimp only
  · exact Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl) fun _ =>
      Preserves.bind Preserves.traceLength fun _ =>
      Preserves.bind (preserves_logSkippedKeys _ _ _ _ _ _ _ hc) fun _ =>
      Preserves.bind (preserves_logTR_inert _) fun _ =>
      preserves_logMessageKeyAndStore b _ .receiver _ _ _ _ _ _ hseed hst'
  · exact Preserves.bind (preserves_logTR_inert _) fun _ =>
      bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, enter_honestDH _ st.dhs _ hst.dhsZero tr h⟩) fun _ =>
      bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, by rw [logEvent_snd]; exact h.append_other rfl rfl⟩) fun _ =>
      bind_trans (fun tr h => by unfold DY.Libsignal.TripleRatchet.traceLength; simp only [Traceful.run_mk]; exact ⟨rfl, h⟩) fun _ =>
      bind_trans (fun tr h => ⟨logSkippedKeys_isSome _ _ _ _ _ _ _ tr, preservesExcept_logSkippedKeys st.dhs _ _ _ _ _ _ _ hc tr h⟩) fun _ =>
      bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, preservesExcept_logTR_inert st.dhs _ rfl tr h⟩) fun _ =>
      resolve_logMessageKeyAndStore st.dhs b _ _ _ _ _ _ _ _ hseed hst' rfl

theorem compInv_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) : CompInv tr :=
  reachable_ind_standard CompInv.nil (fun n => Preserves.genRand (fun _ _ h => h.append_other rfl rfl) n)
    (fun m => Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) m)
    (fun _ _ => Preserves.logEvent fun _ h => h.append_other rfl rfl)
    (fun _ _ => Preserves.storeLocalState_pq fun _ h => h.append_other rfl rfl) (fun _ _ _ => preserves_logTR_inert _)
    (fun _ _ _ _ => preserves_logTR_inert _) (fun a b idStateIdx regIdxB bh => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
      refine Preserves.bind_with (preservesWith_aliceHandshake (fun _ _ h => h.append_other rfl rfl) a b idStateIdx regIdxB bh) fun o ⟨ikm, hkeys⟩ =>
        Preserves.bind_with (preservesWith_genRand_sd 32) fun dhsA hdhsA =>
        Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
        Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
        Preserves.bind Preserves.traceLength fun _ =>
        Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl) fun _ =>
        Preserves.bind (preserves_logTR_inert _) fun _ =>
        Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl) fun _ =>
        Preserves.storeLocalState_tr fun _ h => h.append_storeTR
          ⟨ValidRoot.step o.spk dhsA (hkeys ▸ ValidRoot.pqxdh ikm),
           ValidChain.of_root (ValidChainRoot.chain o.spk dhsA (hkeys ▸ ValidRoot.pqxdh ikm)),
           fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact ValidChain.of_root (hkeys ▸ ValidChainRoot.pqxdh ikm), hdhsA⟩)
    (fun b a kh regIdxA mh pqIdx spqrMsgIdx => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
      refine Preserves.bind_with (preservesWith_bobHandshake b a kh regIdxA mh.ek mh.ct) fun o ⟨ikm, hkeys⟩ =>
        Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg =>
        Preserves.bind_with (preservesWith_ensureReceiverChain _ msg.ratchetKey (.inr ⟨hkeys ▸ ValidRoot.pqxdh ikm, rfl⟩)) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
      dsimp only; rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · obtain ⟨hseed, hc'⟩ := consumeMessageKey_valid hc hcons
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · refine Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
            Preserves.bind (Preserves.receiveMessage _) fun pqSalt =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun m => ?_
          rcases hopk : o.opk with _ | _ <;> dsimp only
          · rw [← hopk]; exact preserves_bobStart_afterOpk b a o st hst msg c c' hc hc' ratcheted seed pqSalt m hseed spqr'
          · exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
              Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl) fun _ => by
              rw [← hopk]; exact preserves_bobStart_afterOpk b a o st hst msg c c' hc hc' ratcheted seed pqSalt m hseed spqr')
    (fun me stH coinsLen pqIdx => by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      exact Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst =>
        Preserves.bind (Preserves.guardP _) fun _ =>
        Preserves.bind (Preserves.genRand (fun _ _ h => h.append_other rfl rfl) 32) fun _ =>
        Preserves.bind (Preserves.genRand (fun _ _ h => h.append_other rfl rfl) coinsLen) fun _ =>
        Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
        Preserves.bind (Preserves.receiveMessage _) fun _ =>
        Preserves.bind (preserves_logTR_inert _) fun _ =>
        Preserves.bind (preserves_logMessageKeyAndStore me _ .sender _ _ _ _ _ _ (ValidSeed.of_chain hst.cksValid)
          ⟨hst.rkValid, hst.cksValid.kdfCk_fst, hst.recvValid, hst.dhsZero⟩) fun _ =>
        Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _)
    (fun me stH msgH pqIdx spqrMsgIdx => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st₀ hst₀ =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind_with (preservesWith_ensureReceiverChain st₀ msg.ratchetKey (.inl hst₀)) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
      dsimp only; rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · obtain ⟨hseed, hc'⟩ := consumeMessageKey_valid hc hcons
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · refine Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
            Preserves.bind (Preserves.receiveMessage _) fun _ =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
          have hst' : StoredValid { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
            ⟨hst.rkValid, hst.cksValid, setRecvChain_valid hst.recvValid hc', hst.dhsZero⟩
          cases ratcheted
          · exact Preserves.bind (preserves_logSkippedKeys _ _ _ _ _ _ _ hc) fun _ =>
              Preserves.bind (preserves_logTR_inert _) fun _ =>
              preserves_logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ hseed hst'
          · exact Preserves.bind (preserves_logTR_inert _) fun _ =>
              bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, enter_honestDH _ st.dhs _ hst.dhsZero tr h⟩) fun _ =>
              bind_trans (fun tr h => ⟨logSkippedKeys_isSome _ _ _ _ _ _ _ tr, preservesExcept_logSkippedKeys st.dhs _ _ _ _ _ _ _ hc tr h⟩) fun _ =>
              bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, preservesExcept_logTR_inert st.dhs _ rfl tr h⟩) fun _ =>
              resolve_logMessageKeyAndStore st.dhs me _ _ _ _ _ _ _ _ hseed hst' rfl)
    (fun me stH msgH evH pqIdx spqrMsgIdx => by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind_with (preservesWith_getEntry_trEv evH) fun ⟨ev⟩ he => ?_
      cases ev with
      | SkippedKeyStored s pk n seed rIdx src =>
        have hseed := he s pk n seed rIdx src rfl; dsimp only
        refine Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (Preserves.guardTrace _) fun _ => ?_
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _) fun _ =>
            Preserves.bind (Preserves.receiveMessage _) fun _ =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
            Preserves.bind (preserves_logTR_inert _) fun _ =>
            Preserves.bind (preserves_logTR_inert _) fun _ =>
            preserves_logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ hseed ⟨hst.rkValid, hst.cksValid, hst.recvValid, hst.dhsZero⟩
      | _ => exact Preserves.failure)
    (fun me stH k => by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst => ?_
      cases k <;> dsimp only
      · exact Preserves.bind (preserves_logTR_inert _) fun _ => Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _
      · exact Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH (fun _ _ _ he => by cases he)
          (h.2.append_trEv (fun _ _ _ he => by cases he; exact hst.dhsZero) (fun _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ he => by cases he))) fun _ =>
          Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _
      · exact Preserves.bind (preserves_logTR_inert _) fun _ => Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _
      · rcases findRecvChain st.recv _ with _ | _ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (preserves_logTR_inert _) fun _ => Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl) _)
    hReach

theorem honestDH_event_imp_stored {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {s : SessionInfo} {d : Bytes} {r : Nat} (h : tr.EventLogged (TREvent.HonestDH s d r)) :
    ∃ me st j, StateStoredAt me st j tr ∧ st.dhs = d :=
  (compInv_reachable hReach).1 s d r h

theorem not_dhs_excuses_msgKey {tr : ExecTrace} {Knows : Bytes → Prop}
    (hReach : tr.Reachable reachability) {mk : Bytes}
    (hmk : (mkTestTracePredicates tr Knows).MessageKey mk) {d : Bytes}
    (hd : (∃ s' i', tr.EventLogged (TREvent.ExposedDHs s' d i')) ∨ (mkTestTracePredicates tr Knows).HonestDH d) :
    mk ≠ d ∧ ¬ DerivesMsgKey d mk ∧ ∀ ck, ¬ (DerivesChain d ck ∧ DerivesMsgKey ck mk) := by
  have hShape := (compInv_reachable hReach).2
  rcases hmk with ⟨pq, s, dir, n, i, p, hev⟩
  have hd0 : saltDepth d = 0 := by
    rcases hd with ⟨s', i', he⟩ | ⟨s', i', hh⟩ | ⟨me, st, j, hst, rfl⟩
    · exact hShape.exposedDHsZero s' d i' he
    · exact hShape.honestDHZero s' d i' hh
    · exact (hShape.storedOK me st j hst).dhsZero
  exact not_excused_of_validSeed_of_saltDepth_zero (hShape.msgKeySeedValid s dir mk pq n i p hev) hd0

end

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces
