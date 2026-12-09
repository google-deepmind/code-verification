/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Symbolic.Proofs.DyWP.ComposedWP
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.PersistentGlobalState
import DY.Actions.Random
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent

public section

set_option autoImplicit false

/-!
# Unreachability of Direct Handshake Root and Sending-Chain Key Exposure

Proves `exposedCKs_handshakeCk_dead_shared` and `exposedRK_handshakeRk_dead_shared`: on reachable
traces of `DY.Libsignal.Composed.reachability`, no `TREvent.ExposedCKs` or `TREvent.ExposedRK`
event ever exposes the initial PQXDH handshake keys `keys.ck` or `keys.rk` of any completed
handshake (`HandshakeKeysAt tr j keys`). Every stored `TRState` snapshot derives `st.rk` and
`st.cks` through `createChain` or `kdfCk`, which are domain-separated from `pqxdhKdf`.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeDead

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet (RecvChain SessionInfo KeyComponent KeyDir
  createChain kdfCk findRecvChain setRecvChain recvChainFor consumeMessageKey
  TRState TREvent TRSignalMsg receiveSignalMsg ensureReceiverChain dhRatchetStep
  verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore traceLength
  messageEncrypt messageDecrypt messageDecryptSkipped exposeKey)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys HandshakeKeysAt
  BundleHandles BobKeyHandles PreKeyMsgHandles BobHandshakeOut pqxdhKdf)
open Symbolic.Proofs.DyWP.ComposedWP (EvP EvT NonDonePQX PQXDHEntry Preserves PreservesWith StT TREntry eventLoggedAt_append_other eventLoggedAt_append_same getLocalState_tr_fst getLocalState_tr_snd handshakeKeysAt_append_done handshakeKeysAt_append_nonDone handshakeKeysAt_append_other pqxdhKdf_ck_ne_createChain_snd pqxdhKdf_ck_ne_kdfCk_fst pqxdhKdf_rk_ne_createChain_fst preservesWith_aliceHandshake preservesWith_bobHandshake reachable_ind_standard trStateStoredAt_append_other trStateStoredAt_append_same)

abbrev TRStEntry : Type := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

abbrev TRStE (me : Participant) (st : TRState) : TRStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState TRState)⟩

abbrev TRStateStoredAt (p : Participant) (st : TRState) (i : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? i : Option TRStEntry) = some (TRStE p st)

/-- A root key `rk` is a `createChain` first output (`hkdfBlock1 (hmac _ _) (lit "WhisperRatchet")`). -/
def IsRkShape (rk : Bytes) : Prop := ∃ r₀ p₀ s₀, rk = (createChain r₀ p₀ s₀).1

/-- A sending chain key `ck` is either a `createChain` second output or a `(kdfCk _).1` step. -/
def IsCksShape (ck : Bytes) : Prop := (∃ r₀ p₀ s₀, ck = (createChain r₀ p₀ s₀).2) ∨ ∃ ck₀, ck = (kdfCk ck₀).1

def StoredShape (st : TRState) : Prop := IsRkShape st.rk ∧ IsCksShape st.cks

/-- Reachable-trace invariant separating `pqxdhKdf` outputs from stored and exposed ratchet keys. -/
structure DeadInv (tr : ExecTrace) : Prop where
  handshakeKdf : ∀ doneIdx keys, HandshakeKeysAt tr doneIdx keys → ∃ ikm, keys = pqxdhKdf ikm
  storedOK : ∀ p st j, TRStateStoredAt p st j tr → StoredShape st
  exposedRK : ∀ s rk r, tr.EventLogged (TREvent.ExposedRK s rk r) → IsRkShape rk
  exposedCKs : ∀ s ck n r, tr.EventLogged (TREvent.ExposedCKs s ck n r) → IsCksShape ck

private theorem DeadInv.nil : DeadInv Trace.nil where
  handshakeKdf _ _ h := by
    rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, hev⟩ | ⟨_, _, hev⟩⟩ <;>
      simp only [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at hev
  storedOK _ _ _ h := by
    simp only [TRStateStoredAt, Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h
  exposedRK _ _ _ := fun ⟨_, hev⟩ => by
    simp only [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at hev
  exposedCKs _ _ _ _ := fun ⟨_, hev⟩ => by
    simp only [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at hev

private theorem DeadInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hpq : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (htr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : DeadInv tr) : DeadInv (tr.append e) :=
  ⟨fun j k hk => h.handshakeKdf j k (handshakeKeysAt_append_other hpq hk),
   fun p st j hs => h.storedOK p st j (trStateStoredAt_append_other hst hs),
   fun s rk r ⟨k, hk⟩ => h.exposedRK s rk r ⟨k, eventLoggedAt_append_other htr hk⟩,
   fun s ck n r ⟨k, hk⟩ => h.exposedCKs s ck n r ⟨k, eventLoggedAt_append_other htr hk⟩⟩

private theorem DeadInv.append_pqx {tr : ExecTrace} {ev : PQXDHEvent}
    (hd : ∀ j k, HandshakeKeysAt (tr.append (EvP ev)) j k → HandshakeKeysAt tr j k ∨ ∃ ikm, k = pqxdhKdf ikm)
    (h : DeadInv tr) : DeadInv (tr.append (EvP ev)) :=
  ⟨fun j k hk => (hd j k hk).elim (h.handshakeKdf j k) id,
   fun p st j hs => h.storedOK p st j (trStateStoredAt_append_other rfl hs),
   fun s rk r ⟨k, hk⟩ => h.exposedRK s rk r ⟨k, eventLoggedAt_append_other rfl hk⟩,
   fun s ck n r ⟨k, hk⟩ => h.exposedCKs s ck n r ⟨k, eventLoggedAt_append_other rfl hk⟩⟩

private theorem DeadInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hrk : ∀ s rk r, ev = .ExposedRK s rk r → IsRkShape rk)
    (hcks : ∀ s ck n r, ev = .ExposedCKs s ck n r → IsCksShape ck) (h : DeadInv tr) : DeadInv (tr.append (EvT ev)) :=
  ⟨fun j k hk => h.handshakeKdf j k (handshakeKeysAt_append_other rfl hk),
   fun p st j hs => h.storedOK p st j (trStateStoredAt_append_other rfl hs),
   fun s rk r ⟨k, hk⟩ => (eventLoggedAt_append_same hk).elim (fun ⟨_, h'⟩ => h.exposedRK s rk r ⟨k, h'⟩) (fun ⟨_, he⟩ => hrk s rk r he),
   fun s ck n r ⟨k, hk⟩ => (eventLoggedAt_append_same hk).elim (fun ⟨_, h'⟩ => h.exposedCKs s ck n r ⟨k, h'⟩) (fun ⟨_, he⟩ => hcks s ck n r he)⟩

private theorem DeadInv.append_storeTR {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : StoredShape st₀) (h : DeadInv tr) : DeadInv (tr.append (StT p₀ st₀)) :=
  ⟨fun j k hk => h.handshakeKdf j k (handshakeKeysAt_append_other rfl hk),
   fun p st j hs => (trStateStoredAt_append_same hs).elim (fun ⟨_, h'⟩ => h.storedOK p st j h') (fun ⟨_, _, rfl⟩ => hst₀),
   fun s rk r ⟨k, hk⟩ => h.exposedRK s rk r ⟨k, eventLoggedAt_append_other rfl hk⟩,
   fun s ck n r ⟨k, hk⟩ => h.exposedCKs s ck n r ⟨k, eventLoggedAt_append_other rfl hk⟩⟩

private theorem p_net (m : Bytes) : Preserves DeadInv (Network.sendMessage m) :=
  Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl rfl) m

private theorem p_rnd (n : Nat) : Preserves DeadInv (Random.genRand n) :=
  Preserves.genRand (fun _ _ h => h.append_other rfl rfl rfl) n

private theorem p_stPQ (p : Participant) (st : PQXDHState) : Preserves DeadInv (PersistentLocalState.storeLocalState p st) :=
  Preserves.storeLocalState_pq (fun _ h => h.append_other rfl rfl rfl)

private theorem p_cev (ev : ComposedEvent) : Preserves DeadInv (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent (fun _ h => h.append_other rfl rfl rfl)

private theorem p_pqx_non (ev : PQXDHEvent) (hne : NonDonePQX ev) : Preserves DeadInv (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent (fun _ h => h.append_pqx fun _ _ hk => .inl (handshakeKeysAt_append_nonDone hne hk))

private theorem p_tr_inert (ev : TREvent)
    (hrk : ∀ s rk r, ev ≠ .ExposedRK s rk r) (hcks : ∀ s ck n r, ev ≠ .ExposedCKs s ck n r) :
    Preserves DeadInv (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent (fun _ h => h.append_trEv (fun s rk r he => absurd he (hrk s rk r)) (fun s ck n r he => absurd he (hcks s ck n r)))

private theorem p_stTR (p : Participant) (st : TRState) (hst : StoredShape st) :
    Preserves DeadInv (PersistentLocalState.storeLocalState p st) :=
  Preserves.storeLocalState_tr (fun _ h => h.append_storeTR hst)

private theorem p_logSkipped (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat), Preserves DeadInv (logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0 => Preserves.pure ()
  | ck, n, k + 1 => Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
      p_logSkipped s pk rIdx src (kdfCk ck).1 (n + 1) k

private theorem p_logMkStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState) (hst : StoredShape st) :
    Preserves DeadInv (logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ => p_stTR me st hst

private theorem pw_getTR (me : Participant) (stH : Nat) :
    PreservesWith DeadInv StoredShape (PersistentLocalState.getLocalState me stH : Traceful TRState) := by
  intro tr hInv; rw [getLocalState_tr_fst, getLocalState_tr_snd]; refine ⟨hInv, fun st h => ?_⟩
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [he] at h; nomatch h
  · rw [he] at h; dsimp only at h; split at h
    · next hp => subst hp; cases h; exact hInv.storedOK p st stH he
    · nomatch h

private theorem pw_ensure (st₀ : TRState) (theirPk : Bytes) (h₀ : StoredShape st₀ ∨ st₀.recv = []) :
    PreservesWith DeadInv (fun p : TRState × RecvChain × Bool => StoredShape p.1) (ensureReceiverChain st₀ theirPk) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  rcases hrec : recvChainFor st₀.toDRState theirPk with _ | ⟨c, _ | _⟩ <;> dsimp only
  · exact PreservesWith.failure
  · rcases h₀ with hst₀ | hnil
    · exact PreservesWith.pure (st₀, c, false) hst₀
    · unfold DY.Libsignal.TripleRatchet.recvChainFor DY.Libsignal.TripleRatchet.findRecvChain at hrec
      simp only [hnil, List.find?_nil] at hrec; split at hrec <;> nomatch hrec
  · refine PreservesWith.bind (P := fun p : TRState × RecvChain => StoredShape p.1) ?_ fun ⟨st, c'⟩ hst => PreservesWith.pure (st, c', true) hst
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    exact PreservesWith.bind_preserves (Preserves.guardP _) fun _ =>
      PreservesWith.bind_preserves (p_rnd 32) fun _ => PreservesWith.pure _ ⟨⟨_, _, _, rfl⟩, .inl ⟨_, _, _, rfl⟩⟩

private theorem p_bobAfterOpk (b a : Participant) (o : BobHandshakeOut)
    (hkdf : ∃ ikm, o.keys = pqxdhKdf ikm) (st : TRState) (hst : StoredShape st)
    (msg : TRSignalMsg) (c c' : RecvChain) (ratcheted : Bool) (seed pqSalt m spqr' : Bytes) :
    Preserves DeadInv (do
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
      logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx { st with recv := setRecvChain st.recv c', spqr := spqr' }) := by
  have hDone : Preserves DeadInv (ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)) :=
    Preserves.logEvent fun _ h => h.append_pqx fun _ _ hhk => by
      rcases handshakeKeysAt_append_done hhk with h' | ⟨_, ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩⟩
      · exact .inl h'
      · nomatch he
      · injection he with _ _ _ _ _ _ _ _ _ hk; exact .inr (hk ▸ hkdf)
  have hTail : ∀ doneIdx, Preserves DeadInv (do
      ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
      let skipped := msg.counter.toNat - c.index.toNat
      let childIdx := (← traceLength) + skipped + 2
      logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx { st with recv := setRecvChain st.recv c', spqr := spqr' }) :=
    fun _ => Preserves.bind (p_cev _) fun _ => Preserves.bind Preserves.traceLength fun _ =>
      Preserves.bind (p_logSkipped _ _ _ _ _ _ _) fun _ =>
      Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
      p_logMkStore b _ .receiver _ _ _ _ _ _ ⟨hst.1, hst.2⟩
  refine Preserves.bind Preserves.traceLength fun doneIdx => Preserves.bind hDone fun _ => ?_
  cases ratcheted <;> dsimp only
  · exact hTail doneIdx
  · exact Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
      Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ => hTail doneIdx

theorem deadInv_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) : DeadInv tr :=
  reachable_ind_standard DeadInv.nil p_rnd p_net p_pqx_non p_stPQ
    (fun _ _ _ => p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h))
    (fun _ _ _ _ => p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h))
    (fun a b idH regB bh => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
      refine Preserves.bind_with (preservesWith_aliceHandshake (fun _ _ h => h.append_other rfl rfl rfl) a b idH regB bh) fun o hkdf =>
        Preserves.bind (p_rnd 32) fun _ => Preserves.bind (p_net _) fun _ => Preserves.bind (p_net _) fun _ =>
        Preserves.bind Preserves.traceLength fun _ => Preserves.bind ?_ fun _ =>
        Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
        Preserves.bind (p_cev _) fun _ => p_stTR a _ ⟨⟨_, _, _, rfl⟩, .inl ⟨_, _, _, rfl⟩⟩
      exact Preserves.logEvent fun _ h => h.append_pqx fun _ _ hhk => by
        rcases handshakeKeysAt_append_done hhk with h' | ⟨_, ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩⟩
        · exact .inl h'
        · injection he with _ _ _ _ _ _ _ _ _ hk; exact .inr (hk ▸ hkdf)
        · nomatch he)
    (fun b a kh regA mh pqIdx spqrMsgIdx => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
      refine Preserves.bind_with (preservesWith_bobHandshake b a kh regA mh.ek mh.ct) fun o hkdf =>
        Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg =>
        Preserves.bind_with (pw_ensure _ msg.ratchetKey (.inr rfl)) fun ⟨st, c, ratcheted⟩ hst => ?_
      dsimp only
      rcases consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · refine Preserves.bind (p_net _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun pqSalt =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun m => ?_
          rcases hopk : o.opk with _ | _ <;> dsimp only
          · rw [← hopk]; exact p_bobAfterOpk b a o hkdf st hst msg c c' ratcheted seed pqSalt m spqr'
          · refine Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
              Preserves.bind (p_pqx_non _ fun _ _ _ _ _ _ _ _ _ _ => And.intro (fun h => by cases h) (fun h => by cases h)) fun _ => ?_
            rw [← hopk]; exact p_bobAfterOpk b a o hkdf st hst msg c c' ratcheted seed pqSalt m spqr')
    (fun me stH coinsLen pqIdx => by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      exact Preserves.bind_with (pw_getTR me stH) fun st hst =>
        Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (p_rnd 32) fun _ =>
        Preserves.bind (p_rnd coinsLen) fun _ => Preserves.bind (p_net _) fun _ =>
        Preserves.bind (Preserves.receiveMessage _) fun _ =>
        Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
        Preserves.bind (p_logMkStore me _ .sender _ _ _ _ _ _ ⟨hst.1, .inr ⟨_, rfl⟩⟩) fun _ => p_net _)
    (fun me stH msgH pqIdx spqrMsgIdx => by
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      refine Preserves.bind_with (pw_getTR me stH) fun st₀ hst₀ =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind_with (pw_ensure st₀ msg.ratchetKey (.inl hst₀)) fun ⟨st, c, ratcheted⟩ hst => ?_
      dsimp only
      rcases consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · refine Preserves.bind (p_net _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun _ =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
          cases ratcheted
          · exact Preserves.bind (p_logSkipped _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
              p_logMkStore me _ .receiver _ _ _ _ _ _ ⟨hst.1, hst.2⟩
          · exact Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
              Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
              Preserves.bind (p_logSkipped _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
              p_logMkStore me _ .receiver _ _ _ _ _ _ ⟨hst.1, hst.2⟩)
    (fun me stH msgH evH pqIdx spqrMsgIdx => by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine Preserves.bind_with (pw_getTR me stH) fun st hst =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
      cases ev with
      | SkippedKeyStored _ _ _ _ _ _ =>
        dsimp only
        refine Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (Preserves.guardTrace _) fun _ => ?_
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (p_net _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun _ =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
            Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
            Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ =>
            p_logMkStore me _ .receiver _ _ _ _ _ _ ⟨hst.1, hst.2⟩
      | _ => exact Preserves.failure)
    (fun me stH k => by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Preserves.bind_with (pw_getTR me stH) fun st hst => ?_
      cases k <;> dsimp only
      case rk =>
        exact Preserves.bind (Preserves.logEvent fun _ h => h.append_trEv (fun _ _ _ he => by injection he with _ hrk _; exact hrk ▸ hst.1) (fun _ _ _ _ he => by cases he)) fun _ => p_net _
      case dhs =>
        exact Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ => p_net _
      case cks =>
        exact Preserves.bind (Preserves.logEvent fun _ h => h.append_trEv (fun _ _ _ he => by cases he) (fun _ _ _ _ he => by injection he with _ hck _ _; exact hck ▸ hst.2)) fun _ => p_net _
      case ckr pk =>
        rcases findRecvChain st.recv pk with _ | _ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (p_tr_inert _ (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)) fun _ => p_net _)
    hReach

/-! ## Main Deadness Theorems -/

/-- No reachable trace logs `ExposedCKs s keys.ck n r` for any completed handshake's `keys`. -/
theorem exposedCKs_handshakeCk_dead_shared : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys n r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧ HandshakeKeysAt tr j keys ∧
      tr.EventLogged (TREvent.ExposedCKs s keys.ck n r) := by
  intro tr hR ⟨s, j, keys, n, r, _, hK, hE⟩
  have hInv := deadInv_reachable hR
  obtain ⟨ikm, rfl⟩ := hInv.handshakeKdf j keys hK
  rcases hInv.exposedCKs s (pqxdhKdf ikm).ck n r hE with ⟨r₀, p₀, s₀, hcc⟩ | ⟨ck₀, hck⟩
  · exact pqxdhKdf_ck_ne_createChain_snd ikm r₀ p₀ s₀ hcc
  · exact pqxdhKdf_ck_ne_kdfCk_fst ikm ck₀ hck

/-- No reachable trace logs `ExposedRK s keys.rk r` for any completed handshake's `keys`. -/
theorem exposedRK_handshakeRk_dead_shared : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧ HandshakeKeysAt tr j keys ∧
      tr.EventLogged (TREvent.ExposedRK s keys.rk r) := by
  intro tr hR ⟨s, j, keys, r, _, hK, hE⟩
  have hInv := deadInv_reachable hR
  obtain ⟨ikm, rfl⟩ := hInv.handshakeKdf j keys hK
  obtain ⟨r₀, p₀, s₀, hrk⟩ := hInv.exposedRK s (pqxdhKdf ikm).rk r hE
  exact pqxdhKdf_rk_ne_createChain_fst ikm r₀ p₀ s₀ hrk

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeDead
