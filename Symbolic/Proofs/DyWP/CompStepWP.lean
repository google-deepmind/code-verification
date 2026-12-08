/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Composed-Model `Preserves` Combinators (`CompStepWP`)

Reusable parametric `CompTrace.Preserves` combinators for every primitive and protocol transition of
`DY.Libsignal.Composed`, parameterized solely by trace-append closure hooks on `Inv : ExecTrace → Prop`.
Eliminates repeated 200–400-line per-transition `Preserves` boilerplate across invariant files.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.DyWP.CompStepWP

open DY
open DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles
  PreKeyMsgHandles getKey registerIdentity registerCorruptIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH breakKEM
  invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo KeyDir KeyComponent kdfCk
  dhRatchetStep ensureReceiverChain logSkippedKeys logMessageKeyAndStore messageEncrypt
  messageEncryptAbort messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE Preserves
  bind_aliceHandshake_at bind_bobHandshake_at TRStateStoredAt TRStEntry NetEntry
  getLocalState_tr_fst getLocalState_tr_snd receiveMessage_fst receiveMessage_snd
  verifyMacAndDecrypt_trace mkRand run_bind_fst run_bind_snd)

/-! ## Single-append `Preserves` wrappers -/

theorem preserves_sendMessage {Inv : ExecTrace → Prop}
    (h : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg))) (msg : Bytes) :
    Preserves Inv (Network.sendMessage msg) := by
  intro tr hInv
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr msg hInv

theorem preserves_genRand {Inv : ExecTrace → Prop}
    (h : ∀ tr n, Inv tr → Inv (tr.append (RndE n))) (n : Nat) :
    Preserves Inv (Random.genRand n) := by
  intro tr hInv
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr n hInv

theorem preserves_storeLocalState_pq {Inv : ExecTrace → Prop} {me : Participant} {st : PQXDHState}
    (h : ∀ tr, Inv tr → Inv (tr.append (PQStE me st))) :
    Preserves Inv (PersistentLocalState.storeLocalState me st) := by
  intro tr hInv
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr hInv

theorem preserves_storeLocalState_tr {Inv : ExecTrace → Prop} {me : Participant} {st : TRState}
    (h : ∀ tr, Inv tr → Inv (tr.append (TRStE me st))) :
    Preserves Inv (PersistentLocalState.storeLocalState me st) := by
  intro tr hInv
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr hInv

theorem preserves_logEvent_pq {Inv : ExecTrace → Prop} {ev : PQXDHEvent}
    (h : ∀ tr, Inv tr → Inv (tr.append (PQEvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := by
  intro tr hInv
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr hInv

theorem preserves_logEvent_tr {Inv : ExecTrace → Prop} {ev : TREvent}
    (h : ∀ tr, Inv tr → Inv (tr.append (TREvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := by
  intro tr hInv
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr hInv

theorem preserves_logEvent_c {Inv : ExecTrace → Prop} {ev : ComposedEvent}
    (h : ∀ tr, Inv tr → Inv (tr.append (CEvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := by
  intro tr hInv
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr hInv

/-! ## Subprogram combinators -/

theorem preserves_getKey {Inv : ExecTrace → Prop}
    (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    Preserves Inv (getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Preserves.bind (Preserves.getLocalState_pq p stateIdx) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

theorem preserves_logMessageKeyAndStore {Inv : ExecTrace → Prop}
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes)
    (counter : UInt32) (rIdx childStateIdx : Nat) (st : TRState) :
    Preserves Inv (logMessageKeyAndStore me s dir seed pqSalt counter rIdx childStateIdx st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
    preserves_storeLocalState_tr (htrSt · me st)

theorem preserves_logSkippedKeys_sk {Inv : ExecTrace → Prop}
    (htrEv : ∀ tr s pk n seed rIdx src, Inv tr →
      Inv (tr.append (TREvE (.SkippedKeyStored s pk n seed rIdx src))))
    (s : SessionInfo) (ratchetKey : Bytes) (rIdx sourceStateIdx : Nat) :
    ∀ (count : Nat) (ck : Bytes) (idx : UInt32),
      Preserves Inv (logSkippedKeys s ratchetKey rIdx sourceStateIdx ck idx count)
  | 0, _, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact Preserves.pure ()
  | count + 1, ck, idx => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact Preserves.bind (preserves_logEvent_tr (htrEv · _ _ _ _ _ _)) fun _ =>
      preserves_logSkippedKeys_sk htrEv s ratchetKey rIdx sourceStateIdx count (kdfCk ck).1 (idx + 1)

theorem preserves_logSkippedKeys {Inv : ExecTrace → Prop}
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (s : SessionInfo) (ratchetKey : Bytes) (rIdx sourceStateIdx : Nat)
    (count : Nat) (ck : Bytes) (idx : UInt32) :
    Preserves Inv (logSkippedKeys s ratchetKey rIdx sourceStateIdx ck idx count) :=
  preserves_logSkippedKeys_sk (fun tr _ _ _ _ _ _ h => htrEv tr _ h) s ratchetKey rIdx sourceStateIdx count ck idx

theorem preserves_dhRatchetStep {Inv : ExecTrace → Prop}
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (st : TRState) (peerRatchetKey : Bytes) :
    Preserves Inv (dhRatchetStep st peerRatchetKey) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  exact Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ => Preserves.pure _

theorem preserves_ensureReceiverChain {Inv : ExecTrace → Prop}
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (st : TRState) (peerRatchetKey : Bytes) :
    Preserves Inv (ensureReceiverChain st peerRatchetKey) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · exact Preserves.pure _
  · exact Preserves.bind (preserves_dhRatchetStep hrnd st peerRatchetKey) fun ⟨_, _⟩ =>
      Preserves.pure _
  · exact Preserves.failure

/-! ## Protocol transition combinators -/

theorem preserves_registerIdentity {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr p ik vk, Inv tr → Inv (tr.append (PQEvE (.IdentityRegistered p ik vk true))))
    (hpqSt : ∀ tr p sk, Inv tr → Inv (tr.append (PQStE p { kind := .identity, sk })))
    (p : Participant) :
    Preserves Inv (registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · p _ _)) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    preserves_storeLocalState_pq (hpqSt · p _)

theorem preserves_registerCorruptIdentity {Inv : ExecTrace → Prop}
    (hpqEv1 : ∀ tr p ik vk, Inv tr → Inv (tr.append (PQEvE (.IdentityRegistered p ik vk false))))
    (hpqEv2 : ∀ tr p ik, Inv tr → Inv (tr.append (PQEvE (.CompromisedIK p ik))))
    (p : Participant) (skIdx : Nat) :
    Preserves Inv (registerCorruptIdentity p skIdx) := by
  unfold DY.Libsignal.PQXDH.registerCorruptIdentity
  exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (Preserves.receiveMessage skIdx) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv1 · p _ _)) fun _ =>
    preserves_logEvent_pq (hpqEv2 · p _)

theorem preserves_genSignedPrekey {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b spk, Inv tr → Inv (tr.append (PQEvE (.SignedPrekeyPublished b spk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .signedPrekey, sk })))
    (b : Participant) (idStateIdx : Nat) :
    Preserves Inv (genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  exact Preserves.bind (preserves_getKey b idStateIdx .identity) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ =>
    Preserves.bind (preserves_genRand hrnd 64) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    Preserves.bind (preserves_storeLocalState_pq (hpqSt · b _)) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.pure _

theorem preserves_genPQPrekey {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b pqpk, Inv tr → Inv (tr.append (PQEvE (.PQPrekeyPublished b pqpk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .pqPrekey, sk })))
    (b : Participant) (idStateIdx : Nat) :
    Preserves Inv (genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  exact Preserves.bind (preserves_getKey b idStateIdx .identity) fun _ =>
    Preserves.bind (preserves_genRand hrnd 64) fun _ =>
    Preserves.bind (preserves_genRand hrnd 64) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    Preserves.bind (preserves_storeLocalState_pq (hpqSt · b _)) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.pure _

theorem preserves_genOneTimePrekey {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.OneTimePrekeyPublished b opk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .oneTimePrekey, sk })))
    (b : Participant) :
    Preserves Inv (genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  exact Preserves.bind (preserves_genRand hrnd 32) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    Preserves.bind (preserves_storeLocalState_pq (hpqSt · b _)) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.pure _

theorem preserves_aliceStart_honest {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr a b ikA ikB spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.AliceDone a b ikA ikB spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr a b pk1 pk2, Inv tr → Inv (tr.append (TREvE (.InitSession a b pk1 pk2))))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves Inv (aliceStart a b idStateIdx regIdxB bh) := by
  intro tr hInv
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hInv (hrnd tr 32 hInv) ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hInv2 : Inv ((tr.append (RndE 32)).append (RndE 32)) :=
    hrnd _ 32 (hrnd tr 32 hInv)
  refine (show Preserves Inv _ by
    exact Preserves.bind (preserves_genRand hrnd 32) fun _ =>
      Preserves.bind (preserves_sendMessage hnet _) fun _ =>
      Preserves.bind (preserves_sendMessage hnet _) fun _ =>
      Preserves.bind Preserves.traceLength fun _ =>
      Preserves.bind (preserves_logEvent_pq (hpqEv · a b _ _ _ _ _ _ _ _)) fun _ =>
      Preserves.bind (preserves_logEvent_tr (htrEv · a b _ _)) fun _ =>
      Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
      preserves_storeLocalState_tr (htrSt · a _)) _ hInv2

theorem preserves_aliceStart {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr a b ikA ikB spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.AliceDone a b ikA ikB spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves Inv (aliceStart a b idStateIdx regIdxB bh) :=
  preserves_aliceStart_honest hnet hrnd hpqEv (fun tr _ _ _ _ h => htrEv tr _ h) hcEv htrSt a b idStateIdx regIdxB bh

theorem preserves_bobStart {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqOpk : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.OPKUsed b opk))))
    (hpqBob : ∀ tr b a ikB ikA spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.BobDone b a ikB ikA spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  intro tr hInv
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.Composed.bobStart_eq_inline]
  refine bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr hInv ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine (show Preserves Inv _ by
    refine Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun _ => ?_
    refine Preserves.bind (preserves_ensureReceiverChain hrnd _ _) fun ⟨_, _, _⟩ => ?_
    dsimp only
    split
    · split
      · refine Preserves.bind (preserves_sendMessage hnet _) fun _ => ?_
        refine Preserves.bind (Preserves.receiveMessage pqIdx) fun _ => ?_
        refine Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
        split
        · refine Preserves.bind (Preserves.guardTrace _) fun _ =>
            Preserves.bind (preserves_logEvent_pq (hpqOpk · b _)) fun _ =>
            Preserves.bind Preserves.traceLength fun _ =>
            Preserves.bind (preserves_logEvent_pq (hpqBob · b a _ _ _ _ _ _ _ _)) fun _ => ?_
          split
          · exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
              Preserves.bind Preserves.traceLength fun _ =>
              Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              preserves_logMessageKeyAndStore htrEv htrSt b _ .receiver _ _ _ _ _ _
          · exact Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
              Preserves.bind Preserves.traceLength fun _ =>
              Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              preserves_logMessageKeyAndStore htrEv htrSt b _ .receiver _ _ _ _ _ _
        · refine Preserves.bind Preserves.traceLength fun _ =>
            Preserves.bind (preserves_logEvent_pq (hpqBob · b a _ _ _ _ _ _ _ _)) fun _ => ?_
          split
          · exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
              Preserves.bind Preserves.traceLength fun _ =>
              Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              preserves_logMessageKeyAndStore htrEv htrSt b _ .receiver _ _ _ _ _ _
          · exact Preserves.bind (preserves_logEvent_c (hcEv · _)) fun _ =>
              Preserves.bind Preserves.traceLength fun _ =>
              Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
              Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
              preserves_logMessageKeyAndStore htrEv htrSt b _ .receiver _ _ _ _ _ _
      · exact Preserves.failure
    · exact Preserves.failure) _ hInv

theorem preserves_messageEncrypt {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves Inv (messageEncrypt me stH coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  exact Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ =>
    Preserves.bind (preserves_genRand hrnd coinsLen) fun _ =>
    Preserves.bind (preserves_sendMessage hnet _) fun _ =>
    Preserves.bind (Preserves.receiveMessage pqIdx) fun _ =>
    Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
    Preserves.bind (preserves_logMessageKeyAndStore htrEv htrSt me _ .sender _ _ _ _ _ _) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_messageEncryptAbort {Inv : ExecTrace → Prop}
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (me : Participant) (stH : Nat) :
    Preserves Inv (messageEncryptAbort me stH) := by
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  exact Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ => Preserves.failure

theorem preserves_messageDecrypt {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx) := by
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
    Preserves.bind (Preserves.receiveSignalMsg msgH) fun _ =>
    Preserves.bind (preserves_ensureReceiverChain hrnd _ _) fun ⟨_, _, _⟩ => ?_
  dsimp only
  split
  · split
    · refine Preserves.bind (preserves_sendMessage hnet _) fun _ =>
        Preserves.bind (Preserves.receiveMessage pqIdx) fun _ =>
        Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
      split
      · exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
          Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
          preserves_logMessageKeyAndStore htrEv htrSt me _ .receiver _ _ _ _ _ _
      · exact Preserves.bind (preserves_logSkippedKeys htrEv _ _ _ _ _ _ _) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
          preserves_logMessageKeyAndStore htrEv htrSt me _ .receiver _ _ _ _ _ _
    · exact Preserves.failure
  · exact Preserves.failure

theorem preserves_messageDecryptSkipped {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
    Preserves.bind (Preserves.receiveSignalMsg msgH) fun _ =>
    Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
  cases ev with
  | SkippedKeyStored _ _ _ _ _ _ =>
    dsimp only
    refine Preserves.bind (Preserves.guardP _) fun _ =>
      Preserves.bind (Preserves.guardTrace _) fun _ => ?_
    split
    · exact Preserves.bind (preserves_sendMessage hnet _) fun _ =>
        Preserves.bind (Preserves.receiveMessage pqIdx) fun _ =>
        Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
        Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
        Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
        preserves_logMessageKeyAndStore htrEv htrSt me _ .receiver _ _ _ _ _ _
    · exact Preserves.failure
  | _ => exact Preserves.failure

theorem preserves_exposeKey {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (me : Participant) (stH : Nat) (k : KeyComponent) :
    Preserves Inv (exposeKey me stH k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine Preserves.bind (Preserves.getLocalState_tr me stH) fun _ => ?_
  cases k with
  | ckr pk =>
    dsimp only
    split
    · exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
        preserves_sendMessage hnet _
    · exact Preserves.failure
  | _ =>
    exact Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
      preserves_sendMessage hnet _

theorem preserves_exposeSpqr {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (me : Participant) (stH : Nat) :
    Preserves Inv (exposeSpqr me stH) := by
  unfold DY.Libsignal.TripleRatchet.exposeSpqr
  exact Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
    Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_exposeSkipped {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (evH : Nat) :
    Preserves Inv (exposeSkipped evH) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
  cases ev with
  | SkippedKeyStored _ _ _ _ _ _ =>
    dsimp only
    exact Preserves.bind (Preserves.guardTrace _) fun _ =>
      Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
      preserves_sendMessage hnet _
  | _ => exact Preserves.failure

theorem preserves_compromiseIK {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr p ik, Inv tr → Inv (tr.append (PQEvE (.CompromisedIK p ik))))
    (p : Participant) (stateIdx : Nat) :
    Preserves Inv (compromiseIK p stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseIK
  exact Preserves.bind (preserves_getKey p stateIdx .identity) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · p _)) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_compromiseSPK {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b spk, Inv tr → Inv (tr.append (PQEvE (.CompromisedSPK b spk))))
    (b : Participant) (stateIdx : Nat) :
    Preserves Inv (compromiseSPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseSPK
  exact Preserves.bind (preserves_getKey b stateIdx .signedPrekey) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_compromisePQSPK {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b pqpk, Inv tr → Inv (tr.append (PQEvE (.CompromisedPQSPK b pqpk))))
    (b : Participant) (stateIdx : Nat) :
    Preserves Inv (compromisePQSPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromisePQSPK
  exact Preserves.bind (preserves_getKey b stateIdx .pqPrekey) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_compromiseOPK {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.CompromisedOPK b opk))))
    (b : Participant) (stateIdx : Nat) :
    Preserves Inv (compromiseOPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseOPK
  exact Preserves.bind (preserves_getKey b stateIdx .oneTimePrekey) fun _ =>
    Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (preserves_logEvent_pq (hpqEv · b _)) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_breakDH {Inv : ExecTrace → Prop}
    (hpqEv : ∀ tr, Inv tr → Inv (tr.append (PQEvE .BrokenDH))) :
    Preserves Inv breakDH :=
  preserves_logEvent_pq hpqEv

theorem preserves_breakKEM {Inv : ExecTrace → Prop}
    (hpqEv : ∀ tr, Inv tr → Inv (tr.append (PQEvE .BrokenKEM))) :
    Preserves Inv breakKEM :=
  preserves_logEvent_pq hpqEv

theorem preserves_invertDH {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (msgIdx : Nat) :
    Preserves Inv (invertDH msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH
  refine Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (Preserves.receiveMessage msgIdx) fun _ => ?_
  split
  · exact preserves_sendMessage hnet _
  · exact Preserves.failure

theorem preserves_invertKEM {Inv : ExecTrace → Prop}
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (msgIdx : Nat) :
    Preserves Inv (invertKEM msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM
  exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
    Preserves.bind (Preserves.receiveMessage msgIdx) fun _ =>
    Preserves.bind (Preserves.monadLiftErr _) fun _ =>
    preserves_sendMessage hnet _

/-! ## Generic `TraceWP` Hoare-Style Combinators -/

/-- Postcondition-carrying trace preservation at a concrete trace `tr`: if `Inv tr` holds then
`Inv` holds on the output trace and any `some a` return value satisfies `Q tr' a`. -/
@[expose] def TraceWP (Inv : ExecTrace → Prop) (tr : ExecTrace) {α : Type}
    (Q : ExecTrace → α → Prop) (x : Traceful α) : Prop :=
  Inv tr → Inv (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q (x.run tr).2.val a

theorem TraceWP.to_preserves {Inv : ExecTrace → Prop} {α : Type} {Q : ExecTrace → α → Prop}
    {x : Traceful α} (h : ∀ tr, TraceWP Inv tr Q x) : Preserves Inv x :=
  fun tr hI => (h tr hI).1

theorem TraceWP.weaken {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type}
    {Q₁ Q₂ : ExecTrace → α → Prop} {x : Traceful α}
    (hx : TraceWP Inv tr Q₁ x) (hw : ∀ tr' a, Q₁ tr' a → Q₂ tr' a) : TraceWP Inv tr Q₂ x :=
  fun hI => let ⟨h1, h2⟩ := hx hI; ⟨h1, fun a ha => hw _ a (h2 a ha)⟩

theorem TraceWP.of_preserves {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type} {x : Traceful α}
    (hx : Preserves Inv x) : TraceWP Inv tr (fun _ _ => True) x :=
  fun hI => ⟨hx tr hI, fun _ _ => trivial⟩

theorem TraceWP.bind {Inv : ExecTrace → Prop} {tr : ExecTrace} {α β : Type}
    {Q : ExecTrace → α → Prop} {R : ExecTrace → β → Prop} {x : Traceful α} {f : α → Traceful β}
    (hx : TraceWP Inv tr Q x) (hf : ∀ tr1 a, tr ≤ tr1 → Q tr1 a → TraceWP Inv tr1 R (f a)) :
    TraceWP Inv tr R (x >>= f) := by
  intro hI; rw [DY.Traceful.run_bind]; have hx0 := hx hI
  rcases h : x.run tr with ⟨_ | a, trMid, hmid⟩ <;> rw [h] at hx0
  · exact ⟨hx0.1, fun _ hb => by cases hb⟩
  · exact hf trMid a hmid (hx0.2 a rfl) hx0.1

theorem TraceWP.of_id {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type} {x : Traceful α}
    (hx : (x.run tr).2.val = tr) : TraceWP Inv tr (fun tr1 _ => tr1 = tr) x :=
  fun hI => by rw [hx]; exact ⟨hI, fun _ _ => rfl⟩

theorem TraceWP.pure {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} (a : α) (ha : Q tr a) :
    TraceWP Inv tr Q (Pure.pure a : Traceful α) := by
  intro hI; rw [DY.Traceful.run_pure]; exact ⟨hI, fun _ hb => Option.some.inj hb ▸ ha⟩

theorem TraceWP.failure {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} : TraceWP Inv tr Q (Alternative.failure : Traceful α) := by
  intro hI; rw [DY.Traceful.run_failure]; exact ⟨hI, fun _ hb => by cases hb⟩

theorem TraceWP.guardP {Inv : ExecTrace → Prop} {tr : ExecTrace} (p : Prop) [Decidable p] :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr ∧ p) (_root_.guard p : Traceful Unit) := by
  unfold _root_.guard; split
  · rename_i hp; exact TraceWP.pure () ⟨rfl, hp⟩
  · exact TraceWP.failure

theorem TraceWP.guardTrace {Inv : ExecTrace → Prop} {tr : ExecTrace} (p : ExecTrace → Bool) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr) (DY.Libsignal.TripleRatchet.guardTrace p) :=
  TraceWP.of_id (by unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk])

theorem TraceWP.traceLength {Inv : ExecTrace → Prop} {tr : ExecTrace} :
    TraceWP Inv tr (fun tr1 n => tr1 = tr ∧ n = tr.length) DY.Libsignal.TripleRatchet.traceLength := by
  intro hI; unfold DY.Libsignal.TripleRatchet.traceLength; rw [DY.Traceful.run_mk]
  exact ⟨hI, fun _ h => ⟨rfl, (Option.some.inj h).symm⟩⟩

theorem TraceWP.getEntry {Inv : ExecTrace → Prop} {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    (i : Nat) : TraceWP Inv tr (fun tr1 e => tr1 = tr ∧ (tr.at? i : Option E) = some e)
      (DY.getEntry i : Traceful E) := by
  intro hI; simp only [DY.getEntry_eq_1]; rw [DY.Traceful.run_mk]
  exact ⟨hI, fun _ ha => ⟨rfl, ha⟩⟩

theorem TraceWP.getLocalState_tr {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH : Nat) :
    TraceWP Inv tr (fun tr1 st => tr1 = tr ∧ TRStateStoredAt me st stH tr)
      (PersistentLocalState.getLocalState me stH : Traceful TRState) := by
  intro hI; rw [getLocalState_tr_snd]; refine ⟨hI, fun st hst => ?_⟩
  rw [getLocalState_tr_fst] at hst
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [he] at hst; cases hst
  · rw [he] at hst; dsimp only at hst
    by_cases hp : p = me
    · subst hp; simp only [↓reduceIte] at hst; cases hst; exact ⟨rfl, he⟩
    · simp only [hp, ↓reduceIte] at hst; cases hst

theorem TraceWP.receiveMessage {Inv : ExecTrace → Prop} {tr : ExecTrace} (msgH : Nat) :
    TraceWP Inv tr (fun tr1 b => tr1 = tr ∧ b.AttackerKnows tr) (Network.receiveMessage msgH) := by
  intro hI; rw [receiveMessage_snd]; refine ⟨hI, fun a ha => ?_⟩
  rw [receiveMessage_fst] at ha
  rcases hat : (tr.at? msgH : Option NetEntry) with _ | ⟨⟨b⟩⟩ <;> rw [hat] at ha
  · cases ha
  · injection ha with ha; subst ha
    exact ⟨rfl, Trace.MessageSentAt_implies_AttackerKnows tr b msgH
      ((DY.Trace.MessageSentAt_eq_1 tr b msgH).mpr hat)⟩

theorem TraceWP.receiveSignalMsg {Inv : ExecTrace → Prop} {tr : ExecTrace} (msgH : Nat) :
    TraceWP Inv tr
      (fun tr1 msg => tr1 = tr ∧ ∃ raw : DY.Bytes, raw.AttackerKnows tr ∧
        DY.Libsignal.TripleRatchet.parseTrSignalMsg raw = some msg)
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgH) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TraceWP.bind (TraceWP.receiveMessage msgH) fun tr1 t _ ⟨ht, hraw_ak⟩ => ?_
  subst tr1
  rcases hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg t with _ | msg
  · exact TraceWP.failure
  · exact TraceWP.bind (TraceWP.guardP _) fun _ _ _ ⟨ht1, _⟩ => TraceWP.pure msg ⟨ht1, t, hraw_ak, hp⟩

theorem TraceWP.verifyMacAndDecrypt {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (st : TRState) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) (pqSalt seed : DY.Bytes) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) :=
  TraceWP.of_id (verifyMacAndDecrypt_trace st msg pqSalt seed tr)

theorem TraceWP.genRand {Inv : ExecTrace → Prop} {tr : ExecTrace} (n : Nat)
    (hrnd : Inv tr → Inv (tr.append (RndE n))) :
    TraceWP Inv tr (fun tr1 r => r = mkRand tr.length n ∧ tr1 = tr.append (RndE n))
      (Random.genRand n) := by
  intro hI
  have h1 : ((Random.genRand n).run tr).1 = some (mkRand tr.length n) := by
    rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, run_bind_fst, DY.Traceful.run_mk]
    dsimp only; rw [DY.Traceful.run_pure]
  have h2 : ((Random.genRand n).run tr).2.val = tr.append (RndE n) := by
    rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, run_bind_snd, DY.Traceful.run_mk]
    dsimp only; rw [DY.Traceful.run_pure]
  rw [h2, h1]; exact ⟨hrnd hI, fun _ hb => ⟨(Option.some.inj hb).symm, rfl⟩⟩

theorem TraceWP.sendMessage {Inv : ExecTrace → Prop} {tr : ExecTrace} {m : DY.Bytes}
    (hnet : Inv tr → Inv (tr.append (NetE m))) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr.append (NetE m)) (Network.sendMessage m) := by
  intro hI; rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨hnet hI, fun _ _ => rfl⟩

theorem TraceWP.logEvent_tr {Inv : ExecTrace → Prop} {tr : ExecTrace} {ev : TREvent}
    (hev : Inv tr → Inv (tr.append (TREvE ev))) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr.append (TREvE ev)) (ProtocolEvent.logEvent ev) := by
  intro hI
  have h2 : ((ProtocolEvent.logEvent ev).run tr).2.val = tr.append (TREvE ev) := by
    rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, run_bind_snd, DY.Traceful.run_mk]
    dsimp only; rw [DY.Traceful.run_pure]
  rw [h2]; exact ⟨hev hI, fun _ _ => rfl⟩

theorem TraceWP.storeLocalState_tr {Inv : ExecTrace → Prop} {tr : ExecTrace}
    {p : Participant} {st : TRState}
    (hst : Inv tr → Inv (tr.append (TRStE p st))) :
    TraceWP Inv tr (fun tr1 i => tr1 = tr.append (TRStE p st) ∧ i = tr.length)
      (PersistentLocalState.storeLocalState p st) := by
  intro hI
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨hst hI, fun _ hb => ⟨rfl, (Option.some.inj hb).symm⟩⟩

theorem logSkippedKeys_run_fst_and_len (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (idx : UInt32) (k : Nat) (tr : ExecTrace),
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).1 = some () ∧
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).2.val.length = tr.length + k
  | _, _, 0, tr => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | ck, idx, k + 1, tr => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys; rw [run_bind_fst, run_bind_snd]
    have hlog1 : ((ProtocolEvent.logEvent
        (TREvent.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)).run tr).1 = some () := by
      simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
        DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
    have hlog2 : ((ProtocolEvent.logEvent
        (TREvent.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)).run tr).2.val.length =
        tr.length + 1 := by
      simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
        DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure,
        DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hlog1]; dsimp only
    obtain ⟨hfst, hlen⟩ := logSkippedKeys_run_fst_and_len s pk rIdx src (kdfCk ck).1 (idx + 1) k _
    exact ⟨hfst, by omega⟩

theorem TraceWP.logSkippedKeys {Inv : ExecTrace → Prop}
    (hev : ∀ tr s pk n seed rIdx src, Inv tr →
      Inv (tr.append (TREvE (.SkippedKeyStored s pk n seed rIdx src))))
    (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) {tr : ExecTrace},
      TraceWP Inv tr (fun _ _ => True) (logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact TraceWP.pure () trivial
  | k + 1, ck, n, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact TraceWP.bind (TraceWP.logEvent_tr (hev _ _ _ _ _ _ _)) fun _ _ _ _ =>
      TraceWP.logSkippedKeys hev s pk rIdx src k (kdfCk ck).1 (n + 1)

/-! ## Prefix-Bounded Weakest-Precondition Combinators (`TraceWPLe`) -/

/-- Prefix-bounded weakest-precondition predicate for invariants `Inv : ExecTrace → Prop`
parameterized by an ambient target trace `T` with `(x.run tr).2.val ≤ T`. -/
@[expose] def TraceWPLe (T : ExecTrace) (Inv : ExecTrace → Prop) (tr : ExecTrace) {α : Type}
    (Q : ExecTrace → α → Prop) (x : Traceful α) : Prop :=
  Inv tr → (x.run tr).2.val ≤ T →
    Inv (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q (x.run tr).2.val a

theorem TraceWPLe.of_traceWP {T : ExecTrace} {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} {x : Traceful α} (h : TraceWP Inv tr Q x) :
    TraceWPLe T Inv tr Q x :=
  fun hI _ => h hI

theorem TraceWPLe.weaken {T : ExecTrace} {Inv : ExecTrace → Prop} {tr : ExecTrace} {α : Type}
    {Q R : ExecTrace → α → Prop} {x : Traceful α}
    (h : TraceWPLe T Inv tr Q x) (hQR : ∀ tr1 a, Q tr1 a → R tr1 a) :
    TraceWPLe T Inv tr R x :=
  fun hI hle => let ⟨h1, h2⟩ := h hI hle; ⟨h1, fun a ha => hQR _ a (h2 a ha)⟩

theorem TraceWPLe.bind {T : ExecTrace} {Inv : ExecTrace → Prop} {tr : ExecTrace} {α β : Type}
    {Q : ExecTrace → α → Prop} {R : ExecTrace → β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TraceWPLe T Inv tr Q x)
    (hf : ∀ tr1 a, tr ≤ tr1 → tr1 ≤ T → Q tr1 a → TraceWPLe T Inv tr1 R (f a)) :
    TraceWPLe T Inv tr R (x >>= f) := by
  intro hI hle
  rw [DY.Traceful.run_bind] at hle ⊢
  rcases h : x.run tr with ⟨_ | a, trMid, hmid⟩ <;> rw [h] at hle
  · have hx0 := hx hI (by rw [h]; exact hle)
    rw [h] at hx0; exact ⟨hx0.1, fun _ hb => by cases hb⟩
  · have hmid_le : trMid ≤ T := Trace.le_trans _ _ _ ((f a).run trMid).2.property hle
    have hx0 := hx hI (by rw [h]; exact hmid_le)
    rw [h] at hx0; exact hf trMid a hmid hmid_le (hx0.2 a rfl) hx0.1 hle

theorem TraceWPLe.getLocalState_tr {T : ExecTrace} {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH : Nat) :
    TraceWPLe T Inv tr
      (fun tr1 st => tr1 = tr ∧ TRStateStoredAt me st stH tr ∧ TRStateStoredAt me st stH T)
      (PersistentLocalState.getLocalState me stH : Traceful TRState) := by
  intro hI hle
  rw [getLocalState_tr_snd] at hle
  have ⟨h1, h2⟩ := TraceWP.getLocalState_tr (Inv := Inv) (tr := tr) me stH hI
  refine ⟨h1, fun st hst => ?_⟩
  obtain ⟨htr, hstored⟩ := h2 st hst
  exact ⟨htr, hstored, Symbolic.Swarm.COMPOSED.CompTrace.trStateStoredAt_mono hle hstored⟩

/-! ## One-Shot Composed Reachability Induction -/

/-- One-shot reachability induction for `DY.Libsignal.Composed.reachability` that automatically
discharges `Trace.nil` and all 18 non-TR-state-mutating transitions (adversary send, all 13 PQXDH
registration/key-gen/compromise/break/invert steps, `messageEncryptAbort`, and all 3 expose steps),
requiring proofs only for the 5 TR-state-mutating steps (`aliceStart`, `bobStart`, `messageEncrypt`,
`messageDecrypt`, `messageDecryptSkipped`) with `tr.Reachable reachability` and step preconditions
available. -/
theorem reachability_of_steps (Inv : ExecTrace → Prop)
    (hnil : Inv Trace.nil)
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st)))
    (htrEvExp : ∀ tr ev,
      (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) →
      Inv tr → Inv (tr.append (TREvE ev)))
    (hAlice : ∀ a b idStateIdx regIdxB bh tr,
      tr.Reachable reachability → Inv tr → Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val)
    (hBob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → Inv tr → Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val)
    (hEnc : ∀ me stH coinsLen pqIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨8, by decide⟩, (me, stH, coinsLen, pqIdx)⟩ tr →
      Inv tr → Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val)
    (hDec : ∀ me stH msgH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨10, by decide⟩, (me, stH, msgH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val)
    (hDecSk : ∀ me stH msgH evH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨11, by decide⟩, (me, stH, msgH, evH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val) :
    ∀ {tr : ExecTrace}, tr.Reachable reachability → Inv tr := by
  intro tr hReach
  induction hReach with
  | Base => exact hnil
  | Step input hPre hR ih =>
    rcases input with ⟨⟨i, hi⟩, inp⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact preserves_sendMessage hnet inp _ ih
    · exact preserves_registerIdentity hnet hrnd (fun t _ _ _ h => hpqEv t _ h) (fun t p sk h => hpqSt t p _ h) inp _ ih
    · rcases inp with ⟨p, skIdx⟩
      exact preserves_registerCorruptIdentity (fun t _ _ _ h => hpqEv t _ h) (fun t _ _ h => hpqEv t _ h) p skIdx _ ih
    · rcases inp with ⟨b, idH⟩
      exact preserves_genSignedPrekey hnet hrnd (fun t _ _ h => hpqEv t _ h) (fun t b sk h => hpqSt t b _ h) b idH _ ih
    · rcases inp with ⟨b, idH⟩
      exact preserves_genPQPrekey hnet hrnd (fun t _ _ h => hpqEv t _ h) (fun t b sk h => hpqSt t b _ h) b idH _ ih
    · exact preserves_genOneTimePrekey hnet hrnd (fun t _ _ h => hpqEv t _ h) (fun t b sk h => hpqSt t b _ h) inp _ ih
    · rcases inp with ⟨a, b, idH, regB, bh⟩; exact hAlice a b idH regB bh _ hR ih
    · rcases inp with ⟨b, a, kh, regA, mh, pqIdx, spqrIdx⟩; exact hBob b a kh regA mh pqIdx spqrIdx _ hR ih
    · rcases inp with ⟨me, stH, coinsLen, pqIdx⟩; exact hEnc me stH coinsLen pqIdx _ hR hPre ih
    · rcases inp with ⟨me, stH⟩; exact preserves_messageEncryptAbort hrnd me stH _ ih
    · rcases inp with ⟨me, stH, msgH, pqIdx, spqrIdx⟩; exact hDec me stH msgH pqIdx spqrIdx _ hR hPre ih
    · rcases inp with ⟨me, stH, msgH, evH, pqIdx, spqrIdx⟩; exact hDecSk me stH msgH evH pqIdx spqrIdx _ hR hPre ih
    · rcases inp with ⟨me, stH, k⟩
      refine (show Preserves Inv (exposeKey me stH k) from ?_) _ ih
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Preserves.bind (Preserves.getLocalState_tr me stH) fun _ => ?_
      cases k with
      | ckr pk =>
        dsimp only; split
        · exact Preserves.bind (preserves_logEvent_tr (htrEvExp · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
            preserves_sendMessage hnet _
        · exact Preserves.failure
      | rk | cks | dhs =>
        exact Preserves.bind (preserves_logEvent_tr (htrEvExp · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
          preserves_sendMessage hnet _
    · rcases inp with ⟨me, stH⟩
      exact (show Preserves Inv (exposeSpqr me stH) from
        Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
        Preserves.bind (preserves_logEvent_tr (htrEvExp · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
        preserves_sendMessage hnet _) _ ih
    · refine (show Preserves Inv (exposeSkipped inp) from ?_) _ ih
      unfold DY.Libsignal.TripleRatchet.exposeSkipped
      refine Preserves.bind (Preserves.getEntry inp) fun ⟨ev⟩ => ?_
      cases ev with
      | SkippedKeyStored _ _ _ _ _ _ =>
        exact Preserves.bind (Preserves.guardTrace _) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htrEvExp · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
          preserves_sendMessage hnet _
      | _ => exact Preserves.failure
    · rcases inp with ⟨p, stateIdx⟩; exact preserves_compromiseIK hnet (fun t _ _ h => hpqEv t _ h) p stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromiseSPK hnet (fun t _ _ h => hpqEv t _ h) b stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromisePQSPK hnet (fun t _ _ h => hpqEv t _ h) b stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromiseOPK hnet (fun t _ _ h => hpqEv t _ h) b stateIdx _ ih
    · exact preserves_breakDH (fun t h => hpqEv t _ h) _ ih
    · exact preserves_breakKEM (fun t h => hpqEv t _ h) _ ih
    · exact preserves_invertDH hnet inp _ ih
    · exact preserves_invertKEM hnet inp _ ih
    · omega

/-- Prefix-bounded variant of `reachability_of_steps` for invariants `Inv : ExecTrace → Prop`
parameterized by an ambient trace `T` (`tr ≤ T`). Automatically discharges `Trace.nil` and all 18
non-TR-state-mutating transitions, handing `tr ≤ T` and `((step ...).run tr).2.val ≤ T` to the 5
TR-state transitions. -/
theorem reachability_of_steps_le {T : ExecTrace} (Inv : ExecTrace → Prop)
    (hnil : Inv Trace.nil)
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st)))
    (htrEvExp : ∀ tr ev,
      (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) →
      Inv tr → Inv (tr.append (TREvE ev)))
    (hAlice : ∀ a b idStateIdx regIdxB bh tr,
      tr.Reachable reachability → tr ≤ T →
      ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val ≤ T →
      Inv tr → Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val)
    (hBob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      Inv tr → Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val)
    (hEnc : ∀ me stH coinsLen pqIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨8, by decide⟩, (me, stH, coinsLen, pqIdx)⟩ tr →
      Inv tr → Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val)
    (hDec : ∀ me stH msgH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨10, by decide⟩, (me, stH, msgH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val)
    (hDecSk : ∀ me stH msgH evH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨11, by decide⟩, (me, stH, msgH, evH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val) :
    ∀ {tr : ExecTrace}, tr.Reachable reachability → tr ≤ T → Inv tr :=
  reachability_of_steps (fun tr => tr ≤ T → Inv tr)
    (fun _ => hnil)
    (fun tr msg ih hle => hnet tr msg (ih (Trace.le_trans _ _ _ (Trace.append_le tr _) hle)))
    (fun tr n ih hle => hrnd tr n (ih (Trace.le_trans _ _ _ (Trace.append_le tr _) hle)))
    (fun tr ev ih hle => hpqEv tr ev (ih (Trace.le_trans _ _ _ (Trace.append_le tr _) hle)))
    (fun tr p st ih hle => hpqSt tr p st (ih (Trace.le_trans _ _ _ (Trace.append_le tr _) hle)))
    (fun tr ev h1 h2 ih hle => htrEvExp tr ev h1 h2 (ih (Trace.le_trans _ _ _ (Trace.append_le tr _) hle)))
    (fun a b i r bh tr hR ih hle =>
      have hprev := Trace.le_trans _ _ _ ((aliceStart a b i r bh).run tr).2.property hle
      hAlice a b i r bh tr hR hprev hle (ih hprev))
    (fun b a kh r mh pq sp tr hR ih hle =>
      have hprev := Trace.le_trans _ _ _ ((bobStart b a kh r mh pq sp).run tr).2.property hle
      hBob b a kh r mh pq sp tr hR hprev hle (ih hprev))
    (fun me st c pq tr hR hP ih hle =>
      have hprev := Trace.le_trans _ _ _ ((messageEncrypt me st c pq).run tr).2.property hle
      hEnc me st c pq tr hR hprev hle hP (ih hprev))
    (fun me st m pq sp tr hR hP ih hle =>
      have hprev := Trace.le_trans _ _ _ ((messageDecrypt me st m pq sp).run tr).2.property hle
      hDec me st m pq sp tr hR hprev hle hP (ih hprev))
    (fun me st m ev pq sp tr hR hP ih hle =>
      have hprev := Trace.le_trans _ _ _ ((messageDecryptSkipped me st m ev pq sp).run tr).2.property hle
      hDecSk me st m ev pq sp tr hR hprev hle hP (ih hprev))

end Symbolic.Proofs.DyWP.CompStepWP
