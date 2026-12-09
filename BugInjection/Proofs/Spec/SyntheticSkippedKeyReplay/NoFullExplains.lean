/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs

/-!
# Unconditional `¬ Explains` Proof for `synthetic-skipped-key-replay`
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## Symbolic Trace Execution & Invariant Lemmas for `not_explains_trace` -/

theorem p_c1_message_tryFrom_counter_zero :
    ∃ m, CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message = .ok m ∧
      m.counter = 0 := by
  have h : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message with
    | .ok m => decide (m.counter = 0)
    | .error _ => false) = true := by decide +kernel
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message with
  | error _ => rw [htry] at h; cases h
  | ok m => rw [htry] at h; exact ⟨m, rfl, of_decide_eq_true h⟩

theorem runWrapped_ev4 : runWrapped ev4 = true := by
  show (ev4.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [ev4_input_eq_fast]; decide +kernel

theorem runWrapped_ev5 : runWrapped ev5 = true := by
  show (ev5.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [← ev4_input_eq_ev5_input, ev4_input_eq_fast]; decide +kernel

theorem runWrapped_ev3 : runWrapped ev3 = true := by
  show (ev3.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [ev3_input_eq_fast]; decide +kernel

theorem run_bind_isSome {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (h : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1.isSome = true ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [CompTrace.run_bind_fst] at h
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at h; cases h
  · refine ⟨a, rfl, ?_, ?_⟩
    · rw [hx] at h; exact h
    · rw [CompTrace.run_bind_snd, hx]

theorem sendMessage_run (t : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage t : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage t : Traceful Nat).run tr).2.val = tr.append (CompTrace.NetE t) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

theorem genRand_run (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).1 = some (CompTrace.mkRand tr.length n) ∧
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).2.val = tr.append (CompTrace.RndE n) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem logEvent_tr_run (ev : DY.Libsignal.TripleRatchet.TREvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val = tr.append (CompTrace.TREvE ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem logEvent_pq_run (ev : DY.Libsignal.PQXDH.PQXDHEvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val = tr.append (CompTrace.PQEvE ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem logEvent_c_run (ev : ComposedEvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val = tr.append (CompTrace.CEvE ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem storeLocalState_tr_run (me : Participant) (st : DY.Libsignal.TripleRatchet.TRState)
    (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.TRStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

theorem storeLocalState_pq_run (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState)
    (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.PQStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

def NoBobBefore3 (tr : ExecTrace) : Prop :=
  (∀ idx st, ¬ CompTrace.TRStateStoredAt "bob" st idx tr) ∧
  (∀ idx s pk n seed rIdx src,
    ¬ tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) idx) ∧
  (∀ idx b a ikB ikA spk pqpk opk ek ct keys,
    ¬ tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx)

theorem noBobBefore3_nil : NoBobBefore3 Trace.nil := by
  refine ⟨fun idx st h => ?_, fun idx _ _ _ _ _ _ h => ?_, fun idx _ _ _ _ _ _ _ _ _ _ h => ?_⟩
  · simp [CompTrace.TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h
  · rw [DY.Trace.EventLoggedAt_eq_1] at h
    simp [Trace.at?, DY.Trace.length_eq_1] at h
  · rw [DY.Trace.EventLoggedAt_eq_1] at h
    simp [Trace.at?, DY.Trace.length_eq_1] at h

theorem noBobBefore3_append_net {tr : ExecTrace} (t : DY.Bytes) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.NetE t)) :=
  ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
   fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

theorem noBobBefore3_append_rnd {tr : ExecTrace} (n : Nat) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.RndE n)) :=
  ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
   fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

theorem noBobBefore3_append_pqSt {tr : ExecTrace} (p : Participant)
    (st : DY.Libsignal.PQXDH.PQXDHState) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.PQStE p st)) :=
  ⟨fun i st' hs => h.1 i st' (CompTrace.trStateStoredAt_append_other rfl hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
   fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

theorem noBobBefore3_append_trSt_alice {tr : ExecTrace}
    (st : DY.Libsignal.TripleRatchet.TRState) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.TRStE "alice" st)) := by
  refine ⟨fun i st' hs => ?_,
    fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
    fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩
  rcases CompTrace.trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, hp, _⟩
  · exact h.1 i st' hs
  · exact absurd hp (by decide)

theorem noBobBefore3_append_cEv {tr : ExecTrace} (ev : ComposedEvent) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.CEvE ev)) :=
  ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
   fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

theorem noBobBefore3_append_trEv {tr : ExecTrace}
    (ev : DY.Libsignal.TripleRatchet.TREvent)
    (hnot : ∀ s pk n seed rIdx src,
      ev ≠ DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src)
    (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.TREvE ev)) := by
  refine ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
    fun i s pk n seed rIdx src he => ?_,
    fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩
  rcases CompTrace.eventLoggedAt_append_same he with ⟨_, he⟩ | ⟨_, heq⟩
  · exact h.2.1 i s pk n seed rIdx src he
  · exact hnot s pk n seed rIdx src heq

theorem noBobBefore3_append_pqEv {tr : ExecTrace}
    (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys)
    (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.PQEvE ev)) := by
  refine ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
    fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
    fun i b a ikB ikA spk pqpk opk ek ct keys he => ?_⟩
  rcases CompTrace.eventLoggedAt_append_same he with ⟨_, he⟩ | ⟨_, heq⟩
  · exact h.2.2 i b a ikB ikA spk pqpk opk ek ct keys he
  · exact hnot b a ikB ikA spk pqpk opk ek ct keys heq

theorem preserves_sendMessage (t : DY.Bytes) :
    CompTrace.Preserves NoBobBefore3 (DY.Network.sendMessage t) := by
  intro tr h; rw [(sendMessage_run t tr).2]; exact noBobBefore3_append_net t h

theorem preserves_genRand (n : Nat) :
    CompTrace.Preserves NoBobBefore3 (DY.Random.genRand n) := by
  intro tr h; rw [(genRand_run n tr).2]; exact noBobBefore3_append_rnd n h

theorem preserves_storePq (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    CompTrace.Preserves NoBobBefore3 (DY.PersistentLocalState.storeLocalState p st) := by
  intro tr h; rw [(storeLocalState_pq_run p st tr).2]; exact noBobBefore3_append_pqSt p st h

theorem preserves_storeTr_alice (st : DY.Libsignal.TripleRatchet.TRState) :
    CompTrace.Preserves NoBobBefore3 (DY.PersistentLocalState.storeLocalState "alice" st) := by
  intro tr h; rw [(storeLocalState_tr_run "alice" st tr).2]; exact noBobBefore3_append_trSt_alice st h

theorem preserves_logTr (ev : DY.Libsignal.TripleRatchet.TREvent)
    (hnot : ∀ s pk n seed rIdx src,
      ev ≠ DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) :
    CompTrace.Preserves NoBobBefore3 (DY.ProtocolEvent.logEvent ev) := by
  intro tr h; rw [(logEvent_tr_run ev tr).2]; exact noBobBefore3_append_trEv ev hnot h

theorem preserves_logPq (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) :
    CompTrace.Preserves NoBobBefore3 (DY.ProtocolEvent.logEvent ev) := by
  intro tr h; rw [(logEvent_pq_run ev tr).2]; exact noBobBefore3_append_pqEv ev hnot h

theorem preserves_logC (ev : ComposedEvent) :
    CompTrace.Preserves NoBobBefore3 (DY.ProtocolEvent.logEvent ev) := by
  intro tr h; rw [(logEvent_c_run ev tr).2]; exact noBobBefore3_append_cEv ev h

theorem preserves_getKey (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
    CompTrace.Preserves NoBobBefore3 (DY.Libsignal.PQXDH.getKey p idx k) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p idx) fun _ =>
    CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _

theorem preserves_registerIdentity (p : Participant) :
    CompTrace.Preserves NoBobBefore3 (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logPq _ fun _ _ _ _ _ _ _ _ _ _ h => by cases h) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
  exact preserves_storePq _ _

theorem preserves_genSignedPrekey (b : Participant) (idx : Nat) :
    CompTrace.Preserves NoBobBefore3 (DY.Libsignal.PQXDH.genSignedPrekey b idx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine CompTrace.Preserves.bind (preserves_getKey _ _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logPq _ fun _ _ _ _ _ _ _ _ _ _ h => by cases h) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storePq _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
  exact CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => CompTrace.Preserves.pure _

theorem preserves_genPQPrekey (b : Participant) (idx : Nat) :
    CompTrace.Preserves NoBobBefore3 (DY.Libsignal.PQXDH.genPQPrekey b idx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine CompTrace.Preserves.bind (preserves_getKey _ _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logPq _ fun _ _ _ _ _ _ _ _ _ _ h => by cases h) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storePq _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
  exact CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => CompTrace.Preserves.pure _

theorem preserves_genOneTimePrekey (b : Participant) :
    CompTrace.Preserves NoBobBefore3 (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logPq _ fun _ _ _ _ _ _ _ _ _ _ h => by cases h) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storePq _ _) fun _ => ?_
  exact CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => CompTrace.Preserves.pure _

theorem preserves_aliceStart (idIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) :
    CompTrace.Preserves NoBobBefore3 (aliceStart "alice" "bob" idIdx regIdxB bh) := by
  intro tr hInv
  unfold aliceStart
  exact CompTrace.bind_aliceHandshake_at "alice" "bob" idIdx regIdxB bh tr hInv
    (noBobBefore3_append_rnd 32 hInv)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      have hInv2 := noBobBefore3_append_rnd 32 (noBobBefore3_append_rnd 32 hInv)
      refine (CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_) _ hInv2
      refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
      refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
      refine CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ => ?_
      refine CompTrace.Preserves.bind (preserves_logPq _ fun _ _ _ _ _ _ _ _ _ _ h => by cases h) fun _ => ?_
      refine CompTrace.Preserves.bind (preserves_logTr _ fun _ _ _ _ _ _ h => by cases h) fun _ => ?_
      refine CompTrace.Preserves.bind (preserves_logC _) fun _ => ?_
      exact preserves_storeTr_alice _)

theorem preserves_messageEncrypt_alice (stIdx coinsLen pqIdx : Nat) :
    CompTrace.Preserves NoBobBefore3
      (DY.Libsignal.TripleRatchet.messageEncrypt "alice" stIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage _) fun _ => ?_
  refine CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logTr _ fun _ _ _ _ _ _ h => by cases h) fun _ => ?_
  refine CompTrace.Preserves.bind ?_ fun _ => preserves_sendMessage _
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact CompTrace.Preserves.bind (preserves_logTr _ fun _ _ _ _ _ _ h => by cases h) fun _ =>
    preserves_storeTr_alice _

theorem preserves_messageEncryptAbort_alice (stIdx : Nat) :
    CompTrace.Preserves NoBobBefore3
      (DY.Libsignal.TripleRatchet.messageEncryptAbort "alice" stIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr _ _) fun _ =>
    CompTrace.Preserves.bind (preserves_genRand _) fun _ => CompTrace.Preserves.failure

theorem noBobBefore3_step_invisible {s : Step} {tr : ExecTrace}
    (hInv : s.cls = .invisible) (h : NoBobBefore3 tr) : NoBobBefore3 (s.next tr) := by
  obtain ⟨t, rfl⟩ := invisible_step_eq_network hInv
  dsimp only [Step.next, Step.toInput]
  rw [stepIn_next DY.Network.reachability t tr]
  exact preserves_sendMessage t tr h

theorem noBobBefore3_runSteps_invisible {ss : List Step} {tr : ExecTrace}
    (hInv : ∀ x ∈ ss, x.cls = .invisible) (h : NoBobBefore3 tr) :
    NoBobBefore3 (runSteps ss tr) := by
  induction ss generalizing tr with
  | nil => exact h
  | cons s ss ih =>
    exact ih (fun x hx => hInv x (List.mem_cons_of_mem s hx))
      (noBobBefore3_step_invisible (hInv s List.mem_cons_self) h)

theorem noBobBefore3_setupTrace (r : ProtocolSetup) : NoBobBefore3 (setupTrace r) := by
  unfold setupTrace DY.Libsignal.Composed.Refinement.setupAct
  refine (CompTrace.Preserves.bind (preserves_registerIdentity _) fun _ => ?_) Trace.nil noBobBefore3_nil
  refine CompTrace.Preserves.bind (preserves_registerIdentity _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genSignedPrekey _ _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genPQPrekey _ _) fun _ => ?_
  split
  · exact CompTrace.Preserves.bind (preserves_genOneTimePrekey _) fun _ => CompTrace.Preserves.pure _
  · exact CompTrace.Preserves.pure _

theorem noBobBefore3_alice_step {s : Step} {tr : ExecTrace}
    (hstep : (∃ idStateIdx regIdxB h, s = .aliceStart "alice" "bob" idStateIdx regIdxB h) ∨
             (∃ stateIdx coinsLen pqIdx, s = .messageEncrypt "alice" stateIdx coinsLen pqIdx) ∨
             (∃ stateIdx, s = .messageEncryptAbort "alice" stateIdx))
    (h : NoBobBefore3 tr) : NoBobBefore3 (s.next tr) := by
  rcases hstep with ⟨i, j, bh, rfl⟩ | ⟨st, cl, pq, rfl⟩ | ⟨st, rfl⟩
  · rw [show (Step.aliceStart "alice" "bob" i j bh).next tr =
      ((aliceStart "alice" "bob" i j bh).run tr).2.val from
      stepIn_next aliceStart.reachability ("alice", "bob", i, j, bh) tr]
    exact preserves_aliceStart i j bh tr h
  · rw [show (Step.messageEncrypt "alice" st cl pq).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt "alice" st cl pq).run tr).2.val from
      stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability ("alice", st, cl, pq) tr]
    exact preserves_messageEncrypt_alice st cl pq tr h
  · rw [show (Step.messageEncryptAbort "alice" st).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncryptAbort "alice" st).run tr).2.val from
      stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability ("alice", st) tr]
    exact preserves_messageEncryptAbort_alice st tr h

theorem getMessageSentAt_eq_of_at? {tr : ExecTrace} {idx : Nat} {msg : DY.Bytes}
    (h : (tr.at? idx : Option CompTrace.NetEntry) = some ⟨msg⟩) :
    tr.getMessageSentAt idx = some msg := by
  simp only [DY.Trace.getMessageSentAt_eq_1, h]

theorem receiveMessage_some {idx : Nat} {tr : ExecTrace} {msg : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some msg) :
    (tr.at? idx : Option CompTrace.NetEntry) = some ⟨msg⟩ := by
  rw [CompTrace.receiveMessage_fst] at h
  cases he : (tr.at? idx : Option CompTrace.NetEntry) with
  | none => rw [he] at h; cases h
  | some e =>
    rcases e with ⟨m⟩
    rw [he] at h; injection h with h; subst h; rfl

theorem receiveSignalMsg_some {idx : Nat} {tr : ExecTrace}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (h : ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).1 = some msg) :
    ∃ raw, (tr.at? idx : Option CompTrace.NetEntry) = some ⟨raw⟩ ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg raw = some msg ∧
      ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).2.val = tr := by
  have htr : ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).2.val = tr :=
    CompTrace.Preserves.receiveSignalMsg (Inv := fun t => t = tr) idx tr rfl
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at h
  obtain ⟨raw, hraw, h2, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨msg, h⟩)
  rw [CompTrace.receiveMessage_snd] at h2
  have hat := receiveMessage_some hraw
  rcases hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg raw with _ | pm
  · rw [hp, Traceful.run_failure] at h2; cases h2
  · rw [CompTrace.run_bind_fst, hraw, CompTrace.receiveMessage_snd] at h
    dsimp only at h
    rw [hp] at h
    unfold _root_.guard at h
    by_cases hver : pm.version = DY.Libsignal.TripleRatchet.messageVersion
    · simp only [hver, ↓reduceIte, CompTrace.run_bind_fst, Traceful.run_pure] at h
      injection h with h; subst h
      exact ⟨raw, hat, hp, htr⟩
    · simp only [hver, ↓reduceIte, CompTrace.run_bind_fst, Traceful.run_failure] at h
      cases h

theorem getLocalState_tr_some {me : Participant} {idx : Nat} {tr : ExecTrace}
    {st : DY.Libsignal.TripleRatchet.TRState}
    (h : ((DY.PersistentLocalState.getLocalState me idx :
      Traceful DY.Libsignal.TripleRatchet.TRState).run tr).1 = some st) :
    CompTrace.TRStateStoredAt me st idx tr := by
  rw [CompTrace.getLocalState_tr_fst] at h
  rcases he : (tr.at? idx : Option CompTrace.TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [he] at h; cases h
  · rw [he] at h; dsimp only at h
    split at h
    · next hp => subst hp; injection h with h; subst h; exact he
    · cases h

theorem getEntry_trEv_some {idx : Nat} {tr : ExecTrace}
    {e : DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent}
    (h : ((DY.getEntry idx :
      Traceful (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)).run tr).1 = some e) :
    tr.EventLoggedAt e.ev idx ∧
    ((DY.getEntry idx :
      Traceful (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)).run tr).2.val = tr := by
  simp only [DY.getEntry_eq_1] at h ⊢
  rw [Traceful.run_mk] at h ⊢
  dsimp only at h ⊢
  refine ⟨?_, rfl⟩
  rw [DY.Trace.EventLoggedAt_eq_1]
  rcases e with ⟨ev⟩
  exact h

theorem guard_some {p : Prop} [Decidable p] {tr : ExecTrace}
    (h : ((_root_.guard p : Traceful Unit).run tr).1.isSome = true) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard at h ⊢
  split at h
  · next hp => rw [ite_eq_left_iff.mpr fun hc => absurd hp hc, Traceful.run_pure]; exact ⟨hp, rfl⟩
  · rw [Traceful.run_failure] at h; cases h

theorem guardTrace_tr_some {p : ExecTrace → Bool} {tr : ExecTrace}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1.isSome = true) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace at h ⊢
  rw [Traceful.run_mk] at h ⊢
  dsimp only at h ⊢
  split at h
  · next hp => exact ⟨hp, rfl⟩
  · cases h

theorem verifyMacAndDecrypt_some_mac {st : DY.Libsignal.TripleRatchet.TRState}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {pqSalt seed : DY.Bytes} {tr : ExecTrace}
    (h : ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run tr).1.isSome = true) :
    msg.mac = DY.Libsignal.TripleRatchet.computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at h
  obtain ⟨_, hg, _, _⟩ := run_bind_isSome h
  exact (guard_some (Option.isSome_iff_exists.mpr ⟨_, hg⟩)).1

theorem bobHandshake_trace {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA ekIdx ctIdx : Nat} {tr : ExecTrace} :
    ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).2.val = tr := by
  have h := CompTrace.bind_bobHandshake_at (Inv := fun t => t = tr) b a kh regIdxA ekIdx ctIdx
    (f := Pure.pure) tr rfl
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Traceful.run_pure])
  rw [CompTrace.run_bind_snd] at h
  rcases hfst : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).1 with _ | o
  · rw [hfst] at h; exact h
  · rw [hfst] at h; dsimp only at h; rw [Traceful.run_pure] at h; exact h

theorem bobHandshake_ek_at? {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA ekIdx ctIdx : Nat} {tr : ExecTrace} {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (h : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).1 = some o) :
    (tr.at? ekIdx : Option CompTrace.NetEntry) = some ⟨o.ek⟩ ∧
    (tr.at? ctIdx : Option CompTrace.NetEntry) = some ⟨o.ct⟩ := by
  let Inv : ExecTrace → Prop := fun t =>
    t = tr ∨ ∃ ek ct, t = tr.append (CompTrace.NetE (DY.Concat.concat ek ct)) ∧
      (tr.at? ekIdx : Option CompTrace.NetEntry) = some ⟨ek⟩ ∧
      (tr.at? ctIdx : Option CompTrace.NetEntry) = some ⟨ct⟩
  have hInv := CompTrace.bind_bobHandshake_at (Inv := Inv) b a kh regIdxA ekIdx ctIdx
    (f := fun out => DY.Network.sendMessage (DY.Concat.concat out.ek out.ct)) tr (Or.inl rfl)
    (fun _ _ _ _ _ _ ek ct _ _ _ _ _ _ _ hek hct _ _ => by
      rw [(sendMessage_run (DY.Concat.concat ek ct) tr).2]
      exact Or.inr ⟨ek, ct, rfl, hek, hct⟩)
  rw [CompTrace.run_bind_snd, h, bobHandshake_trace] at hInv
  dsimp only at hInv
  rw [(sendMessage_run _ tr).2] at hInv
  rcases hInv with hlen | ⟨ek, ct, heq, hek, hct⟩
  · exfalso
    have hl := congrArg Trace.length hlen
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hl
  · have hat : ((tr.append (CompTrace.NetE (DY.Concat.concat o.ek o.ct))).at? tr.length :
        Option CompTrace.NetEntry) = some ⟨DY.Concat.concat ek ct⟩ := by
      rw [heq]; exact CompTrace.at?_append_here tr _
    rw [CompTrace.at?_append_here] at hat
    injection hat with hat; injection hat with hat
    have hv := congrArg (fun x : DY.Bytes => x.view? DY.Concat.Concat.SubF) hat
    simp only [DY.Concat.concat, BytesView.view_pack, Option.some.injEq,
      DY.Concat.Concat.SubF.mk.injEq] at hv
    rw [hv.1, hv.2]
    exact ⟨hek, hct⟩

theorem mem_bobDoneBaseKeys_of_loggedAt {tr : ExecTrace}
    {b a : Participant} {ikB ikA spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {i : Nat}
    (h : tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i) :
    ek ∈ bobDoneBaseKeys tr := by
  have hat : (tr.at? i : Option CompTrace.PQXDHEntry) =
      some ⟨DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi : i < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.PQXDHEntry) tr i
    rw [hat] at this; exact this
  unfold bobDoneBaseKeys
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat]

theorem skippedKeyUsedB_true_of_loggedAt {tr : ExecTrace}
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {skIdx i : Nat}
    (h : tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx) i) :
    DY.Libsignal.TripleRatchet.skippedKeyUsedB tr skIdx = true := by
  have hat : (tr.at? i : Option CompTrace.TREntry) =
      some ⟨DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi : i < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.TREntry) tr i
    rw [hat] at this; exact this
  unfold DY.Libsignal.TripleRatchet.skippedKeyUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat, beq_self_eq_true]

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
