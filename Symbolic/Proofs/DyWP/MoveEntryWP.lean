/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace

/-!
# Entry-Invariant `Traceful` WP Combinators for Composed Moves (`MoveEntryWP`)

Unifies per-entry `(TRState, PQXDHState, PQXDHEvent)` trace invariants across `Move.next` /
`runMoves` / `runTraceMoves`, supporting trace-monotone predicates, position-indexed invariants,
and downward-closed ambient trace bounds (`tr ≤ T`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.DyWP.MoveEntryWP

open DY (Bytes Participant Trace ExecTrace Traceful TraceEntryHas ExecTraceTypes getEntry)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (Move ProtocolSetup availableStates storedStates
  runMoves runTraceMoves setupAct randTerm runMoves_le)
open DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles
  PreKeyMsgHandles AliceHandshakeOut BobHandshakeOut getKey lookupIdentity registerIdentity
  genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK
  compromiseOPK breakDH breakKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg SessionInfo KeyDir KeyComponent
  RecvChain PendingDecrypt initAliceState initBobState findRecvChain setRecvChain pushRecvChain
  recvHalfStep createChain kdfCk consumeMessageKey parseTrSignalMsg receiveSignalMsg
  ensureReceiverChain dhRatchetStep verifyMacAndDecrypt decryptInMemory logSkippedKeys
  logMessageKeyAndStore messageEncrypt messageEncryptAbort messageDecrypt messageDecryptSkipped
  exposeKey exposeSpqr exposeSkipped traceLength)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE
  run_bind_fst run_bind_snd)

/-- Stored `TRState` trace entry. -/
abbrev TRStEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)

/-- Stored `PQXDHState` trace entry. -/
abbrev PQStEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState)

/-- Logged `PQXDHEvent` trace entry. -/
abbrev PQEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent

/-- Specification of a trace-monotone per-entry invariant with a downward-closed ambient bound. -/
structure EntrySpec where
  /-- Downward-closed ambient trace bound (e.g., `fun _ => True` or `fun tr => tr ≤ T`). -/
  Bound : ExecTrace → Prop
  /-- Invariant on stored `TRState` entries `(tr, idx, owner, state)`. -/
  PTR : ExecTrace → Nat → Participant → TRState → Prop
  /-- Invariant on stored `PQXDHState` entries `(tr, idx, owner, state)`. -/
  PPQ : ExecTrace → Nat → Participant → PQXDHState → Prop
  /-- Invariant on logged `PQXDHEvent` entries `(tr, idx, ev)`. -/
  PEv : ExecTrace → Nat → PQXDHEvent → Prop
  bound_le : ∀ {t₁ t₂}, t₁ ≤ t₂ → Bound t₂ → Bound t₁
  ptr_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∀ {j p st}, PTR t₁ j p st → PTR t₂ j p st
  ppq_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∀ {j p st}, PPQ t₁ j p st → PPQ t₂ j p st
  pev_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∀ {j ev}, PEv t₁ j ev → PEv t₂ j ev

/-- Per-entry obligation at index `j` of `tr`. -/
@[expose] def EntrySpec.EntryOk (S : EntrySpec) (tr : ExecTrace) (j : Nat)
    (ent : ExecTrace.Entry) : Prop :=
  (∀ e : TRStEntry, TraceEntryHas.proj ent = some e → S.PTR tr j e.st.participant e.st.state) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e → S.PPQ tr j e.st.participant e.st.state) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → S.PEv tr j e.ev)

/-- Trace-wide per-entry invariant. -/
@[expose] def EntrySpec.TraceOk (S : EntrySpec) (tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length), S.EntryOk tr j (tr.at j hj)

theorem EntrySpec.TraceOk.nil (S : EntrySpec) : S.TraceOk (Trace.nil : ExecTrace) :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

theorem EntrySpec.TraceOk.append {S : EntrySpec} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hent : S.EntryOk (tr.append e) tr.length (TraceEntryHas.inj e))
    (htr : S.TraceOk tr) : S.TraceOk (tr.append e) := by
  have hle : tr ≤ tr.append e := Trace.append_le tr e
  intro j hj
  by_cases hlt : j < tr.length
  · rw [← Trace.at_le tr (tr.append e) j hlt hle]
    have h := htr j hlt
    exact ⟨fun x hx => S.ptr_mono hle (h.1 x hx),
           fun x hx => S.ppq_mono hle (h.2.1 x hx),
           fun x hx => S.pev_mono hle (h.2.2 x hx)⟩
  · have heq : j = tr.length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj
      omega
    subst heq
    simpa [DY.Trace.append_eq_1, Trace.snoc, DY.Trace.at_eq_2,
      DY.Trace.nil_length_not_lt, DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

theorem EntrySpec.TraceOk.append_inert {S : EntrySpec} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hTR : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (hPQ : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntry) = none)
    (hEv : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntry) = none)
    (htr : S.TraceOk tr) : S.TraceOk (tr.append e) :=
  htr.append
    ⟨fun _ h => (by rw [hTR] at h; cases h),
     fun _ h => (by rw [hPQ] at h; cases h),
     fun _ h => (by rw [hEv] at h; cases h)⟩

theorem EntrySpec.TraceOk.at?_tr {S : EntrySpec} {tr : ExecTrace} (htr : S.TraceOk tr)
    {j : Nat} {e : TRStEntry} (hat : (tr.at? j : Option TRStEntry) = some e) :
    j < tr.length ∧ S.PTR tr j e.st.participant e.st.state := by
  unfold Trace.at? at hat
  split at hat
  · next hj => exact ⟨hj, (htr j hj).1 e hat⟩
  · cases hat

theorem EntrySpec.TraceOk.at?_pq {S : EntrySpec} {tr : ExecTrace} (htr : S.TraceOk tr)
    {j : Nat} {e : PQStEntry} (hat : (tr.at? j : Option PQStEntry) = some e) :
    j < tr.length ∧ S.PPQ tr j e.st.participant e.st.state := by
  unfold Trace.at? at hat
  split at hat
  · next hj => exact ⟨hj, (htr j hj).2.1 e hat⟩
  · cases hat

theorem EntrySpec.TraceOk.at?_ev {S : EntrySpec} {tr : ExecTrace} (htr : S.TraceOk tr)
    {j : Nat} {e : PQEvEntry} (hat : (tr.at? j : Option PQEvEntry) = some e) :
    j < tr.length ∧ S.PEv tr j e.ev := by
  unfold Trace.at? at hat
  split at hat
  · next hj => exact ⟨hj, (htr j hj).2.2 e hat⟩
  · cases hat

theorem EntrySpec.TraceOk.of_mem_availableStates {S : EntrySpec} {r₀ : ProtocolSetup}
    {tr : ExecTrace} (htr : S.TraceOk tr) {st : TRState} (hst : st ∈ availableStates r₀ tr) :
    ∃ j p, j < tr.length ∧ S.PTR tr j p st := by
  unfold availableStates storedStates DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e, hat, rfl⟩ := he
  obtain ⟨hj, hP⟩ := htr.at?_tr hat
  exact ⟨j, e.st.participant, hj, hP⟩

/-! ## `TracefulAt` WP Monad Combinators -/

/-- Weakest-precondition judgement for `Traceful` actions starting at trace `tr`. -/
@[expose] def TracefulAt (S : EntrySpec) (tr : ExecTrace) {α : Type}
    (Q : ExecTrace → α → Prop) (x : Traceful α) : Prop :=
  S.TraceOk tr → S.Bound (x.run tr).2.val →
    S.TraceOk (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q (x.run tr).2.val a

theorem TracefulAt.pure {S : EntrySpec} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} {a : α} (ha : S.Bound tr → Q tr a) :
    TracefulAt S tr Q (Pure.pure a) := fun htr hB => by
  rw [DY.Traceful.run_pure] at hB ⊢
  exact ⟨htr, fun b hb => by cases hb; exact ha hB⟩

theorem TracefulAt.failure {S : EntrySpec} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} :
    TracefulAt S tr Q (Alternative.failure : Traceful α) := fun htr _ => by
  rw [DY.Traceful.run_failure]
  exact ⟨htr, fun _ hb => by cases hb⟩

theorem TracefulAt.bind {S : EntrySpec} {tr : ExecTrace} {α β : Type}
    {Q₁ : ExecTrace → α → Prop} {Q₂ : ExecTrace → β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TracefulAt S tr Q₁ x)
    (hf : ∀ tr₁ a, tr ≤ tr₁ → Q₁ tr₁ a → TracefulAt S tr₁ Q₂ (f a)) :
    TracefulAt S tr Q₂ (x >>= f) := fun htr hB => by
  rw [run_bind_snd] at hB ⊢
  rw [run_bind_fst]
  cases hres : (x.run tr).1 with
  | none =>
    simp only [hres] at hB ⊢
    exact ⟨(hx htr hB).1, fun _ hb => by cases hb⟩
  | some a =>
    simp only [hres] at hB ⊢
    have hB₁ : S.Bound (x.run tr).2.val := S.bound_le ((f a).run (x.run tr).2.val).2.property hB
    have h1 := hx htr hB₁
    exact hf (x.run tr).2.val a (x.run tr).2.property (h1.2 a hres) h1.1 hB

theorem TracefulAt.mono {S : EntrySpec} {tr : ExecTrace} {α : Type}
    {Q₁ Q₂ : ExecTrace → α → Prop} {x : Traceful α}
    (hx : TracefulAt S tr Q₁ x) (himp : ∀ tr' a, Q₁ tr' a → Q₂ tr' a) :
    TracefulAt S tr Q₂ x := fun htr hB =>
  let ⟨h1, h2⟩ := hx htr hB
  ⟨h1, fun a ha => himp _ a (h2 a ha)⟩

theorem TracefulAt.run_snd {S : EntrySpec} {tr : ExecTrace} {α : Type}
    {Q : ExecTrace → α → Prop} {x : Traceful α}
    (hx : TracefulAt S tr Q x) (htr : S.TraceOk tr)
    (hB : S.Bound ((x >>= fun _ => Pure.pure ()).run tr).2.val) :
    S.TraceOk ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (hx.bind (fun _ _ _ _ => TracefulAt.pure (Q := fun _ _ => True) fun _ => trivial) htr hB).1

theorem TracefulAt.guardP {S : EntrySpec} {tr : ExecTrace} (p : Prop) [Decidable p] :
    TracefulAt S tr (fun tr' _ => tr' = tr ∧ p) (_root_.guard p) := by
  unfold _root_.guard
  split
  · next hp => exact TracefulAt.pure fun _ => ⟨rfl, hp⟩
  · exact TracefulAt.failure

theorem TracefulAt.guardTrace {S : EntrySpec} {tr : ExecTrace} (p : ExecTrace → Bool) :
    TracefulAt S tr (fun tr' _ => tr' = tr ∧ p tr = true) (DY.Libsignal.TripleRatchet.guardTrace p) := by
  intro htr _
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [DY.Traceful.run_mk]
  dsimp only
  split
  · next hp => exact ⟨htr, fun _ _ => ⟨rfl, hp⟩⟩
  · exact ⟨htr, fun _ hb => by cases hb⟩

theorem TracefulAt.pqGuardTrace {S : EntrySpec} {tr : ExecTrace} (p : ExecTrace → Bool) :
    TracefulAt S tr (fun tr' _ => tr' = tr ∧ p tr = true) (DY.Libsignal.PQXDH.guardTrace p) := by
  intro htr _
  unfold DY.Libsignal.PQXDH.guardTrace
  rw [DY.Traceful.run_mk]
  dsimp only
  split
  · next hp => exact ⟨htr, fun _ _ => ⟨rfl, hp⟩⟩
  · exact ⟨htr, fun _ hb => by cases hb⟩

theorem TracefulAt.traceLength {S : EntrySpec} {tr : ExecTrace} :
    TracefulAt S tr (fun tr' n => tr' = tr ∧ n = tr.length) traceLength := fun htr _ => by
  unfold DY.Libsignal.TripleRatchet.traceLength
  rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ hb => by cases hb; exact ⟨rfl, rfl⟩⟩

theorem TracefulAt.getEntry_any {S : EntrySpec} {tr : ExecTrace} {E : Type}
    [ExecTraceTypes.Has E] (j : Nat) :
    TracefulAt S tr (fun tr' (e : E) => tr' = tr ∧ (tr.at? j : Option E) = some e) (getEntry j) :=
  fun htr _ => by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
    exact ⟨htr, fun _ hb => ⟨rfl, hb⟩⟩

theorem TracefulAt.getEntry_tr {S : EntrySpec} {tr : ExecTrace} (j : Nat) :
    TracefulAt S tr
      (fun tr' (e : TRStEntry) => tr' = tr ∧ j < tr.length ∧ S.PTR tr j e.st.participant e.st.state)
      (getEntry j) := fun htr hB =>
  let h := (TracefulAt.getEntry_any (S := S) (tr := tr) (E := TRStEntry) j) htr hB
  ⟨h.1, fun e he => let ⟨heq, hat⟩ := h.2 e he; ⟨heq, htr.at?_tr hat⟩⟩

theorem TracefulAt.getEntry_pq {S : EntrySpec} {tr : ExecTrace} (j : Nat) :
    TracefulAt S tr
      (fun tr' (e : PQStEntry) => tr' = tr ∧ j < tr.length ∧ S.PPQ tr j e.st.participant e.st.state)
      (getEntry j) := fun htr hB =>
  let h := (TracefulAt.getEntry_any (S := S) (tr := tr) (E := PQStEntry) j) htr hB
  ⟨h.1, fun e he => let ⟨heq, hat⟩ := h.2 e he; ⟨heq, htr.at?_pq hat⟩⟩

theorem TracefulAt.getEntry_ev {S : EntrySpec} {tr : ExecTrace} (j : Nat) :
    TracefulAt S tr
      (fun tr' (e : PQEvEntry) => tr' = tr ∧ j < tr.length ∧ S.PEv tr j e.ev)
      (getEntry j) := fun htr hB =>
  let h := (TracefulAt.getEntry_any (S := S) (tr := tr) (E := PQEvEntry) j) htr hB
  ⟨h.1, fun e he => let ⟨heq, hat⟩ := h.2 e he; ⟨heq, htr.at?_ev hat⟩⟩

theorem TracefulAt.getLocalState_tr {S : EntrySpec} {tr : ExecTrace} (p : Participant) (j : Nat) :
    TracefulAt S tr
      (fun tr' (st : TRState) => tr' = tr ∧ j < tr.length ∧ S.PTR tr j p st)
      (DY.PersistentLocalState.getLocalState p j) := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  refine ((TracefulAt.getEntry_tr j).bind fun _ e _ ⟨heq, hj, hP⟩ =>
    TracefulAt.pure (Q := fun tr' (ls : DY.PersistentLocalState.LocalState TRState) =>
      tr' = tr ∧ j < tr.length ∧ S.PTR tr j ls.participant ls.state)
      fun _ => ⟨heq, hj, hP⟩).bind fun _ ls _ ⟨heq, hj, hP⟩ => ?_
  subst heq
  refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq2, hpeq⟩ => ?_
  subst heq2; subst hpeq
  exact TracefulAt.pure fun _ => ⟨rfl, hj, hP⟩

theorem TracefulAt.getLocalState_pq {S : EntrySpec} {tr : ExecTrace} (p : Participant) (j : Nat) :
    TracefulAt S tr
      (fun tr' (st : PQXDHState) => tr' = tr ∧ j < tr.length ∧ S.PPQ tr j p st)
      (DY.PersistentLocalState.getLocalState p j) := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  refine ((TracefulAt.getEntry_pq j).bind fun _ e _ ⟨heq, hj, hP⟩ =>
    TracefulAt.pure (Q := fun tr' (ls : DY.PersistentLocalState.LocalState PQXDHState) =>
      tr' = tr ∧ j < tr.length ∧ S.PPQ tr j ls.participant ls.state)
      fun _ => ⟨heq, hj, hP⟩).bind fun _ ls _ ⟨heq, hj, hP⟩ => ?_
  subst heq
  refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq2, hpeq⟩ => ?_
  subst heq2; subst hpeq
  exact TracefulAt.pure fun _ => ⟨rfl, hj, hP⟩

theorem TracefulAt.getKey {S : EntrySpec} {tr : ExecTrace} (p : Participant) (j : Nat)
    (k : KeyKind) :
    TracefulAt S tr
      (fun tr' (sk : Bytes) => tr' = tr ∧ j < tr.length ∧ S.PPQ tr j p { kind := k, sk := sk })
      (getKey p j k) := by
  unfold DY.Libsignal.PQXDH.getKey
  refine (TracefulAt.getLocalState_pq p j).bind fun _ st _ ⟨heq, hj, hP⟩ => ?_
  subst heq
  refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq2, hk⟩ => ?_
  subst heq2
  have hst : st = { kind := k, sk := st.sk } := by cases st; cases hk; rfl
  exact TracefulAt.pure fun _ => ⟨rfl, hj, hst ▸ hP⟩

theorem TracefulAt.lookupIdentity {S : EntrySpec} {tr : ExecTrace} (p : Participant) (j : Nat) :
    TracefulAt S tr
      (fun tr' (ikv : Bytes × Bytes) => tr' = tr ∧ j < tr.length ∧
        ∃ honest, S.PEv tr j (.IdentityRegistered p ikv.1 ikv.2 honest))
      (lookupIdentity p j) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine (TracefulAt.getEntry_ev j).bind fun _ ⟨ev⟩ _ ⟨heq, hj, hP⟩ => ?_
  subst heq
  cases ev with
  | IdentityRegistered p' ikPk vkPk honest =>
    dsimp only
    refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq2, hpeq⟩ => ?_
    subst heq2; subst hpeq
    exact TracefulAt.pure fun _ => ⟨rfl, hj, honest, hP⟩
  | _ => exact TracefulAt.failure

theorem TracefulAt.receiveMessage {S : EntrySpec} {tr : ExecTrace} (j : Nat) :
    TracefulAt S tr
      (fun tr' (msg : Bytes) => tr' = tr ∧ msg.AttackerKnows tr ∧
        (tr.at? j : Option DY.Network.ExecEntryT) = some ⟨msg⟩)
      (DY.Network.receiveMessage j) := by
  simp only [DY.Network.receiveMessage_eq_1]
  refine (TracefulAt.getEntry_any (E := DY.Network.ExecEntryT) j).bind fun tr₁ ⟨msg⟩ _ ⟨heq, hat⟩ => ?_
  subst heq
  have hkn : msg.AttackerKnows tr₁ :=
    Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hat
  exact TracefulAt.pure fun _ => ⟨rfl, hkn, hat⟩

private theorem attackerKnows_ratchetKey_of_parse {tr : ExecTrace} {t : Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg) :
    msg.ratchetKey.AttackerKnows tr ∧ msg.wire.AttackerKnows tr := by
  unfold DY.Libsignal.TripleRatchet.parseTrSignalMsg at hparse
  dsimp only [bind, Option.bind] at hparse
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hparse; cases hparse
  · rw [hsp] at hparse; dsimp only at hparse
    rcases hfw : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hfw] at hparse; cases hparse
    · rw [hfw] at hparse; injection hparse with hmsg; subst hmsg
      have hsp_ak := DY.Concat.attacker_knows_split t (t.length - DY.Trunc.trunc8Length) tr ht
      rw [hsp] at hsp_ak
      have hwire_ak : wire.AttackerKnows tr := hsp_ak.1
      rw [DY.TrWire.trWireMsg_of_fields? hfw] at hsp_ak
      exact ⟨(DY.TrWire.attacker_knows_trWireMsg_args
        x.version x.senderRatchetKey x.counter x.previousCounter
        x.ciphertext x.pqRatchet x.encodingVariation tr hsp_ak.1).1, hwire_ak⟩

theorem TracefulAt.receiveSignalMsg {S : EntrySpec} {tr : ExecTrace} (j : Nat) :
    TracefulAt S tr
      (fun tr' (msg : TRSignalMsg) => tr' = tr ∧
        msg.ratchetKey.AttackerKnows tr ∧ msg.wire.AttackerKnows tr)
      (receiveSignalMsg j) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine (TracefulAt.receiveMessage j).bind fun _ raw _ ⟨heq, hraw, _⟩ => ?_
  subst heq
  cases hparse : parseTrSignalMsg raw with
  | none => exact TracefulAt.failure
  | some msg =>
    dsimp only
    refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq2, _⟩ => ?_
    subst heq2
    have hkn := attackerKnows_ratchetKey_of_parse hraw hparse
    exact TracefulAt.pure fun _ => ⟨rfl, hkn.1, hkn.2⟩

theorem TracefulAt.genRand {S : EntrySpec} {tr : ExecTrace} (n : Nat) :
    TracefulAt S tr
      (fun tr' r => tr' = tr.append (RndE n) ∧ S.Bound tr' ∧ r = randTerm tr.length n)
      (DY.Random.genRand n) := fun htr hB => by
  rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk] at hB ⊢
  dsimp only at hB ⊢
  rw [DY.Traceful.run_pure] at hB ⊢
  refine ⟨htr.append_inert rfl rfl rfl, fun a ha => ?_⟩
  cases ha
  exact ⟨rfl, hB, rfl⟩

theorem TracefulAt.sendMessage {S : EntrySpec} {tr : ExecTrace} (m : Bytes) :
    TracefulAt S tr (fun tr' _ => tr' = tr.append (NetE m) ∧ S.Bound tr')
      (DY.Network.sendMessage m) := fun htr hB => by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk] at hB ⊢
  exact ⟨htr.append_inert rfl rfl rfl, fun _ _ => ⟨rfl, hB⟩⟩

theorem TracefulAt.logEvent_tr {S : EntrySpec} {tr : ExecTrace} (ev : TREvent) :
    TracefulAt S tr (fun tr' _ => tr' = tr.append (TREvE ev) ∧ S.Bound tr')
      (DY.ProtocolEvent.logEvent ev) := fun htr hB => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk] at hB ⊢
  dsimp only at hB ⊢
  rw [DY.Traceful.run_pure] at hB ⊢
  exact ⟨htr.append_inert rfl rfl rfl, fun _ _ => ⟨rfl, hB⟩⟩

theorem TracefulAt.logEvent_c {S : EntrySpec} {tr : ExecTrace} (ev : ComposedEvent) :
    TracefulAt S tr (fun tr' _ => tr' = tr.append (CEvE ev) ∧ S.Bound tr')
      (DY.ProtocolEvent.logEvent ev) := fun htr hB => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk] at hB ⊢
  dsimp only at hB ⊢
  rw [DY.Traceful.run_pure] at hB ⊢
  exact ⟨htr.append_inert rfl rfl rfl, fun _ _ => ⟨rfl, hB⟩⟩

theorem TracefulAt.logEvent_pq {S : EntrySpec} {tr : ExecTrace} (ev : PQXDHEvent)
    (hev : S.Bound (tr.append (PQEvE ev)) → S.PEv (tr.append (PQEvE ev)) tr.length ev) :
    TracefulAt S tr
      (fun tr' _ => tr' = tr.append (PQEvE ev) ∧ S.Bound tr' ∧
        (tr'.at? tr.length : Option PQEvEntry) = some ⟨ev⟩)
      (DY.ProtocolEvent.logEvent ev) := fun htr hB => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk] at hB ⊢
  dsimp only at hB ⊢
  rw [DY.Traceful.run_pure] at hB ⊢
  refine ⟨htr.append
    ⟨fun _ h => (by cases h), fun _ h => (by cases h),
     fun e he => (by rw [TraceEntryHas.inj_proj_eq] at he; cases he; exact hev hB)⟩,
    fun _ _ => ⟨rfl, hB, Trace.at?_append tr (PQEvE ev)⟩⟩

theorem TracefulAt.storeLocalState_tr {S : EntrySpec} {tr : ExecTrace} (p : Participant)
    (st : TRState)
    (hst : S.Bound (tr.append (TRStE p st)) → S.PTR (tr.append (TRStE p st)) tr.length p st) :
    TracefulAt S tr (fun tr' n => tr' = tr.append (TRStE p st) ∧ n = tr.length ∧ S.Bound tr')
      (DY.PersistentLocalState.storeLocalState p st) := fun htr hB => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk] at hB ⊢
  refine ⟨htr.append
    ⟨fun e he => (by rw [TraceEntryHas.inj_proj_eq] at he; cases he; exact hst hB),
     fun _ h => (by cases h), fun _ h => (by cases h)⟩,
    fun _ ha => by cases ha; exact ⟨rfl, rfl, hB⟩⟩

theorem TracefulAt.storeLocalState_pq {S : EntrySpec} {tr : ExecTrace} (p : Participant)
    (st : PQXDHState)
    (hst : S.Bound (tr.append (PQStE p st)) → S.PPQ (tr.append (PQStE p st)) tr.length p st) :
    TracefulAt S tr (fun tr' n => tr' = tr.append (PQStE p st) ∧ n = tr.length ∧ S.Bound tr')
      (DY.PersistentLocalState.storeLocalState p st) := fun htr hB => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk] at hB ⊢
  refine ⟨htr.append
    ⟨fun _ h => (by cases h),
     fun e he => (by rw [TraceEntryHas.inj_proj_eq] at he; cases he; exact hst hB),
     fun _ h => (by cases h)⟩,
    fun _ ha => by cases ha; exact ⟨rfl, rfl, hB⟩⟩

/-! ## Subprogram Combinators -/

theorem TracefulAt.verifyMacAndDecrypt {S : EntrySpec} {tr : ExecTrace}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) :
    TracefulAt S tr (fun tr' _ => tr' = tr) (verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq, _⟩ => ?_
  subst heq
  intro htr _
  dsimp only [liftM, monadLift, MonadLift.monadLift]
  rw [DY.Traceful.run_mk]
  exact ⟨htr, fun _ _ => rfl⟩

theorem TracefulAt.logSkippedKeys {S : EntrySpec}
    (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) (tr : ExecTrace),
      TracefulAt S tr (fun _ _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact TracefulAt.pure fun _ => trivial
  | k + 1, ck, n, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    exact (TracefulAt.logEvent_tr _).bind fun tr₁ _ _ _ =>
      TracefulAt.logSkippedKeys s pk rIdx src k (kdfCk ck).1 (n + 1) tr₁

theorem TracefulAt.logMessageKeyAndStore {S : EntrySpec} {tr : ExecTrace}
    (me : Participant) (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes)
    (ctr : UInt32) (rIdx parIdx : Nat) (st : TRState)
    (hst : ∀ tr₁, tr ≤ tr₁ →
      S.Bound (tr₁.append (TRStE me st)) → S.PTR (tr₁.append (TRStE me st)) tr₁.length me st) :
    TracefulAt S tr (fun _ _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt ctr rIdx parIdx st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  exact (TracefulAt.logEvent_tr _).bind fun tr₁ _ hle _ =>
    (TracefulAt.storeLocalState_tr me st (hst tr₁ hle)).mono fun _ _ _ => trivial

theorem TracefulAt.pendingLogRatchet {S : EntrySpec} {tr : ExecTrace}
    (p : PendingDecrypt) (me : Participant) :
    TracefulAt S tr (fun _ _ => True) (p.logRatchet me) := by
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet
  split
  · exact (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_tr _).mono fun _ _ _ => trivial
  · exact TracefulAt.pure fun _ => trivial

theorem TracefulAt.pendingCommit {S : EntrySpec} {tr : ExecTrace}
    (p : PendingDecrypt) (me : Participant) (parentStateIdx : Option Nat)
    (hst : ∀ tr₁, tr ≤ tr₁ →
      let st' := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
      S.Bound (tr₁.append (TRStE me st')) → S.PTR (tr₁.append (TRStE me st')) tr₁.length me st') :
    TracefulAt S tr (fun _ _ => True) (p.commit me parentStateIdx) := by
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
  have htail : ∀ tr₀ (hle₀ : tr ≤ tr₀) (idx : Nat), TracefulAt S tr₀ (fun _ _ => True)
      (do DY.Libsignal.TripleRatchet.logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
            idx p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
          DY.ProtocolEvent.logEvent
            (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
          DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (p.st.sessionInfo me) .receiver
            p.seed p.pqSalt p.msg.counter p.c.rIdx idx
            { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }) :=
    fun tr₀ hle₀ _ =>
      (TracefulAt.logSkippedKeys _ _ _ _ _ _ _ tr₀).bind fun tr₁ _ hle₁ _ =>
      (TracefulAt.logEvent_tr _).bind fun tr₂ _ hle₂ _ =>
      TracefulAt.logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ fun tr₃ hle₃ =>
        hst tr₃ (Trace.le_trans _ _ _ (Trace.le_trans _ _ _ hle₀ hle₁) (Trace.le_trans _ _ _ hle₂ hle₃))
  cases parentStateIdx with
  | some idx => exact htail tr (Trace.le_refl tr) idx
  | none => exact TracefulAt.traceLength.bind fun tr₀ _ hle₀ _ => htail tr₀ hle₀ _

/-! ## Inert Moves & Bundled `MoveHooks` -/

/-- Preservation obligations for the non-inert protocol moves on `S : EntrySpec`. -/
structure MoveHooks (S : EntrySpec) where
  nonReg : ∀ (tr' : ExecTrace) (ev : PQXDHEvent),
    (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) →
    S.Bound (tr'.append (PQEvE ev)) → S.PEv (tr'.append (PQEvE ev)) tr'.length ev
  aliceStart : ∀ (tr : ExecTrace) (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles), TracefulAt S tr (fun _ _ => True) (aliceStart a b idStateIdx regIdxB bh)
  bobStart : ∀ (tr : ExecTrace) (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32),
    TracefulAt S tr (fun _ _ => True) (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)
  encrypt : ∀ (tr₀ tr₁ : ExecTrace) (j : Nat) (me : Participant) (st : TRState) (coins : Bytes),
    j < tr₀.length → S.PTR tr₀ j me st → tr₀ ≤ tr₁ →
    let st' := { st with
      cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (DY.Spqr.spqrSend st.spqr coins).1 }
    S.Bound (tr₁.append (TRStE me st')) → S.PTR (tr₁.append (TRStE me st')) tr₁.length me st'
  noRatchet : ∀ (tr₀ tr₁ : ExecTrace) (j : Nat) (me : Participant) (st : TRState)
    (msg : TRSignalMsg) (c c' : RecvChain) (seed spqr' key : Bytes) (spqrMsgIdx : UInt32),
    j < tr₀.length → S.PTR tr₀ j me st → tr₀ ≤ tr₁ →
    msg.ratchetKey.AttackerKnows tr₀ →
    findRecvChain st.recv msg.ratchetKey = some c →
    consumeMessageKey c msg.counter = some (seed, c') →
    DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
    let st' := { st with recv := setRecvChain st.recv c', spqr := spqr' }
    S.Bound (tr₁.append (TRStE me st')) → S.PTR (tr₁.append (TRStE me st')) tr₁.length me st'
  ratchet : ∀ (tr₀ tr₁ : ExecTrace) (j : Nat) (me : Participant) (st : TRState)
    (msg : TRSignalMsg) (rk1 : Bytes) (c c' : RecvChain) (seed spqr' key : Bytes)
    (spqrMsgIdx : UInt32),
    j < tr₀.length → S.PTR tr₀ j me st → tr₀.append (RndE 32) ≤ tr₁ →
    msg.ratchetKey.AttackerKnows tr₀ →
    findRecvChain st.recv msg.ratchetKey = none →
    recvHalfStep st.toDRState msg.ratchetKey = some (rk1, c) →
    consumeMessageKey c msg.counter = some (seed, c') →
    let dhs := randTerm tr₀.length 32
    let st1 : TRState := { st with
      rk := (createChain rk1 msg.ratchetKey dhs).1, dhs := dhs,
      cks := (createChain rk1 msg.ratchetKey dhs).2, ns := 0,
      pn := if st.ns = 0 then 0 else st.ns - 1, rIdx := st.rIdx + 2,
      recv := pushRecvChain st.recv c }
    DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
    let st' := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
    S.Bound (tr₁.append (TRStE me st')) → S.PTR (tr₁.append (TRStE me st')) tr₁.length me st'
  decryptSkipped : ∀ (tr₀ tr₁ : ExecTrace) (j : Nat) (me : Participant) (st : TRState)
    (pqMsg : Bytes) (spqrMsgIdx : UInt32) (spqr' key : Bytes),
    j < tr₀.length → S.PTR tr₀ j me st → tr₀ ≤ tr₁ →
    DY.Spqr.spqrRecv st.spqr pqMsg spqrMsgIdx = some (spqr', key) →
    let st' := { st with spqr := spqr' }
    S.Bound (tr₁.append (TRStE me st')) → S.PTR (tr₁.append (TRStE me st')) tr₁.length me st'

theorem TracefulAt.messageEncryptAbort {S : EntrySpec} {tr : ExecTrace}
    (me : Participant) (stateIdx : Nat) :
    TracefulAt S tr (fun _ _ => True) (messageEncryptAbort me stateIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
  exact (TracefulAt.getLocalState_tr me stateIdx).bind fun _ _ _ _ =>
    (TracefulAt.genRand 32).bind fun _ _ _ _ => TracefulAt.failure

theorem TracefulAt.exposeKey {S : EntrySpec} {tr : ExecTrace}
    (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    TracefulAt S tr (fun _ _ => True) (exposeKey me stateIdx k) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun _ _ _ _ => ?_
  cases k with
  | rk | dhs | cks =>
    exact (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial
  | ckr _ =>
    dsimp only; split
    · exact (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
        (TracefulAt.sendMessage _).mono fun _ _ _ => trivial
    · exact TracefulAt.failure

theorem TracefulAt.exposeSpqr {S : EntrySpec} {tr : ExecTrace}
    (me : Participant) (stateIdx : Nat) :
    TracefulAt S tr (fun _ _ => True) (exposeSpqr me stateIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSpqr
  exact (TracefulAt.getLocalState_tr me stateIdx).bind fun _ _ _ _ =>
    (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).mono fun _ _ _ => trivial

theorem TracefulAt.exposeSkipped {S : EntrySpec} {tr : ExecTrace} (evIdx : Nat) :
    TracefulAt S tr (fun _ _ => True) (exposeSkipped evIdx) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine (TracefulAt.getEntry_any (E := DY.ProtocolEvent.ExecEntryT TREvent) evIdx).bind
    fun _ ⟨ev⟩ _ _ => ?_
  cases ev with
  | SkippedKeyStored _ _ _ _ _ _ =>
    dsimp only
    exact (TracefulAt.guardTrace _).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial
  | _ => exact TracefulAt.failure

theorem MoveHooks.messageEncrypt {S : EntrySpec} (H : MoveHooks S) {tr : ExecTrace}
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    TracefulAt S tr (fun _ _ => True) (messageEncrypt me stateIdx coinsLen pqIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun tr₀ st _ ⟨heq, hj, hst⟩ => ?_
  subst heq
  exact (TracefulAt.guardP _).bind fun _ _ hle₁ _ =>
    (TracefulAt.genRand 32).bind fun _ _ hle₂ _ =>
    (TracefulAt.genRand coinsLen).bind fun _ coins hle₃ _ =>
    (TracefulAt.sendMessage _).bind fun _ _ hle₄ _ =>
    (TracefulAt.receiveMessage pqIdx).bind fun _ _ hle₅ _ =>
    (TracefulAt.logEvent_tr _).bind fun _ _ hle₆ _ =>
    (TracefulAt.logMessageKeyAndStore me _ .sender _ _ _ _ _ _ fun tr₇ hle₇ =>
      H.encrypt tr₀ tr₇ stateIdx me st coins hj hst
        (Trace.le_trans _ _ _ hle₁ (Trace.le_trans _ _ _ hle₂ (Trace.le_trans _ _ _ hle₃
          (Trace.le_trans _ _ _ hle₄ (Trace.le_trans _ _ _ hle₅
            (Trace.le_trans _ _ _ hle₆ hle₇))))))).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).mono fun _ _ _ => trivial

theorem MoveHooks.messageDecryptSkipped {S : EntrySpec} (H : MoveHooks S) {tr : ExecTrace}
    (me : Participant) (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TracefulAt S tr (fun _ _ => True)
      (messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun tr₀ st _ ⟨heq, hj, hst⟩ => ?_
  subst heq
  refine (TracefulAt.receiveSignalMsg msgIdx).bind fun tr₁ msg _ ⟨heq2, _, _⟩ => ?_
  subst heq2
  refine (TracefulAt.getEntry_any (E := DY.ProtocolEvent.ExecEntryT TREvent)
    skippedKeyEventIdx).bind fun tr₂ ⟨ev⟩ _ ⟨heq3, _⟩ => ?_
  subst heq3
  cases ev with
  | SkippedKeyStored _ _ _ _ _ _ =>
    dsimp only
    refine (TracefulAt.guardP _).bind fun tr₃ _ _ ⟨heq4, _⟩ => ?_
    subst heq4
    refine (TracefulAt.guardTrace _).bind fun tr₄ _ _ ⟨heq5, _⟩ => ?_
    subst heq5
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => exact TracefulAt.failure
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      dsimp only
      exact (TracefulAt.sendMessage key).bind fun _ _ hle₁ _ =>
        (TracefulAt.receiveMessage pqIdx).bind fun _ pqSalt hle₂ _ =>
        (TracefulAt.verifyMacAndDecrypt st msg pqSalt _).bind fun _ _ hle₃ _ =>
        (TracefulAt.logEvent_tr _).bind fun _ _ hle₄ _ =>
        (TracefulAt.logEvent_tr _).bind fun _ _ hle₅ _ =>
        TracefulAt.logMessageKeyAndStore me _ .receiver _ _ _ _ _ _ fun tr₆ hle₆ =>
          H.decryptSkipped tr₄ tr₆ stateIdx me st msg.pqRatchet spqrMsgIdx spqr' key hj hst
            (Trace.le_trans _ _ _ hle₁ (Trace.le_trans _ _ _ hle₂ (Trace.le_trans _ _ _ hle₃
              (Trace.le_trans _ _ _ hle₄ (Trace.le_trans _ _ _ hle₅ hle₆))))) hspqr
  | _ => exact TracefulAt.failure

theorem MoveHooks.messageDecrypt {S : EntrySpec} (H : MoveHooks S) {tr : ExecTrace}
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    TracefulAt S tr (fun _ _ => True)
      (messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.messageDecrypt
  refine (TracefulAt.getLocalState_tr me stateIdx).bind fun tr₀ st₀ _ ⟨heq, hj, hst₀⟩ => ?_
  subst heq
  refine (TracefulAt.receiveSignalMsg msgIdx).bind fun tr₁ msg _ ⟨heq2, hpk, _⟩ => ?_
  subst heq2
  have hdim : TracefulAt S tr₁
      (fun tr' p => ∀ tr₂, tr' ≤ tr₂ →
        let st' := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
        S.Bound (tr₂.append (TRStE me st')) → S.PTR (tr₂.append (TRStE me st')) tr₂.length me st')
      (decryptInMemory st₀ msg pqIdx spqrMsgIdx) := by
    unfold DY.Libsignal.TripleRatchet.decryptInMemory DY.Libsignal.TripleRatchet.ensureReceiverChain
    cases hfind : findRecvChain st₀.recv msg.ratchetKey with
    | some c =>
      dsimp only
      refine (TracefulAt.pure (Q := fun tr' (y : TRState × RecvChain × Bool) =>
        tr' = tr₁ ∧ y = (st₀, c, false)) fun _ => ⟨rfl, rfl⟩).bind fun tr₂ ⟨_, _, _⟩ _ ⟨heq3, hpair⟩ => ?_
      cases hpair; subst heq3
      cases hcm : consumeMessageKey c msg.counter with
      | none => exact TracefulAt.failure
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        dsimp only
        cases hspqr : DY.Spqr.spqrRecv st₀.spqr msg.pqRatchet spqrMsgIdx with
        | none => exact TracefulAt.failure
        | some sk =>
          rcases sk with ⟨spqr', key⟩
          dsimp only
          exact (TracefulAt.sendMessage key).bind fun _ _ hle₁ _ =>
            (TracefulAt.receiveMessage pqIdx).bind fun _ pqSalt hle₂ _ =>
            (TracefulAt.verifyMacAndDecrypt st₀ msg pqSalt seed).bind fun _ _ hle₃ _ =>
            TracefulAt.pure fun _ tr₃ hle₄ =>
              H.noRatchet tr₂ tr₃ stateIdx me st₀ msg c c' seed spqr' key spqrMsgIdx hj hst₀
                (Trace.le_trans _ _ _ hle₁ (Trace.le_trans _ _ _ hle₂ (Trace.le_trans _ _ _ hle₃ hle₄)))
                hpk hfind hcm hspqr
    | none =>
      dsimp only
      unfold DY.Libsignal.TripleRatchet.dhRatchetStep
      cases hhalf : recvHalfStep st₀.toDRState msg.ratchetKey with
      | none =>
        exact ((TracefulAt.failure (Q := fun _ _ => False)).bind fun _ _ _ h => False.elim h).bind
          fun _ _ _ h => False.elim h
      | some rc =>
        rcases rc with ⟨rk1, c⟩
        let dhs := randTerm tr₁.length 32
        let st1 : TRState := { st₀ with
          rk := (createChain rk1 msg.ratchetKey dhs).1, dhs := dhs,
          cks := (createChain rk1 msg.ratchetKey dhs).2, ns := 0,
          pn := if st₀.ns = 0 then 0 else st₀.ns - 1, rIdx := st₀.rIdx + 2,
          recv := pushRecvChain st₀.recv c }
        refine (((TracefulAt.genRand 32).bind fun _ dhs' _ ⟨heq1, _, hdhs⟩ =>
            TracefulAt.pure (Q := fun tr' (x : TRState × RecvChain) =>
              tr' = tr₁.append (RndE 32) ∧ x = (st1, c))
              fun _ => ⟨heq1, by subst hdhs; rfl⟩).bind
          fun _ ⟨_, _⟩ _ ⟨heq1, hpair⟩ =>
            TracefulAt.pure (Q := fun tr' (y : TRState × RecvChain × Bool) =>
              tr' = tr₁.append (RndE 32) ∧ y = (st1, c, true))
              fun _ => ⟨heq1, by cases hpair; rfl⟩).bind fun _ ⟨_, _, _⟩ _ ⟨heq1, hpair⟩ => ?_
        cases hpair; subst heq1
        cases hcm : consumeMessageKey c msg.counter with
        | none => exact TracefulAt.failure
        | some sc =>
          rcases sc with ⟨seed, c'⟩
          dsimp only
          cases hspqr : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
          | none => exact TracefulAt.failure
          | some sk =>
            rcases sk with ⟨spqr', key⟩
            dsimp only
            exact (TracefulAt.sendMessage key).bind fun _ _ hle₁ _ =>
              (TracefulAt.receiveMessage pqIdx).bind fun _ pqSalt hle₂ _ =>
              (TracefulAt.verifyMacAndDecrypt st1 msg pqSalt seed).bind fun _ _ hle₃ _ =>
              TracefulAt.pure fun _ tr₃ hle₄ =>
                H.ratchet tr₁ tr₃ stateIdx me st₀ msg rk1 c c' seed spqr' key spqrMsgIdx hj hst₀
                  (Trace.le_trans _ _ _ hle₁ (Trace.le_trans _ _ _ hle₂ (Trace.le_trans _ _ _ hle₃ hle₄)))
                  hpk hfind hhalf hcm hspqr
  exact hdim.bind fun _ pending _ hpend =>
    (TracefulAt.pendingLogRatchet pending me).bind fun _ _ hle₂ _ =>
    TracefulAt.pendingCommit pending me (some stateIdx) fun tr₃ hle₃ =>
      hpend tr₃ (Trace.le_trans _ _ _ hle₂ hle₃)

/-- Generic `Move.next` preservation for all non-setup moves (`m.isSetup = false`). -/
theorem MoveHooks.move_next_nonSetup {S : EntrySpec} (H : MoveHooks S)
    {tr : ExecTrace} {m : Move} (hm : m.isSetup = false)
    (htr : S.TraceOk tr) (hB : S.Bound (m.next tr)) :
    S.TraceOk (m.next tr) := by
  unfold Move.next Move.act at hB ⊢
  cases m with
  | setup _ _ _ => simp [Move.isSetup] at hm
  | aliceStart a b idStateIdx regIdxB h _ =>
    exact (H.aliceStart tr a b idStateIdx regIdxB h).run_snd htr hB
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx _ =>
    exact (H.bobStart tr b a kh regIdxA mh pqIdx spqrMsgIdx).run_snd htr hB
  | encrypt me stateIdx coinsLen pqIdx _ =>
    exact (H.messageEncrypt me stateIdx coinsLen pqIdx).run_snd htr hB
  | encryptAbort me stateIdx =>
    exact (TracefulAt.messageEncryptAbort me stateIdx).run_snd htr hB
  | encryptFail me stateIdx coinsLen =>
    dsimp only at hB ⊢
    exact (TracefulAt.traceLength.bind (fun _ n _ _ =>
      (H.messageEncrypt me stateIdx coinsLen (n + 3)).bind fun _ _ _ _ =>
        TracefulAt.pure (Q := fun _ _ => True) fun _ => trivial) htr hB).1
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx _ =>
    exact (H.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run_snd htr hB
  | decryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx _ =>
    exact (H.messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx).run_snd htr hB
  | reject _ => dsimp only; rw [DY.Traceful.run_pure]; exact htr
  | compromiseIK p stateIdx =>
    exact ((TracefulAt.getKey p stateIdx .identity).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_pq _ (H.nonReg _ _ fun _ _ _ _ h => by cases h)).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial).run_snd htr hB
  | compromiseSPK p stateIdx =>
    exact ((TracefulAt.getKey p stateIdx .signedPrekey).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_pq _ (H.nonReg _ _ fun _ _ _ _ h => by cases h)).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial).run_snd htr hB
  | compromisePQSPK p stateIdx =>
    exact ((TracefulAt.getKey p stateIdx .pqPrekey).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_pq _ (H.nonReg _ _ fun _ _ _ _ h => by cases h)).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial).run_snd htr hB
  | compromiseOPK p stateIdx =>
    exact ((TracefulAt.getKey p stateIdx .oneTimePrekey).bind fun _ _ _ _ =>
      (TracefulAt.pqGuardTrace _).bind fun _ _ _ _ =>
      (TracefulAt.logEvent_pq _ (H.nonReg _ _ fun _ _ _ _ h => by cases h)).bind fun _ _ _ _ =>
      (TracefulAt.sendMessage _).mono fun _ _ _ => trivial).run_snd htr hB
  | exposeKey me stateIdx k =>
    exact (TracefulAt.exposeKey me stateIdx k).run_snd htr hB
  | exposeSpqr me stateIdx =>
    exact (TracefulAt.exposeSpqr me stateIdx).run_snd htr hB
  | exposeSkipped evIdx =>
    exact (TracefulAt.exposeSkipped evIdx).run_snd htr hB
  | attackerSend msg =>
    exact (TracefulAt.sendMessage msg).run_snd htr hB
  | brkDH =>
    exact (TracefulAt.logEvent_pq .BrokenDH (H.nonReg _ _ fun _ _ _ _ h => by cases h) htr hB).1
  | brkKEM =>
    exact (TracefulAt.logEvent_pq .BrokenKEM (H.nonReg _ _ fun _ _ _ _ h => by cases h) htr hB).1

/-- Generic `Move.next` preservation for all 19 moves (including `setup`). -/
theorem MoveHooks.move_next {S : EntrySpec} (H : MoveHooks S)
    (hSetup : ∀ (tr : ExecTrace) (a b : Participant) (withOpk : Bool),
      TracefulAt S tr (fun _ _ => True) (setupAct a b withOpk))
    {tr : ExecTrace} {m : Move} (htr : S.TraceOk tr) (hB : S.Bound (m.next tr)) :
    S.TraceOk (m.next tr) := by
  cases m with
  | setup a b withOpk => exact (hSetup tr a b withOpk htr hB).1
  | _ => exact H.move_next_nonSetup rfl htr hB

theorem EntrySpec.runMoves_of {S : EntrySpec}
    (hStep : ∀ (tr : ExecTrace) (m : Move),
      S.TraceOk tr → S.Bound (m.next tr) → S.TraceOk (m.next tr)) :
    ∀ (L : List Move) (tr : ExecTrace),
      S.TraceOk tr → S.Bound (runMoves L tr).1 → S.TraceOk (runMoves L tr).1
  | [], _, htr, _ => htr
  | m :: ms, tr, htr, hB =>
    S.runMoves_of hStep ms (m.next tr)
      (hStep tr m htr (S.bound_le (runMoves_le ms (m.next tr)) hB)) hB

theorem EntrySpec.runMoves_nonSetup_of {S : EntrySpec}
    (hStep : ∀ (tr : ExecTrace) (m : Move),
      m.isSetup = false → S.TraceOk tr → S.Bound (m.next tr) → S.TraceOk (m.next tr)) :
    ∀ (L : List Move) (tr : ExecTrace),
      (∀ m ∈ L, m.isSetup = false) →
      S.TraceOk tr → S.Bound (runMoves L tr).1 → S.TraceOk (runMoves L tr).1
  | [], _, _, htr, _ => htr
  | m :: ms, tr, hL, htr, hB =>
    S.runMoves_nonSetup_of hStep ms (m.next tr)
      (fun m' hm' => hL m' (List.mem_cons_of_mem m hm'))
      (hStep tr m (hL m List.mem_cons_self) htr (S.bound_le (runMoves_le ms (m.next tr)) hB)) hB

/-! ## Setup & Handshake Combinators -/

theorem TracefulAt.registerIdentity_of_final {S : EntrySpec} {tr : ExecTrace} (p : Participant)
    (hEv : let ik := randTerm tr.length 32
      let ev := PQXDHEvent.IdentityRegistered p (DY.DiffieHellman.dhPk ik) (DY.Signature.vk ik) true
      let tr₁ := tr.append (RndE 32)
      let tr₂ := tr₁.append (PQEvE ev)
      let tr₃ := tr₂.append (NetE (DY.DiffieHellman.dhPk ik))
      let tr₄ := tr₃.append (NetE (DY.Signature.vk ik))
      let tr₅ := tr₄.append (PQStE p { kind := .identity, sk := ik })
      S.Bound tr₅ → S.PEv tr₂ tr₁.length ev)
    (hSt : let ik := randTerm tr.length 32
      let ev := PQXDHEvent.IdentityRegistered p (DY.DiffieHellman.dhPk ik) (DY.Signature.vk ik) true
      let tr₄ := (((tr.append (RndE 32)).append (PQEvE ev)).append
        (NetE (DY.DiffieHellman.dhPk ik))).append (NetE (DY.Signature.vk ik))
      let st : PQXDHState := { kind := .identity, sk := ik }
      S.Bound (tr₄.append (PQStE p st)) → S.PPQ (tr₄.append (PQStE p st)) tr₄.length p st) :
    TracefulAt S tr (fun _ _ => True) (registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine (TracefulAt.pqGuardTrace _).bind fun tr₀ _ _ ⟨heq0, _⟩ => ?_
  subst heq0
  intro htr hB
  simp only [DY.Random.genRand_eq_1, DY.ProtocolEvent.logEvent_eq_1, DY.Network.sendMessage_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure] at hB ⊢
  let ik := randTerm tr₀.length 32
  have h1 := htr.append_inert (e := RndE 32) rfl rfl rfl
  have h2 := h1.append (e := PQEvE (.IdentityRegistered p (DY.DiffieHellman.dhPk ik) (DY.Signature.vk ik) true))
    ⟨fun _ h => (by cases h), fun _ h => (by cases h),
     fun e he => (by rw [TraceEntryHas.inj_proj_eq] at he; cases he; exact hEv hB)⟩
  have h3 := h2.append_inert (e := NetE (DY.DiffieHellman.dhPk ik)) rfl rfl rfl
  have h4 := h3.append_inert (e := NetE (DY.Signature.vk ik)) rfl rfl rfl
  have h5 := h4.append (e := PQStE p { kind := .identity, sk := ik })
    ⟨fun _ h => (by cases h),
     fun e he => (by rw [TraceEntryHas.inj_proj_eq] at he; cases he; exact hSt hB),
     fun _ h => (by cases h)⟩
  exact ⟨h5, fun _ _ => trivial⟩

theorem TracefulAt.registerIdentity_of {S : EntrySpec} {tr : ExecTrace} (p : Participant)
    (hEv : ∀ tr₁, tr₁ = tr.append (RndE 32) →
      let ik := randTerm tr.length 32
      let ev := PQXDHEvent.IdentityRegistered p (DY.DiffieHellman.dhPk ik) (DY.Signature.vk ik) true
      S.Bound (tr₁.append (PQEvE ev)) → S.PEv (tr₁.append (PQEvE ev)) tr₁.length ev)
    (hSt : ∀ tr₄, tr₄ = (((tr.append (RndE 32)).append (PQEvE (.IdentityRegistered p
      (DY.DiffieHellman.dhPk (randTerm tr.length 32)) (DY.Signature.vk (randTerm tr.length 32)) true))).append
      (NetE (DY.DiffieHellman.dhPk (randTerm tr.length 32)))).append
      (NetE (DY.Signature.vk (randTerm tr.length 32))) →
      let st : PQXDHState := { kind := .identity, sk := randTerm tr.length 32 }
      S.Bound (tr₄.append (PQStE p st)) → S.PPQ (tr₄.append (PQStE p st)) tr₄.length p st) :
    TracefulAt S tr (fun _ _ => True) (registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine (TracefulAt.pqGuardTrace _).bind fun tr₀ _ _ ⟨heq0, _⟩ => ?_
  subst heq0
  refine (TracefulAt.genRand 32).bind fun tr₁ ik _ ⟨heq1, _, hik⟩ => ?_
  subst hik
  refine (TracefulAt.logEvent_pq _ (hEv tr₁ heq1)).bind fun tr₂ _ _ ⟨heq2, _, _⟩ => ?_
  refine (TracefulAt.sendMessage _).bind fun tr₃ _ _ ⟨heq3, _⟩ => ?_
  refine (TracefulAt.sendMessage _).bind fun tr₄ _ _ ⟨heq4, _⟩ => ?_
  exact (TracefulAt.storeLocalState_pq p _ (hSt tr₄ (by subst heq1 heq2 heq3 heq4; rfl))).mono
    fun _ _ _ => trivial

theorem TracefulAt.genSignedPrekey_of {S : EntrySpec} {tr : ExecTrace}
    (b : Participant) (idStateIdx : Nat)
    (hEv : ∀ tr₂, tr₂ = (tr.append (RndE 32)).append (RndE 64) →
      let ev := PQXDHEvent.SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm tr.length 32))
      S.Bound (tr₂.append (PQEvE ev)) → S.PEv (tr₂.append (PQEvE ev)) tr₂.length ev)
    (hSt : ∀ tr₃, tr₃ = ((tr.append (RndE 32)).append (RndE 64)).append
      (PQEvE (.SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm tr.length 32)))) →
      let st : PQXDHState := { kind := .signedPrekey, sk := randTerm tr.length 32 }
      S.Bound (tr₃.append (PQStE b st)) → S.PPQ (tr₃.append (PQStE b st)) tr₃.length b st) :
    TracefulAt S tr (fun _ _ => True) (genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine (TracefulAt.getKey b idStateIdx .identity).bind fun tr₀ _ _ ⟨heq0, _, _⟩ => ?_
  subst heq0
  refine (TracefulAt.genRand 32).bind fun tr₁ spk _ ⟨heq1, _, hspk⟩ => ?_
  subst hspk
  refine (TracefulAt.genRand 64).bind fun tr₂ _ _ ⟨heq2, _, _⟩ => ?_
  refine (TracefulAt.logEvent_pq _ (hEv tr₂ (by subst heq1 heq2; rfl))).bind fun tr₃ _ _ ⟨heq3, _, _⟩ => ?_
  refine (TracefulAt.storeLocalState_pq b _ (hSt tr₃ (by subst heq1 heq2 heq3; rfl))).bind fun _ _ _ _ => ?_
  exact (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    TracefulAt.pure fun _ => trivial

theorem TracefulAt.genPQPrekey_of {S : EntrySpec} {tr : ExecTrace}
    (b : Participant) (idStateIdx : Nat)
    (hEv : ∀ tr₂, tr₂ = (tr.append (RndE 64)).append (RndE 64) →
      let ev := PQXDHEvent.PQPrekeyPublished b (DY.PQKem.kemPk (randTerm tr.length 64))
      S.Bound (tr₂.append (PQEvE ev)) → S.PEv (tr₂.append (PQEvE ev)) tr₂.length ev)
    (hSt : ∀ tr₃, tr₃ = ((tr.append (RndE 64)).append (RndE 64)).append
      (PQEvE (.PQPrekeyPublished b (DY.PQKem.kemPk (randTerm tr.length 64)))) →
      let st : PQXDHState := { kind := .pqPrekey, sk := randTerm tr.length 64 }
      S.Bound (tr₃.append (PQStE b st)) → S.PPQ (tr₃.append (PQStE b st)) tr₃.length b st) :
    TracefulAt S tr (fun _ _ => True) (genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine (TracefulAt.getKey b idStateIdx .identity).bind fun tr₀ _ _ ⟨heq0, _, _⟩ => ?_
  subst heq0
  refine (TracefulAt.genRand 64).bind fun tr₁ pqsk _ ⟨heq1, _, hpq⟩ => ?_
  subst hpq
  refine (TracefulAt.genRand 64).bind fun tr₂ _ _ ⟨heq2, _, _⟩ => ?_
  refine (TracefulAt.logEvent_pq _ (hEv tr₂ (by subst heq1 heq2; rfl))).bind fun tr₃ _ _ ⟨heq3, _, _⟩ => ?_
  refine (TracefulAt.storeLocalState_pq b _ (hSt tr₃ (by subst heq1 heq2 heq3; rfl))).bind fun _ _ _ _ => ?_
  exact (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    TracefulAt.pure fun _ => trivial

theorem TracefulAt.genOneTimePrekey_of {S : EntrySpec} {tr : ExecTrace} (b : Participant)
    (hEv : ∀ tr₁, tr₁ = tr.append (RndE 32) →
      let ev := PQXDHEvent.OneTimePrekeyPublished b (DY.DiffieHellman.dhPk (randTerm tr.length 32))
      S.Bound (tr₁.append (PQEvE ev)) → S.PEv (tr₁.append (PQEvE ev)) tr₁.length ev)
    (hSt : ∀ tr₂, tr₂ = (tr.append (RndE 32)).append
      (PQEvE (.OneTimePrekeyPublished b (DY.DiffieHellman.dhPk (randTerm tr.length 32)))) →
      let st : PQXDHState := { kind := .oneTimePrekey, sk := randTerm tr.length 32 }
      S.Bound (tr₂.append (PQStE b st)) → S.PPQ (tr₂.append (PQStE b st)) tr₂.length b st) :
    TracefulAt S tr (fun _ _ => True) (genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine (TracefulAt.genRand 32).bind fun tr₁ opk _ ⟨heq1, _, hopk⟩ => ?_
  subst hopk
  refine (TracefulAt.logEvent_pq _ (hEv tr₁ heq1)).bind fun tr₂ _ _ ⟨heq2, _, _⟩ => ?_
  refine (TracefulAt.storeLocalState_pq b _ (hSt tr₂ (by subst heq1 heq2; rfl))).bind fun _ _ _ _ => ?_
  exact (TracefulAt.sendMessage _).bind fun _ _ _ _ => TracefulAt.pure fun _ => trivial

theorem TracefulAt.setupAct_of {S : EntrySpec} {tr : ExecTrace}
    (hReg : ∀ tr' p, TracefulAt S tr' (fun _ _ => True) (registerIdentity p))
    (hSpk : ∀ tr' b j, TracefulAt S tr' (fun _ _ => True) (genSignedPrekey b j))
    (hPq : ∀ tr' b j, TracefulAt S tr' (fun _ _ => True) (genPQPrekey b j))
    (hOpk : ∀ tr' b, TracefulAt S tr' (fun _ _ => True) (genOneTimePrekey b))
    (a b : Participant) (withOpk : Bool) :
    TracefulAt S tr (fun _ _ => True) (setupAct a b withOpk) := by
  unfold DY.Libsignal.Composed.Refinement.setupAct
  refine (hReg tr a).bind fun tr₁ _ _ _ =>
    (hReg tr₁ b).bind fun tr₂ idB _ _ =>
    (hSpk tr₂ b idB).bind fun tr₃ _ _ _ =>
    (hPq tr₃ b idB).bind fun tr₄ _ _ _ => ?_
  cases withOpk with
  | false => exact TracefulAt.pure fun _ => trivial
  | true => exact (hOpk tr₄ b).bind fun _ _ _ _ => TracefulAt.pure fun _ => trivial

theorem TracefulAt.aliceHandshake_at {S : EntrySpec} {tr : ExecTrace}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    TracefulAt S tr
      (fun tr' (o : AliceHandshakeOut) =>
        tr' = (tr.append (RndE 32)).append (RndE 32) ∧
        ∃ (ikA vkB : Bytes) (honest : Bool),
          idStateIdx < tr.length ∧ S.PPQ tr idStateIdx a { kind := .identity, sk := ikA } ∧
          regIdxB < tr.length ∧ S.PEv tr regIdxB (.IdentityRegistered b o.ikB vkB honest) ∧
          o.spk.AttackerKnows tr ∧ o.pqpk.AttackerKnows tr ∧
          (∀ op, o.opk = some op → op.AttackerKnows tr) ∧
          o.ikA = DY.DiffieHellman.dhPk ikA ∧
          o.ek = DY.DiffieHellman.dhPk (randTerm tr.length 32) ∧
          DY.Libsignal.PQXDH.aliceAgreement ikA (randTerm tr.length 32) o.ikB o.spk o.pqpk o.opk
            (randTerm (tr.length + 1) 32) = (o.ct, o.keys))
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  refine (TracefulAt.getKey a idStateIdx .identity).bind fun tr₀ ikA _ ⟨heq0, hid, hppq⟩ => ?_
  subst heq0
  refine (TracefulAt.lookupIdentity b regIdxB).bind fun tr₁ ⟨ikB, vkB⟩ _ ⟨heq1, hreg, honest, hpev⟩ => ?_
  subst heq1
  refine (TracefulAt.receiveMessage bh.spk).bind fun tr₂ spk _ ⟨heq2, hspk, _⟩ => ?_
  subst heq2
  refine (TracefulAt.receiveMessage bh.spkSig).bind fun tr₃ _ _ ⟨heq3, _, _⟩ => ?_
  subst heq3
  refine (TracefulAt.receiveMessage bh.pqpk).bind fun tr₄ pqpk _ ⟨heq4, hpqpk, _⟩ => ?_
  subst heq4
  refine (TracefulAt.receiveMessage bh.pqpkSig).bind fun tr₅ _ _ ⟨heq5, _, _⟩ => ?_
  subst heq5
  refine (TracefulAt.guardP _).bind fun tr₆ _ _ ⟨heq6, _⟩ => ?_
  subst heq6
  refine (TracefulAt.guardP _).bind fun tr₇ _ _ ⟨heq7, _⟩ => ?_
  subst heq7
  have hTail : ∀ (opk : Option Bytes), (∀ op, opk = some op → op.AttackerKnows tr₇) →
      TracefulAt S tr₇
        (fun tr' (o : AliceHandshakeOut) =>
          tr' = (tr₇.append (RndE 32)).append (RndE 32) ∧
          ∃ (ikA vkB : Bytes) (honest : Bool),
            idStateIdx < tr₇.length ∧ S.PPQ tr₇ idStateIdx a { kind := .identity, sk := ikA } ∧
            regIdxB < tr₇.length ∧ S.PEv tr₇ regIdxB (.IdentityRegistered b o.ikB vkB honest) ∧
            o.spk.AttackerKnows tr₇ ∧ o.pqpk.AttackerKnows tr₇ ∧
            (∀ op, o.opk = some op → op.AttackerKnows tr₇) ∧
            o.ikA = DY.DiffieHellman.dhPk ikA ∧
            o.ek = DY.DiffieHellman.dhPk (randTerm tr₇.length 32) ∧
            DY.Libsignal.PQXDH.aliceAgreement ikA (randTerm tr₇.length 32) o.ikB o.spk o.pqpk o.opk
              (randTerm (tr₇.length + 1) 32) = (o.ct, o.keys))
        (do let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikA ek ikB spk pqpk opk entropy
            Pure.pure ({
              ikA := DY.DiffieHellman.dhPk ikA, ikB := ikB, spk := spk, pqpk := pqpk,
              opk := opk, ek := DY.DiffieHellman.dhPk ek, ct := ct, keys := keys } : AliceHandshakeOut)) := by
    intro opk hopk
    refine (TracefulAt.genRand 32).bind fun _ ek _ ⟨heq1, _, hek⟩ =>
      (TracefulAt.guardP _).bind fun _ _ _ ⟨heq1', _⟩ =>
      (TracefulAt.guardP _).bind fun _ _ _ ⟨heq1'', _⟩ =>
      (TracefulAt.genRand 32).bind fun _ ent _ ⟨heq2, _, hent⟩ => ?_
    subst heq1; subst heq1'; subst heq1''; subst heq2; subst hek; subst hent
    have hlen1 : (tr₇.append (RndE 32)).length = tr₇.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rcases hag : DY.Libsignal.PQXDH.aliceAgreement ikA (randTerm tr₇.length 32) ikB spk pqpk opk
      (randTerm (tr₇.append (RndE 32)).length 32) with ⟨ct, keys⟩
    dsimp only
    exact TracefulAt.pure fun _ =>
      ⟨rfl, ikA, vkB, honest, hid, hppq, hreg, hpev, hspk, hpqpk, hopk, rfl, rfl,
        by rw [← hlen1]; exact hag⟩
  cases bh.opk with
  | none =>
    exact (TracefulAt.pure (Q := fun tr' (o : Option Bytes) => tr' = tr₇ ∧ o = none)
      fun _ => ⟨rfl, rfl⟩).bind fun _ opk _ ⟨heq8, hopk⟩ => by
        subst heq8; subst hopk; exact hTail none (fun _ h => by cases h)
  | some oi =>
    exact (TracefulAt.receiveMessage oi).bind fun tr₈ o _ ⟨heq8, ho, _⟩ => by
      subst heq8
      exact (TracefulAt.pure (Q := fun tr' (op : Option Bytes) => tr' = tr₈ ∧ op = some o)
        fun _ => ⟨rfl, rfl⟩).bind fun _ opk _ ⟨heq9, hopk⟩ => by
          subst heq9; subst hopk; exact hTail (some o) (fun _ h => by cases h; exact ho)

theorem TracefulAt.aliceStart_of_full {S : EntrySpec} {tr : ExecTrace}
    (hNonReg : ∀ (tr' : ExecTrace) (ev : PQXDHEvent),
      (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) →
      S.Bound (tr'.append (PQEvE ev)) → S.PEv (tr'.append (PQEvE ev)) tr'.length ev)
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    (hStore : ∀ (ikA vkB : Bytes) (honest : Bool) (o : AliceHandshakeOut) (tr₆ tr₈ : ExecTrace),
      idStateIdx < tr.length → S.PPQ tr idStateIdx a { kind := .identity, sk := ikA } →
      regIdxB < tr.length → S.PEv tr regIdxB (.IdentityRegistered b o.ikB vkB honest) →
      o.spk.AttackerKnows tr → o.pqpk.AttackerKnows tr →
      (∀ op, o.opk = some op → op.AttackerKnows tr) →
      o.ikA = DY.DiffieHellman.dhPk ikA →
      o.ek = DY.DiffieHellman.dhPk (randTerm tr.length 32) →
      DY.Libsignal.PQXDH.aliceAgreement ikA (randTerm tr.length 32) o.ikB o.spk o.pqpk o.opk
        (randTerm (tr.length + 1) 32) = (o.ct, o.keys) →
      ((tr.append (RndE 32)).append (RndE 32)).append (RndE 32) ≤ tr₆ → tr₆ ≤ tr₈ →
      (tr₆.at? (tr.length + 5) : Option PQEvEntry) = some
        ⟨.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩ →
      tr₈.length = tr.length + 8 →
      let dhsA := randTerm (tr.length + 2) 32
      let stA := initAliceState b (DY.Libsignal.PQXDH.serializedIk o.ikA)
        (DY.Libsignal.PQXDH.serializedIk o.ikB) dhsA o.spk o.keys.rk o.keys.ck o.keys.pqr
      S.Bound (tr₈.append (TRStE a stA)) → S.PTR (tr₈.append (TRStE a stA)) tr₈.length a stA) :
    TracefulAt S tr (fun _ _ => True) (aliceStart a b idStateIdx regIdxB bh) := by
  unfold DY.Libsignal.Composed.aliceStart
  refine (TracefulAt.aliceHandshake_at a b idStateIdx regIdxB bh).bind
    fun tr₂ o _ ⟨heq2, ikA, vkB, honest, hid, hppq, hreg, hpev, hspk, hpqpk, hopk, hikA, hek, hag⟩ =>
    (TracefulAt.genRand 32).bind fun tr₃ dhsA _ ⟨heq3, _, hdhs⟩ =>
    (TracefulAt.sendMessage o.ek).bind fun tr₄ _ hle34 ⟨heq4, _⟩ =>
    (TracefulAt.sendMessage o.ct).bind fun tr₅ _ hle45 ⟨heq5, _⟩ =>
    TracefulAt.traceLength.bind fun tr₅' _ _ ⟨heq5', _⟩ =>
    (TracefulAt.logEvent_pq _ (hNonReg _ _ fun _ _ _ _ h => by cases h)).bind
      fun tr₆ _ hle56 ⟨heq6, _, hat6⟩ =>
    (TracefulAt.logEvent_tr _).bind fun tr₇ _ hle67 ⟨heq7, _⟩ =>
    (TracefulAt.logEvent_c _).bind fun tr₈ _ hle78 ⟨heq8, _⟩ => ?_
  subst hdhs
  have hl2 : tr₂.length = tr.length + 2 := by rw [heq2]; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hl5 : tr₅'.length = tr.length + 5 := by
    rw [heq5', heq5, heq4, heq3]; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hl2]
  have hl8 : tr₈.length = tr.length + 8 := by
    rw [heq8, heq7, heq6]; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hl5]
  have hle36 : ((tr.append (RndE 32)).append (RndE 32)).append (RndE 32) ≤ tr₆ := by
    rw [← heq2, ← heq3]
    exact Trace.le_trans _ _ _ hle34 (Trace.le_trans _ _ _ hle45 (heq5' ▸ hle56))
  rw [hl2] at *
  rw [hl5] at hat6
  exact (TracefulAt.storeLocalState_tr a _ (hStore ikA vkB honest o tr₆ tr₈ hid hppq hreg hpev
    hspk hpqpk hopk hikA hek hag hle36 (Trace.le_trans _ _ _ hle67 hle78) hat6 hl8)).mono
    fun _ _ _ => trivial

theorem TracefulAt.aliceStart_of {S : EntrySpec} {tr : ExecTrace}
    (hNonReg : ∀ (tr' : ExecTrace) (ev : PQXDHEvent),
      (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) →
      S.Bound (tr'.append (PQEvE ev)) → S.PEv (tr'.append (PQEvE ev)) tr'.length ev)
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    (hStore : ∀ (ikA vkB : Bytes) (honest : Bool) (o : AliceHandshakeOut) (tr₆ tr₈ : ExecTrace),
      idStateIdx < tr.length → S.PPQ tr idStateIdx a { kind := .identity, sk := ikA } →
      regIdxB < tr.length → S.PEv tr regIdxB (.IdentityRegistered b o.ikB vkB honest) →
      o.spk.AttackerKnows tr → o.pqpk.AttackerKnows tr →
      (∀ op, o.opk = some op → op.AttackerKnows tr) →
      o.ikA = DY.DiffieHellman.dhPk ikA →
      o.ek = DY.DiffieHellman.dhPk (randTerm tr.length 32) →
      DY.Libsignal.PQXDH.aliceAgreement ikA (randTerm tr.length 32) o.ikB o.spk o.pqpk o.opk
        (randTerm (tr.length + 1) 32) = (o.ct, o.keys) →
      tr ≤ tr₆ → tr₆ ≤ tr₈ →
      (tr₆.at? (tr.length + 5) : Option PQEvEntry) = some
        ⟨.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩ →
      tr₈.length = tr.length + 8 →
      let dhsA := randTerm (tr.length + 2) 32
      let stA := initAliceState b (DY.Libsignal.PQXDH.serializedIk o.ikA)
        (DY.Libsignal.PQXDH.serializedIk o.ikB) dhsA o.spk o.keys.rk o.keys.ck o.keys.pqr
      S.Bound (tr₈.append (TRStE a stA)) → S.PTR (tr₈.append (TRStE a stA)) tr₈.length a stA) :
    TracefulAt S tr (fun _ _ => True) (aliceStart a b idStateIdx regIdxB bh) :=
  TracefulAt.aliceStart_of_full hNonReg a b idStateIdx regIdxB bh
    fun ikA vkB honest o tr₆ tr₈ hid hppq hreg hpev hspk hpqpk hopk hikA hek hag hle36 hle68 hat6 hl8 =>
      hStore ikA vkB honest o tr₆ tr₈ hid hppq hreg hpev hspk hpqpk hopk hikA hek hag
        (Trace.le_trans _ _ _ (Trace.append_le tr _)
          (Trace.le_trans _ _ _ (Trace.append_le _ _)
            (Trace.le_trans _ _ _ (Trace.append_le _ _) hle36))) hle68 hat6 hl8

theorem TracefulAt.bobHandshake_at {S : EntrySpec} {tr : ExecTrace}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA ekIdx ctIdx : Nat) :
    TracefulAt S tr
      (fun tr' (o : BobHandshakeOut) =>
        tr' = tr ∧
        ∃ (ikB pqsk : Bytes) (opkSk : Option Bytes) (vkA : Bytes) (honest : Bool),
          kh.ik < tr.length ∧ S.PPQ tr kh.ik b { kind := .identity, sk := ikB } ∧
          kh.spk < tr.length ∧ S.PPQ tr kh.spk b { kind := .signedPrekey, sk := o.spkSk } ∧
          kh.pqspk < tr.length ∧ S.PPQ tr kh.pqspk b { kind := .pqPrekey, sk := pqsk } ∧
          (∀ op, opkSk = some op → ∃ oi, kh.opk = some oi ∧ oi < tr.length ∧
            S.PPQ tr oi b { kind := .oneTimePrekey, sk := op }) ∧
          regIdxA < tr.length ∧ S.PEv tr regIdxA (.IdentityRegistered a o.ikA vkA honest) ∧
          o.ek.AttackerKnows tr ∧ o.ct.AttackerKnows tr ∧
          o.ikB = DY.DiffieHellman.dhPk ikB ∧ o.spk = DY.DiffieHellman.dhPk o.spkSk ∧
          o.pqpk = DY.PQKem.kemPk pqsk ∧ o.opk = opkSk.map DY.DiffieHellman.dhPk ∧
          DY.Libsignal.PQXDH.bobAgreement ikB o.spkSk pqsk opkSk o.ikA o.ek o.ct = some o.keys)
      (DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  refine (TracefulAt.getKey b kh.ik .identity).bind fun tr₀ ikB _ ⟨heq0, hik, hppq_ik⟩ => ?_
  subst heq0
  refine (TracefulAt.getKey b kh.spk .signedPrekey).bind fun tr₁ spkSk _ ⟨heq1, hspk, hppq_spk⟩ => ?_
  subst heq1
  refine (TracefulAt.getKey b kh.pqspk .pqPrekey).bind fun tr₂ pqsk _ ⟨heq2, hpq, hppq_pq⟩ => ?_
  subst heq2
  have hTail : ∀ (opkSk : Option Bytes),
      (∀ op, opkSk = some op → ∃ oi, kh.opk = some oi ∧ oi < tr₂.length ∧
        S.PPQ tr₂ oi b { kind := .oneTimePrekey, sk := op }) →
      TracefulAt S tr₂
        (fun tr' (o : BobHandshakeOut) =>
          tr' = tr₂ ∧
          ∃ (ikB pqsk : Bytes) (opkSk : Option Bytes) (vkA : Bytes) (honest : Bool),
            kh.ik < tr₂.length ∧ S.PPQ tr₂ kh.ik b { kind := .identity, sk := ikB } ∧
            kh.spk < tr₂.length ∧ S.PPQ tr₂ kh.spk b { kind := .signedPrekey, sk := o.spkSk } ∧
            kh.pqspk < tr₂.length ∧ S.PPQ tr₂ kh.pqspk b { kind := .pqPrekey, sk := pqsk } ∧
            (∀ op, opkSk = some op → ∃ oi, kh.opk = some oi ∧ oi < tr₂.length ∧
              S.PPQ tr₂ oi b { kind := .oneTimePrekey, sk := op }) ∧
            regIdxA < tr₂.length ∧ S.PEv tr₂ regIdxA (.IdentityRegistered a o.ikA vkA honest) ∧
            o.ek.AttackerKnows tr₂ ∧ o.ct.AttackerKnows tr₂ ∧
            o.ikB = DY.DiffieHellman.dhPk ikB ∧ o.spk = DY.DiffieHellman.dhPk o.spkSk ∧
            o.pqpk = DY.PQKem.kemPk pqsk ∧ o.opk = opkSk.map DY.DiffieHellman.dhPk ∧
            DY.Libsignal.PQXDH.bobAgreement ikB o.spkSk pqsk opkSk o.ikA o.ek o.ct = some o.keys)
        (do let (ikA, _) ← DY.Libsignal.PQXDH.lookupIdentity a regIdxA
            let ek ← DY.Network.receiveMessage ekIdx
            let ct ← DY.Network.receiveMessage ctIdx
            guard (DY.X25519.isCanonicalKey ek)
            let some keys := DY.Libsignal.PQXDH.bobAgreement ikB spkSk pqsk opkSk ikA ek ct | Alternative.failure
            Pure.pure ({
              ikB := DY.DiffieHellman.dhPk ikB, ikA := ikA,
              spk := DY.DiffieHellman.dhPk spkSk, pqpk := DY.PQKem.kemPk pqsk,
              opk := opkSk.map DY.DiffieHellman.dhPk, ek := ek, ct := ct,
              spkSk := spkSk, keys := keys } : BobHandshakeOut)) := by
    intro opkSk hopk
    refine (TracefulAt.lookupIdentity a regIdxA).bind fun _ ⟨ikA, vkA⟩ _ ⟨heq3, hreg, honest, hpev⟩ => ?_
    subst heq3
    refine (TracefulAt.receiveMessage ekIdx).bind fun _ ek _ ⟨heq4, hek, _⟩ => ?_
    subst heq4
    refine (TracefulAt.receiveMessage ctIdx).bind fun _ ct _ ⟨heq5, hct, _⟩ => ?_
    subst heq5
    refine (TracefulAt.guardP _).bind fun _ _ _ ⟨heq6, _⟩ => ?_
    subst heq6
    cases hba : DY.Libsignal.PQXDH.bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
    | none => exact TracefulAt.failure
    | some keys =>
      exact TracefulAt.pure fun _ =>
        ⟨rfl, ikB, pqsk, opkSk, vkA, honest, hik, hppq_ik, hspk, hppq_spk, hpq, hppq_pq,
          hopk, hreg, hpev, hek, hct, rfl, rfl, rfl, rfl, hba⟩
  rcases hkh : kh.opk with _ | oi
  · exact (TracefulAt.pure (Q := fun tr' (o : Option Bytes) => tr' = tr₂ ∧ o = none)
      fun _ => ⟨rfl, rfl⟩).bind fun _ opkSk _ ⟨heq3, hopk⟩ => by
        subst heq3; subst hopk; dsimp only; rw [← hkh]; exact hTail none (fun _ h => by cases h)
  · exact (TracefulAt.getKey b oi .oneTimePrekey).bind fun tr₃ o _ ⟨heq3, hoi, hppq_o⟩ => by
      subst heq3
      exact (TracefulAt.pure (Q := fun tr' (op : Option Bytes) => tr' = tr₃ ∧ op = some o)
        fun _ => ⟨rfl, rfl⟩).bind fun _ opkSk _ ⟨heq4, hopk⟩ => by
          subst heq4; subst hopk; dsimp only; rw [← hkh]
          exact hTail (some o) (fun _ h => by cases h; exact ⟨oi, hkh, hoi, hppq_o⟩)

theorem TracefulAt.bobStart_of {S : EntrySpec} {tr : ExecTrace}
    (hNonReg : ∀ (tr' : ExecTrace) (ev : PQXDHEvent),
      (∀ p ik vk h, ev ≠ .IdentityRegistered p ik vk h) →
      S.Bound (tr'.append (PQEvE ev)) → S.PEv (tr'.append (PQEvE ev)) tr'.length ev)
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hStore : ∀ (ikB pqsk : Bytes) (opkSk : Option Bytes) (vkA : Bytes) (honest : Bool)
      (o : BobHandshakeOut) (msg : TRSignalMsg) (rk1 : Bytes) (c c' : RecvChain)
      (seed spqr' key : Bytes) (tr_bd tr_st : ExecTrace),
      kh.ik < tr.length → S.PPQ tr kh.ik b { kind := .identity, sk := ikB } →
      kh.spk < tr.length → S.PPQ tr kh.spk b { kind := .signedPrekey, sk := o.spkSk } →
      kh.pqspk < tr.length → S.PPQ tr kh.pqspk b { kind := .pqPrekey, sk := pqsk } →
      (∀ op, opkSk = some op → ∃ oi, kh.opk = some oi ∧ oi < tr.length ∧
        S.PPQ tr oi b { kind := .oneTimePrekey, sk := op }) →
      regIdxA < tr.length → S.PEv tr regIdxA (.IdentityRegistered a o.ikA vkA honest) →
      o.ek.AttackerKnows tr → o.ct.AttackerKnows tr → msg.ratchetKey.AttackerKnows tr →
      o.ikB = DY.DiffieHellman.dhPk ikB → o.spk = DY.DiffieHellman.dhPk o.spkSk →
      o.pqpk = DY.PQKem.kemPk pqsk → o.opk = opkSk.map DY.DiffieHellman.dhPk →
      DY.Libsignal.PQXDH.bobAgreement ikB o.spkSk pqsk opkSk o.ikA o.ek o.ct = some o.keys →
      let st0 := initBobState a (DY.Libsignal.PQXDH.serializedIk o.ikB)
        (DY.Libsignal.PQXDH.serializedIk o.ikA) o.spkSk msg.ratchetKey o.keys.rk o.keys.ck o.keys.pqr
      recvHalfStep st0.toDRState msg.ratchetKey = some (rk1, c) →
      consumeMessageKey c msg.counter = some (seed, c') →
      let dhs := randTerm tr.length 32
      let st1 : TRState := { st0 with
        rk := (createChain rk1 msg.ratchetKey dhs).1, dhs := dhs,
        cks := (createChain rk1 msg.ratchetKey dhs).2, ns := 0, pn := 0, rIdx := 2,
        recv := pushRecvChain [] c }
      DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      tr.append (RndE 32) ≤ tr_bd → tr_bd ≤ tr_st →
      (∃ j_bd, (tr_bd.at? j_bd : Option PQEvEntry) = some
        ⟨.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys⟩) →
      let st' := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
      S.Bound (tr_st.append (TRStE b st')) → S.PTR (tr_st.append (TRStE b st')) tr_st.length b st') :
    TracefulAt S tr (fun _ _ => True) (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.Composed.bobStart
  refine (TracefulAt.bobHandshake_at b a kh regIdxA mh.ek mh.ct).bind
    fun tr₀ o _ ⟨heq0, ikB, pqsk, opkSk, vkA, honest, hik, hppq_ik, hspk, hppq_spk, hpq, hppq_pq,
      hopk_ppq, hreg, hpev, hek, hct, hikB_eq, hspk_eq, hpqpk_eq, hopk_eq, hba⟩ => ?_
  subst heq0
  refine (TracefulAt.receiveSignalMsg mh.msg).bind fun tr₁ msg _ ⟨heq1, hpk, _⟩ => ?_
  subst heq1
  let st0 := initBobState a (DY.Libsignal.PQXDH.serializedIk o.ikB)
    (DY.Libsignal.PQXDH.serializedIk o.ikA) o.spkSk msg.ratchetKey o.keys.rk o.keys.ck o.keys.pqr
  have hdim : TracefulAt S tr₁
      (fun tr_dim p => tr₁.append (RndE 32) ≤ tr_dim ∧
        ∃ (rk1 : Bytes) (c : RecvChain),
          recvHalfStep st0.toDRState msg.ratchetKey = some (rk1, c) ∧
          consumeMessageKey c msg.counter = some (p.seed, p.c') ∧
          p.st = { st0 with
            rk := (createChain rk1 msg.ratchetKey (randTerm tr₁.length 32)).1,
            dhs := randTerm tr₁.length 32,
            cks := (createChain rk1 msg.ratchetKey (randTerm tr₁.length 32)).2,
            ns := 0, pn := 0, rIdx := 2, recv := pushRecvChain [] c } ∧
          ∃ key, DY.Spqr.spqrRecv p.st.spqr msg.pqRatchet spqrMsgIdx = some (p.spqr', key))
      (decryptInMemory st0 msg pqIdx spqrMsgIdx) := by
    unfold DY.Libsignal.TripleRatchet.decryptInMemory DY.Libsignal.TripleRatchet.ensureReceiverChain
    have hfind0 : findRecvChain st0.recv msg.ratchetKey = none := rfl
    rw [hfind0]; dsimp only
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    cases hhalf : recvHalfStep st0.toDRState msg.ratchetKey with
    | none =>
      exact ((TracefulAt.failure (Q := fun _ _ => False)).bind fun _ _ _ h => False.elim h).bind
        fun _ _ _ h => False.elim h
    | some rc =>
      rcases rc with ⟨rk1, c⟩
      let dhs := randTerm tr₁.length 32
      let st1 : TRState := { st0 with
        rk := (createChain rk1 msg.ratchetKey dhs).1, dhs := dhs,
        cks := (createChain rk1 msg.ratchetKey dhs).2, ns := 0, pn := 0, rIdx := 2,
        recv := pushRecvChain [] c }
      refine (((TracefulAt.genRand 32).bind fun _ dhs' _ ⟨heq1, _, hdhs⟩ =>
          TracefulAt.pure (Q := fun tr' (x : TRState × RecvChain) =>
            tr' = tr₁.append (RndE 32) ∧ x = (st1, c))
            fun _ => ⟨heq1, by subst hdhs; rfl⟩).bind
        fun _ ⟨_, _⟩ _ ⟨heq1, hpair⟩ =>
          TracefulAt.pure (Q := fun tr' (y : TRState × RecvChain × Bool) =>
            tr' = tr₁.append (RndE 32) ∧ y = (st1, c, true))
            fun _ => ⟨heq1, by cases hpair; rfl⟩).bind fun _ ⟨_, _, _⟩ _ ⟨heq1, hpair⟩ => ?_
      cases hpair; subst heq1
      cases hcm : consumeMessageKey c msg.counter with
      | none => exact TracefulAt.failure
      | some sc =>
        rcases sc with ⟨seed, c'⟩
        dsimp only
        cases hspqr : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
        | none => exact TracefulAt.failure
        | some sk =>
          rcases sk with ⟨spqr', key⟩
          dsimp only
          exact (TracefulAt.sendMessage key).bind fun _ _ hle₁ _ =>
            (TracefulAt.receiveMessage pqIdx).bind fun _ pqSalt hle₂ _ =>
            (TracefulAt.verifyMacAndDecrypt st1 msg pqSalt seed).bind fun _ _ hle₃ _ =>
            TracefulAt.pure fun _ =>
              ⟨Trace.le_trans _ _ _ hle₁ (Trace.le_trans _ _ _ hle₂ hle₃),
                rk1, c, rfl, hcm, rfl, key, hspqr⟩
  refine hdim.bind fun tr_dim pending _ ⟨hle_r, rk1, c, hhalf, hcm, hst1, key, hspqr⟩ => ?_
  have hTail2 : ∀ (tr_pre : ExecTrace) (hle_pre : tr₁.append (RndE 32) ≤ tr_pre)
      (opk' : Option Bytes), opk' = o.opk →
      TracefulAt S tr_pre (fun _ _ => True)
        (do let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
            DY.ProtocolEvent.logEvent
              (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk opk' o.ek o.ct o.keys)
            pending.logRatchet b
            DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
            pending.commit b) := fun tr_pre hle_pre opk' hopk_eq2 => by
    subst hopk_eq2
    refine TracefulAt.traceLength.bind fun tr_a _ hle_a _ =>
      (TracefulAt.logEvent_pq _ (hNonReg _ _ fun _ _ _ _ h => by cases h)).bind
        fun tr_bd _ hle_bd ⟨_, _, hat_bd⟩ =>
      (TracefulAt.pendingLogRatchet pending b).bind fun _ _ hle_lr _ =>
      (TracefulAt.logEvent_c _).bind fun _ _ hle_c _ =>
      TracefulAt.pendingCommit pending b none fun tr_st hle_st hB_st => ?_
    rw [hst1] at hspqr hB_st ⊢
    exact hStore ikB pqsk opkSk vkA honest o msg rk1 c pending.c' pending.seed pending.spqr' key
      tr_bd tr_st hik hppq_ik hspk hppq_spk hpq hppq_pq hopk_ppq hreg hpev hek hct hpk
      hikB_eq hspk_eq hpqpk_eq hopk_eq hba hhalf hcm hspqr
      (Trace.le_trans _ _ _ hle_pre (Trace.le_trans _ _ _ hle_a hle_bd))
      (Trace.le_trans _ _ _ hle_lr (Trace.le_trans _ _ _ hle_c hle_st))
      ⟨tr_a.length, hat_bd⟩ hB_st
  cases hopk_o : o.opk with
  | none => exact hTail2 tr_dim hle_r none hopk_o.symm
  | some opkPk =>
    exact (TracefulAt.guardTrace _).bind fun _ _ hle_g _ =>
      (TracefulAt.logEvent_pq _ (hNonReg _ _ fun _ _ _ _ h => by cases h)).bind
        fun tr_u _ hle_u _ =>
      hTail2 tr_u (Trace.le_trans _ _ _ hle_r (Trace.le_trans _ _ _ hle_g hle_u))
        (some opkPk) hopk_o.symm

end Symbolic.Proofs.DyWP.MoveEntryWP
