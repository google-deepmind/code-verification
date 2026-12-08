/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Specifications.Model.EquationalTheory.Kem
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics
/-!
# Composed PQXDH-Side Invariant Preservation

Proves preservation of `SpqrInv` across the network, identity registration, prekey generation,
`aliceStart`, key compromise, cryptographic break, and public-key inversion transitions of
`DY.Libsignal.Composed`.
-/

public section
set_option autoImplicit false
namespace Symbolic.Swarm.COMPOSED.CompPresPQXDH
open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
/-! ## Trace-Append Characterizations and Single-Entry Preservation -/
theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e :=
  CompTrace.proj_inj_eq e
theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  CompTrace.at?_append_of_lt tr e hi
theorem at?_append_eq {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e :=
  Trace.at?_append tr e
theorem randAt_here (tr : ExecTrace) (n : Nat) : RandAt (tr.append (RndE n)) tr.length n := at?_append_eq tr (RndE n)
theorem netAt_here (tr : ExecTrace) (msg : Bytes) : NetAt (tr.append (NetE msg)) msg tr.length :=
  at?_append_eq tr (NetE msg)
private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem eventLoggedAt_here {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev tr.length :=
  CompTrace.eventLoggedAt_here tr ev

theorem at?_append_cases {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {e : E1} {x : E2} {i : Nat} (h : ((tr.append e).at? i : Option E2) = some x) :
    (i < tr.length ∧ (tr.at? i : Option E2) = some x) ∨
    (i = tr.length ∧ (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = some x) :=
  CompTrace.at?_append_cases h
theorem storedAt_append_st_iff {tr : ExecTrace} {me₀ me : Participant}
    {st₀ st : PQXDHState} {idx : Nat} :
    StoredAt (tr.append (StE me₀ st₀)) me st idx ↔
    (idx < tr.length ∧ StoredAt tr me st idx) ∨ (idx = tr.length ∧ me₀ = me ∧ st₀ = st) :=
  ⟨CompTrace.pqxdhStoredAt_append_same, fun h => h.elim (fun ⟨_, h⟩ => h.mono (Trace.append_le tr _))
    (fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ at?_append_eq tr (StE me₀ st₀))⟩
theorem storedAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    {me : Participant} {st : PQXDHState} {idx : Nat} (h : StoredAt (tr.append e) me st idx)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none) :
    StoredAt tr me st idx :=
  CompTrace.pqxdhStoredAt_append_other hnone h
theorem trStoredAt_append_trSt_iff {tr : ExecTrace} {me₀ me : Participant}
    {st₀ st : TRState} {idx : Nat} :
    TRStoredAt (tr.append (TRStE me₀ st₀)) me st idx ↔
    (idx < tr.length ∧ TRStoredAt tr me st idx) ∨ (idx = tr.length ∧ me₀ = me ∧ st₀ = st) :=
  ⟨CompTrace.trStateStoredAt_append_same, fun h => h.elim (fun ⟨_, h⟩ => h.mono (Trace.append_le tr _))
    (fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ at?_append_eq tr (TRStE me₀ st₀))⟩
theorem trStoredAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    {me : Participant} {st : TRState} {idx : Nat} (h : TRStoredAt (tr.append e) me st idx)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none) :
    TRStoredAt tr me st idx :=
  CompTrace.trStateStoredAt_append_other hnone h
theorem eventLoggedAt_append_ev_iff {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} {i : Nat} :
    (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev i ↔
    (i < tr.length ∧ tr.EventLoggedAt ev i) ∨ (i = tr.length ∧ ev₀ = ev) :=
  ⟨CompTrace.eventLoggedAt_append_same, fun h => h.elim (fun ⟨_, h⟩ => evAt_mono (Trace.append_le tr _) h)
    (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ eventLoggedAt_here tr ev₀)⟩
theorem eventLoggedAt_append_other {E Ev : Type}
    [ExecTraceTypes.Has E] [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e : E} {ev : Ev} {i : Nat} (h : (tr.append e).EventLoggedAt ev i)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none) :
    tr.EventLoggedAt ev i :=
  CompTrace.eventLoggedAt_append_other hnone h
theorem eventLogged_append_ev_iff {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} :
    (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLogged ev ↔
    tr.EventLogged ev ∨ ev₀ = ev :=
  CompTrace.eventLogged_append_same_iff
@[scoped simp] theorem baseAttackerKnows_append_net (tr : ExecTrace) (msg x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (NetE msg)) x ↔
    x = msg ∨ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_net tr msg x
@[scoped simp] theorem baseAttackerKnows_append_rnd (tr : ExecTrace) (n : Nat) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (RndE n)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_rnd tr n x
@[scoped simp] theorem baseAttackerKnows_append_trEv (tr : ExecTrace) (ev : TREvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TREvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_trEv tr ev x
@[scoped simp] theorem baseAttackerKnows_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (EvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_pqEv tr ev x
@[scoped simp] theorem baseAttackerKnows_append_cEv (tr : ExecTrace) (ev : ComposedEvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (CEvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_cEv tr ev x
@[scoped simp] theorem baseAttackerKnows_append_trSt (tr : ExecTrace) (me : Participant) (st : TRState) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TRStE me st)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_trSt tr me st x
@[scoped simp] theorem baseAttackerKnows_append_st (tr : ExecTrace) (me : Participant) (st : PQXDHState) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (StE me st)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_pqSt tr me st x
theorem append_net {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hmsg : Pub (tr.append (NetE msg)) msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_net hmsg
theorem append_net_of_pub {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hmsg : Pub tr msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_net (hmsg.mono (Trace.append_le tr (NetE msg)))
theorem append_rnd {tr : ExecTrace} (hinv : SpqrInv tr) (n : Nat) : SpqrInv (tr.append (RndE n)) := hinv.append_rnd n
theorem append_st {tr : ExecTrace} (hinv : SpqrInv tr) {me : Participant}
    {st : PQXDHState} (hok : KindOK tr me st) : SpqrInv (tr.append (StE me st)) :=
  hinv.append_st hok
theorem append_irCorrupt {tr : ExecTrace} (hinv : SpqrInv tr) (p : Participant) (ik vkp : Bytes) :
    let tr1 := tr.append (EvE (PQXDHEvent.IdentityRegistered p ik vkp false))
    let tr2 := tr1.append (EvE (PQXDHEvent.CompromisedIK p ik))
    SpqrInv tr2 := by
  intro tr1 tr2
  exact hinv.of_le (Trace.le_trans tr tr1 tr2 (Trace.append_le tr _) (Trace.append_le tr1 _))
    (fun x hx => .inl ((baseAttackerKnows_append_ev tr _ x).mp ((baseAttackerKnows_append_ev tr1 _ x).mp hx)))
    (fun _ _ _ h => .inl (storedAt_append_other (storedAt_append_other h rfl) rfl))
    (fun _ _ _ h => .inl (trStoredAt_append_other (trStoredAt_append_other h rfl) rfl))
    (fun _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other h rfl) rfl))
    (fun _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
      (fun ⟨_, h1⟩ => (eventLoggedAt_append_ev_iff.mp h1).elim (fun ⟨_, h0⟩ => .inl h0) (fun ⟨_, hEq⟩ => by cases hEq))
      (fun ⟨_, hEq⟩ => by cases hEq))
    (fun _ _ _ _ h => by
      rcases eventLoggedAt_append_ev_iff.mp h with ⟨_, h1⟩ | ⟨_, hEq⟩
      · rcases eventLoggedAt_append_ev_iff.mp h1 with ⟨_, h0⟩ | ⟨rfl, hEq⟩
        · exact .inl h0
        · injection hEq with hp hik _; subst hp hik
          exact .inr (by rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]; exact eventLoggedAt_here tr1 _)
      · cases hEq)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
      (fun ⟨_, h1⟩ => (eventLoggedAt_append_ev_iff.mp h1).elim (fun ⟨_, h0⟩ => .inl h0) (fun ⟨_, hEq⟩ => by cases hEq))
      (fun ⟨_, hEq⟩ => by cases hEq))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
      (fun ⟨_, h1⟩ => (eventLoggedAt_append_ev_iff.mp h1).elim (fun ⟨_, h0⟩ => .inl h0) (fun ⟨_, hEq⟩ => by cases hEq))
      (fun ⟨_, hEq⟩ => by cases hEq))
    ((hinv.opkOrder.append_ev (ev := PQXDHEvent.IdentityRegistered p ik vkp false) nofun nofun).append_ev
      (ev := PQXDHEvent.CompromisedIK p ik) nofun nofun)
theorem append_expose_ev {tr : ExecTrace} (hinv : SpqrInv tr) {ev : PQXDHEvent}
    (hno_ir : ∀ p ik vkp hon, ev ≠ PQXDHEvent.IdentityRegistered p ik vkp hon)
    (hno_ad : ∀ a b ikA ikB spk pqpk opk ek ct keys, ev ≠ PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys)
    (hno_bd : ∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys)
    (hno_co : ∀ b o, ev = PQXDHEvent.CompromisedOPK b o → opkUsedB tr b o = false := by exact nofun) :
    SpqrInv (tr.append (EvE ev)) :=
  hinv.append_ev (fun p ik vkp h => (hno_ir p ik vkp true h).elim) (fun p ik vkp h => hno_ir p ik vkp false h)
    (fun a b ikA ikB spk pqpk opk ek ct keys h => (hno_ad a b ikA ikB spk pqpk opk ek ct keys h).elim)
    (fun b a ikB ikA spk pqpk opk ek ct keys h => (hno_bd b a ikB ikA spk pqpk opk ek ct keys h).elim)
    (hinv.opkOrder.append_ev
      (fun b a ikB ikA spk pqpk o ek ct keys h => (hno_bd b a ikB ikA spk pqpk (some o) ek ct keys h).elim)
      (fun b o h => not_loggedBefore_opkUsed_of_opkUsedB_eq_false (hno_co b o h)))
/-! ## Registration and Prekey Transitions -/
theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) : ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1
      | none => none := CompTrace.run_bind_fst x f tr
theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) : ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val
      | none => (x.run tr).2.val := CompTrace.run_bind_snd x f tr
theorem run_bind_assoc_snd {α β γ : Type}
    (x : Traceful α) (f : α → Traceful β) (g : β → Traceful γ) (tr : ExecTrace) :
    (((x >>= f) >>= g).run tr).2.val = ((x >>= fun a => f a >>= g).run tr).2.val :=
  CompTrace.run_bind_assoc_snd x f g tr
theorem run_pure_bind_snd {α β : Type} (a : α) (f : α → Traceful β) (tr : ExecTrace) :
    (((Pure.pure a : Traceful α) >>= f).run tr).2.val = ((f a).run tr).2.val :=
  CompTrace.run_pure_bind_snd a f tr
theorem run_genRand_bind_snd {α : Type} (n : Nat) (f : Bytes → Traceful α) (tr : ExecTrace) :
    ((Random.genRand n >>= f).run tr).2.val = ((f (rnd tr.length n)).run (tr.append (RndE n))).2.val :=
  CompTrace.run_genRand_bind_snd n f tr
theorem getLocalState_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful PQXDHState).run tr).1 =
      match (tr.at? stH : Option StEntry) with
      | some ⟨⟨p, st⟩⟩ => if p = me then some st else none
      | none => none := CompTrace.getLocalState_pq_fst me stH tr
theorem getLocalState_snd (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful PQXDHState).run tr).2.val = tr :=
  CompTrace.getLocalState_pq_snd me stH tr
theorem bind_guard_at {Inv : ExecTrace → Prop} {α : Type} (p : Prop) [Decidable p] {f : Unit → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (hf : p → Inv ((f ()).run tr).2.val) :
    Inv (((_root_.guard p >>= f).run tr).2.val) :=
  CompTrace.bind_guardP_at p tr hInv hf
theorem bind_guardOnTrace_at {Inv : ExecTrace → Prop} {α : Type} (p : ExecTrace → Bool) {f : Unit → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (hf : p tr = true → Inv ((f ()).run tr).2.val) :
    Inv (((DY.Libsignal.PQXDH.guardTrace p >>= f).run tr).2.val) := by
  rw [run_bind_snd]; unfold DY.Libsignal.PQXDH.guardTrace; rw [Traceful.run_mk]; dsimp only
  by_cases hp : p tr = true <;> simp [hp, hf, hInv]
theorem bind_getKey_at {Inv : ExecTrace → Prop} {α : Type}
    (p : Participant) (stateIdx : Nat) (kind : KeyKind) {f : Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ sk, StoredAt tr p { kind, sk } stateIdx → Inv ((f sk).run tr).2.val) :
    Inv (((getKey p stateIdx kind >>= f).run tr).2.val) :=
  CompTrace.bind_getKey_at p stateIdx kind tr hInv hf
theorem receiveMessage_fst (h : Nat) (tr : ExecTrace) : ((Network.receiveMessage h).run tr).1 =
      match (tr.at? h : Option NetEntry) with
      | some ⟨msg⟩ => some msg
      | none => none := CompTrace.receiveMessage_fst h tr
theorem receiveMessage_snd (h : Nat) (tr : ExecTrace) :
    ((Network.receiveMessage h).run tr).2.val = tr := CompTrace.receiveMessage_snd h tr
theorem NetAt.baseAttackerKnows {tr : ExecTrace} {msg : Bytes} {idx : Nat}
    (h : NetAt tr msg idx) : Trace.BaseAttackerKnows tr msg :=
  CompTrace.NetMsgAt.baseAttackerKnows h
theorem NetAt.attackerKnows {tr : ExecTrace} {msg : Bytes} {idx : Nat}
    (h : NetAt tr msg idx) : msg.AttackerKnows tr :=
  CompTrace.NetMsgAt.attackerKnows h
theorem bind_receiveMessage_at {Inv : ExecTrace → Prop} {α : Type} (h : Nat) {f : Bytes → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ msg, NetAt tr msg h → msg.AttackerKnows tr → Inv ((f msg).run tr).2.val) :
    Inv (((Network.receiveMessage h >>= f).run tr).2.val) :=
  CompTrace.bind_receiveMessage_at h tr hInv hf

private theorem run_failure_end {Inv : ExecTrace → Prop} {α : Type} {tr : ExecTrace}
    (h : Inv tr) : Inv ((failure : Traceful α).run tr).2.val := by
  rw [Traceful.run_failure]; exact h

private theorem run_pure_end {Inv : ExecTrace → Prop} {α : Type} {a : α} {tr : ExecTrace}
    (h : Inv tr) : Inv ((pure a : Traceful α).run tr).2.val := by
  rw [Traceful.run_pure]; exact h

private theorem logEvent_run_eq {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (ev : Ev) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((ProtocolEvent.logEvent ev).run tr).2.val = tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1,
    DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  exact ⟨trivial, trivial⟩

private theorem run_logEvent {Inv : ExecTrace → Prop} {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (ev : Ev) {tr : ExecTrace}
    (hf : Inv (tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev))) :
    Inv ((ProtocolEvent.logEvent ev).run tr).2.val := by
  rw [(logEvent_run_eq ev tr).2]; exact hf

private theorem run_bind_logEvent {Inv : ExecTrace → Prop} {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] {α : Type} (ev : Ev)
    {f : Unit → Traceful α} {tr : ExecTrace}
    (hf : Inv ((f ()).run (tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev))).2.val) :
    Inv ((ProtocolEvent.logEvent ev >>= f).run tr).2.val := by
  rw [run_bind_snd, (logEvent_run_eq ev tr).1, (logEvent_run_eq ev tr).2]
  exact hf

private theorem run_sendMessage {Inv : ExecTrace → Prop} (msg : Bytes) {tr : ExecTrace}
    (hf : Inv (tr.append (NetE msg))) :
    Inv ((Network.sendMessage msg).run tr).2.val := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact hf

private theorem run_bind_sendMessage {Inv : ExecTrace → Prop} {α : Type}
    (msg : Bytes) {f : Nat → Traceful α} (tr : ExecTrace)
    (hf : Inv ((f tr.length).run (tr.append (NetE msg))).2.val) :
    Inv ((Network.sendMessage msg >>= f).run tr).2.val := by
  rw [run_bind_snd, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact hf

private theorem run_storeLocalState {Inv : ExecTrace → Prop} {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)] (p : Participant) (st : St) {tr : ExecTrace}
    (hf : Inv (tr.append (PersistentGlobalState.State.ExecEntryT.mk
      ({ participant := p, state := st } : PersistentLocalState.LocalState St)))) :
    Inv ((PersistentLocalState.storeLocalState p st).run tr).2.val := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact hf

private theorem run_bind_storeLocalState {Inv : ExecTrace → Prop} {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)] {α : Type}
    (p : Participant) (st : St) {f : Nat → Traceful α} {tr : ExecTrace}
    (hf : Inv ((f tr.length).run (tr.append (PersistentGlobalState.State.ExecEntryT.mk
      ({ participant := p, state := st } : PersistentLocalState.LocalState St)))).2.val) :
    Inv ((PersistentLocalState.storeLocalState p st >>= f).run tr).2.val := by
  rw [run_bind_snd, DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact hf

private theorem run_bind_traceLength {Inv : ExecTrace → Prop} {α : Type}
    {f : Nat → Traceful α} {tr : ExecTrace} (hf : Inv ((f tr.length).run tr).2.val) :
    Inv ((traceLength >>= f).run tr).2.val := by
  unfold traceLength; rw [run_bind_snd, Traceful.run_mk]; exact hf

theorem preserves_net_step (msg : Bytes) (tr : ExecTrace) (hPre : msg.AttackerKnows tr)
    (hinv : SpqrInv tr) : SpqrInv ((Network.sendMessage msg).run tr).2.val :=
  run_sendMessage msg (append_net_of_pub hinv (Pub.of_attackerKnows hinv hPre))
theorem preserves_registerIdentity_step (p : Participant) : Preserves SpqrInv (registerIdentity p) := by
  intro tr hinv
  unfold registerIdentity
  refine bind_guardOnTrace_at _ tr hinv fun _ => ?_
  rw [run_genRand_bind_snd]
  refine run_bind_logEvent _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_storeLocalState p _ ?_
  change SpqrInv (let s := rnd tr.length 32
    let tr1 := tr.append (RndE 32)
    let tr2 := tr1.append (EvE (PQXDHEvent.IdentityRegistered p (DiffieHellman.dhPk s) (Signature.vk s) true))
    let tr3 := tr2.append (NetE (DiffieHellman.dhPk s))
    let tr4 := tr3.append (NetE (Signature.vk s))
    tr4.append (StE p { kind := .identity, sk := s }))
  dsimp only
  let s := rnd tr.length 32
  let tr1 := tr.append (RndE 32)
  let tr2 := tr1.append (EvE (PQXDHEvent.IdentityRegistered p (DiffieHellman.dhPk s) (Signature.vk s) true))
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hle2 : tr1 ≤ tr2 := Trace.append_le tr1 _
  have hle02 : tr ≤ tr2 := Trace.le_trans tr tr1 tr2 hle1 hle2
  have hrand : RandAt tr2 tr.length 32 := (randAt_here tr 32).mono hle2
  have hev : tr2.EventLoggedAt (PQXDHEvent.IdentityRegistered p (DiffieHellman.dhPk s) (Signature.vk s) true)
      (tr.length + 1) := by
    rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
    exact eventLoggedAt_here tr1 (PQXDHEvent.IdentityRegistered p (DiffieHellman.dhPk s) (Signature.vk s) true)
  have hik : IKAt tr2 p s := ⟨tr.length, rfl, hrand, hev⟩
  have hinv2 : SpqrInv tr2 :=
    (append_rnd hinv 32).append_ev (fun p' ik' vkp' hEq => by cases hEq; exact ⟨s, hik, rfl, rfl⟩)
      nofun nofun nofun ((hinv.opkOrder.append_other rfl).append_ev nofun nofun)
  have hinv3 := append_net_of_pub hinv2 (Pub.dhPub (.inl ⟨p, hik⟩))
  have hik3 : IKAt (tr2.append (NetE (DiffieHellman.dhPk s))) p s := hik.mono (Trace.append_le tr2 _)
  have hinv4 := append_net_of_pub hinv3 (Pub.vkPub hik3)
  have hik4 : IKAt ((tr2.append (NetE (DiffieHellman.dhPk s))).append (NetE (Signature.vk s))) p s :=
    hik3.mono (Trace.append_le _ _)
  exact append_st hinv4 hik4
theorem preserves_registerCorruptIdentity_step (p : Participant) (skIdx : Nat) :
    Preserves SpqrInv (registerCorruptIdentity p skIdx) := by
  intro tr hinv
  unfold registerCorruptIdentity
  refine bind_guardOnTrace_at _ tr hinv fun _ => ?_
  refine bind_receiveMessage_at skIdx tr hinv fun sk _ _ => ?_
  exact run_bind_logEvent _ (run_logEvent _ (append_irCorrupt hinv p (DiffieHellman.dhPk sk) (Signature.vk sk)))
theorem preserves_genSignedPrekey_step (b : Participant) (idStateIdx : Nat) :
    Preserves SpqrInv (genSignedPrekey b idStateIdx) := by
  intro tr hinv
  unfold genSignedPrekey
  refine bind_getKey_at b idStateIdx .identity tr hinv fun ik hst => ?_
  have hik : IKAt tr b ik := hinv.stOK b { kind := .identity, sk := ik } idStateIdx hst
  let spk := rnd tr.length 32
  let tr1 := tr.append (RndE 32)
  let nonce := rnd tr1.length 64
  let tr2 := tr1.append (RndE 64)
  let tr3 := tr2.append (EvE (PQXDHEvent.SignedPrekeyPublished b (DiffieHellman.dhPk spk)))
  let tr4 := tr3.append (StE b { kind := .signedPrekey, sk := spk })
  let tr5 := tr4.append (NetE (DiffieHellman.dhPk spk))
  let tr6 := tr5.append (NetE (Signature.sign ik nonce (encodeEC (DiffieHellman.dhPk spk))))
  rw [run_genRand_bind_snd, run_genRand_bind_snd]
  refine run_bind_logEvent _ ?_
  refine run_bind_storeLocalState b _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_pure_end ?_
  change SpqrInv tr6
  have hle01 : tr ≤ tr1 := Trace.append_le tr _
  have hle12 : tr1 ≤ tr2 := Trace.append_le tr1 _
  have hle23 : tr2 ≤ tr3 := Trace.append_le tr2 _
  have hle34 : tr3 ≤ tr4 := Trace.append_le tr3 _
  have hle45 : tr4 ≤ tr5 := Trace.append_le tr4 _
  have hle13 : tr1 ≤ tr3 := Trace.le_trans tr1 tr2 tr3 hle12 hle23
  have hle03 : tr ≤ tr3 := Trace.le_trans tr tr1 tr3 hle01 hle13
  have hr0 : RandAt tr3 tr.length 32 := (randAt_here tr 32).mono hle13
  have hr1 : RandAt tr3 (tr.length + 1) 64 := by
    rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
    exact (randAt_here tr1 64).mono hle23
  have hev : tr3.EventLoggedAt (PQXDHEvent.SignedPrekeyPublished b (DiffieHellman.dhPk spk)) (tr.length + 2) := by
    rw [show tr.length + 2 = tr2.length by simp [tr2, tr1, append_len]]
    exact eventLoggedAt_here tr2 (PQXDHEvent.SignedPrekeyPublished b (DiffieHellman.dhPk spk))
  have hspk3 : SPKAt tr3 b spk := ⟨tr.length, rfl, hr0, hr1, hev⟩
  have hik3 : IKAt tr3 b ik := hik.mono hle03
  have hinv2 : SpqrInv tr2 := append_rnd (append_rnd hinv 32) 64
  have hinv3 : SpqrInv tr3 :=
    append_expose_ev hinv2 (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hinv4 : SpqrInv tr4 := append_st hinv3 hspk3
  have hspk4 : SPKAt tr4 b spk := hspk3.mono hle34
  have hik4 : IKAt tr4 b ik := hik3.mono hle34
  have hinv5 : SpqrInv tr5 := append_net_of_pub hinv4 (.dhPub (.inr (.inl ⟨b, hspk4⟩)))
  have hspk5 : SPKAt tr5 b spk := hspk4.mono hle45
  have hik5 : IKAt tr5 b ik := hik4.mono hle45
  exact append_net_of_pub hinv5
    (.sigHonest nonce (encodeEC (DiffieHellman.dhPk spk)) ⟨b, hik5, .inl ⟨spk, hspk5, rfl⟩⟩)
theorem preserves_genPQPrekey_step (b : Participant) (idStateIdx : Nat) :
    Preserves SpqrInv (genPQPrekey b idStateIdx) := by
  intro tr hinv
  unfold genPQPrekey
  refine bind_getKey_at b idStateIdx .identity tr hinv fun ik hst => ?_
  have hik : IKAt tr b ik := hinv.stOK b { kind := .identity, sk := ik } idStateIdx hst
  let pqsk := rnd tr.length 64
  let tr1 := tr.append (RndE 64)
  let nonce := rnd tr1.length 64
  let tr2 := tr1.append (RndE 64)
  let tr3 := tr2.append (EvE (PQXDHEvent.PQPrekeyPublished b (PQKem.kemPk pqsk)))
  let tr4 := tr3.append (StE b { kind := .pqPrekey, sk := pqsk })
  let tr5 := tr4.append (NetE (PQKem.kemPk pqsk))
  let tr6 := tr5.append (NetE (Signature.sign ik nonce (encodeKEM (PQKem.kemPk pqsk))))
  rw [run_genRand_bind_snd, run_genRand_bind_snd]
  refine run_bind_logEvent _ ?_
  refine run_bind_storeLocalState b _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_pure_end ?_
  change SpqrInv tr6
  have hle01 : tr ≤ tr1 := Trace.append_le tr _
  have hle12 : tr1 ≤ tr2 := Trace.append_le tr1 _
  have hle23 : tr2 ≤ tr3 := Trace.append_le tr2 _
  have hle34 : tr3 ≤ tr4 := Trace.append_le tr3 _
  have hle45 : tr4 ≤ tr5 := Trace.append_le tr4 _
  have hle13 : tr1 ≤ tr3 := Trace.le_trans tr1 tr2 tr3 hle12 hle23
  have hle03 : tr ≤ tr3 := Trace.le_trans tr tr1 tr3 hle01 hle13
  have hr0 : RandAt tr3 tr.length 64 := (randAt_here tr 64).mono hle13
  have hr1 : RandAt tr3 (tr.length + 1) 64 := by
    rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
    exact (randAt_here tr1 64).mono hle23
  have hev : tr3.EventLoggedAt (PQXDHEvent.PQPrekeyPublished b (PQKem.kemPk pqsk)) (tr.length + 2) := by
    rw [show tr.length + 2 = tr2.length by simp [tr2, tr1, append_len]]
    exact eventLoggedAt_here tr2 (PQXDHEvent.PQPrekeyPublished b (PQKem.kemPk pqsk))
  have hpq3 : PQAt tr3 b pqsk := ⟨tr.length, rfl, hr0, hr1, hev⟩
  have hik3 : IKAt tr3 b ik := hik.mono hle03
  have hinv2 : SpqrInv tr2 := append_rnd (append_rnd hinv 64) 64
  have hinv3 : SpqrInv tr3 :=
    append_expose_ev hinv2 (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hinv4 : SpqrInv tr4 := append_st hinv3 hpq3
  have hpq4 : PQAt tr4 b pqsk := hpq3.mono hle34
  have hik4 : IKAt tr4 b ik := hik3.mono hle34
  have hinv5 : SpqrInv tr5 := append_net_of_pub hinv4 (.kemPub ⟨b, hpq4⟩)
  have hpq5 : PQAt tr5 b pqsk := hpq4.mono hle45
  have hik5 : IKAt tr5 b ik := hik4.mono hle45
  exact append_net_of_pub hinv5 (.sigHonest nonce (encodeKEM (PQKem.kemPk pqsk)) ⟨b, hik5, .inr ⟨pqsk, hpq5, rfl⟩⟩)

theorem preserves_genOneTimePrekey_step (b : Participant) : Preserves SpqrInv (genOneTimePrekey b) := by
  intro tr hinv
  unfold genOneTimePrekey
  let opk := rnd tr.length 32
  let tr1 := tr.append (RndE 32)
  let tr2 := tr1.append (EvE (PQXDHEvent.OneTimePrekeyPublished b (DiffieHellman.dhPk opk)))
  let tr3 := tr2.append (StE b { kind := .oneTimePrekey, sk := opk })
  let tr4 := tr3.append (NetE (DiffieHellman.dhPk opk))
  rw [run_genRand_bind_snd]
  refine run_bind_logEvent _ ?_
  refine run_bind_storeLocalState b _ ?_
  refine run_bind_sendMessage _ _ ?_
  refine run_pure_end ?_
  change SpqrInv tr4
  have hle12 : tr1 ≤ tr2 := Trace.append_le tr1 _
  have hle23 : tr2 ≤ tr3 := Trace.append_le tr2 _
  have hr0 : RandAt tr2 tr.length 32 := (randAt_here tr 32).mono hle12
  have hev : tr2.EventLoggedAt (PQXDHEvent.OneTimePrekeyPublished b (DiffieHellman.dhPk opk)) (tr.length + 1) := by
    rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
    exact eventLoggedAt_here tr1 (PQXDHEvent.OneTimePrekeyPublished b (DiffieHellman.dhPk opk))
  have hopk2 : OPKAt tr2 b opk := ⟨tr.length, rfl, hr0, hev⟩
  have hinv1 : SpqrInv tr1 := append_rnd hinv 32
  have hinv2 : SpqrInv tr2 :=
    append_expose_ev hinv1 (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hinv3 : SpqrInv tr3 := append_st hinv2 hopk2
  have hopk3 : OPKAt tr3 b opk := hopk2.mono hle23
  exact append_net_of_pub hinv3 (.dhPub (.inr (.inr (.inl ⟨b, hopk3⟩))))

/-! ## Compromise, Break, and Inversion Transitions -/

theorem dhSkOf_eq_some {pk sk : Bytes} (h : extractDhSecretKey pk = some sk) : pk = DiffieHellman.dhPk sk := by
  dsimp only [extractDhSecretKey] at h
  have hpack := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  rcases hpk : pk.view? DiffieHellman.DhPk.SubF with _ | ⟨sk'⟩
  · rw [hpk] at h; cases h
  · rw [hpk] at h hpack
    injection h with hsk
    subst hsk
    exact hpack.symm

theorem kemPkInvert_eq_some {pk sk : Bytes} (h : PQKem.invertKemPublicKey pk = some sk) : pk = PQKem.kemPk sk := by
  dsimp only [PQKem.invertKemPublicKey] at h
  have hpack := Bytes.pack_view? PQKem.Pk.SubF pk
  rcases hpk : pk.view? PQKem.Pk.SubF with _ | ⟨sk'⟩
  · rw [hpk] at h; cases h
  · rw [hpk] at h hpack
    injection h with hsk
    subst hsk
    exact hpack.symm

theorem DhClass.is_rnd {tr : ExecTrace} {r : Bytes} (h : DhClass tr r) : ∃ t n, r = rnd t n := by
  rcases h with ⟨_, t, rfl, _⟩ | ⟨_, t, rfl, _⟩ | ⟨_, t, rfl, _⟩ |
    ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩ | ⟨t, _, rfl, _⟩
  · exact ⟨t, 32, rfl⟩
  · exact ⟨t, 32, rfl⟩
  · exact ⟨t, 32, rfl⟩
  · exact ⟨t, 32, rfl⟩
  · exact ⟨t + 2, 32, rfl⟩
  · exact ⟨t, 32, rfl⟩

theorem PQClass.is_rnd {tr : ExecTrace} {r : Bytes} (h : PQClass tr r) : ∃ t n, r = rnd t n := by
  obtain ⟨_, t, rfl, _⟩ := h
  exact ⟨t, 64, rfl⟩

theorem eventLogged_of_someEventB {tr : ExecTrace} {p : PQXDHEvent → Bool}
    (h : (DY.Libsignal.PQXDH.anyEventOnTrace DY.Libsignal.PQXDH.PQXDHEvent) tr p = true) : ∃ ev i, tr.EventLoggedAt ev i ∧ p ev = true := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?] at h
  rw [List.any_eq_true] at h
  obtain ⟨i, _, hm⟩ := h
  rcases he : (tr.at? i : Option EvEntry) with _ | ⟨⟨ev⟩⟩
  · rw [he] at hm; cases hm
  · rw [he] at hm
    exact ⟨ev, i, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he, hm⟩

theorem eventLogged_of_brokenDHB {tr : ExecTrace} (h : brokenDHB tr = true) : tr.EventLogged PQXDHEvent.BrokenDH := by
  obtain ⟨ev, i, hev, hp⟩ := eventLogged_of_someEventB h
  cases ev <;> try contradiction
  exact ⟨i, hev⟩

theorem eventLogged_of_brokenKEMB {tr : ExecTrace} (h : brokenKEMB tr = true) :
    tr.EventLogged PQXDHEvent.BrokenKEM := by
  obtain ⟨ev, i, hev, hp⟩ := eventLogged_of_someEventB h
  cases ev <;> try contradiction
  exact ⟨i, hev⟩

theorem Preserves.bind_guardOnTrace {Inv : ExecTrace → Prop} {α : Type} (p : ExecTrace → Bool) {f : Unit → Traceful α}
    (hf : ∀ tr, Inv tr → p tr = true → Inv ((f ()).run tr).2.val) :
    Preserves Inv (DY.Libsignal.PQXDH.guardTrace p >>= f) := by
  intro tr hInv
  rw [run_bind_snd]
  unfold DY.Libsignal.PQXDH.guardTrace
  rw [Traceful.run_mk]
  dsimp only
  by_cases hp : p tr = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
    exact hf tr hInv hp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hp]
    exact hInv

theorem preserves_compromiseIK_step (p : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseIK p stateIdx) := by
  intro tr hinv
  unfold compromiseIK
  refine bind_getKey_at p stateIdx .identity tr hinv fun sk hst => ?_
  have hik : IKAt tr p sk := hinv.stOK p { kind := .identity, sk := sk } stateIdx hst
  let tr1 := tr.append (EvE (PQXDHEvent.CompromisedIK p (DiffieHellman.dhPk sk)))
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hinv1 : SpqrInv tr1 :=
    append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hik1 : IKAt tr1 p sk := hik.mono hle1
  have hev1 : tr1.EventLogged (PQXDHEvent.CompromisedIK p (DiffieHellman.dhPk sk)) :=
    eventLogged_append_ev_iff.mpr (.inr rfl)
  obtain ⟨t, rfl, _, _⟩ := hik
  exact run_bind_logEvent _ (run_sendMessage _ (append_net_of_pub hinv1 (Pub.rand (.inl ⟨p, hik1, hev1⟩))))

theorem preserves_compromiseSPK_step (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseSPK b stateIdx) := by
  intro tr hinv
  unfold compromiseSPK
  refine bind_getKey_at b stateIdx .signedPrekey tr hinv fun sk hst => ?_
  have hspk : SPKAt tr b sk := hinv.stOK b { kind := .signedPrekey, sk := sk } stateIdx hst
  let tr1 := tr.append (EvE (PQXDHEvent.CompromisedSPK b (DiffieHellman.dhPk sk)))
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hinv1 : SpqrInv tr1 :=
    append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hspk1 : SPKAt tr1 b sk := hspk.mono hle1
  have hev1 : tr1.EventLogged (PQXDHEvent.CompromisedSPK b (DiffieHellman.dhPk sk)) :=
    eventLogged_append_ev_iff.mpr (.inr rfl)
  obtain ⟨t, rfl, _, _, _⟩ := hspk
  exact run_bind_logEvent _ (run_sendMessage _ (append_net_of_pub hinv1 (Pub.rand (.inr (.inl ⟨b, hspk1, hev1⟩)))))

theorem preserves_compromisePQSPK_step (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromisePQSPK b stateIdx) := by
  intro tr hinv
  unfold compromisePQSPK
  refine bind_getKey_at b stateIdx .pqPrekey tr hinv fun sk hst => ?_
  have hpq : PQAt tr b sk := hinv.stOK b { kind := .pqPrekey, sk := sk } stateIdx hst
  let tr1 := tr.append (EvE (PQXDHEvent.CompromisedPQSPK b (PQKem.kemPk sk)))
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hinv1 : SpqrInv tr1 :=
    append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
  have hpq1 : PQAt tr1 b sk := hpq.mono hle1
  have hev1 : tr1.EventLogged (PQXDHEvent.CompromisedPQSPK b (PQKem.kemPk sk)) :=
    eventLogged_append_ev_iff.mpr (.inr rfl)
  obtain ⟨t, rfl, _, _, _⟩ := hpq
  exact run_bind_logEvent _ (run_sendMessage _
    (append_net_of_pub hinv1 (Pub.rand (.inr (.inr (.inl ⟨b, hpq1, hev1⟩))))))

theorem preserves_compromiseOPK_step (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseOPK b stateIdx) := by
  intro tr hinv
  unfold compromiseOPK
  refine bind_getKey_at b stateIdx .oneTimePrekey tr hinv fun sk hst => ?_
  refine bind_guardOnTrace_at (fun tr => !opkUsedB tr b (DiffieHellman.dhPk sk)) tr hinv fun hguard => ?_
  have hUnused : opkUsedB tr b (DiffieHellman.dhPk sk) = false := Bool.eq_false_iff.mpr (by simpa using hguard)
  have hopk : OPKAt tr b sk := hinv.stOK b { kind := .oneTimePrekey, sk := sk } stateIdx hst
  let tr1 := tr.append (EvE (PQXDHEvent.CompromisedOPK b (DiffieHellman.dhPk sk)))
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hinv1 : SpqrInv tr1 :=
    append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩)
      (by rintro _ _ ⟨⟩; exact hUnused)
  have hopk1 : OPKAt tr1 b sk := hopk.mono hle1
  have hev1 : tr1.EventLogged (PQXDHEvent.CompromisedOPK b (DiffieHellman.dhPk sk)) :=
    eventLogged_append_ev_iff.mpr (.inr rfl)
  obtain ⟨t, rfl, _, _⟩ := hopk
  exact run_bind_logEvent _ (run_sendMessage _
    (append_net_of_pub hinv1 (Pub.rand (.inr (.inr (.inr (.inl ⟨b, hopk1, hev1⟩)))))))

theorem preserves_breakDH_step : Preserves SpqrInv breakDH := by
  intro tr hinv
  unfold breakDH
  exact run_logEvent _ (append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩))

theorem preserves_breakKEM_step : Preserves SpqrInv breakKEM := by
  intro tr hinv
  unfold breakKEM
  exact run_logEvent _ (append_expose_ev hinv (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩))

theorem preserves_invertDH_step (pkIdx : Nat) : Preserves SpqrInv (invertDH pkIdx) := by
  unfold invertDH
  refine Preserves.bind_guardOnTrace brokenDHB fun tr hinv hbrok => ?_
  have hBrokenDH : tr.EventLogged PQXDHEvent.BrokenDH := eventLogged_of_brokenDHB hbrok
  refine bind_receiveMessage_at pkIdx tr hinv fun pk hnet _ => ?_
  have hpub_pk : Pub tr pk := hinv.netPub pk (NetAt.baseAttackerKnows hnet)
  have hpub_x : Pub tr (X25519.normalizeX25519Key pk) := Pub.normalizeX25519Key hinv hpub_pk
  rcases hdh : extractDhSecretKey (X25519.normalizeX25519Key pk) with _ | sk
  · dsimp only; exact run_failure_end hinv
  · dsimp only
    rw [dhSkOf_eq_some hdh] at hpub_x
    have hpub_sk : Pub tr sk := by
      rcases Pub.inv_dhPk hinv hpub_x with hcls | hpub
      · obtain ⟨t, n, rfl⟩ := DhClass.is_rnd hcls
        exact Pub.rand (.inr (.inr (.inr (.inr (.inl ⟨hcls, hBrokenDH⟩)))))
      · exact hpub
    exact run_sendMessage sk (append_net_of_pub hinv hpub_sk)

theorem preserves_invertKEM_step (pkIdx : Nat) : Preserves SpqrInv (invertKEM pkIdx) := by
  unfold invertKEM
  refine Preserves.bind_guardOnTrace brokenKEMB fun tr hinv hbrok => ?_
  have hBrokenKEM : tr.EventLogged PQXDHEvent.BrokenKEM := eventLogged_of_brokenKEMB hbrok
  refine bind_receiveMessage_at pkIdx tr hinv fun pk hnet _ => ?_
  have hpub_pk : Pub tr pk := hinv.netPub pk (NetAt.baseAttackerKnows hnet)
  rcases hkem : PQKem.invertKemPublicKey pk with _ | sk
  · dsimp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [run_bind_snd, Traceful.run_mk]
    exact hinv
  · dsimp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [run_bind_snd, Traceful.run_mk]
    rw [kemPkInvert_eq_some hkem] at hpub_pk
    have hpub_sk : Pub tr sk := by
      rcases Pub.inv_kemPk hinv hpub_pk with hcls | hpub
      · obtain ⟨t, n, rfl⟩ := PQClass.is_rnd hcls
        exact Pub.rand (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcls, hBrokenKEM⟩))))))
      · exact hpub
    exact run_sendMessage sk (append_net_of_pub hinv hpub_sk)

/-! ## `aliceStart` Transition -/

theorem bind_lookupIdentity_at {Inv : ExecTrace → Prop} {α : Type}
    (p : Participant) (regIdx : Nat) {f : Bytes × Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ ikPk vkPk honest, tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ikPk vkPk honest) regIdx →
      Inv ((f (ikPk, vkPk)).run tr).2.val) :
    Inv (((lookupIdentity p regIdx >>= f).run tr).2.val) :=
  CompTrace.bind_lookupIdentity_at p regIdx tr hInv hf

@[expose] def aliceOut (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes) (opk : Option Bytes) :
    AliceHandshakeOut :=
  CompTrace.aliceOut tr ikA ikBPk spkPk pqPk opk

def aliceHandshakeJp (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) : Traceful AliceHandshakeOut :=
  CompTrace.aliceHandshakeJp ikA ikB spk pqpk opk

theorem bind_aliceHandshakeJp_at {Inv : ExecTrace → Prop} {α : Type} (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (habort : Inv (tr.append (RndE 32)))
    (hf : x25519LowOrder spk = false → (opk.all fun o => !x25519LowOrder o) = true →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshakeJp ikA ikB spk pqpk opk >>= f).run tr).2.val) :=
  CompTrace.bind_aliceHandshakeJp_at ikA ikB spk pqpk opk tr habort hf

theorem bind_aliceHandshake_at {Inv : ExecTrace → Prop} {α : Type}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB vkB spk spkSig pqpk pqpkSig : Bytes) (opk : Option Bytes) (honest : Bool),
      StoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      spkSig.AttackerKnows tr →
      pqpkSig.AttackerKnows tr →
      Signature.verify vkB (encodeEC spk) spkSig = true →
      Signature.verify vkB (encodeKEM pqpk) pqpkSig = true →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) :=
  CompTrace.bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hInv habort
    fun ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB _ hspkSig _ hpqSig hv1 hv2 _ _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB hspkSig.attackerKnows hpqSig.attackerKnows hv1 hv2

theorem preserves_aliceStart_step (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves SpqrInv (aliceStart a b idStateIdx regIdxB bh) := by
  intro tr hinv
  sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hinv (append_rnd hinv 32)
    fun ikA ikBPk vkBPk spkPk spkSig pqPk pqSig opk honest hstA hregB hspkSig hpqSig hv1 hv2 => ?_
  have hikA : IKAt tr a ikA := hinv.stOK a { kind := .identity, sk := ikA } idStateIdx hstA
  have hbundle : BundleOK tr b ikBPk spkPk pqPk (tr.length + 5) :=
    bundleOK_of_verify hinv hregB hspkSig hpqSig hv1 hv2 (by omega)
  let hs := aliceOut tr ikA ikBPk spkPk pqPk opk
  let tr1 := tr.append (RndE 32)
  let tr2 := tr1.append (RndE 32)
  let dhsA := rnd tr2.length 32
  let rkA := (createChain hs.keys.rk hs.spk dhsA).1
  let cksA := (createChain hs.keys.rk hs.spk dhsA).2
  let stA : TRState :=
    { peer := b, myIk := serializedIk hs.ikA, peerIk := serializedIk hs.ikB,
      rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
      sid := Concat.concat (DiffieHellman.dhPk dhsA) hs.keys.rk,
      initiator := true, rIdx := 1,
      recv := [{ ratchetKey := hs.spk, chainKey := hs.keys.ck, index := 0, rIdx := 1 }],
      spqr := Spqr.spqrInit hs.keys.pqr spqrA2B }
  let tr3 := tr2.append (RndE 32); let tr4 := tr3.append (NetE hs.ek)
  let tr5 := tr4.append (NetE hs.ct)
  let tr6 := tr5.append (EvE (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))
  let tr7 := tr6.append (TREvE (TREvent.InitSession a b (DiffieHellman.dhPk dhsA) hs.spk))
  let tr8 := tr7.append (CEvE (ComposedEvent.HandshakeSession (stA.sessionInfo a) tr5.length))
  let tr9 := tr8.append (TRStE a stA)
  rw [run_genRand_bind_snd]
  dsimp only
  refine run_bind_sendMessage hs.ek tr3 ?_
  refine run_bind_sendMessage hs.ct tr4 ?_
  refine run_bind_traceLength ?_
  refine run_bind_logEvent (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys) ?_
  refine run_bind_logEvent (TREvent.InitSession a b (DiffieHellman.dhPk dhsA) hs.spk) ?_
  refine run_bind_logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) tr5.length) ?_
  refine run_storeLocalState a stA ?_
  change SpqrInv tr9
  have hlen1 : tr1.length = tr.length + 1 := append_len tr (RndE 32)
  have hlen2 : tr2.length = tr.length + 2 := by rw [append_len tr1 (RndE 32), hlen1]
  have hlen3 : tr3.length = tr.length + 3 := by rw [append_len tr2 (RndE 32), hlen2]
  have hlen4 : tr4.length = tr.length + 4 := by rw [append_len tr3 (NetE hs.ek), hlen3]
  have hlen5 : tr5.length = tr.length + 5 := by rw [append_len tr4 (NetE hs.ct), hlen4]
  have hle01 : tr ≤ tr1 := Trace.append_le tr _; have hle12 : tr1 ≤ tr2 := Trace.append_le tr1 _
  have hle23 : tr2 ≤ tr3 := Trace.append_le tr2 _; have hle34 : tr3 ≤ tr4 := Trace.append_le tr3 _
  have hle45 : tr4 ≤ tr5 := Trace.append_le tr4 _; have hle56 : tr5 ≤ tr6 := Trace.append_le tr5 _
  have hle67 : tr6 ≤ tr7 := Trace.append_le tr6 _; have hle78 : tr7 ≤ tr8 := Trace.append_le tr7 _
  have hle89 : tr8 ≤ tr9 := Trace.append_le tr8 _
  have hle02 : tr ≤ tr2 := Trace.le_trans tr tr1 tr2 hle01 hle12
  have hle03 : tr ≤ tr3 := Trace.le_trans tr tr2 tr3 hle02 hle23
  have hle04 : tr ≤ tr4 := Trace.le_trans tr tr3 tr4 hle03 hle34
  have hle05 : tr ≤ tr5 := Trace.le_trans tr tr4 tr5 hle04 hle45
  have hle06 : tr ≤ tr6 := Trace.le_trans tr tr5 tr6 hle05 hle56
  have hle07 : tr ≤ tr7 := Trace.le_trans tr tr6 tr7 hle06 hle67
  have hle08 : tr ≤ tr8 := Trace.le_trans tr tr7 tr8 hle07 hle78
  have hle09 : tr ≤ tr9 := Trace.le_trans tr tr8 tr9 hle08 hle89
  have hle46 : tr4 ≤ tr6 := Trace.le_trans tr4 tr5 tr6 hle45 hle56
  have hle36 : tr3 ≤ tr6 := Trace.le_trans tr3 tr4 tr6 hle34 hle46
  have hle26 : tr2 ≤ tr6 := Trace.le_trans tr2 tr3 tr6 hle23 hle36
  have hle16 : tr1 ≤ tr6 := Trace.le_trans tr1 tr2 tr6 hle12 hle26
  have hle68 : tr6 ≤ tr8 := Trace.le_trans tr6 tr7 tr8 hle67 hle78
  have hle69 : tr6 ≤ tr9 := Trace.le_trans tr6 tr8 tr9 hle68 hle89
  have hr0 : RandAt tr6 tr.length 32 := (randAt_here tr 32).mono hle16
  have hr1 : RandAt tr6 (tr.length + 1) 32 := hlen1 ▸ (randAt_here tr1 32).mono hle26
  have hr2 : RandAt tr6 (tr.length + 2) 32 := hlen2 ▸ (randAt_here tr2 32).mono hle36
  have hn3 : NetAt tr6 hs.ek (tr.length + 3) := hlen3 ▸ (netAt_here tr3 hs.ek).mono hle46
  have hn4 : NetAt tr6 hs.ct (tr.length + 4) := hlen4 ▸ (netAt_here tr4 hs.ct).mono hle56
  have had5 : tr6.EventLoggedAt (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys)
      (tr.length + 5) :=
    hlen5 ▸ eventLoggedAt_here tr5 (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys)
  have hslot6 : AliceSlot tr6 tr.length :=
    ⟨hr0, hr1, hr2, a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk, hs.ek, hs.ct, hs.keys, hn3, hn4, had5⟩
  have hslot8 : AliceSlot tr8 tr.length := hslot6.mono hle68
  have had_facts6 : AliceDoneFacts tr6 a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys (tr.length + 5) :=
    ⟨tr.length, ikA, rfl, hslot6, hikA.mono hle06, rfl, rfl, Prod.ext rfl rfl, hbundle.mono hle06⟩
  have hstA_ok8 : TRStateOK tr8 a stA := by
    refine ⟨tr5.length, hs.keys, by simp only [tr8, tr7, tr6, append_len]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk, .inl ⟨hs.ek, hs.ct, hlen5.symm ▸ evAt_mono hle68 had5⟩⟩
    · exact ⟨tr7.length, eventLoggedAt_here tr7 (ComposedEvent.HandshakeSession (stA.sessionInfo a) tr5.length)⟩
    · exact .inl ⟨tr.length, congrArg (rnd · 32) hlen2, hslot8⟩
    · exact .init (.literal _)
    · exact ⟨hs.keys.rk, hs.spk, dhsA, rfl⟩
    · exact ⟨hs.keys.rk, hs.spk, dhsA, 0, .inl rfl, rfl⟩
    · intro c hc; simp only [stA, List.mem_singleton] at hc; subst hc; exact .inl ⟨rfl, rfl, rfl⟩
  have hinv6 : SpqrInv tr6 :=
    hinv.of_le hle06 (fun x hx => by
        rcases (baseAttackerKnows_append_net tr4 hs.ct x).mp ((baseAttackerKnows_append_ev tr5 _ x).mp hx) with rfl | hx4
        · exact .inr (Pub.encap pqPk (rnd (tr.length + 1) 32))
        · rcases (baseAttackerKnows_append_net tr3 hs.ek x).mp hx4 with rfl | hx3
          · exact .inr (Pub.dhPub (.inr (.inr (.inr (.inl ⟨tr.length, rfl, hslot6⟩)))))
          · exact .inl ((baseAttackerKnows_append_rnd tr 32 x).mp ((baseAttackerKnows_append_rnd tr1 32 x).mp ((baseAttackerKnows_append_rnd tr2 32 x).mp hx3))))
      (fun _ _ _ h => .inl (storedAt_append_other (storedAt_append_other (storedAt_append_other (storedAt_append_other (storedAt_append_other (storedAt_append_other h rfl) rfl) rfl) rfl) rfl) rfl))
      (fun _ _ _ h => .inl (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other h rfl) rfl) rfl) rfl) rfl) rfl))
      (fun _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other h rfl) rfl) rfl) rfl) rfl) rfl))
      (fun _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other h5 rfl) rfl) rfl) rfl) rfl))
        (fun ⟨_, hEq⟩ => by cases hEq))
      (fun _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other h5 rfl) rfl) rfl) rfl) rfl))
        (fun ⟨_, hEq⟩ => by cases hEq))
      (fun _ _ _ _ _ _ _ _ _ _ _i h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other h5 rfl) rfl) rfl) rfl) rfl))
        (fun ⟨hi, hEq⟩ => by cases hEq; exact hi ▸ .inr (hlen5.symm ▸ had_facts6)))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other h5 rfl) rfl) rfl) rfl) rfl))
        (fun ⟨_, hEq⟩ => by cases hEq))
      ((((((hinv.opkOrder.append_other (e := RndE 32) rfl).append_other (e := RndE 32) rfl).append_other
        (e := RndE 32) rfl).append_other (e := NetE hs.ek) rfl).append_other (e := NetE hs.ct) rfl).append_ev
        (ev := PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys) nofun nofun)
  exact ((hinv6.append_trEv (fun _ _ _ _ _ _ h => by cases h)).append_cEv _).append_trSt hstA_ok8

end Symbolic.Swarm.COMPOSED.CompPresPQXDH

namespace Symbolic.Swarm.COMPOSED.CompInv

open Symbolic.Swarm.COMPOSED.CompPresPQXDH

abbrev preserves_net := @preserves_net_step
abbrev preserves_registerIdentity := @preserves_registerIdentity_step
abbrev preserves_registerCorruptIdentity := @preserves_registerCorruptIdentity_step
abbrev preserves_genSignedPrekey := @preserves_genSignedPrekey_step
abbrev preserves_genPQPrekey := @preserves_genPQPrekey_step
abbrev preserves_genOneTimePrekey := @preserves_genOneTimePrekey_step
abbrev preserves_aliceStart := @preserves_aliceStart_step
abbrev preserves_compromiseIK := @preserves_compromiseIK_step
abbrev preserves_compromiseSPK := @preserves_compromiseSPK_step
abbrev preserves_compromisePQSPK := @preserves_compromisePQSPK_step
abbrev preserves_compromiseOPK := @preserves_compromiseOPK_step
abbrev preserves_breakDH := @preserves_breakDH_step
abbrev preserves_breakKEM := @preserves_breakKEM_step
abbrev preserves_invertDH := @preserves_invertDH_step
abbrev preserves_invertKEM := @preserves_invertKEM_step

end Symbolic.Swarm.COMPOSED.CompInv
