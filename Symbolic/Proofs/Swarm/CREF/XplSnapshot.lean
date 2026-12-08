/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Aesop.BuiltinRules
public import Mathlib.Data.Subtype
public import Mathlib.Tactic.ToAdditive
public import Symbolic.Specifications.Model.Instance
import Mathlib.Tactic.Push
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Monad
public import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
public import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Snapshot Lineage on Composed Traces

Proves `snapshotChain_of_reachable`: on a reachable composed trace, every `TREvent.MessageKey`
event at index `k` with parent snapshot `par` stores a child snapshot for the same participant and
role at `k + 1` with no intervening same-role snapshot in `(par, k + 1)`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY.Libsignal.TripleRatchet (ensureReceiverChain_eq_recvChainFor)
open DY.ProtocolEvent (logEvent_eq_1)
open DY.TraceEntryHas (proj)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_snd)

cref_open
open DY
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg isCurrentSnapshot logSkippedKeys
  logMessageKeyAndStore ensureReceiverChain verifyMacAndDecrypt receiveSignalMsg traceLength
  SessionInfo KeyDir RecvChain findRecvChain setRecvChain recvChainFor x25519LowOrder kdfCk)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind BundleHandles BobKeyHandles PreKeyMsgHandles)
open DY.Libsignal.Composed (ComposedEvent reachability)
open Symbolic.Proofs.DyWP.ComposedWP (
  Preserves Preserves.bind Preserves.pure Preserves.failure Preserves.guardP Preserves.guardTrace
  Preserves.requireTracePredicate Preserves.traceLength Preserves.getEntry Preserves.receiveMessage
  Preserves.receiveSignalMsg Preserves.getLocalState_tr Preserves.verifyMacAndDecrypt
  Preserves.genRand Preserves.sendMessage Preserves.storeLocalState_tr Preserves.storeLocalState_pq
  Preserves.logEvent getLocalState_tr_fst getLocalState_tr_snd
  preservesWith_aliceHandshake preservesWith_bobHandshake
  preserves_registerIdentity preserves_registerCorruptIdentity preserves_genSignedPrekey
  preserves_genPQPrekey preserves_genOneTimePrekey preserves_messageEncryptAbort
  preserves_exposeSpqr preserves_exposeSkipped preserves_compromiseIK preserves_compromiseSPK
  preserves_compromisePQSPK preserves_compromiseOPK preserves_invertDH preserves_invertKEM
  at?_append_of_lt at?_append_cases proj_inj_eq
)

abbrev XplStEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev XplEvEntry := DY.ProtocolEvent.ExecEntryT TREvent

private theorem at?_lt_length {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {idx : Nat} {e : E}
    (h : (tr.at? idx : Option E) = some e) : idx < tr.length := by
  have h0 := DY.Trace.at?_eq_some_implies_length_le (EntryT := E) tr idx; rwa [h] at h0

private theorem preserves_and {P Q : ExecTrace → Prop} {α : Type} {x : Traceful α}
    (hP : Preserves P x) (hQ : Preserves Q x) : Preserves (fun tr => P tr ∧ Q tr) x :=
  fun tr ⟨hp, hq⟩ => ⟨hP tr hp, hQ tr hq⟩

private theorem bind_from {P Q : ExecTrace → Prop} {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : Preserves (fun t => P t ∧ Q t) x) (hf : ∀ a t, P t ∧ Q t → P ((f a).run t).2.val) :
    ∀ t, P t ∧ Q t → P ((x >>= f).run t).2.val := fun t hPQ => by
  rw [run_bind_snd]
  have hPQ' := hx t hPQ
  rcases (x.run t).1 with _ | a
  · exact hPQ'.1
  · exact hf a _ hPQ'

private theorem bind_guard_from {P Q : ExecTrace → Prop} {q : Prop} [Decidable q]
    {β : Type} {f : Unit → Traceful β} (hf : q → ∀ t, P t ∧ Q t → P ((f ()).run t).2.val) :
    ∀ t, P t ∧ Q t → P ((_root_.guard q >>= f).run t).2.val := fun t hPQ => by
  rw [run_bind_snd]; unfold _root_.guard
  by_cases hq : q
  · rw [ite_eq_left_iff.mpr fun h => absurd hq h, DY.Traceful.run_pure]; exact hf hq t hPQ
  · rw [ite_eq_right_iff.mpr fun h => absurd h hq, DY.Traceful.run_failure]; exact hPQ.1

/-! ## `SnapshotChainInv` and `IsLatestRoleSnapshot` -/

/-- Inductive invariant for `snapshotChain_of_reachable`: every logged `TREvent.MessageKey` at `k`
with parent `par` satisfies `par ≤ k + 1 < tr.length` and links `par` directly to `k + 1` with no
intervening snapshot for the same `(participant, initiator)`. -/
def SnapshotChainInv (tr : ExecTrace) : Prop :=
  ∀ k (ev : XplEvEntry) (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat),
    (tr.at? k : Option XplEvEntry) = some ev →
    ev.ev = TREvent.MessageKey s dir seed pqSalt n rIdx par →
    par ≤ k + 1 ∧ k + 1 < tr.length ∧
    ∀ (e : XplStEntry), (tr.at? par : Option XplStEntry) = some e →
      (∃ e' : XplStEntry, (tr.at? (k + 1) : Option XplStEntry) = some e' ∧
        e'.st.participant = e.st.participant ∧ e'.st.state.initiator = e.st.state.initiator) ∧
      ∀ j, par < j → j < k + 1 → ∀ e'' : XplStEntry, (tr.at? j : Option XplStEntry) = some e'' →
        (e''.st.participant != e.st.participant || e''.st.state.initiator != e.st.state.initiator) = true

private theorem SnapshotChainInv.nil : SnapshotChainInv DY.Trace.nil := fun k ev _ _ _ _ _ _ _ hk =>
  absurd ((DY.Trace.at?_eq_some (DY.Trace.nil : ExecTrace) k ev).mp hk).1 (DY.Trace.nil_length_not_lt k)

private theorem SnapshotChainInv.append_non_mk {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {x : E}
    (hnon : ∀ (ev : XplEvEntry) s dir seed pqSalt n rIdx par,
      (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option XplEvEntry) = some ev →
      ev.ev ≠ TREvent.MessageKey s dir seed pqSalt n rIdx par)
    (hInv : SnapshotChainInv tr) : SnapshotChainInv (tr.append x) := fun k ev s dir seed pqSalt n rIdx par hk hev => by
  rcases at?_append_cases hk with ⟨_, hk_tr⟩ | ⟨_, hproj⟩
  · obtain ⟨hpar_le, hch_lt, hbody⟩ := hInv k ev s dir seed pqSalt n rIdx par hk_tr hev
    have hlen : (tr.append x).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hpar_lt : par < tr.length := Nat.lt_of_le_of_lt hpar_le hch_lt
    refine ⟨hpar_le, by omega, fun e hpar => ?_⟩
    rw [at?_append_of_lt tr x hpar_lt] at hpar
    obtain ⟨⟨e', hch, hp, hi⟩, hmid⟩ := hbody e hpar
    exact ⟨⟨e', by rw [at?_append_of_lt tr x hch_lt]; exact hch, hp, hi⟩, fun j hj1 hj2 e'' hj => by
      rw [at?_append_of_lt tr x (Nat.lt_trans hj2 hch_lt)] at hj; exact hmid j hj1 hj2 e'' hj⟩
  · exact False.elim (hnon ev s dir seed pqSalt n rIdx par hproj hev)

private theorem SnapshotChainInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {x : E}
    (hnone : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option XplEvEntry) = none)
    (hInv : SnapshotChainInv tr) : SnapshotChainInv (tr.append x) :=
  SnapshotChainInv.append_non_mk (fun _ _ _ _ _ _ _ _ hp => by rw [hnone] at hp; cases hp) hInv

private theorem inv_logEvent_other (ev : TREvent)
    (hne : ∀ s dir seed pqSalt n rIdx par, ev ≠ TREvent.MessageKey s dir seed pqSalt n rIdx par) :
    Preserves SnapshotChainInv (DY.ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ hInv => SnapshotChainInv.append_non_mk (fun ev' s dir seed pqSalt n rIdx par hp => by
    rw [proj_inj_eq] at hp; injection hp with hp; subst hp; exact hne s dir seed pqSalt n rIdx par) hInv

private theorem inv_genRand (n : Nat) : Preserves SnapshotChainInv (DY.Random.genRand n) :=
  Preserves.genRand (fun _ _ h => SnapshotChainInv.append_other rfl h) n

private theorem inv_sendMessage (m : Bytes) : Preserves SnapshotChainInv (DY.Network.sendMessage m) :=
  Preserves.sendMessage (fun _ _ h => SnapshotChainInv.append_other rfl h) m

private theorem inv_storeTR (p : Participant) (st : TRState) :
    Preserves SnapshotChainInv (PersistentLocalState.storeLocalState p st) :=
  Preserves.storeLocalState_tr fun _ h => SnapshotChainInv.append_other rfl h

private theorem inv_storePQ (p : Participant) (st : PQXDHState) :
    Preserves SnapshotChainInv (PersistentLocalState.storeLocalState p st) :=
  Preserves.storeLocalState_pq fun _ h => SnapshotChainInv.append_other rfl h

private theorem inv_logPQ (ev : PQXDHEvent) : Preserves SnapshotChainInv (DY.ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => SnapshotChainInv.append_other rfl h

private theorem inv_logC (ev : ComposedEvent) : Preserves SnapshotChainInv (DY.ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => SnapshotChainInv.append_other rfl h

private theorem inv_logSkippedKeys (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (idx : UInt32) (k : Nat), Preserves SnapshotChainInv (logSkippedKeys s pk rIdx src ck idx k)
  | _, _, 0 => Preserves.pure _
  | ck, idx, k + 1 => by
    unfold logSkippedKeys
    exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
      inv_logSkippedKeys s pk rIdx src _ _ k

private def IsLatestRoleSnapshot (me : Participant) (st₀ : TRState) (stH : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? stH : Option XplStEntry) = some ⟨⟨me, st₀⟩⟩ ∧
  ∀ j, stH < j → ∀ e'' : XplStEntry, (tr.at? j : Option XplStEntry) = some e'' →
    (e''.st.participant != me || e''.st.state.initiator != st₀.initiator) = true

private theorem isLatestRoleSnapshot_of_isCurrentSnapshot {tr : ExecTrace} {me : Participant}
    {st₀ : TRState} {stH : Nat} (hcur : isCurrentSnapshot tr stH = true)
    (hst₀ : (tr.at? stH : Option XplStEntry) = some ⟨⟨me, st₀⟩⟩) : IsLatestRoleSnapshot me st₀ stH tr := by
  refine ⟨hst₀, fun j hj e'' he'' => ?_⟩
  have hlt := at?_lt_length he''
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur
  rw [hst₀, List.all_eq_true] at hcur
  have h := hcur j (by rw [List.mem_range'_1]; omega); rwa [he''] at h

private theorem IsLatestRoleSnapshot.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {x : E}
    (hnone : (proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) : Option XplStEntry) = none)
    {me : Participant} {st₀ : TRState} {stH : Nat} (h : IsLatestRoleSnapshot me st₀ stH tr) :
    IsLatestRoleSnapshot me st₀ stH (tr.append x) :=
  ⟨by rw [at?_append_of_lt tr x (at?_lt_length h.1)]; exact h.1, fun j hj e'' he'' =>
    (at?_append_cases he'').elim (fun ⟨_, he_tr⟩ => h.2 j hj e'' he_tr) (fun ⟨_, hp⟩ => by rw [hnone] at hp; cases hp)⟩

private theorem latest_logSkippedKeys (me : Participant) (st₀ : TRState) (stH : Nat)
    (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (idx : UInt32) (k : Nat), Preserves (IsLatestRoleSnapshot me st₀ stH) (logSkippedKeys s pk rIdx src ck idx k)
  | _, _, 0 => Preserves.pure _
  | ck, idx, k + 1 => by
    unfold logSkippedKeys
    exact Preserves.bind (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h) fun _ =>
      latest_logSkippedKeys me st₀ stH s pk rIdx src _ _ k

private theorem SnapshotChainInv.logMessageKeyAndStore_core
    {tr : ExecTrace} {me : Participant} {s : SessionInfo} {dir : KeyDir}
    {seed pqSalt : Bytes} {n : UInt32} {rIdx par₀ : Nat} {stC : TRState}
    (hInv : SnapshotChainInv tr) (hpar_le₀ : par₀ ≤ tr.length + 1) (hnew : ∀ (e : XplStEntry),
      (((tr.append (⟨TREvent.MessageKey s dir seed pqSalt n rIdx par₀⟩ : XplEvEntry)).append (⟨⟨me, stC⟩⟩ : XplStEntry)).at? par₀ :
        Option XplStEntry) = some e →
      (e.st.participant = me ∧ e.st.state.initiator = stC.initiator) ∧
      ∀ j, par₀ < j → j < tr.length + 1 → ∀ e'' : XplStEntry, (tr.at? j : Option XplStEntry) = some e'' →
        (e''.st.participant != e.st.participant || e''.st.state.initiator != e.st.state.initiator) = true) :
    SnapshotChainInv ((logMessageKeyAndStore me s dir seed pqSalt n rIdx par₀ stC).run tr).2.val := by
  let tr1 := tr.append (⟨TREvent.MessageKey s dir seed pqSalt n rIdx par₀⟩ : XplEvEntry)
  let tr2 := tr1.append (⟨⟨me, stC⟩⟩ : XplStEntry)
  unfold logMessageKeyAndStore
  simp only [logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  change SnapshotChainInv tr2
  have hlen1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlen2 : tr2.length = tr1.length + 1 := by simp [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  intro k ev s' dir' seed' pqSalt' n' rIdx' par hk hev
  rcases at?_append_cases hk with ⟨_, hk1⟩ | ⟨_, hp⟩
  · rcases at?_append_cases hk1 with ⟨_, hk_tr⟩ | ⟨rfl, hp1⟩
    · obtain ⟨hpar_le, hch_lt, hbody⟩ := hInv k ev s' dir' seed' pqSalt' n' rIdx' par hk_tr hev
      have hpar_lt := Nat.lt_of_le_of_lt hpar_le hch_lt
      refine ⟨hpar_le, by omega, fun e hpar => ?_⟩
      rw [at?_append_of_lt tr1 _ (by omega : par < tr1.length), at?_append_of_lt tr _ hpar_lt] at hpar
      obtain ⟨⟨e', hch, hp, hi⟩, hmid⟩ := hbody e hpar
      exact ⟨⟨e', by rw [at?_append_of_lt tr1 _ (by omega : k + 1 < tr1.length), at?_append_of_lt tr _ hch_lt]; exact hch, hp, hi⟩,
        fun j hj1 hj2 e'' hj => by
          rw [at?_append_of_lt tr1 _ (by omega : j < tr1.length), at?_append_of_lt tr _ (Nat.lt_trans hj2 hch_lt)] at hj
          exact hmid j hj1 hj2 e'' hj⟩
    · rw [proj_inj_eq] at hp1; injection hp1 with hp1; subst hp1
      dsimp only at hev; injection hev with _ _ _ _ _ _ hpar_eq; subst hpar_eq
      refine ⟨hpar_le₀, by omega, fun e hpar => ?_⟩
      obtain ⟨⟨hp_e, hi_e⟩, hmid⟩ := hnew e hpar
      refine ⟨⟨⟨⟨me, stC⟩⟩, by rw [← hlen1]; exact DY.Trace.at?_append tr1 (⟨⟨me, stC⟩⟩ : XplStEntry), hp_e.symm, hi_e.symm⟩,
        fun j hj1 hj2 e'' hj => ?_⟩
      rw [at?_append_of_lt tr1 _ (by omega : j < tr1.length)] at hj
      rcases at?_append_cases hj with ⟨_, hj_tr⟩ | ⟨_, hp_ev⟩
      · exact hmid j hj1 hj2 e'' hj_tr
      · cases hp_ev
  · cases hp

private theorem SnapshotChainInv.logMessageKeyAndStore_of_latest
    {tr : ExecTrace} {me : Participant} {s : SessionInfo} {dir : KeyDir}
    {seed pqSalt : Bytes} {n : UInt32} {rIdx stH : Nat} {st₀ stC : TRState}
    (hInv : SnapshotChainInv tr) (hlat : IsLatestRoleSnapshot me st₀ stH tr) (hinit : stC.initiator = st₀.initiator) :
    SnapshotChainInv ((logMessageKeyAndStore me s dir seed pqSalt n rIdx stH stC).run tr).2.val := by
  have hstH_lt := at?_lt_length hlat.1
  refine SnapshotChainInv.logMessageKeyAndStore_core hInv (by omega) fun e hpar => ?_
  have hlen1 : (tr.append (⟨TREvent.MessageKey s dir seed pqSalt n rIdx stH⟩ : XplEvEntry)).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [at?_append_of_lt _ _ (by omega), at?_append_of_lt tr _ hstH_lt, hlat.1] at hpar
  injection hpar with he; subst he
  exact ⟨⟨rfl, hinit.symm⟩, fun j hj1 _ e'' hj => hlat.2 j hj1 e'' hj⟩

private theorem SnapshotChainInv.logMessageKeyAndStore_self
    {tr : ExecTrace} {me : Participant} {s : SessionInfo} {dir : KeyDir}
    {seed pqSalt : Bytes} {n : UInt32} {rIdx : Nat} {stC : TRState} (hInv : SnapshotChainInv tr) :
    SnapshotChainInv ((logMessageKeyAndStore me s dir seed pqSalt n rIdx (tr.length + 1) stC).run tr).2.val :=
  SnapshotChainInv.logMessageKeyAndStore_core hInv (Nat.le_refl _) fun e hpar => by
    let tr1 := tr.append (⟨TREvent.MessageKey s dir seed pqSalt n rIdx (tr.length + 1)⟩ : XplEvEntry)
    have hlen1 : tr1.length = tr.length + 1 := by simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    change (tr1.append (⟨⟨me, stC⟩⟩ : XplStEntry) |>.at? (tr.length + 1) : Option XplStEntry) = some e at hpar
    rw [← hlen1, DY.Trace.at?_append] at hpar; injection hpar with he; subst he
    exact ⟨⟨rfl, rfl⟩, fun j hj1 hj2 _ _ => by omega⟩

/-! ## Triple Ratchet & Composed Transitions -/

private theorem bind_getLocalState_cur {P : ExecTrace → Prop} (me : Participant) (stH : Nat)
    {β : Type} {f : TRState → Traceful β} (tr : ExecTrace) (hP : P tr) (hcur : isCurrentSnapshot tr stH = true)
    (hf : ∀ st t, P t ∧ IsLatestRoleSnapshot me st stH t → P ((f st).run t).2.val) :
    P ((PersistentLocalState.getLocalState me stH >>= f).run tr).2.val := by
  rw [run_bind_snd, getLocalState_tr_fst, getLocalState_tr_snd]
  rcases he : (tr.at? stH : Option XplStEntry) with _ | ⟨⟨p, st⟩⟩
  · exact hP
  · dsimp only; by_cases hp : p = me
    · subst hp; simp only [↓reduceIte]; exact hf st tr ⟨hP, isLatestRoleSnapshot_of_isCurrentSnapshot hcur he⟩
    · simp only [hp, ↓reduceIte]; exact hP

private theorem inv_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) (tr : ExecTrace)
    (hcur : isCurrentSnapshot tr stH = true) (hInv : SnapshotChainInv tr) :
    SnapshotChainInv ((DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine bind_getLocalState_cur me stH tr hInv hcur fun st =>
    bind_from (preserves_and (Preserves.guardP _) (Preserves.guardP _)) fun _ =>
    bind_from (preserves_and (inv_genRand 32) (Preserves.genRand (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) 32)) fun _ =>
    bind_from (preserves_and (inv_genRand coinsLen) (Preserves.genRand (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) coinsLen)) fun coins =>
    bind_from (preserves_and (inv_sendMessage _) (Preserves.sendMessage (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) _)) fun _ =>
    bind_from (preserves_and (Preserves.receiveMessage _) (Preserves.receiveMessage _)) fun pqSalt =>
    bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
      (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ t ⟨hIt, hLt⟩ => ?_
  rw [run_bind_snd]
  have hIt' := SnapshotChainInv.logMessageKeyAndStore_of_latest
    (s := st.sessionInfo me) (dir := .sender) (seed := (kdfCk st.cks).2) (pqSalt := pqSalt)
    (n := st.ns) (rIdx := st.rIdx)
    (stC := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (DY.Spqr.spqrSend st.spqr coins).1 })
    hIt hLt rfl
  split
  · exact inv_sendMessage _ _ hIt'
  · exact hIt'

private theorem bind_ensureReceiverChain_latest {α : Type} (me : Participant) (st₀ : TRState) (stH : Nat) (pk : Bytes)
    {f : TRState × RecvChain × Bool → Traceful α} (hf : ∀ st c ratcheted, st.initiator = st₀.initiator →
      ∀ t, SnapshotChainInv t ∧ IsLatestRoleSnapshot me st₀ stH t → SnapshotChainInv ((f (st, c, ratcheted)).run t).2.val) :
    ∀ t, SnapshotChainInv t ∧ IsLatestRoleSnapshot me st₀ stH t → SnapshotChainInv ((ensureReceiverChain st₀ pk >>= f).run t).2.val := by
  intro tr ⟨hInv, hlat⟩
  cases hfind : findRecvChain st₀.recv pk with
  | some c =>
    rw [ensureReceiverChain_eq_recvChainFor]; unfold recvChainFor
    dsimp only [TRState.toDRState]; rw [hfind]; dsimp only
    rw [run_bind_snd, DY.Traceful.run_pure]; exact hf st₀ c false rfl tr ⟨hInv, hlat⟩
  | none =>
    by_cases hlo : x25519LowOrder pk = true
    · rw [ensureReceiverChain_eq_recvChainFor]; unfold recvChainFor
      dsimp only [TRState.toDRState]; rw [hfind]; dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hlo h, run_bind_snd, DY.Traceful.run_failure]; exact hInv
    · sym_zeta_simp [ensureReceiverChain_eq_recvChainFor,
        DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard, recvChainFor, TRState.toDRState]
      rw [hfind]; dsimp only; rw [ite_eq_right_iff.mpr fun h => absurd h hlo]; dsimp only
      simp only [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_assoc_snd]
      refine bind_from (preserves_and (Preserves.guardP ((!x25519LowOrder pk) = true)) (Preserves.guardP ((!x25519LowOrder pk) = true))) (fun _ t₀ ht₀ => ?_) tr ⟨hInv, hlat⟩
      rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_assoc_snd]
      refine bind_from (preserves_and (inv_genRand 32)
        (Preserves.genRand (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) 32)) (fun dhs t ht => ?_) t₀ ht₀
      simp only [Symbolic.Swarm.COMPOSED.CompTrace.run_pure_bind_snd]
      refine hf _ _ true ?_ t ht
      rfl

private theorem inv_decryptTail (me : Participant) (stH : Nat) (st₀ st : TRState)
    (msg : TRSignalMsg) (c c' : RecvChain) (seed pqSalt spqr' m : Bytes) (hinit : st.initiator = st₀.initiator) :
    ∀ t, SnapshotChainInv t ∧ IsLatestRoleSnapshot me st₀ stH t → SnapshotChainInv ((do
        logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stH c.chainKey c.index (msg.counter.toNat - c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
        logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx stH
          { st with recv := setRecvChain st.recv c', spqr := spqr' }).run t).2.val :=
  bind_from (preserves_and
      (inv_logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stH c.chainKey c.index (msg.counter.toNat - c.index.toNat))
      (latest_logSkippedKeys me st₀ stH (st.sessionInfo me) msg.ratchetKey c.rIdx stH c.chainKey c.index (msg.counter.toNat - c.index.toNat)))
    fun _ =>
  bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
    (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ _ ⟨hIt, hLt⟩ =>
    SnapshotChainInv.logMessageKeyAndStore_of_latest hIt hLt hinit

private theorem inv_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) (hcur : isCurrentSnapshot tr stH = true) (hInv : SnapshotChainInv tr) :
    SnapshotChainInv ((DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine bind_getLocalState_cur me stH tr hInv hcur fun st₀ =>
    bind_from (preserves_and (Preserves.receiveSignalMsg _) (Preserves.receiveSignalMsg _)) fun msg =>
    bind_ensureReceiverChain_latest me st₀ stH msg.ratchetKey fun st c ratcheted hinit => ?_
  dsimp only; split
  · next seed c' _ =>
    split
    · next spqr' key _ =>
      refine bind_from (preserves_and (inv_sendMessage _) (Preserves.sendMessage (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) _)) fun _ =>
        bind_from (preserves_and (Preserves.receiveMessage _) (Preserves.receiveMessage _)) fun pqSalt =>
        bind_from (preserves_and (Preserves.verifyMacAndDecrypt st msg pqSalt seed) (Preserves.verifyMacAndDecrypt st msg pqSalt seed)) fun m => ?_
      split
      · exact bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
            (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ =>
          bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
            (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ =>
          inv_decryptTail me stH st₀ st msg c c' seed pqSalt spqr' m hinit
      · exact inv_decryptTail me stH st₀ st msg c c' seed pqSalt spqr' m hinit
    · exact fun _ h => by rw [DY.Traceful.run_failure]; exact h.1
  · exact fun _ h => by rw [DY.Traceful.run_failure]; exact h.1

private theorem inv_messageDecryptSkipped (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) (hcur : isCurrentSnapshot tr stH = true) (hInv : SnapshotChainInv tr) :
    SnapshotChainInv ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine bind_getLocalState_cur me stH tr hInv hcur fun st =>
    bind_from (preserves_and (Preserves.receiveSignalMsg _) (Preserves.receiveSignalMsg _)) fun msg =>
    bind_from (preserves_and (Preserves.getEntry _) (Preserves.getEntry _)) fun e => ?_
  rcases e with ⟨ev⟩; cases ev with
  | SkippedKeyStored s pk n seed rIdx sourceStateIdx =>
    dsimp only
    refine bind_guard_from (q := (s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
        (findRecvChain st.toDRState.recv pk).isSome = true)) fun _ =>
      bind_from (preserves_and (Preserves.guardTrace _) (Preserves.guardTrace _)) fun _ => ?_
    split
    · next spqr' key _ =>
      exact bind_from (preserves_and (inv_sendMessage _) (Preserves.sendMessage (fun _ _ h => IsLatestRoleSnapshot.append_other rfl h) _)) fun _ =>
        bind_from (preserves_and (Preserves.receiveMessage _) (Preserves.receiveMessage _)) fun pqSalt =>
        bind_from (preserves_and (Preserves.verifyMacAndDecrypt st msg pqSalt seed) (Preserves.verifyMacAndDecrypt st msg pqSalt seed)) fun _ =>
        bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
          (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ =>
        bind_from (preserves_and (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h))
          (Preserves.logEvent fun _ h => IsLatestRoleSnapshot.append_other rfl h)) fun _ _ ⟨hIt', hLt'⟩ =>
          SnapshotChainInv.logMessageKeyAndStore_of_latest hIt' hLt' rfl
    · exact fun _ h => by rw [DY.Traceful.run_failure]; exact h.1
  | _ => exact fun _ h => by dsimp only; rw [DY.Traceful.run_failure]; exact h.1

private theorem inv_ensureReceiverChain (st₀ : TRState) (pk : Bytes) :
    Preserves SnapshotChainInv (ensureReceiverChain st₀ pk) := by
  sym_zeta_simp [ensureReceiverChain_eq_recvChainFor, DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  split
  · exact Preserves.pure _
  · exact Preserves.bind (Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (inv_genRand 32) fun _ => Preserves.pure _) fun _ => Preserves.pure _
  · exact Preserves.failure

private theorem inv_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat) (h : BundleHandles) :
    Preserves SnapshotChainInv (DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB h) := by
  sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
  exact Preserves.bind (fun tr hI => (preservesWith_aliceHandshake (fun _ _ h => SnapshotChainInv.append_other rfl h) a b idStateIdx regIdxB h tr hI).1) fun _ =>
    Preserves.bind (inv_genRand 32) fun _ => Preserves.bind (inv_sendMessage _) fun _ =>
    Preserves.bind (inv_sendMessage _) fun _ => Preserves.bind Preserves.traceLength fun _ =>
    Preserves.bind (inv_logPQ _) fun _ => Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
    Preserves.bind (inv_logC _) fun _ => inv_storeTR a _

private theorem logSkippedKeys_run_fst_and_len (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (idx : UInt32) (k : Nat) (tr : ExecTrace),
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).1 = some () ∧
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).2.val.length = tr.length + k
  | _, _, 0, _ => by unfold logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | ck, idx, k + 1, tr => by
    unfold logSkippedKeys; rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst, run_bind_snd]
    have hlog : ((DY.ProtocolEvent.logEvent (TREvent.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)).run tr).1 = some () ∧
        ((DY.ProtocolEvent.logEvent (TREvent.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)).run tr).2.val.length = tr.length + 1 := by
      simp [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
        DY.Traceful.run_pure, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hlog.1]; dsimp only
    obtain ⟨hfst, hlen⟩ := logSkippedKeys_run_fst_and_len s pk rIdx src (kdfCk ck).1 (idx + 1) k _
    exact ⟨hfst, by omega⟩

private theorem inv_bobStart_storeTail (b : Participant) (st : TRState) (msg : TRSignalMsg)
    (c c' : RecvChain) (seed pqSalt spqr' m : Bytes) :
    Preserves SnapshotChainInv (do
      let skipped := msg.counter.toNat - c.index.toNat
      let childIdx := (← traceLength) + skipped + 2
      logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped
      DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx childIdx
        { st with recv := setRecvChain st.recv c', spqr := spqr' }) := fun tr0 hInv0 => by
  dsimp only; rw [run_bind_snd]
  have htl : (traceLength.run tr0).1 = some tr0.length ∧ (traceLength.run tr0).2.val = tr0 := by
    unfold traceLength; simp [DY.Traceful.run_mk]
  rw [htl.1, htl.2]; dsimp only; rw [run_bind_snd]
  let skipped := msg.counter.toNat - c.index.toNat
  let childIdx := tr0.length + skipped + 2
  obtain ⟨hsk_fst, hsk_len⟩ := logSkippedKeys_run_fst_and_len (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr0
  have hInv1 := inv_logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped tr0 hInv0
  rw [hsk_fst]; dsimp only; rw [run_bind_snd]
  let tr1 := ((logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx c.chainKey c.index skipped).run tr0).2.val
  have hrec : ((DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)).run tr1).1 = some () ∧
      ((DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)).run tr1).2.val.length = tr1.length + 1 := by
    simp [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
      DY.Traceful.run_pure, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hrec.1]; dsimp only
  have hInv2 := inv_logEvent_other (TREvent.Received b st.peer msg.ratchetKey msg.counter m) (by intro _ _ _ _ _ _ _ h; cases h) tr1 hInv1
  have htr1_len : tr1.length = tr0.length + (msg.counter.toNat - c.index.toNat) := hsk_len
  have hchild : tr0.length + (msg.counter.toNat - c.index.toNat) + 2 =
      ((DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)).run tr1).2.val.length + 1 := by
    rw [hrec.2, htr1_len]
  change SnapshotChainInv ((logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx
    (tr0.length + (msg.counter.toNat - c.index.toNat) + 2)
    { st with recv := setRecvChain st.recv c', spqr := spqr' }).run
    ((DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)).run tr1).2.val).2.val
  rw [hchild]
  exact SnapshotChainInv.logMessageKeyAndStore_self hInv2

private theorem inv_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves SnapshotChainInv (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  refine Preserves.bind (fun tr hI => (preservesWith_bobHandshake b a kh regIdxA mh.ek mh.ct tr hI).1) fun o =>
    Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg =>
    Preserves.bind (inv_ensureReceiverChain _ msg.ratchetKey) fun ⟨st, c, ratcheted⟩ => ?_
  dsimp only; split
  · next seed c' _ =>
    split
    · next spqr' key _ =>
      refine Preserves.bind (inv_sendMessage key) fun _ => Preserves.bind (Preserves.receiveMessage pqIdx) fun pqSalt =>
        Preserves.bind (Preserves.verifyMacAndDecrypt st msg pqSalt seed) fun m => ?_
      cases o.opk <;> dsimp only
      · refine Preserves.bind Preserves.traceLength fun _ => Preserves.bind (inv_logPQ _) fun _ => ?_
        split
        · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
            Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
            Preserves.bind (inv_logC _) fun _ => inv_bobStart_storeTail b st msg c c' seed pqSalt spqr' m
        · exact Preserves.bind (inv_logC _) fun _ => inv_bobStart_storeTail b st msg c c' seed pqSalt spqr' m
      · refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => Preserves.bind (inv_logPQ _) fun _ =>
          Preserves.bind Preserves.traceLength fun _ => Preserves.bind (inv_logPQ _) fun _ => ?_
        split
        · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
            Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ =>
            Preserves.bind (inv_logC _) fun _ => inv_bobStart_storeTail b st msg c c' seed pqSalt spqr' m
        · exact Preserves.bind (inv_logC _) fun _ => inv_bobStart_storeTail b st msg c c' seed pqSalt spqr' m
    · exact Preserves.failure
  · exact Preserves.failure

private theorem inv_exposeKey (me : Participant) (stH : Nat) (comp : DY.Libsignal.TripleRatchet.KeyComponent) :
    Preserves SnapshotChainInv (DY.Libsignal.TripleRatchet.exposeKey me stH comp) := by
  unfold DY.Libsignal.TripleRatchet.exposeKey
  refine Preserves.bind (Preserves.getLocalState_tr me stH) fun st => ?_
  cases comp <;> dsimp only
  · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ => inv_sendMessage _
  · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ => inv_sendMessage _
  · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ => inv_sendMessage _
  · next pk =>
    rcases findRecvChain st.recv pk with _ | _
    · exact Preserves.failure
    · exact Preserves.bind (inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) fun _ => inv_sendMessage _

theorem snapshotChainInv_of_reachable {tr : ExecTrace} (hreach : tr.Reachable reachability) :
    SnapshotChainInv tr := by
  have hPQ : ∀ ev : PQXDHEvent, Symbolic.Proofs.DyWP.ComposedWP.NonDonePQX ev → Preserves SnapshotChainInv (DY.ProtocolEvent.logEvent ev) :=
    fun ev _ => inv_logPQ ev
  induction hreach with
  | Base => exact SnapshotChainInv.nil
  | Step input hpre _ ih =>
    rcases input with ⟨⟨k, hk⟩, inp⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact inv_sendMessage inp _ ih
    · exact preserves_registerIdentity inv_genRand inv_sendMessage hPQ inv_storePQ inp _ ih
    · exact preserves_registerCorruptIdentity hPQ inp.1 inp.2 _ ih
    · exact preserves_genSignedPrekey inv_genRand inv_sendMessage hPQ inv_storePQ inp.1 inp.2 _ ih
    · exact preserves_genPQPrekey inv_genRand inv_sendMessage hPQ inv_storePQ inp.1 inp.2 _ ih
    · exact preserves_genOneTimePrekey inv_genRand inv_sendMessage hPQ inv_storePQ inp _ ih
    · exact inv_aliceStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 _ ih
    · exact inv_bobStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2.1 inp.2.2.2.2.2.2 _ ih
    · exact inv_messageEncrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 _ hpre ih
    · exact preserves_messageEncryptAbort inv_genRand inp.1 inp.2 _ ih
    · exact inv_messageDecrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 _ hpre ih
    · exact inv_messageDecryptSkipped inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2 _ hpre ih
    · exact inv_exposeKey inp.1 inp.2.1 inp.2.2 _ ih
    · exact preserves_exposeSpqr inv_sendMessage (fun _ _ _ => inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) inp.1 inp.2 _ ih
    · exact preserves_exposeSkipped inv_sendMessage (fun _ _ _ _ => inv_logEvent_other _ (by intro _ _ _ _ _ _ _ h; cases h)) inp _ ih
    · exact preserves_compromiseIK inv_sendMessage hPQ inp.1 inp.2 _ ih
    · exact preserves_compromiseSPK inv_sendMessage hPQ inp.1 inp.2 _ ih
    · exact preserves_compromisePQSPK inv_sendMessage hPQ inp.1 inp.2 _ ih
    · exact preserves_compromiseOPK inv_sendMessage hPQ inp.1 inp.2 _ ih
    · exact inv_logPQ _ _ ih
    · exact inv_logPQ _ _ ih
    · exact preserves_invertDH inv_sendMessage inp _ ih
    · exact preserves_invertKEM inv_sendMessage inp _ ih
    · omega

/-- On a reachable composed trace, every `TREvent.MessageKey` event at index `k` links its input
snapshot `par` to its output snapshot `k + 1` with no intervening same-role snapshot. -/
theorem snapshotChain_of_reachable {tr : ExecTrace} (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {k : Nat} {ev : XplEvEntry}
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {dir : DY.Libsignal.TripleRatchet.KeyDir}
    {seed pqSalt : Bytes} {n : UInt32} {rIdx par : Nat} (hk : (tr.at? k : Option XplEvEntry) = some ev)
    (hev : ev.ev = TREvent.MessageKey s dir seed pqSalt n rIdx par)
    {e : XplStEntry} (hpar : (tr.at? par : Option XplStEntry) = some e) :
    par ≤ k + 1 ∧
    (∃ e' : XplStEntry, (tr.at? (k + 1) : Option XplStEntry) = some e' ∧
      e'.st.participant = e.st.participant ∧ e'.st.state.initiator = e.st.state.initiator) ∧
    ∀ j, par < j → j < k + 1 → ∀ e'' : XplStEntry, (tr.at? j : Option XplStEntry) = some e'' →
      (e''.st.participant != e.st.participant || e''.st.state.initiator != e.st.state.initiator) = true :=
  let ⟨hpar_le, _, hbody⟩ := snapshotChainInv_of_reachable hreach k ev s dir seed pqSalt n rIdx par hk hev
  ⟨hpar_le, hbody e hpar⟩

end Symbolic.Swarm.CREF
