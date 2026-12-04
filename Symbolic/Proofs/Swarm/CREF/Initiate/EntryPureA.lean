/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Initiate.TransferPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostBridgePure -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.Random
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.OooPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PureSessionBounds
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.PrefixReach
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRelPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie

/-!
# `session_initiate` Frame and History Invariants

Proves `b2NsInv` and `b2Frame` preservation across `aliceStart`, `COooAll` updates on Alice's new
session record, and `NoSessionEffect` for `aliceStart` moves that do not log `AliceDone`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.IniSndPure
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet (SessionInfo TRState TREvent)
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Symbolic.Swarm.COMPOSED

theorem b2_quietPost {r : ProtocolSetup} {ms₀ pre post : List Move} {m : Move}
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    XplQuiet.QuietExt (runTraceMoves r (ms₀ ++ pre ++ [m])) (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) :=
  Symbolic.Swarm.CREF.CliPure.b2_quietPost hpost

theorem b2_quietPre {r : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    XplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) :=
  Symbolic.Swarm.CREF.CliPure.b2_quietPre hpre

@[expose] def b2NsInv (n : Nat) (tr : ExecTrace) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState),
    ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
    st.ns.toNat ≤ n

theorem b2NsInv_iff (n : Nat) (tr : ExecTrace) :
    b2NsInv n tr ↔ ∀ (i : Nat) (e : CompTrace.TRStEntry),
      (tr.at? i : Option CompTrace.TRStEntry) = some e → e.st.state.ns.toNat ≤ n :=
  Symbolic.Swarm.CREF.CliPure.b2NsInv_iff n tr

theorem b2NsInv_append {E : Type} [DY.ExecTraceTypes.Has E] {n : Nat} {tr : ExecTrace} {x : E}
    (hx : ∀ e : CompTrace.TRStEntry,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
        Option CompTrace.TRStEntry) = some e → e.st.state.ns.toNat ≤ n)
    (h : b2NsInv n tr) : b2NsInv n (tr.append x) :=
  Symbolic.Swarm.CREF.CliPure.b2NsInv_append hx h

theorem b2NsInv_append_other {E : Type} [DY.ExecTraceTypes.Has E] {n : Nat} {tr : ExecTrace} {x : E}
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none)
    (h : b2NsInv n tr) : b2NsInv n (tr.append x) :=
  Symbolic.Swarm.CREF.CliPure.b2NsInv_append_other hnone h

theorem b2NsInv_quiet {n : Nat} {tr tr' : ExecTrace} (h : XplQuiet.QuietExt tr tr')
    (hI : b2NsInv n tr) : b2NsInv n tr' :=
  Symbolic.Swarm.CREF.CliPure.b2NsInv_quiet h hI

theorem b2_store {n : Nat} (p : Participant) (st : TRState) (hst : st.ns.toNat ≤ n) :
    CompTrace.Preserves (b2NsInv n) (DY.PersistentLocalState.storeLocalState p st) :=
  Symbolic.Swarm.CREF.CliPure.b2_store p st hst

@[expose] def b2BobEv (b : Participant) : TREvent → Prop
  | .SkippedKeyUsed _ _ => False
  | .MessageKey s _ _ _ _ _ _ => s.me = b
  | .SkippedKeyStored s _ _ _ _ _ => s.me = b
  | _ => True

@[expose] def b2Frame (b : Participant) (tr₀ tr : ExecTrace) : Prop :=
  tr₀ ≤ tr ∧ ∀ i, tr₀.length ≤ i →
    (∀ e : CompTrace.TRStEntry, (tr.at? i : Option CompTrace.TRStEntry) = some e →
      e.st.participant = b) ∧
    (∀ e : CompTrace.TREntry, (tr.at? i : Option CompTrace.TREntry) = some e → b2BobEv b e.ev)

theorem b2Frame_refl (b : Participant) (tr : ExecTrace) : b2Frame b tr tr :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_refl b tr

theorem b2Frame_append {E : Type} [DY.ExecTraceTypes.Has E] {b : Participant}
    {tr₀ tr : ExecTrace} {x : E}
    (hst : ∀ e : CompTrace.TRStEntry,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
        Option CompTrace.TRStEntry) = some e → e.st.participant = b)
    (hev : ∀ e : CompTrace.TREntry,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
        Option CompTrace.TREntry) = some e → b2BobEv b e.ev)
    (h : b2Frame b tr₀ tr) : b2Frame b tr₀ (tr.append x) :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_append hst hev h

theorem b2Frame_append_other {E : Type} [DY.ExecTraceTypes.Has E] {b : Participant}
    {tr₀ tr : ExecTrace} {x : E}
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option CompTrace.TREntry) = none)
    (h : b2Frame b tr₀ tr) : b2Frame b tr₀ (tr.append x) :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_append_other h1 h2 h

theorem b2_at?_lt {EntryT : Type} [DY.TraceEntryHas EntryT ExecTrace.Entry] {tr₀ tr : ExecTrace}
    (hle : tr₀ ≤ tr) {j : Nat} (hj : j < tr₀.length) :
    (tr.at? j : Option EntryT) = tr₀.at? j :=
  Symbolic.Swarm.CREF.CliPure.b2_at?_lt hle hj

theorem b2Frame_getLocalState {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    {p : Participant} {i : Nat} {st : TRState}
    (hget : ((DY.PersistentLocalState.getLocalState p i : Traceful TRState).run tr₀).1 = some st) :
    ((DY.PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_getLocalState h hget

theorem b2Frame_isCurrentSnapshot {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    {p : Participant} (hp : p ≠ b) {i : Nat} {st : TRState}
    (hget : ((DY.PersistentLocalState.getLocalState p i : Traceful TRState).run tr₀).1 = some st)
    (hcur : TripleRatchet.isCurrentSnapshot tr₀ i = true) :
    TripleRatchet.isCurrentSnapshot tr i = true :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_isCurrentSnapshot h hp hget hcur

theorem b2Frame_eventLoggedAt {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    {ev : TREvent} {i : Nat} (hl : tr₀.EventLoggedAt ev i) : tr.EventLoggedAt ev i :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_eventLoggedAt h hl

theorem b2Frame_someEventOnTraceB {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    (P : TREvent → Bool) (hP : ∀ ev, b2BobEv b ev → P ev = false)
    (h0 : (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr₀ P = false) :
    (TripleRatchet.anyEventOnTrace TripleRatchet.TREvent) tr P = false :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_someEventOnTraceB h P hP h0

theorem b2Frame_skippedKeyUsedB {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    {k : Nat} (hsu : (!TripleRatchet.skippedKeyUsedB tr₀ k) = true) :
    (!TripleRatchet.skippedKeyUsedB tr k) = true :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_skippedKeyUsedB h hsu

theorem b2Frame_receiverKeyUsedB {b : Participant} {tr₀ tr : ExecTrace} (h : b2Frame b tr₀ tr)
    {p : Participant} (hp : p ≠ b) {st : TRState} {seed : DY.Bytes} {n : UInt32} {rIdx : Nat}
    (hru : (!TripleRatchet.receiverKeyUsedB tr₀ (st.sessionInfo p) seed n rIdx) = true) :
    (!TripleRatchet.receiverKeyUsedB tr (st.sessionInfo p) seed n rIdx) = true :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_receiverKeyUsedB h hp hru

theorem b2Frame_trRecordStateInv {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {Z : TR.PureTRSlots} {g : Ghost} {ms ms' : List Move} {records : Participant → Option HwBytes}
    {b : Participant} (h : b2Frame b (runTraceMoves r ms) (runTraceMoves r ms'))
    (hrec : ∀ q bs, records q = some bs → q ≠ b)
    (hrsi : TR.PureTRRecordStateInv interpretation r S Z g ms records) :
    TR.PureTRRecordStateInv interpretation r S Z g ms' records :=
  Symbolic.Swarm.CREF.CliPure.b2Frame_trRecordStateInv h hrec hrsi

theorem ini_no_accept_in_blk (bundle : HwBytes) (ds : List HwBytes) :
    ∀ e ∈ (MachineEvent.recv bundle :: ds.map MachineEvent.rng), eventKind e ≠ .accept := by
  intro e hmem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with rfl | ⟨_, _, rfl⟩ <;> simp [eventKind]

theorem ini_sentBodies_nil (bundle : HwBytes) (ds : List HwBytes) :
    TR.sentBodies (MachineEvent.recv bundle :: ds.map MachineEvent.rng) = [] := by
  simp only [TR.sentBodies, List.filterMap_cons, List.filterMap_map]
  induction ds <;> simp_all

theorem ini_sendsFit (bundle : HwBytes) (ds : List HwBytes) :
    TR.SendsFit (MachineEvent.recv bundle :: ds.map MachineEvent.rng) := by
  intro m hm
  simp only [List.mem_cons, List.mem_map, reduceCtorEq, false_or] at hm
  rcases hm with ⟨_, _, h⟩
  cases h

theorem ini_prefix_reachable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {acc : List MachineEvent} :
    ∀ g ms, MatchedPrefix interpretation r S who g ms acc →
      ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable reachability :=
  fun _ _ h => matchedPrefix_prefix_reachable h

theorem pqStateOf_of_pureRecordCanonical_Q {Q : HwBytes → Prop} {bs : HwBytes}
    {s : Session HwBytes} (hc : TR.Pure.slots_RecordCanonical_Q Q bs s) :
    pqStateOf bs = s.state.pqRatchetState := by
  obtain ⟨henc_eq, _, _, _, hchains_sc, halice_lt, _, hpq_lt, hsess_lt⟩ := hc
  have hsess_lt' : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 62 := hsess_lt
  have hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63 := by
    intro rc hrc mk hmk; have := (hchains_sc rc hrc).2 mk hmk; omega
  have hrc_len : ∀ rc ∈ s.state.receiverChains,
      (CryptoVerification.E2E.Record.encReceiverChain rc).length < 2 ^ 64 := by
    intro rc hrc
    have h1 := TR.Pure.lenField_encReceiverChain_length_le rc (hchains_sc rc hrc).1 (hchains_sc rc hrc).2
    unfold CryptoVerification.E2E.Record.lenField at h1
    simp only [List.length_append] at h1; omega
  have hrec := recordBytes_sessionToRecordRecPending_eq_encodeRecord s
    (by omega) (by omega) hseeds hrc_len (by omega)
  rw [henc_eq, ← hrec, pqStateOf_recordBytes, sessionToRecordRecPending_pqRatchetState]

theorem ini_ok_spqrOooBounded (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState) :
    SpqrOooBounded (pqStateOf recState) := by
  let g0 : Ghost := ⟨fun _ _ => [], fun _ => []⟩
  let S0 : OpaqueSymbolSemantics := compSemOf interpretation r
  let agr0 := aliceLitAgreement r bundle ds
  let pqr0 := gamma interpretation S0 g0 agr0.2.pqr
  obtain ⟨ourIdentity, theirIdentity, theirRatchetKey, baseKey, rk1, ck0,
    sendingKeyPair, ck1, opkId?, spkId, kyberPreKeyId, remoteRegId,
    hcanon, _⟩ := hV1
  rw [pqStateOf_of_pureRecordCanonical_Q hcanon]
  have hpqr_len : pqr0.length = 32 :=
    (length_gamma_pqxdhKdf interpretation S0 g0 _).2.2
  exact (spqrOooBounded_spqrInitOf_a2b interpretation pqr0 (by omega)).1

theorem ini_ok_cOOO (interpretation : ExternInterpretation) (r : ProtocolSetup)
    {records : Participant → Option HwBytes}
    (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState)
    (hooo : COooAll records) :
    COooAll (fun q => if q = r.alice then some recState else records q) :=
  cOOO_step_update hooo (ini_ok_spqrOooBounded interpretation r bundle ds recState hV1)

@[expose] def LogsAliceDone (tr : ExecTrace) (m : Move) : Prop :=
  (eventIdx isAliceDone tr (m.next tr)).isSome

theorem noSessionEffect_aliceStart_of_not_logsAliceDone {tr : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {bh : PQXDH.BundleHandles} {shown : Nat}
    (hno : ¬LogsAliceDone tr (.aliceStart a b idStateIdx regIdxB bh shown)) :
    NoSessionEffect tr (.aliceStart a b idStateIdx regIdxB bh shown) := by
  rcases XplSteps.xmix_move_aliceStart tr (a := a) (b := b) (i := idStateIdx) (r := regIdxB)
    (h := bh) (shown := shown) with hq | hq
  · exact XplSteps.xpl_noEff_of_quietFrom hq
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (XplSteps.xpl_eventIdx_ne_none hq)
    exact False.elim (hno (by simp [LogsAliceDone, hj]))

theorem ini_invisible_nil :
    ∀ (δ : List Move) (tr : ExecTrace),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | [], _, _ => rfl
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    simp only [runMoves, hv, List.nil_append]
    exact ini_invisible_nil δ (m.next tr) hδ

theorem b2NsInv_aliceStartTrOfOut {n : Nat} {tr : ExecTrace} (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) (h : b2NsInv n tr) :
    b2NsInv n (aliceStartTrOfOut tr a b o) := by
  unfold aliceStartTrOfOut
  refine b2NsInv_append
    (fun _ hp => by rw [CompTrace.proj_inj_eq] at hp; cases hp; simp [aliceStartState]) ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  refine b2NsInv_append_other rfl ?_
  exact b2NsInv_append_other rfl h

theorem b2NsInv_next_aliceStart {n : Nat} {tr : ExecTrace}
    (a b : DY.Participant) (idStateIdx regIdxB : Nat)
    (bh : PQXDH.BundleHandles) (shown : Nat) (h : b2NsInv n tr) :
    b2NsInv n ((Move.aliceStart a b idStateIdx regIdxB bh shown).next tr) := by
  rcases aliceStart_next_cases a b idStateIdx regIdxB bh shown tr with h_id | h_rnd |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_ok⟩
  · rw [h_id]; exact h
  · rw [h_rnd]; exact b2NsInv_append_other rfl h
  · rw [h_ok]; exact b2NsInv_aliceStartTrOfOut a b _ h

theorem b2Frame_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    b2Frame a tr (aliceStartTrOfOut tr a b o) := by
  unfold aliceStartTrOfOut
  refine b2Frame_append
    (fun _ hp => by rw [CompTrace.proj_inj_eq] at hp; cases hp; rfl)
    (fun _ hp => by cases hp) ?_
  refine b2Frame_append_other rfl rfl ?_
  refine b2Frame_append (fun _ hp => by cases hp)
    (fun _ hp => by rw [CompTrace.proj_inj_eq] at hp; cases hp; trivial) ?_
  refine b2Frame_append_other rfl rfl ?_
  refine b2Frame_append_other rfl rfl ?_
  refine b2Frame_append_other rfl rfl ?_
  refine b2Frame_append_other rfl rfl ?_
  refine b2Frame_append_other rfl rfl ?_
  exact b2Frame_append_other rfl rfl (b2Frame_refl a tr)

theorem b2Frame_next_aliceStart (tr : ExecTrace) (a b : DY.Participant)
    (idStateIdx regIdxB : Nat) (bh : PQXDH.BundleHandles) (shown : Nat) :
    b2Frame a tr ((Move.aliceStart a b idStateIdx regIdxB bh shown).next tr) := by
  rcases aliceStart_next_cases a b idStateIdx regIdxB bh shown tr with h_id | h_rnd |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_ok⟩
  · rw [h_id]; exact b2Frame_refl a tr
  · rw [h_rnd]; exact b2Frame_append_other rfl rfl (b2Frame_refl a tr)
  · rw [h_ok]; exact b2Frame_aliceStartTrOfOut tr a b _

theorem b2Frame_pureCRecRel_alice {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {p : Participant} {bs : HwBytes}
    (h : b2Frame r.alice (runTraceMoves r ms) (runTraceMoves r ms')) (hp : p ≠ r.alice)
    (hc : PureCRecRel interpretation r S g ms p bs) :
    PureCRecRel interpretation r S g ms' p bs := by
  rcases hc with hc | ⟨hpa, _⟩
  · refine Or.inl (b2Frame_trRecordStateInv h (fun q _ hq => ?_) hc)
    by_cases hqp : q = p
    · subst hqp; exact hp
    · simp [hqp] at hq
  · exact absurd hpa hp

private def rpkT_bdKey (tr : ExecTrace) (i : Nat) : Option DY.Bytes :=
  match tr.getEventAt PQXDH.PQXDHEvent i with
  | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek | _ => none

private theorem rpkT_bobDoneBaseKeys_append {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace)
    (x : E) : bobDoneBaseKeys (tr.append x) =
      bobDoneBaseKeys tr ++ (rpkT_bdKey (tr.append x) tr.length).toList :=
  _root_.Symbolic.Swarm.CREF.rpkT_bobDoneBaseKeys_append tr x

private theorem rpkT_bobDoneBaseKeys_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (x : E) (hx : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none) :
    bobDoneBaseKeys (tr.append x) = bobDoneBaseKeys tr :=
  _root_.Symbolic.Swarm.CREF.rpkT_bobDoneBaseKeys_append_other tr x hx

private theorem rpkT_bobDoneBaseKeys_append_pq (tr : ExecTrace) (ev : PQXDH.PQXDHEvent) :
    bobDoneBaseKeys (tr.append (TR.EvE ev)) = bobDoneBaseKeys tr ++
      (match ev with | .BobDone _ _ _ _ _ _ _ ek _ _ => [ek] | _ => []) := by
  rw [rpkT_bobDoneBaseKeys_append]; congr 1
  (unfold rpkT_bdKey; simp only [DY.Trace.getEventAt_eq_1]); rw [CompTrace.at?_append_here tr (TR.EvE ev)]; cases ev <;> rfl

theorem bobDoneBaseKeys_aliceStartTrOfOut (tr : ExecTrace) (a b : DY.Participant)
    (o : PQXDH.AliceHandshakeOut) :
    bobDoneBaseKeys (aliceStartTrOfOut tr a b o) = bobDoneBaseKeys tr := by
  unfold aliceStartTrOfOut
  dsimp only
  rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_pq, List.append_nil,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl,
      rpkT_bobDoneBaseKeys_append_other _ _ rfl]

theorem bobDoneBaseKeys_next_aliceStart (tr : ExecTrace) (a b : DY.Participant)
    (idStateIdx regIdxB : Nat) (bh : PQXDH.BundleHandles) (shown : Nat) :
    bobDoneBaseKeys ((Move.aliceStart a b idStateIdx regIdxB bh shown).next tr) =
      bobDoneBaseKeys tr := by
  rcases aliceStart_next_cases a b idStateIdx regIdxB bh shown tr with h_id | h_rnd |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_ok⟩
  · rw [h_id]
  · rw [h_rnd]; exact rpkT_bobDoneBaseKeys_append_other _ _ rfl
  · rw [h_ok]; exact bobDoneBaseKeys_aliceStartTrOfOut tr a b _

theorem traceStatesP_aliceStartTrOfOut {P : TripleRatchet.TRState → Prop}
    {tr : ExecTrace} (a b : DY.Participant) (o : PQXDH.AliceHandshakeOut)
    (h_new : P (aliceStartState tr b o))
    (htr : TR.RecvHistStep2.TraceStatesP P tr) :
    TR.RecvHistStep2.TraceStatesP P (aliceStartTrOfOut tr a b o) := by
  unfold aliceStartTrOfOut
  dsimp only
  refine TR.RecvHistStep2.traceStatesP_append ?_ ?_
  · intro e he
    rw [CompTrace.proj_inj_eq] at he
    injection he with he
    subst he
    exact h_new
  · refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    refine TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) ?_
    exact TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) htr

theorem availableStates_aliceStartTrOfOut_forall {P : TripleRatchet.TRState → Prop}
    {r : ProtocolSetup} {tr : ExecTrace} (a b : DY.Participant) (o : PQXDH.AliceHandshakeOut)
    (h_new : P (aliceStartState tr b o))
    (htr : TR.RecvHistStep2.TraceStatesP P tr) :
    ∀ st ∈ availableStates r (aliceStartTrOfOut tr a b o), P st :=
    TR.RecvHistStep2.forall_availableStates_of_traceStatesP r
      (traceStatesP_aliceStartTrOfOut a b o h_new htr)

end Symbolic.Swarm.CREF.CliPure.IniPure
