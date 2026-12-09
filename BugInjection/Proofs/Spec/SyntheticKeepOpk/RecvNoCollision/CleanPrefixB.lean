/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefixA
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Clean-Prefix Trace Invariants (`CleanPrefixB.lean`)

1. Generic `preserves_party_step` engine covering all 6 party `Step` actions.
2. `PkiUnchanged` on `t4Opk` (threshold `26`), `NoNewPartyState`, `HSSidBound`,
   `SessionAliceDone`, and `ActiveAliceSt`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB

open scoped DY.Libsignal.Composed
open DY (Bytes Participant Traceful ExecTrace ExecTraceTypes)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState KeyKind AliceHandshakeOut)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo isCurrentSnapshot)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost Step runSteps pendingPreKey randTerm)
open Symbolic.Swarm.COMPOSED.CompTrace
  (Preserves TRStEntry RndE NetE TRStE PQStE PQEvE CEvE TREvE at?_append_cases proj_inj_eq)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState bks_lt_length_of_at? bks_getEventAt_of_le
   isCurrentSnapshot_false_of_later aliceStartState aliceStartTrOfOut
   length_aliceStartTrOfOut getEventAt_pq_aliceStartTrOfOut)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (storeLocalState_tr_snd_eq logEvent_snd_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encSt StT registerIdentityTr genSignedPrekeyTr genPQPrekeyTr genOneTimePrekeyTr)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (t4Opk t1_length t2_length t3_length t4_length t4Opk_length ikA ikB spkB pqskB opkB)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (t4_entry_facts encTrGen append_len)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixA (StateBytesAgree)

public abbrev PQStEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState)
public abbrev PQEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent
public abbrev CEvEntry := DY.ProtocolEvent.ExecEntryT ComposedEvent

public theorem at?_of_le_lt {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr tr' hle)
  simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]; rw [← DY.Trace.at_le tr tr' i hi hle]

private theorem peel_non {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    {tr0 : ExecTrace} {e : E} {j : Nat} {v : F}
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option F) = none)
    (h : ((tr0.append e).at? j : Option F) = some v) : (tr0.at? j : Option F) = some v := by
  rcases at?_append_cases h with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h0
  · rw [hnone] at hp; cases hp

private theorem runSteps_network_preserves {Inv : ExecTrace → Prop}
    (hnet_step : ∀ m tr, Inv tr → Inv (tr.append (NetE m))) :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → Inv tr → Inv (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨m, rfl⟩ := hnet s List.mem_cons_self
    exact runSteps_network_preserves hnet_step pre
      (fun x hx => hnet x (List.mem_cons_of_mem _ hx))
      (by rw [next_network]; exact hnet_step m tr h)

/-! ## 1. Generic Party-Step `Preserves` Engine -/

local macro "preserves_step_tac" pg:ident ps:ident pst:ident pgk:ident plk:ident pe:ident psk:ident plm:ident plpq:ident plc:ident pltr:ident : tactic => `(tactic| repeat (first
  | with_reducible apply Preserves.bind | with_reducible apply Preserves.pure
  | with_reducible apply Preserves.failure | with_reducible apply $pg | with_reducible apply $ps
  | (apply $pst; rfl) | with_reducible apply Preserves.getLocalState_tr
  | with_reducible apply $pgk | with_reducible apply $plk | with_reducible apply Preserves.receiveMessage
  | with_reducible apply Preserves.getEntry | with_reducible apply Preserves.receiveSignalMsg
  | with_reducible apply Preserves.verifyMacAndDecrypt | with_reducible apply $pe | with_reducible apply $psk
  | with_reducible apply Preserves.guardP | with_reducible apply Preserves.guardTrace
  | with_reducible apply Preserves.requireTracePredicate | with_reducible apply Preserves.traceLength
  | (apply $plm; rfl) | (apply $plpq; intros; rintro ⟨⟩) | (apply $plc; rfl)
  | with_reducible apply $pltr | split | with_reducible intro))

private theorem preserves_party_step {Inv : ExecTrace → Prop} {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (h0 : Inv tr)
    (hgen : ∀ n t, Inv t → Inv (t.append (RndE n)))
    (hsend : ∀ m t, Inv t → Inv (t.append (NetE m)))
    (hstoreTR : ∀ p (st : TRState) t, s.party? = some p → Inv t → Inv (t.append (TRStE p st)))
    (hlogPQ : ∀ (ev0 : PQXDHEvent) t, (∀ p pk vk c, ev0 ≠ PQXDHEvent.IdentityRegistered p pk vk c) → Inv t → Inv (t.append (PQEvE ev0)))
    (hlogC : ∀ p (st : TRState) d t, s.party? = some p → Inv t → Inv (t.append (CEvE (.HandshakeSession (st.sessionInfo p) d))))
    (hlogTR : ∀ (ev0 : TREvent) t, Inv t → Inv (t.append (TREvE ev0))) :
    Inv (s.next tr) := by
  have pgen : ∀ n, Preserves Inv (DY.Random.genRand n : Traceful Bytes) :=
    fun n t h => (Runs.genRand t n).2.symm ▸ hgen n t h
  have psend : ∀ m, Preserves Inv (DY.Network.sendMessage m) :=
    fun m t h => (Runs.sendMessage t m).2.symm ▸ hsend m t h
  have pstoreTR : ∀ p (st : TRState), s.party? = some p → Preserves Inv (DY.PersistentLocalState.storeLocalState p st) :=
    fun p st hp t h => by rw [storeLocalState_tr_snd_eq]; exact hstoreTR p st t hp h
  have plogPQ : ∀ (ev0 : PQXDHEvent), (∀ p pk vk c, ev0 ≠ PQXDHEvent.IdentityRegistered p pk vk c) → Preserves Inv (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 hnr t h => (Runs.logEvent t ev0).2.symm ▸ hlogPQ ev0 t hnr h
  have plogC : ∀ p (st : TRState) d, s.party? = some p → Preserves Inv (DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo p) d)) :=
    fun p st d hp t h => by rw [logEvent_snd_eq]; exact hlogC p st d t hp h
  have plogTR : ∀ ev0 : TREvent, Preserves Inv (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 t h => by rw [logEvent_snd_eq]; exact hlogTR ev0 t h
  have pgetK : ∀ p idx kind, Preserves Inv (DY.Libsignal.PQXDH.getKey p idx kind) :=
    fun p idx _ => Preserves.bind (Preserves.getLocalState_pq p idx) fun _ => Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  have plook : ∀ p idx, Preserves Inv (DY.Libsignal.PQXDH.lookupIdentity p idx) := fun p idx => by
    unfold DY.Libsignal.PQXDH.lookupIdentity; refine Preserves.bind (Preserves.getEntry idx) fun _ => ?_
    split; exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _; exact Preserves.failure
  have pdhr : ∀ st pk, Preserves Inv (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := fun st pk => by
    rw [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (pgen 32) fun _ => Preserves.pure _
  have pens : ∀ st pk, Preserves Inv (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := fun st pk => by
    rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; split
    · exact Preserves.pure _
    · exact Preserves.bind (pdhr st pk) fun _ => Preserves.pure _
    · exact Preserves.failure
  have pskip : ∀ s0 pk rIdx src ck n k, Preserves Inv (DY.Libsignal.TripleRatchet.logSkippedKeys s0 pk rIdx src ck n k) := fun s0 pk rIdx src ck n k => by
    induction k generalizing ck n with
    | zero => exact Preserves.pure _
    | succ k ih => exact Preserves.bind (plogTR _) fun _ => ih _ _
  have plmk : ∀ me s0 dir seed pqSalt n r par (st : TRState), s.party? = some me →
      Preserves Inv (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s0 dir seed pqSalt n r par st) :=
    fun me _ _ _ _ _ _ _ st hp => Preserves.bind (plogTR _) fun _ => pstoreTR me st hp
  have run_step : ∀ {α : Type} {f : Traceful α}, Preserves Inv f → Inv (f.run tr).2 := fun hf => hf tr h0
  cases s with
  | aliceStart a b idIdx regB bh =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.Composed.aliceStart a b idIdx regB bh) (by
      unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | bobStart b a kh regA mh pqIdx spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqr) (by
      rw [DY.Libsignal.Composed.bobStart_eq_inline]; unfold DY.Libsignal.PQXDH.bobHandshake
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageEncrypt me stateIdx cl pq =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) (by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageEncryptAbort me stateIdx =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) (by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageDecrypt me stateIdx mIdx pq spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx mIdx pq spqr) (by
      rw [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageDecryptSkipped me stateIdx mIdx sk pq spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx mIdx sk pq spqr) (by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | _ => simp [Step.cls] at hcls

/-! ## 2. `PkiUnchanged` on `t4Opk` (Threshold `26`) -/

@[expose] public def PkiUnchanged (tr : ExecTrace) : Prop :=
  t4Opk ≤ tr ∧
  (∀ i p kst, 26 ≤ i → (tr.at? i : Option PQStEntry) ≠ some ⟨⟨p, kst⟩⟩) ∧
  (∀ i p pk vk c, 26 ≤ i → (tr.at? i : Option PQEvEntry) ≠ some ⟨.IdentityRegistered p pk vk c⟩)

public theorem pkiUnchanged_t4Opk : PkiUnchanged t4Opk :=
  ⟨DY.Trace.le_refl t4Opk,
   fun i _ _ hi hat => by
     have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQStEntry) t4Opk i
     rw [hat, t4Opk_length] at hlt; simp at hlt; omega,
   fun i _ _ _ _ hi hat => by
     have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQEvEntry) t4Opk i
     rw [hat, t4Opk_length] at hlt; simp at hlt; omega⟩

private theorem pkiUnchanged_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : PkiUnchanged tr) (e : E)
    (hnoneSt : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntry) = none)
    (hnoneEv : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntry) = none) :
    PkiUnchanged (tr.append e) :=
  ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le tr e),
   fun i p kst hi hat => h.2.1 i p kst hi (peel_non hnoneSt hat),
   fun i p pk vk c hi hat => h.2.2 i p pk vk c hi (peel_non hnoneEv hat)⟩

public theorem pkiUnchanged_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → PkiUnchanged tr → PkiUnchanged (runSteps pre tr) :=
  runSteps_network_preserves fun m _ h => pkiUnchanged_append_non h (NetE m) rfl rfl

public theorem pkiUnchanged_step_party {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (hpki : PkiUnchanged tr) : PkiUnchanged (s.next tr) :=
  preserves_party_step hcls hpki
    (fun n _ h => pkiUnchanged_append_non h (RndE n) rfl rfl)
    (fun m _ h => pkiUnchanged_append_non h (NetE m) rfl rfl)
    (fun p st _ _ h => pkiUnchanged_append_non h (TRStE p st) rfl rfl)
    (fun ev0 _ hnr h => ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le _ _),
      fun i p kst hi hat => h.2.1 i p kst hi (peel_non rfl hat),
      fun i p pk vk c hi hat => by
        rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
        · exact h.2.2 i p pk vk c hi hat0
        · simp only [PQEvE, proj_inj_eq, Option.some.injEq] at hproj
          injection hproj with hev; exact hnr p pk vk c hev⟩)
    (fun p st d _ _ h => pkiUnchanged_append_non h (CEvE (.HandshakeSession (st.sessionInfo p) d)) rfl rfl)
    (fun ev0 _ h => pkiUnchanged_append_non h (TREvE ev0) rfl rfl)

public theorem pki_pin_st {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {kst : PQXDHState}
    (hat : (tr.at? i : Option PQStEntry) = some ⟨⟨p, kst⟩⟩) :
    (p = "alice" ∧ kst = { kind := .identity, sk := ikA }) ∨
    (p = "bob" ∧ kst = { kind := .identity, sk := ikB }) ∨
    (p = "bob" ∧ kst = { kind := .signedPrekey, sk := spkB }) ∨
    (p = "bob" ∧ kst = { kind := .pqPrekey, sk := pqskB }) ∨
    (p = "bob" ∧ kst = { kind := .oneTimePrekey, sk := opkB }) := by
  by_cases hlt : i < 26
  · rw [at?_of_le_lt hpki.1 (by rwa [t4Opk_length])] at hat
    obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
    dsimp only [t4Opk, genOneTimePrekeyTr] at hat; replace hat := peel_non rfl hat
    rcases at?_append_cases hat with ⟨_, hat4⟩ | ⟨_, hprojOpk⟩
    · replace hat4 := peel_non rfl (peel_non rfl hat4); rw [ht4] at hat4
      dsimp only [genPQPrekeyTr] at hat4; replace hat4 := peel_non rfl (peel_non rfl hat4)
      rcases at?_append_cases hat4 with ⟨_, hat3⟩ | ⟨_, hproj4⟩
      · iterate 3 replace hat3 := peel_non rfl hat3
        rw [ht3] at hat3; dsimp only [genSignedPrekeyTr] at hat3; iterate 2 replace hat3 := peel_non rfl hat3
        rcases at?_append_cases hat3 with ⟨_, hat2⟩ | ⟨_, hproj3⟩
        · iterate 3 replace hat2 := peel_non rfl hat2
          rw [ht2] at hat2; dsimp only [registerIdentityTr] at hat2
          rcases at?_append_cases hat2 with ⟨_, hat2'⟩ | ⟨_, hproj2⟩
          · iterate 4 replace hat2' := peel_non rfl hat2'
            rw [ht1] at hat2'; dsimp only [registerIdentityTr] at hat2'
            rcases at?_append_cases hat2' with ⟨_, hat1'⟩ | ⟨_, hproj1⟩
            · iterate 4 replace hat1' := peel_non rfl hat1'
              have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQStEntry) (DY.Trace.nil : ExecTrace) i
              rw [hat1', DY.Trace.length_eq_1] at hlt; simp at hlt
            · rw [DY.Trace.length_eq_1] at hproj1; cases hproj1; exact Or.inl ⟨rfl, rfl⟩
          · rw [t1_length] at hproj2; cases hproj2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rw [t2_length] at hproj3; cases hproj3; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [t3_length] at hproj4; cases hproj4; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · rw [t4_length] at hprojOpk; cases hprojOpk; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact False.elim (hpki.2.1 i p kst (by omega) hat)

public theorem pki_pin_reg {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {pk vk : Bytes} {c : Bool}
    (hat : (tr.at? i : Option PQEvEntry) = some ⟨.IdentityRegistered p pk vk c⟩) :
    (p = "alice" ∧ pk = dhPk ikA ∧ vk = DY.Signature.vk ikA) ∨
    (p = "bob" ∧ pk = dhPk ikB ∧ vk = DY.Signature.vk ikB) := by
  by_cases hlt : i < 26
  · rw [at?_of_le_lt hpki.1 (by rwa [t4Opk_length])] at hat
    obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
    dsimp only [t4Opk, genOneTimePrekeyTr] at hat; iterate 2 replace hat := peel_non rfl hat
    rcases at?_append_cases hat with ⟨_, hat4⟩ | ⟨_, hprojOpk⟩
    · replace hat4 := peel_non rfl hat4; rw [ht4] at hat4; dsimp only [genPQPrekeyTr] at hat4
      iterate 3 replace hat4 := peel_non rfl hat4
      rcases at?_append_cases hat4 with ⟨_, hat3⟩ | ⟨_, hproj4⟩
      · iterate 2 replace hat3 := peel_non rfl hat3
        rw [ht3] at hat3; dsimp only [genSignedPrekeyTr] at hat3; iterate 3 replace hat3 := peel_non rfl hat3
        rcases at?_append_cases hat3 with ⟨_, hat2⟩ | ⟨_, hproj3⟩
        · iterate 2 replace hat2 := peel_non rfl hat2
          rw [ht2] at hat2; dsimp only [registerIdentityTr] at hat2; iterate 3 replace hat2 := peel_non rfl hat2
          rcases at?_append_cases hat2 with ⟨_, hat1⟩ | ⟨_, hproj2⟩
          · replace hat1 := peel_non rfl hat1; rw [ht1] at hat1; dsimp only [registerIdentityTr] at hat1
            iterate 3 replace hat1 := peel_non rfl hat1
            rcases at?_append_cases hat1 with ⟨_, hat0⟩ | ⟨_, hproj1⟩
            · replace hat0 := peel_non rfl hat0
              have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQEvEntry) (DY.Trace.nil : ExecTrace) i
              rw [hat0, DY.Trace.length_eq_1] at hlt; simp at hlt
            · rw [DY.Trace.length_eq_1] at hproj1; cases hproj1; exact Or.inl ⟨rfl, rfl, rfl⟩
          · rw [t1_length] at hproj2; cases hproj2; exact Or.inr ⟨rfl, rfl, rfl⟩
        · cases hproj3
      · cases hproj4
    · cases hprojOpk
  · exact False.elim (hpki.2.2 i p pk vk c (by omega) hat)

/-! ## 3. `NoNewPartyState`, `HSSidBound`, `SessionAliceDone`, and `ActiveAliceSt` -/

@[expose] public def NoNewPartyState (party : Participant) (tr₀ tr : ExecTrace) : Prop :=
  tr₀ ≤ tr ∧ ∀ j st, tr₀.length ≤ j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨party, st⟩⟩

private theorem noNewPartyState_refl (party : Participant) (tr : ExecTrace) : NoNewPartyState party tr tr :=
  ⟨DY.Trace.le_refl tr, fun _ _ hj hat => absurd (bks_lt_length_of_at? hat) (by omega)⟩

private theorem noNewPartyState_append_other {E : Type} [ExecTraceTypes.Has E]
    {party : Participant} {tr₀ tr : ExecTrace} (h : NoNewPartyState party tr₀ tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none) :
    NoNewPartyState party tr₀ (tr.append e) :=
  ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le tr e), fun j st hj hat => h.2 j st hj (peel_non hnone hat)⟩

public theorem noNewPartyState_runSteps_network {party : Participant} :
    ∀ (pre : List Step) (tr : ExecTrace),
      (∀ x ∈ pre, ∃ msg, x = .network msg) → NoNewPartyState party tr (runSteps pre tr) :=
  fun pre tr hnet =>
    runSteps_network_preserves (Inv := NoNewPartyState party tr)
      (fun m _ h => noNewPartyState_append_other h (NetE m) rfl) pre hnet (noNewPartyState_refl party tr)

public theorem noNewPartyState_step_other {party : Participant} {s : Step} (tr : ExecTrace)
    (hcls : s.cls = .party) (hne : s.party? ≠ some party) :
    NoNewPartyState party tr (s.next tr) :=
  preserves_party_step hcls (noNewPartyState_refl party tr)
    (fun n _ h => noNewPartyState_append_other h (RndE n) rfl)
    (fun m _ h => noNewPartyState_append_other h (NetE m) rfl)
    (fun p st _ hp h => ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le _ _), fun j st' hj hat => by
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · exact h.2 j st' hj hat0
      · simp only [TRStE, proj_inj_eq, Option.some.injEq] at hproj
        injection hproj with h1; injection h1 with hp_eq _; exact hne (hp_eq ▸ hp)⟩)
    (fun ev0 _ _ h => noNewPartyState_append_other h (PQEvE ev0) rfl)
    (fun p st d _ _ h => noNewPartyState_append_other h (CEvE (.HandshakeSession (st.sessionInfo p) d)) rfl)
    (fun ev0 _ h => noNewPartyState_append_other h (TREvE ev0) rfl)

@[expose] public def HSSidBound (tr : ExecTrace) : Prop :=
  ∀ i s d, tr.getEventAt ComposedEvent i = some (.HandshakeSession s d) →
    s.me ≠ "alice" ∨ ∃ ts rk, ts < tr.length ∧ s.sid = DY.Concat.concat (dhPk (rnd ts 32)) rk

public theorem hsSidBound_t4Opk : HSSidBound t4Opk := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : (t4Opk.at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · exfalso
    dsimp only [t4Opk, genOneTimePrekeyTr] at hat; iterate 4 replace hat := peel_non rfl hat
    rw [ht4] at hat; dsimp only [genPQPrekeyTr] at hat; iterate 6 replace hat := peel_non rfl hat
    rw [ht3] at hat; dsimp only [genSignedPrekeyTr] at hat; iterate 6 replace hat := peel_non rfl hat
    rw [ht2] at hat; dsimp only [registerIdentityTr] at hat; iterate 5 replace hat := peel_non rfl hat
    rw [ht1] at hat; dsimp only [registerIdentityTr] at hat; iterate 5 replace hat := peel_non rfl hat
    have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := CEvEntry) (DY.Trace.nil : ExecTrace) i
    rw [hat, DY.Trace.length_eq_1] at hlt; simp at hlt

private theorem hsSidBound_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : HSSidBound tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option CEvEntry) = none) :
    HSSidBound (tr.append e) := by
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : ((tr.append e).at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; injection hget with hev
    rcases h i s d (by simp [DY.Trace.getEventAt_eq_1, peel_non hnone hat, hev]) with hme | ⟨ts, rk, hts, hsid⟩
    · exact Or.inl hme
    · exact Or.inr ⟨ts, rk, by rw [append_len]; omega, hsid⟩

public theorem hsSidBound_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → HSSidBound tr → HSSidBound (runSteps pre tr) :=
  runSteps_network_preserves fun m _ h => hsSidBound_append_non h (NetE m) rfl

public theorem hsSidBound_aliceStartTrOfOut {tr : ExecTrace} {b : Participant} {o : AliceHandshakeOut}
    (h0 : HSSidBound tr) : HSSidBound (aliceStartTrOfOut tr "alice" b o) := by
  unfold aliceStartTrOfOut; dsimp only; refine hsSidBound_append_non ?_ _ rfl
  let tr7 := (((((((tr.append (Symbolic.Swarm.CREF.TR.RndE 32)).append
    (Symbolic.Swarm.CREF.TR.RndE 32)).append (Symbolic.Swarm.CREF.TR.RndE 32)).append
    (Symbolic.Swarm.CREF.TR.NetE o.ek)).append (Symbolic.Swarm.CREF.TR.NetE o.ct)).append
    (Symbolic.Swarm.CREF.TR.EvE (.AliceDone "alice" b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (DY.ProtocolEvent.ExecEntryT.mk (TREvent.InitSession "alice" b (dhPk (randTerm (tr.length + 2) 32)) o.spk)))
  have h7 : HSSidBound tr7 :=
    hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
      (hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
        (hsSidBound_append_non h0 _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl
  intro i s d hget; simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : ((tr7.append (DY.ProtocolEvent.ExecEntryT.mk
      (ComposedEvent.HandshakeSession ((aliceStartState tr b o).sessionInfo "alice") (tr.length + 5)))).at? i : Option CEvEntry) with _ | ev0
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; injection hget with hev
    rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
    · rcases h7 i s d (by simp [DY.Trace.getEventAt_eq_1, hat0, hev]) with hme | ⟨ts, rk, hts, hsid⟩
      · exact Or.inl hme
      · dsimp only [tr7] at hts; simp only [append_len] at hts ⊢; exact Or.inr ⟨ts, rk, by omega, hsid⟩
    · simp only [proj_inj_eq, Option.some.injEq] at hproj; subst hproj; injection hev with hs_eq _; subst hs_eq
      exact Or.inr ⟨tr.length + 2, o.keys.rk, by simp only [append_len]; omega, rfl⟩

public theorem hsSidBound_encTrGen {tr : ExecTrace} {me : Participant} {stH cl : Nat}
    {st : TRState} {pq : Bytes} (h0 : HSSidBound tr) :
    HSSidBound (encTrGen tr me stH cl st pq) := by
  unfold encTrGen; dsimp only
  exact hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
    (hsSidBound_append_non (hsSidBound_append_non (hsSidBound_append_non
      (hsSidBound_append_non h0 _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl

public theorem hsSidBound_step_other {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (hne : s.party? ≠ some "alice") (h0 : HSSidBound tr) :
    HSSidBound (s.next tr) :=
  preserves_party_step hcls h0
    (fun n _ h => hsSidBound_append_non h (RndE n) rfl)
    (fun m _ h => hsSidBound_append_non h (NetE m) rfl)
    (fun p st _ _ h => hsSidBound_append_non h (TRStE p st) rfl)
    (fun ev0 _ _ h => hsSidBound_append_non h (PQEvE ev0) rfl)
    (fun p st d t hp h => fun i s' d' hget => by
      simp only [DY.Trace.getEventAt_eq_1] at hget
      rcases hat : ((t.append (CEvE (.HandshakeSession (st.sessionInfo p) d))).at? i : Option CEvEntry) with _ | ev0
      · rw [hat] at hget; cases hget
      · rw [hat] at hget; injection hget with hev
        rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
        · rcases h i s' d' (by simp [DY.Trace.getEventAt_eq_1, hat0, hev]) with hme | ⟨ts, rk, hts, hsid⟩
          · exact Or.inl hme
          · exact Or.inr ⟨ts, rk, by rw [append_len]; omega, hsid⟩
        · simp only [CEvE, proj_inj_eq, Option.some.injEq] at hproj
          subst hproj; injection hev with hs_eq _; subst hs_eq
          exact Or.inl (fun hm => hne (by rw [hp]; exact congrArg some hm))
    )
    (fun ev0 _ h => hsSidBound_append_non h (TREvE ev0) rfl)

@[expose] public def SessionAliceDone (s0 : SessionInfo) (ek0 ct0 : Bytes) (tr : ExecTrace) : Prop :=
  ∀ i d, tr.getEventAt ComposedEvent i = some (.HandshakeSession s0 d) →
    d < tr.length ∧
    ∃ a b ik1 ik2 spk pq opk keys,
      tr.getEventAt PQXDHEvent d = some (.AliceDone a b ik1 ik2 spk pq opk ek0 ct0 keys)

private theorem sessionAliceDone_runSteps_network {s0 : SessionInfo} {ek0 ct0 : Bytes} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      SessionAliceDone s0 ek0 ct0 tr → SessionAliceDone s0 ek0 ct0 (runSteps pre tr) :=
  runSteps_network_preserves fun m tr h i d hget => by
    simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : ((tr.append (NetE m)).at? i : Option CEvEntry) with _ | ev0
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hev
      obtain ⟨hd_lt, a, b, ik1, ik2, spk, pq, opk, keys, hpq⟩ :=
        h i d (by simp [DY.Trace.getEventAt_eq_1, peel_non rfl hat, hev])
      exact ⟨by rw [append_len]; omega, a, b, ik1, ik2, spk, pq, opk, keys,
        by rwa [bks_getEventAt_of_le PQXDHEvent (DY.Trace.append_le tr (NetE m)) hd_lt]⟩

public theorem sessionAliceDone_aliceStartTrOfOut {tr : ExecTrace} {b : Participant}
    {o : AliceHandshakeOut} (hSid : HSSidBound tr) :
    SessionAliceDone ((aliceStartState tr b o).sessionInfo "alice") o.ek o.ct
      (aliceStartTrOfOut tr "alice" b o) := by
  let s0 := (aliceStartState tr b o).sessionInfo "alice"
  let tr' := aliceStartTrOfOut tr "alice" b o
  have hle : tr ≤ tr' := by
    dsimp only [tr', aliceStartTrOfOut]
    iterate 8 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.append_le _ _
  have hlen := length_aliceStartTrOfOut tr "alice" b o
  have hpq5 := (getEventAt_pq_aliceStartTrOfOut tr "alice" b o).2.2.2.2.2.1
  intro i d hget
  by_cases hlt : i < tr.length
  · exfalso; rw [bks_getEventAt_of_le ComposedEvent hle hlt] at hget
    rcases hSid i s0 d hget with hme | ⟨ts, rk, hts, hsid⟩
    · exact hme rfl
    · have hdhs := congrArg DY.Concat.Concat.SubF.lhs (DY.BytesView.pack_inj.mp
        (show (({ lhs := dhPk (rnd (tr.length + 2) 32), rhs := o.keys.rk } : DY.Concat.Concat.SubF Bytes).pack) =
              (({ lhs := dhPk (rnd ts 32), rhs := rk } : DY.Concat.Concat.SubF Bytes).pack) from hsid))
      have hsk := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp
        (show (({ sk := rnd (tr.length + 2) 32 } : DY.DiffieHellman.DhPk.SubF Bytes).pack) =
              (({ sk := rnd ts 32 } : DY.DiffieHellman.DhPk.SubF Bytes).pack) from hdhs))
      have hts_eq := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp
        (show (({ timestamp := tr.length + 2, size := 32 } : DY.Random.Random Bytes).pack) =
              (({ timestamp := ts, size := 32 } : DY.Random.Random Bytes).pack) from hsk))
      dsimp only at hts_eq; omega
  · simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : (tr'.at? i : Option CEvEntry) with _ | ev0
    · rw [hat] at hget; cases hget
    · rw [hat] at hget; injection hget with hev
      dsimp only [tr', aliceStartTrOfOut] at hat
      rcases at?_append_cases hat with ⟨_, hat8⟩ | ⟨_, hp8⟩
      · rcases at?_append_cases hat8 with ⟨_, hat7⟩ | ⟨_, hp7⟩
        · exfalso; iterate 7 replace hat7 := peel_non rfl hat7
          exact hlt (bks_lt_length_of_at? hat7)
        · simp only [proj_inj_eq, Option.some.injEq] at hp7; subst hp7; injection hev with _ hd_eq; subst hd_eq
          exact ⟨by rw [hlen]; omega, "alice", b, o.ikA, o.ikB, o.spk, o.pqpk, o.opk, o.keys, hpq5⟩
      · cases hp8

public theorem pendingPreKey_eq_of_sessionAliceDone {stP : TRState} {ek0 ct0 : Bytes}
    {tr : ExecTrace} {stateIdx : Nat} {ek ct : Bytes}
    (hat_st : (tr.at? stateIdx : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩)
    (hsad : SessionAliceDone (stP.sessionInfo "alice") ek0 ct0 tr)
    (hpend : pendingPreKey tr stateIdx = some (ek, ct)) : ek = ek0 ∧ ct = ct0 := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hpend
  rw [hat_st] at hpend; dsimp only [Option.map] at hpend
  split at hpend
  · cases hpend
  · obtain ⟨ev_pq, hmem, hev_pq⟩ := List.exists_of_findSome?_eq_some hpend
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hmem
    rcases hce : tr.getEventAt ComposedEvent i with _ | ⟨s, d⟩
    · rw [hce] at hi; cases hi
    · rw [hce] at hi; dsimp only at hi; split at hi
      · next hs_eq =>
        subst hs_eq; obtain ⟨_, _, _, _, _, _, _, _, _, hpq⟩ := hsad i d hce
        rw [hpq] at hi; injection hi with hi_eq; subst hi_eq
        simp only [Option.some.injEq, Prod.mk.injEq] at hev_pq; exact ⟨hev_pq.1.symm, hev_pq.2.symm⟩
      · cases hi

@[expose] public def ActiveAliceSt (interp : CryptoProofLib.Refinement.ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g g' : Ghost)
    (ek0 ct0 : Bytes) (stClean : TRState) (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
  ∃ idxP stP,
    (tr.at? idxP : Option TRStEntry) = some ⟨⟨"alice", stP⟩⟩ ∧
    (∀ j st, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"alice", st⟩⟩) ∧
    StateBytesAgree interp S g g' stP stClean ∧
    SessionAliceDone (stP.sessionInfo "alice") ek0 ct0 tr

public theorem activeAliceSt_pin_state {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {tr : ExecTrace} {stateIdx : Nat} {st : TRState}
    (hinv : ActiveAliceSt interp S g g' ek0 ct0 stClean tr)
    (hst : ((DY.PersistentLocalState.getLocalState "alice" stateIdx : Traceful TRState).run tr).1 = some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st.initiator = true ∧ StateBytesAgree interp S g g' st stClean ∧
    SessionAliceDone (st.sessionInfo "alice") ek0 ct0 tr := by
  have hat := bks_stored_of_getLocalState hst
  obtain ⟨hrole, idxP, stP, hatP, hmaxP, hagree, hsad⟩ := hinv
  have hle : stateIdx ≤ idxP := by by_contra hgt; exact hmaxP stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxP
  · rw [isCurrentSnapshot_false_of_later hat hatP hlt (by rw [hrole _ _ hatP, hrole _ _ hat])] at hcur; cases hcur
  · have hidx : stateIdx = idxP := by omega
    subst hidx; rw [hatP] at hat; cases hat; exact ⟨hrole _ _ hatP, hagree, hsad⟩

public theorem activeAliceSt_init {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {tr tr' : ExecTrace}
    (hrole_prev : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (hle : tr ≤ tr') {idxP' : Nat} {stP' : TRState}
    (hge : tr.length ≤ idxP')
    (hat' : (tr'.at? idxP' : Option TRStEntry) = some ⟨⟨"alice", stP'⟩⟩)
    (huniq : ∀ j st, tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → j = idxP' ∧ st = stP')
    (hinit' : stP'.initiator = true)
    (hagree' : StateBytesAgree interp S g g' stP' stClean)
    (hsad' : SessionAliceDone (stP'.sessionInfo "alice") ek0 ct0 tr') :
    ActiveAliceSt interp S g g' ek0 ct0 stClean tr' :=
  ⟨fun i st hat => by
     by_cases hlt : i < tr.length
     · rw [at?_of_le_lt hle hlt] at hat; exact hrole_prev i st hat
     · obtain ⟨_, rfl⟩ := huniq i st (Nat.le_of_not_lt hlt) hat; exact hinit',
   idxP', stP', hat', fun j st hj hat => by obtain ⟨hj_eq, _⟩ := huniq j st (by omega) hat; omega,
   hagree', hsad'⟩

public theorem activeAliceSt_runSteps_network {interp : CryptoProofLib.Refinement.ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {ek0 ct0 : Bytes} {stClean : TRState} {pre : List Step} {tr : ExecTrace}
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (h0 : ActiveAliceSt interp S g g' ek0 ct0 stClean tr) :
    ActiveAliceSt interp S g g' ek0 ct0 stClean (runSteps pre tr) := by
  obtain ⟨hrole, idxP, stP, hatP, hmaxP, hagree, hsad⟩ := h0
  have hnn := noNewPartyState_runSteps_network (party := "alice") pre tr hnet
  have hltP : idxP < tr.length := bks_lt_length_of_at? hatP
  refine ⟨fun i st hat => by
      by_cases hlt : i < tr.length
      · rw [at?_of_le_lt hnn.1 hlt] at hat; exact hrole i st hat
      · exact False.elim (hnn.2 i st (Nat.le_of_not_lt hlt) hat),
    idxP, stP, by rwa [at?_of_le_lt hnn.1 hltP],
    fun j st hj hat => by
      by_cases hlt : j < tr.length
      · rw [at?_of_le_lt hnn.1 hlt] at hat; exact hmaxP j st hj hat
      · exact hnn.2 j st (Nat.le_of_not_lt hlt) hat,
    hagree, sessionAliceDone_runSteps_network pre hnet hsad⟩

public theorem aliceAllInit_encTrGen {tr : ExecTrace} {stH cl : Nat} {stA : TRState} {pq : Bytes}
    (hrole : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (hinit : stA.initiator = true) :
    ∀ i st, ((encTrGen tr "alice" stH cl stA pq).at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ →
      st.initiator = true := by
  intro i st hat; unfold encTrGen at hat; dsimp only at hat
  replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat5⟩ | ⟨_, hproj⟩
  · iterate 5 replace hat5 := peel_non rfl hat5
    exact hrole i st hat5
  · simp only [StT, proj_inj_eq, Option.some.injEq] at hproj
    injection hproj with h1; injection h1 with _ hst; subst hst; simpa [encSt] using hinit

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB
