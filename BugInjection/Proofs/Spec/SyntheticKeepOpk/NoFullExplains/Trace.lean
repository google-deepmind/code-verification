/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.Parse
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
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
# Generic `¬ Explains` Disproof for `KeepOpkCli.trace` (`NoFullExplains/Trace.lean`)

Proves `not_explains_keepOpk_generic` for arbitrary `interp : ExternInterpretation` and
`r : ProtocolSetup`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Trace

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant Traceful ExecTrace ExecTraceTypes TraceEntryHas)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH
  (PQXDHState PQXDHEvent KeyKind BundleHandles BobKeyHandles PreKeyMsgHandles
   registerIdentity genSignedPrekey genPQPrekey genOneTimePrekey opkUsedB)
open DY.Libsignal.TripleRatchet
  (TRState TREvent SessionInfo KeyDir logSkippedKeys logMessageKeyAndStore
   messageEncrypt messageEncryptAbort)
open DY.Libsignal.Composed (ComposedEvent reachability aliceStart)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move PreKeyFields
   gamma ecKey received receivedPlaintext bobOpkPk bobVis pqExposureAt trExposureAt exposures
   stepView bobDoneBaseKeys setupAct setupTrace runSteps nextBundleIds randTerm
   RunRejected RunMatches OutputsMatch BytesMatchEntry PreKeyRecvOpkMatches
   MatchesEventsAt Explains runWrapped parsePreKeyWire)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
  (PQXDHEntry PQXDHStEntry RndE NetE PQEvE PQStE TRStE TREvE CEvE PQXDHStoredAt
   pqxdhStoredAt_append_same pqxdhStoredAt_append_other)
open Symbolic.Swarm.CREF
  (bobOpkPk_eq bobStartPreSkipTr bobStartTr
   rpkT_bobStart_inv rpkT_bobDoneBaseKeys_append_other rpkT_bobDoneBaseKeys_append_pq
   rpkT_bobDoneBaseKeys_bobStartTr rpkT_getMessageSentAt_of_at?
   opkUsedB_mono)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next run_bind_pure_snd)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Parse
  (cliTrace ev trace_eq_evs ev_not_rejected ev_alice_init_or_send
   ev2_bob_recv ev5_bob_recv ev2_ev5_preKey_facts)

/-! ## 1. Trace Monotonicity, `MatchesEventsAt` Peeling, & Generic `Preserves` -/

private theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

private theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls] at h; exact ⟨_, rfl⟩

private theorem matchesEventsAt_peel_run {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {e : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hnotRej : ¬ RunRejected e)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run e :: evs) vis) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      RunMatches interp r S g (runSteps pre tr) s e v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds e)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 hinv hrm hrest =>
    exact ⟨_, _, _, _, _, fun x hx => step_invisible_eq_network (hinv x hx), hrm, hrest⟩

private theorem preserves_append_of {P : ExecTrace → Prop}
    (h_nonPq : ∀ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E),
      P tr →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none →
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none →
      P (tr.append e)) :
    (∀ n, CompTrace.Preserves P (DY.Random.genRand n : Traceful DY.Bytes)) ∧
    (∀ msg, CompTrace.Preserves P (DY.Network.sendMessage msg)) ∧
    (∀ ev : TREvent, CompTrace.Preserves P (DY.ProtocolEvent.logEvent ev)) ∧
    (∀ ev : ComposedEvent, CompTrace.Preserves P (DY.ProtocolEvent.logEvent ev)) ∧
    (∀ me (st : TRState), CompTrace.Preserves P (DY.PersistentLocalState.storeLocalState me st)) := by
  refine ⟨fun n tr h => ?_, fun msg tr h => ?_, fun ev tr h => ?_,
    fun ev tr h => ?_, fun me st tr h => ?_⟩
  · simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
    exact h_nonPq (RndE n) h rfl rfl
  · simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
    exact h_nonPq (NetE msg) h rfl rfl
  · simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
    exact h_nonPq (TREvE ev) h rfl rfl
  · simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
    exact h_nonPq (CEvE ev) h rfl rfl
  · simp only [DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
    exact h_nonPq (TRStE me st) h rfl rfl

private theorem bind_preserves_to {P Q : ExecTrace → Prop} {α β : Type}
    {x : Traceful α} {f : α → Traceful β}
    (hpq : ∀ tr, P tr → Q tr) (hx : CompTrace.Preserves P x)
    (hf : ∀ a tr, P tr → Q ((f a).run tr).2.val) :
    ∀ tr, P tr → Q (((x >>= f).run tr).2.val) := by
  intro tr hP; rw [CompTrace.run_bind_snd]
  have hMid := hx tr hP
  rcases (x.run tr).1 with _ | a
  · exact hpq _ hMid
  · exact hf a _ hMid

/-! ## 2. `SetupPreInv`, `FrameInv`, Setup & Alice/Network Preservation -/

private def NoBobOpk (tr : ExecTrace) : Prop :=
  ∀ i sk, ¬ PQXDHStoredAt tr "bob" { kind := .oneTimePrekey, sk } i

private def OnlyOneBobOpk (opkSk₀ : DY.Bytes) (tr : ExecTrace) : Prop :=
  ∀ i sk, PQXDHStoredAt tr "bob" { kind := .oneTimePrekey, sk } i → sk = opkSk₀

private def SetupPreInv (tr : ExecTrace) : Prop :=
  bobDoneBaseKeys tr = [] ∧ NoBobOpk tr

private def FrameInv (L : List DY.Bytes) (opkSk₀ : DY.Bytes) (tr : ExecTrace) : Prop :=
  bobDoneBaseKeys tr = L ∧ OnlyOneBobOpk opkSk₀ tr

private theorem setupPreInv_append_nonPq {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (h : SetupPreInv tr) (e : E)
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none) :
    SetupPreInv (tr.append e) :=
  ⟨(rpkT_bobDoneBaseKeys_append_other tr e h1).trans h.1,
   fun i sk hst => h.2 i sk (pqxdhStoredAt_append_other h2 hst)⟩

private theorem frameInv_append_nonPq {E : Type} [ExecTraceTypes.Has E] {L : List DY.Bytes}
    {opkSk₀ : DY.Bytes} {tr : ExecTrace} (h : FrameInv L opkSk₀ tr) (e : E)
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none) :
    FrameInv L opkSk₀ (tr.append e) :=
  ⟨(rpkT_bobDoneBaseKeys_append_other tr e h1).trans h.1,
   fun i sk hst => h.2 i sk (pqxdhStoredAt_append_other h2 hst)⟩

private theorem onlyOneBobOpk_append_other {E : Type} [ExecTraceTypes.Has E] {sk₀ : DY.Bytes}
    {tr : ExecTrace} (h : OnlyOneBobOpk sk₀ tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none) :
    OnlyOneBobOpk sk₀ (tr.append e) :=
  fun i sk hst => h i sk (pqxdhStoredAt_append_other hnone hst)

private theorem onlyOneBobOpk_logSkippedKeys (sk₀ : DY.Bytes) (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (idx : UInt32),
      CompTrace.Preserves (OnlyOneBobOpk sk₀) (logSkippedKeys s pk rIdx src ck idx k)
  | 0, _, _ => CompTrace.Preserves.pure ()
  | k + 1, _, idx => by
    unfold logSkippedKeys
    refine CompTrace.Preserves.bind (fun t ht => ?_) fun _ =>
      onlyOneBobOpk_logSkippedKeys sk₀ s pk rIdx src k _ (idx + 1)
    simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
    exact onlyOneBobOpk_append_other ht (TREvE _) rfl

private theorem onlyOneBobOpk_bobStartTr {sk₀ : DY.Bytes} {tr : ExecTrace}
    (h : OnlyOneBobOpk sk₀ tr) (b a : Participant) (o : DY.Libsignal.PQXDH.BobHandshakeOut)
    (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) (c' : DY.Libsignal.TripleRatchet.RecvChain)
    (spqr' key seed pqSalt m : DY.Bytes) :
    OnlyOneBobOpk sk₀ (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) := by
  have hpre : OnlyOneBobOpk sk₀ (bobStartPreSkipTr tr b a o msg key) := by
    unfold bobStartPreSkipTr; dsimp only
    iterate 4 apply onlyOneBobOpk_append_other _ _ rfl
    cases o.opk with
    | none => exact onlyOneBobOpk_append_other (onlyOneBobOpk_append_other h _ rfl) _ rfl
    | some _ => exact onlyOneBobOpk_append_other (onlyOneBobOpk_append_other (onlyOneBobOpk_append_other h _ rfl) _ rfl) _ rfl
  unfold bobStartTr; dsimp only
  iterate 3 apply onlyOneBobOpk_append_other _ _ rfl
  exact onlyOneBobOpk_logSkippedKeys sk₀ _ _ _ _ _ _ _ _ hpre

private theorem setupPreInv_logPq (ev : PQXDHEvent)
    (hnb : (match ev with | .BobDone .. => [()] | _ => []) = []) :
    CompTrace.Preserves SetupPreInv (DY.ProtocolEvent.logEvent ev) := by
  intro tr h
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  refine ⟨?_, fun i sk hst => h.2 i sk (pqxdhStoredAt_append_other rfl hst)⟩
  rw [rpkT_bobDoneBaseKeys_append_pq, h.1]; cases ev <;> simp at hnb ⊢

private theorem setupPreInv_storePq (me : Participant) (st : PQXDHState)
    (hk : st.kind ≠ .oneTimePrekey) :
    CompTrace.Preserves SetupPreInv (DY.PersistentLocalState.storeLocalState me st) := by
  intro tr h
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  refine ⟨(rpkT_bobDoneBaseKeys_append_other tr (PQStE me st) rfl).trans h.1, fun i sk hst => ?_⟩
  rcases pqxdhStoredAt_append_same hst with ⟨_, h0⟩ | ⟨_, _, heq⟩
  · exact h.2 i sk h0
  · exact hk (heq ▸ rfl)

private theorem setupPreInv_getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    CompTrace.Preserves SetupPreInv (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p stateIdx) fun _ =>
    CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _

private theorem setupTrace_frameInv (r : ProtocolSetup) :
    ∃ opkSk₀, FrameInv [] opkSk₀ (setupTrace r) := by
  obtain ⟨hRnd, hNet, _, _, _⟩ := preserves_append_of (P := SetupPreInv)
    (fun e h h1 h2 => setupPreInv_append_nonPq h e h1 h2)
  have hReg : ∀ p, CompTrace.Preserves SetupPreInv (registerIdentity p) := fun p =>
    CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ =>
    CompTrace.Preserves.bind (hRnd 32) fun _ =>
    CompTrace.Preserves.bind (setupPreInv_logPq _ rfl) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ => setupPreInv_storePq p _ (fun h => by cases h)
  have hSpk : ∀ b hB, CompTrace.Preserves SetupPreInv (genSignedPrekey b hB) := fun b hB =>
    CompTrace.Preserves.bind (setupPreInv_getKey b hB .identity) fun _ =>
    CompTrace.Preserves.bind (hRnd 32) fun _ =>
    CompTrace.Preserves.bind (hRnd 64) fun _ =>
    CompTrace.Preserves.bind (setupPreInv_logPq _ rfl) fun _ =>
    CompTrace.Preserves.bind (setupPreInv_storePq b _ (fun h => by cases h)) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ => CompTrace.Preserves.pure _
  have hPq : ∀ b hB, CompTrace.Preserves SetupPreInv (genPQPrekey b hB) := fun b hB =>
    CompTrace.Preserves.bind (setupPreInv_getKey b hB .identity) fun _ =>
    CompTrace.Preserves.bind (hRnd 64) fun _ =>
    CompTrace.Preserves.bind (hRnd 64) fun _ =>
    CompTrace.Preserves.bind (setupPreInv_logPq _ rfl) fun _ =>
    CompTrace.Preserves.bind (setupPreInv_storePq b _ (fun h => by cases h)) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ =>
    CompTrace.Preserves.bind (hNet _) fun _ => CompTrace.Preserves.pure _
  have hNil : SetupPreInv (DY.Trace.nil : ExecTrace) :=
    ⟨by simp [bobDoneBaseKeys, DY.Trace.length_eq_1], fun _ _ h => by
      simp only [PQXDHStoredAt, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h⟩
  have hpq : ∀ tr, SetupPreInv tr → ∃ opkSk₀, FrameInv [] opkSk₀ tr :=
    fun _ h => ⟨randTerm 0 0, h.1, fun i sk hst => False.elim (h.2 i sk hst)⟩
  unfold setupTrace setupAct
  refine bind_preserves_to hpq (hReg r.alice)
    (fun _ => bind_preserves_to hpq (hReg r.bob)
    (fun hB => bind_preserves_to hpq (hSpk r.bob hB)
    (fun _ => bind_preserves_to hpq (hPq r.bob hB)
    (fun _ tr htr => ?_)))) DY.Trace.nil hNil
  cases r.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte, DY.Traceful.run_pure]; exact hpq tr htr
  · simp only [↓reduceIte]; rw [run_bind_pure_snd]; unfold genOneTimePrekey
    rw [CompTrace.run_genRand_bind_snd]
    let sk₀ : DY.Bytes := CompTrace.mkRand tr.length 32
    have h1 := setupPreInv_append_nonPq htr (RndE 32) rfl rfl
    refine ⟨sk₀, bind_preserves_to (fun _ ht => ⟨ht.1, fun i sk hst => False.elim (ht.2 i sk hst)⟩)
      (setupPreInv_logPq _ rfl) (fun _ t ht => ?_) _ h1⟩
    rw [CompTrace.run_bind_snd]
    have hst : (DY.PersistentLocalState.storeLocalState r.bob
        ({ kind := .oneTimePrekey, sk := sk₀ } : PQXDHState)).run t =
        (some t.length, ⟨t.append (PQStE r.bob { kind := .oneTimePrekey, sk := sk₀ }),
          DY.Trace.append_le _ _⟩) := by
      simp only [DY.PersistentLocalState.storeLocalState_eq_1,
        DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
    rw [hst]; dsimp only
    have h2 : FrameInv [] sk₀ (t.append (PQStE r.bob { kind := .oneTimePrekey, sk := sk₀ })) :=
      ⟨(rpkT_bobDoneBaseKeys_append_other t _ rfl).trans ht.1, fun i sk hst => by
        rcases pqxdhStoredAt_append_same hst with ⟨_, h0⟩ | ⟨_, _, heq⟩
        · exact False.elim (ht.2 i sk h0)
        · injection heq with _ hsk; exact hsk.symm⟩
    refine CompTrace.Preserves.bind (fun t₂ ht₂ => ?_) (fun _ => CompTrace.Preserves.pure _) _ h2
    simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
    exact frameInv_append_nonPq ht₂ (NetE _) rfl rfl

private theorem frameInv_runSteps_network {L : List DY.Bytes} {opkSk₀ : DY.Bytes} :
    ∀ (pre : List Step) (tr : ExecTrace),
      (∀ x ∈ pre, ∃ msg, x = .network msg) → FrameInv L opkSk₀ tr →
      FrameInv L opkSk₀ (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨msg, rfl⟩ := hnet s (List.mem_cons_self ..)
    exact frameInv_runSteps_network pre _ (fun x hx => hnet x (List.mem_cons_of_mem _ hx))
      ((next_network msg tr).symm ▸ frameInv_append_nonPq h (NetE msg) rfl rfl)

private theorem frameInv_init_or_send_step {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {L : List DY.Bytes} {opkSk₀ : DY.Bytes}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (h : FrameInv L opkSk₀ tr) (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hcmd : e.party = "alice" ∧
      ((∃ peer bp, e.cmd = .init peer bp) ∨ (∃ peer, e.cmd = .send peer)))
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    FrameInv L opkSk₀ (s.next (runSteps pre tr)) ∧ tr ≤ s.next (runSteps pre tr) := by
  set tr₁ := runSteps pre tr
  have h₁ := frameInv_runSteps_network pre tr hnet h
  refine ⟨?_, DY.Trace.le_trans _ _ _ (runSteps_le pre tr) (step_le_next s tr₁)⟩
  obtain ⟨hRnd, hNet, hTr, hC, hSt⟩ := preserves_append_of (P := FrameInv L opkSk₀)
    (fun e h h1 h2 => frameInv_append_nonPq h e h1 h2)
  have hfits := hrm.2.2.1
  rcases hcmd.2 with ⟨peer, bp, hc⟩ | ⟨peer, hc⟩
  · rw [hc] at hfits; cases s <;> try exact False.elim hfits
    rename_i a b idIdx regB bh
    rw [show (Step.aliceStart a b idIdx regB bh).next tr₁ = ((aliceStart a b idIdx regB bh).run tr₁).2.val
      from stepIn_next aliceStart.reachability (a, b, idIdx, regB, bh) tr₁]
    unfold aliceStart
    refine CompTrace.bind_aliceHandshake_at a b idIdx regB bh tr₁ h₁
      (frameInv_append_nonPq h₁ (RndE 32) rfl rfl) ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have h2 := frameInv_append_nonPq (frameInv_append_nonPq h₁ (RndE 32) rfl rfl) (RndE 32) rfl rfl
    refine (show CompTrace.Preserves (FrameInv L opkSk₀) _ from
      CompTrace.Preserves.bind (hRnd 32) fun _ =>
      CompTrace.Preserves.bind (hNet _) fun _ =>
      CompTrace.Preserves.bind (hNet _) fun _ =>
      CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
      CompTrace.Preserves.bind (fun t ht => by
        simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
          DY.Traceful.run_mk, DY.Traceful.run_pure]
        exact ⟨by rw [rpkT_bobDoneBaseKeys_append_pq, ht.1, List.append_nil],
          onlyOneBobOpk_append_other ht.2 (PQEvE _) rfl⟩) fun _ =>
      CompTrace.Preserves.bind (hTr _) fun _ =>
      CompTrace.Preserves.bind (hC _) fun _ => hSt a _) _ h2
  · rw [hc] at hfits; cases s <;> try exact False.elim hfits
    · rename_i me stH cl pq
      rw [show (Step.messageEncrypt me stH cl pq).next tr₁ = ((messageEncrypt me stH cl pq).run tr₁).2.val
        from stepIn_next messageEncrypt.reachability (me, stH, cl, pq) tr₁]
      refine (show CompTrace.Preserves (FrameInv L opkSk₀) (messageEncrypt me stH cl pq) by
        unfold messageEncrypt logMessageKeyAndStore
        exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr me stH) fun _ =>
          CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ =>
          CompTrace.Preserves.bind (hRnd 32) fun _ =>
          CompTrace.Preserves.bind (hRnd cl) fun _ =>
          CompTrace.Preserves.bind (hNet _) fun _ =>
          CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage pq) fun _ =>
          CompTrace.Preserves.bind (hTr _) fun _ =>
          CompTrace.Preserves.bind (CompTrace.Preserves.bind (hTr _) fun _ => hSt me _) fun _ =>
          hNet _) tr₁ h₁
    · rename_i me stH
      rw [show (Step.messageEncryptAbort me stH).next tr₁ = ((messageEncryptAbort me stH).run tr₁).2.val
        from stepIn_next messageEncryptAbort.reachability (me, stH) tr₁]
      refine (show CompTrace.Preserves (FrameInv L opkSk₀) (messageEncryptAbort me stH) by
        unfold messageEncryptAbort
        exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr me stH) fun _ =>
          CompTrace.Preserves.bind (hRnd 32) fun _ => CompTrace.Preserves.failure) tr₁ h₁

/-! ## 3. Bob PreKey `.recv` Step Unpacking & Full 6-Call Disproof -/

private theorem exposures_kind_leak {tr tr' : ExecTrace} {w : VisEntry}
    (hw : w ∈ exposures tr tr') : w.kind = .leak := by
  unfold exposures at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw
    unfold pqExposureAt at hj
    rcases h : tr'.getEventAt PQXDHEvent j with _ | ev_pq <;> rw [h] at hj
    · cases hj
    · cases ev_pq <;> simp at hj <;> subst hj <;> rfl
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hw
    unfold trExposureAt at hj
    rcases h : tr'.getEventAt TREvent j with _ | ev_tr <;> rw [h] at hj
    · cases hj
    · cases ev_tr <;> simp at hj <;> subst hj <;> rfl

private theorem opkUsedB_bobStartTr_true (tr : ExecTrace) (b a : Participant)
    (o : DY.Libsignal.PQXDH.BobHandshakeOut) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (c' : DY.Libsignal.TripleRatchet.RecvChain) (spqr' key seed pqSalt m opkPk : DY.Bytes)
    (hopk : o.opk = some opkPk) :
    opkUsedB (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) b opkPk = true := by
  let tr_send := (tr.append (RndE 32)).append (NetE key)
  let tr_opk := tr_send.append (PQEvE (.OPKUsed b opkPk))
  have hopk_here : opkUsedB tr_opk b opkPk = true := by
    unfold opkUsedB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_true]
    have hat : (tr_opk.at? tr_send.length : Option PQXDHEntry) = some (PQEvE (.OPKUsed b opkPk)) :=
      DY.Trace.at?_append tr_send (PQEvE (.OPKUsed b opkPk))
    refine ⟨tr_send.length, List.mem_range.mpr ?_, by simp [hat]⟩
    have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQXDHEntry) tr_opk tr_send.length
    rw [hat] at hlt; exact hlt
  have hle_pre : tr_opk ≤ bobStartPreSkipTr tr b a o msg key := by
    unfold bobStartPreSkipTr; dsimp only; rw [hopk]; dsimp only
    exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr_opk _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))
  have hle_tr : bobStartPreSkipTr tr b a o msg key ≤ bobStartTr tr b a o msg c' spqr' key seed pqSalt m := by
    unfold bobStartTr; dsimp only
    exact DY.Trace.le_trans _ _ _ ((logSkippedKeys _ _ _ _ _ _ _).run _).2.property
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))
  exact opkUsedB_mono (DY.Trace.le_trans _ _ _ hle_pre hle_tr) hopk_here

private theorem bob_recv_preKey_step {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {L : List DY.Bytes} {opkSk₀ : DY.Bytes}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {s : Step} {e : RunEvent}
    {v : List VisEntry} {p : PreKeyFields}
    (hframe : FrameInv L opkSk₀ tr)
    (hbob : e.party = "bob" ∧ (∃ peer, e.cmd = .recv peer) ∧ runWrapped e = true)
    (hp : parsePreKeyWire e.input = some p) (hopk_some : p.preKeyId ≠ none)
    (hfresh_bk : ∀ ek ∈ L, ecKey (gamma interp S g ek) ≠ p.baseKey.take 33)
    (hrm : RunMatches interp r S g tr s e v initIds) :
    opkUsedB tr "bob" (DY.DiffieHellman.dhPk opkSk₀) = false ∧
    ∃ ek,
      ecKey (gamma interp S g ek) = p.baseKey.take 33 ∧
      FrameInv (L ++ [ek]) opkSk₀ (s.next tr) ∧
      opkUsedB (s.next tr) "bob" (DY.DiffieHellman.dhPk opkSk₀) = true := by
  obtain ⟨_hcls, hparty, hfits, _hpeer, hok, hexit, hvis_eq, inp, _drs, _outs, hv_split, hbm_in, _hdr, hout, _hrf, hpf⟩ := hrm
  obtain ⟨hparty_bob, ⟨peer, hcmd_eq⟩, _hwrap⟩ := hbob
  have hnot_known : ¬ ∃ ek ∈ bobDoneBaseKeys tr, ecKey (gamma interp S g ek) = p.baseKey.take 33 := by
    rintro ⟨ek, hek, heq⟩; rw [hframe.1] at hek; exact hfresh_bk ek hek heq
  have hpath := hpf p hp
  rw [hcmd_eq] at hfits
  cases s <;> try exact False.elim hfits
  case messageDecrypt => exact False.elim (hnot_known hpath)
  case messageDecryptSkipped => exact False.elim (hnot_known hpath)
  case bobStart b a kh regA mh pqIdx spqr =>
    rw [hparty_bob] at hparty; simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    obtain ⟨out, he⟩ := hexit; unfold OutputsMatch at hout; rw [he, hcmd_eq] at hout
    obtain ⟨w_out, rfl, hbm_out⟩ := hout; have hw_accept : w_out.kind = .accept := hbm_out.1.symm
    have hnext_mv : (Step.bobStart "bob" a kh regA mh pqIdx spqr).next tr =
        (Move.bobStart "bob" a kh regA mh pqIdx spqr 0).next tr := by
      dsimp only [Move.next, Move.act, Step.next, Step.toInput]; erw [stepIn_next]
      exact (run_bind_pure_snd _ tr).symm
    have hview : stepView (.bobStart "bob" a kh regA mh pqIdx spqr) tr (runWrapped e) =
        bobVis tr ((Move.bobStart "bob" a kh regA mh pqIdx spqr 0).next tr) mh (bobOpkPk "bob" kh tr) ++
        exposures tr ((Move.bobStart "bob" a kh regA mh pqIdx spqr 0).next tr) := by
      unfold stepView; simp only [hok, ↓reduceIte]; rw [hnext_mv]
    have ⟨pt, hpt⟩ : ∃ pt, receivedPlaintext tr ((Move.bobStart "bob" a kh regA mh pqIdx spqr 0).next tr) = some pt := by
      rcases hpt : receivedPlaintext tr ((Move.bobStart "bob" a kh regA mh pqIdx spqr 0).next tr) with _ | pt
      · exfalso
        have hw_mem : w_out ∈ v := by rw [hv_split]; simp
        rw [hvis_eq, hview, List.mem_append] at hw_mem
        rcases hw_mem with hw_bob | hw_exp
        · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
            List.mem_cons, List.mem_map] at hw_bob
          rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [DY.Libsignal.Composed.Refinement.rngEntry] at hw_accept
        · rw [exposures_kind_leak hw_exp] at hw_accept; cases hw_accept
      · exact ⟨pt, rfl⟩
    obtain ⟨w⟩ := rpkT_bobStart_inv hpt
    have htr' := hnext_mv.trans (w.next_eq 0)
    have hinp_eq : inp = ⟨.recv, [w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList, .preKeyRecv, none⟩ := by
      have hcons := hv_split.symm.trans (hvis_eq.trans hview)
      unfold bobVis at hcons
      rw [show received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] by
        simp only [received, List.filterMap_cons, List.filterMap_nil,
          rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
          rpkT_getMessageSentAt_of_at? w.hmsg],
        bobOpkPk_eq tr "bob" kh w.opk w.hopk] at hcons
      exact List.head_eq_of_cons_eq hcons
    have hbm_opk : PreKeyRecvOpkMatches interp r S g e.input
        ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) := by
      unfold BytesMatchEntry at hbm_in; rw [hinp_eq] at hbm_in; exact hbm_in.2
    rcases hw_opk : w.opk with _ | o
    · exfalso; rw [hw_opk] at hbm_opk
      obtain ⟨p', hp', hp'_none⟩ := hbm_opk.2; rw [hp] at hp'; cases hp'; exact hopk_some hp'_none
    · have ho_eq : o = opkSk₀ := by
        have hopk_st := w.hopk; rw [hw_opk] at hopk_st
        rcases hkh : kh.opk with _ | idx <;> rw [hkh] at hopk_st
        · exact False.elim hopk_st
        · exact hframe.2 idx o hopk_st
      subst o; rw [hw_opk] at hbm_opk
      obtain ⟨p', hp', hbk_eq, _⟩ := hbm_opk.1; rw [hp] at hp'; cases hp'
      have hused_false : opkUsedB tr "bob" (DY.DiffieHellman.dhPk opkSk₀) = false := by
        have hsend_false := w.hused opkSk₀ hw_opk
        rcases hu : opkUsedB tr "bob" (DY.DiffieHellman.dhPk opkSk₀) with _ | _
        · rfl
        · exfalso
          have hsend_true := opkUsedB_mono
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr (RndE 32)) (DY.Trace.append_le _ (NetE w.key))) hu
          rw [hsend_true] at hsend_false; cases hsend_false
      refine ⟨hused_false, w.ek, hbk_eq.symm, ?_, ?_⟩
      · rw [htr']; exact ⟨by rw [rpkT_bobDoneBaseKeys_bobStartTr, hframe.1]; rfl,
          onlyOneBobOpk_bobStartTr hframe.2 "bob" a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m⟩
      · rw [htr']; exact opkUsedB_bobStartTr_true tr "bob" a w.out w.msg w.c' w.spqr'
          w.key w.seed w.pqSalt w.m (DY.DiffieHellman.dhPk opkSk₀)
          (by simp [Symbolic.Swarm.CREF.BobStartOk.out, Symbolic.Swarm.CREF.bobOut, hw_opk])

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Parse.ev

public theorem not_explains_keepOpk_generic {interp : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) :
    ¬ Explains interp r S g ss vis cliTrace := by
  intro hex
  have hm0 := hex.2.2.2; rw [trace_eq_evs] at hm0
  obtain ⟨opkSk₀, hframe0⟩ := setupTrace_frameInv r
  obtain ⟨p₂, p₅, hp₂, hp₅, hp₂_opk, hp₅_opk, hbk_ne⟩ := ev2_ev5_preKey_facts
  obtain ⟨pre0, s0, ss0, v0, vs0, hnet0, hrm0, hm1⟩ := matchesEventsAt_peel_run (ev_not_rejected 0 (by decide)) hm0
  obtain ⟨hframe1, _⟩ := frameInv_init_or_send_step hframe0 hnet0 (ev_alice_init_or_send 0 (by decide)) hrm0
  obtain ⟨pre1, s1, ss1, v1, vs1, hnet1, hrm1, hm2⟩ := matchesEventsAt_peel_run (ev_not_rejected 1 (by decide)) hm1
  obtain ⟨hframe2, _⟩ := frameInv_init_or_send_step hframe1 hnet1 (ev_alice_init_or_send 1 (by decide)) hrm1
  obtain ⟨pre2, s2, ss2, v2, vs2, hnet2, hrm2, hm3⟩ := matchesEventsAt_peel_run (ev_not_rejected 2 (by decide)) hm2
  obtain ⟨_, ek₂, hek₂_bytes, hframe3, hopk_used3⟩ :=
    bob_recv_preKey_step (frameInv_runSteps_network pre2 _ hnet2 hframe2)
      ev2_bob_recv hp₂ hp₂_opk (fun _ hmem => nomatch hmem) hrm2
  obtain ⟨pre3, s3, ss3, v3, vs3, hnet3, hrm3, hm4⟩ := matchesEventsAt_peel_run (ev_not_rejected 3 (by decide)) hm3
  obtain ⟨hframe4, hle3⟩ := frameInv_init_or_send_step hframe3 hnet3 (ev_alice_init_or_send 3 (by decide)) hrm3
  obtain ⟨pre4, s4, ss4, v4, vs4, hnet4, hrm4, hm5⟩ := matchesEventsAt_peel_run (ev_not_rejected 4 (by decide)) hm4
  obtain ⟨hframe5, hle4⟩ := frameInv_init_or_send_step hframe4 hnet4 (ev_alice_init_or_send 4 (by decide)) hrm4
  obtain ⟨pre5, s5, _, _, _, hnet5, hrm5, _⟩ := matchesEventsAt_peel_run (ev_not_rejected 5 (by decide)) hm5
  have hopk_used5 := opkUsedB_mono
    (DY.Trace.le_trans _ _ _ hle3 (DY.Trace.le_trans _ _ _ hle4 (runSteps_le pre5 _))) hopk_used3
  obtain ⟨hopk_unused5, _⟩ :=
    bob_recv_preKey_step (frameInv_runSteps_network pre5 _ hnet5 hframe5)
      ev5_bob_recv hp₅ hp₅_opk (fun ek hek => by rcases List.mem_singleton.mp hek with rfl; rw [hek₂_bytes]; exact hbk_ne) hrm5
  rw [hopk_used5] at hopk_unused5; cases hopk_unused5

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Trace
