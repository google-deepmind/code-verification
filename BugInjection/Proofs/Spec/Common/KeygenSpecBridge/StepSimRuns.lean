/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Per-Step Forward Simulation for the 9 Reachable Composed-Model Transitions

Proves lockstep forward simulation (`PreCond`, `LocalOk`, `ok`, `next`, `TraceRel`) across all 9
reachable steps (`network`, `aliceStart`, `bobStart`, `messageEncrypt`, `messageDecrypt`,
`messageDecryptSkipped`, `exposeKey`, `exposeSpqr`, `exposeSkipped`) and rules out
`messageEncryptAbort` (`messageEncryptAbort_ok_false`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BobHandshakeOut BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent
   PQXDHState PreKeyMsgHandles aliceAgreement aliceHandshake bobAgreement bobHandshake encodeEC
   encodeKEM getKey lookupIdentity pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent KeyDir MessageKeys PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg
   TRState chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain exposeKey exposeSkipped exposeSpqr findRecvChain initAliceState initBobState
   isCurrentSnapshot isSkippedChainCurrent kdfCk logMessageKeyAndStore logSkippedKeys messageDecrypt
   messageDecryptSkipped messageEncrypt messageEncryptAbort messageVersion parseTrSignalMsg
   pushRecvChain receiveSignalMsg receiverKeyUsedB recvHalfStep setRecvChain skippedKeyUsedB
   skippedSeeds trHonestWireMsg trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (Step encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx lastSent randTerm stepIn)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (concat_inj termDepth termDepth_concat termDepth_dhPk termDepth_rand)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign projTerm projTerm_concat projTerm_dhPk
   projTerm_kemEncap projTerm_kemPk projTerm_kemRej projTerm_kemSS projTerm_sign projTerm_sym
   projTerm_vk safeTerm_concat safeTerm_dhPk safeTerm_kemEncap safeTerm_kemPk safeTerm_kemSS
   safeTerm_sym safeTerm_trWire)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_kemEncap fillAllowed_kemPk
   fillAllowed_kemSS fillAllowed_rand fillAllowed_sym fillAllowed_trWire projTerm_literalToBytes
   projTerm_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (EncapKnown NoIkBInUnwrap encapKnown_concat encapKnown_dhPk encapKnown_kemEncap encapKnown_kemPk
   encapKnown_kemSS encapKnown_sym encapKnown_trWire fillAllowed_litByte fillAllowed_mono
   kdfExtract_length noIkB_concat noIkB_dhPk noIkB_kemEncap noIkB_kemPk noIkB_kemSS noIkB_sym
   noIkB_trWire ProjKnowsInv projDRState projHandshakeKeys projRecvChain projSessionInfo
   projTRSignalMsg projTRState projTerm_agree projTerm_computeMac projTerm_consumeMessageKey
   projTerm_createChain projTerm_findRecvChain projTerm_initAliceState projTerm_initBobState
   projTerm_isCanonicalKey projTerm_kdfCk projTerm_kemDecap_bob projTerm_kemPk_eq_bob_iff
   projTerm_normalizeX25519Key projTerm_pqxdhIkm projTerm_pqxdhKdf projTerm_pushRecvChain
   projTerm_recvHalfStep projTerm_setRecvChain projTerm_spqrRecv projTerm_spqrSend
   projTerm_symDec_some projTerm_trHonestWireMsg projTerm_trMsgKeys projTerm_x25519LowOrder
   safeTerm_litByte safeTerm_verify_bob_eq_true)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (ComposedEventSafe PQXDHEventSafe RecvChainSafe TREventSafe TRStateSafe TermSafe
   TraceDepthLe TraceRel baseTotal maxDepthTRState parseTrSignalMsg_subterms
   parseTrSignalMsg_termDepth_lt projComposedEvent projKeyComponent projPQXDHEvent projStep
   projTREvent projTerm_parseTrSignalMsg_of_trunc8_kdf safeTerm_ne_baseA safeTerm_randTerm_5
   step_network_next step_network_ok step_network_preCond termSafe_agree termSafe_bobKemSS
   termSafe_chainKeyAt termSafe_computeMac termSafe_concat termSafe_createChain termSafe_dhPk
   termSafe_kdfCk termSafe_literalToBytes termSafe_mono termSafe_normalizeX25519Key
   termSafe_of_projKnowsInv termSafe_parseTrSignalMsg termSafe_pqxdhIkm termSafe_pqxdhKdf
   termSafe_randTerm_0 termSafe_randTerm_10 termSafe_randTerm_22 termSafe_randTerm_ge
   termSafe_spqrInit termSafe_spqrRecv termSafe_spqrSend termSafe_symDec termSafe_trMsgKeys
   trStateSafe_mono trState_field_depths traceDepthLe_of_le traceRel_append_cEv
   traceRel_append_net traceRel_append_pqEv traceRel_append_rnd traceRel_append_trEv
   traceRel_append_trSt traceRel_attackerKnows_fwd traceRel_getMessageSentAt_inv
   traceRel_isCurrentSnapshot traceRel_isSkippedChainCurrent traceRel_opkUsedB
   traceRel_receiverKeyUsedB traceRel_skippedKeyUsedB)

/-! ## 1. `Traceful` Monad Decomposition & Step-Reduction Helpers -/

private abbrev TREvE (ev : TREvent) : DY.ProtocolEvent.ExecEntryT TREvent := ⟨ev⟩
private abbrev CEvE (ev : ComposedEvent) : DY.ProtocolEvent.ExecEntryT ComposedEvent := ⟨ev⟩

private theorem randTerm_ne_of_ts_ne {i j n m : Nat} (h : i ≠ j) : randTerm i n ≠ randTerm j m :=
  fun he => h (congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he))
private abbrev TRStE (me : Participant) (st : TRState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) :=
  ⟨⟨me, st⟩⟩

private theorem stepIn_preCond_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    DY.Libsignal.Composed.reachability.PreCond (stepIn c x) tr = c.PreCond x tr :=
  (inst.pf_pre x tr).symm

private theorem stepIn_next_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem run_bind_some {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β}
    (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      exact ⟨a, rfl, h, rfl⟩

private theorem run_bind_eq {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx1 : (x.run tr).1 = some a) (hx2 : (x.run tr).2.val = tr1)
    (hf1 : ((f a).run tr1).1 = some b) (hf2 : ((f a).run tr1).2.val = tr2) :
    ((x >>= f).run tr).1 = some b ∧ ((x >>= f).run tr).2.val = tr2 := by
  rw [DY.Traceful.run_bind]
  cases hx : x.run tr with
  | mk o tr' =>
    rw [hx] at hx1 hx2
    dsimp only at hx1 hx2
    subst hx1; subst hx2
    exact ⟨hf1, hf2⟩

private theorem run_bind_pair {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1)
    (hf : ((f a).run tr1).1 = some b ∧ ((f a).run tr1).2.val = tr2) :
    ((x >>= f).run tr).1 = some b ∧ ((x >>= f).run tr).2.val = tr2 :=
  run_bind_eq hx.1 hx.2 hf.1 hf.2

private theorem run_pure_eq {α : Type} (a : α) (tr : ExecTrace) :
    ((pure a : Traceful α).run tr).1 = some a ∧ ((pure a : Traceful α).run tr).2.val = tr := by
  simp [DY.Traceful.run_pure]

private theorem run_guard_some {p : Prop} [Decidable p] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard p : Traceful Unit).run tr).1 = some u) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard at h ⊢
  by_cases hp : p
  · simp [hp, DY.Traceful.run_pure]
  · simp [hp, DY.Traceful.run_failure] at h

private theorem run_guard_of {p : Prop} [Decidable p] (hp : p) (tr : ExecTrace) :
    ((_root_.guard p : Traceful Unit).run tr).1 = some () ∧
    ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard; simp [hp, DY.Traceful.run_pure]

private theorem run_guardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  cases hp : p tr
  · simp [hp] at h
  · exact ⟨rfl, rfl⟩

private theorem run_guardTrace_of {p : ExecTrace → Bool} {tr : ExecTrace} (hp : p tr = true) :
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some () ∧
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [DY.Traceful.run_mk]
  simp [hp]

private theorem run_genRand_eq (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n).run tr).2.val = tr.append (RndE n) := by
  simp [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure, randTerm, RndE]

private theorem run_sendMessage_eq (m : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage m).run tr).2.val = tr.append (NetE m) := by
  simp [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, NetE]

private theorem run_receiveMessage_some {i : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage i).run tr).1 = some m) :
    tr.getMessageSentAt i = some m ∧ ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind] at h ⊢
  rw [DY.Trace.getMessageSentAt_eq_1]
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h ⊢
  cases hat : (tr.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h
    simp only [DY.Traceful.run_pure, Option.some.injEq] at h ⊢
    exact ⟨h, by simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat]⟩

private theorem run_receiveMessage_of {i : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : tr.getMessageSentAt i = some m) :
    ((DY.Network.receiveMessage i).run tr).1 = some m ∧
    ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind]
  rw [DY.Trace.getMessageSentAt_eq_1] at h
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
  cases hat : (tr.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; injection h with he; subst he
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk, DY.Traceful.run_pure]

private theorem run_logEvent_eq {Ev : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev) := by
  simp [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure]

private theorem run_storeLocalState_eq {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)] (me : Participant) (st : S)
    (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st).run tr).2.val =
      tr.append (⟨⟨me, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S)) := by
  simp [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]

private theorem run_getLocalState_some {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {me : Participant} {i : Nat} {tr : ExecTrace} {st : S}
    (h : ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).1 = some st) :
    tr.getLocalStateAt S i = some ⟨me, st⟩ ∧
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1] at h ⊢
  obtain ⟨st0, h1, h2, htr1⟩ := run_bind_some h
  rw [DY.PersistentGlobalState.getGlobalState_eq_1] at h1 h2 htr1
  obtain ⟨e, he1, he2, hetr⟩ := run_bind_some h1
  have hge_tr : ((DY.getEntry i : Traceful (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))).run tr).2.val = tr := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at he2 hetr
  simp only [DY.Traceful.run_pure, Option.some.injEq] at he2 hetr
  rw [hetr] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hp, hgtr⟩ := run_guard_some h3
  rw [hgtr] at h4 htr2
  simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
  have hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) = some e := by
    simpa [DY.getEntry_eq_1, DY.Traceful.run_mk] using he1
  have hst0 : st0 = ⟨me, st⟩ := by
    cases st0 with
    | mk p s => dsimp only at hp h4; subst hp; subst h4; rfl
  refine ⟨by unfold DY.ExecTrace.getLocalStateAt; rw [hat, Option.map_some, he2, hst0], ?_⟩
  rw [DY.PersistentGlobalState.getGlobalState_eq_1, htr1, htr2]

private theorem run_getLocalState_of {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {me : Participant} {i : Nat} {tr : ExecTrace} {st : S}
    (h : tr.getLocalStateAt S i = some ⟨me, st⟩) :
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).1 = some st ∧
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).2.val = tr := by
  unfold DY.ExecTrace.getLocalStateAt at h
  cases hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat, Option.map_some, Option.some.injEq] at h
    rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
    have hge : ((DY.getEntry i : Traceful (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).run tr).1 = some e ∧
        ((DY.getEntry i : Traceful (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))).run tr).2.val = tr := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat]
    have hgg := run_bind_eq (f := fun entry : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S) => pure entry.st)
      hge.1 hge.2 (run_pure_eq e.st tr).1 (run_pure_eq e.st tr).2
    rw [h] at hgg
    have hgd := run_bind_eq (f := fun _ => pure st)
      (run_guard_of (rfl : me = me) tr).1 (run_guard_of (rfl : me = me) tr).2
      (run_pure_eq st tr).1 (run_pure_eq st tr).2
    exact run_bind_eq (f := fun s : DY.PersistentLocalState.LocalState S => do
      guard (s.participant = me); pure s.state) hgg.1 hgg.2 hgd.1 hgd.2

private theorem run_getKey_some {p : Participant} {i : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : ((getKey p i k).run tr).1 = some sk) :
    tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩ ∧
    ((getKey p i k).run tr).2.val = tr := by
  unfold getKey at h ⊢
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some h
  obtain ⟨hst, hst_tr⟩ := run_getLocalState_some h1
  rw [hst_tr] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hk, hg_tr⟩ := run_guard_some h3
  rw [hg_tr] at h4 htr2
  simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
  cases st with
  | mk kind' sk' =>
    dsimp only at hk h4; subst hk; subst h4
    exact ⟨hst, by rw [htr1, htr2]⟩

private theorem run_getKey_of {p : Participant} {i : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩) :
    ((getKey p i k).run tr).1 = some sk ∧ ((getKey p i k).run tr).2.val = tr := by
  unfold getKey
  have ⟨h1, h2⟩ := run_getLocalState_of h
  have ⟨h3, h4⟩ := run_guard_of (rfl : k = k) tr
  exact run_bind_eq h1 h2 (run_bind_eq h3 h4 (run_pure_eq sk tr).1 (run_pure_eq sk tr).2).1
    (run_bind_eq h3 h4 (run_pure_eq sk tr).1 (run_pure_eq sk tr).2).2

private theorem run_lookupIdentity_some {p : Participant} {i : Nat} {tr : ExecTrace}
    {res : DY.Bytes × DY.Bytes} (h : ((lookupIdentity p i).run tr).1 = some res) :
    (∃ hon, tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p res.1 res.2 hon)) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity at h ⊢
  obtain ⟨e, h1, h2, htr1⟩ := run_bind_some h
  have hge_tr : ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).2.val = tr := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h2 htr1
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h1
  rw [DY.Trace.getEventAt_eq_1]
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h1; cases h1
  | some e0 =>
    rw [hat] at h1; injection h1 with he; subst he
    cases hev : e0.ev with
    | IdentityRegistered p' ik vk hon =>
      rw [hev] at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
      obtain ⟨hp, hgtr⟩ := run_guard_some h3
      rw [hgtr] at h4 htr2
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
      subst hp; subst h4
      exact ⟨⟨hon, by simp [hev]⟩, htr1.trans htr2⟩
    | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

private theorem run_lookupIdentity_of {p : Participant} {i : Nat} {tr : ExecTrace}
    {ik vk : DY.Bytes} {hon : Bool}
    (h : tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p ik vk hon)) :
    ((lookupIdentity p i).run tr).1 = some (ik, vk) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity
  rw [DY.Trace.getEventAt_eq_1] at h
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e0 =>
    rw [hat, Option.some.injEq] at h
    have h1 : ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).1 = some e0 := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat]
    have h2 : ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).2.val = tr := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
    refine run_bind_eq h1 h2 ?_ ?_
    · rw [h]; dsimp only
      have ⟨hg1, hg2⟩ := run_guard_of (rfl : p = p) tr
      exact (run_bind_eq hg1 hg2 (run_pure_eq (ik, vk) tr).1 (run_pure_eq (ik, vk) tr).2).1
    · rw [h]; dsimp only
      have ⟨hg1, hg2⟩ := run_guard_of (rfl : p = p) tr
      exact (run_bind_eq hg1 hg2 (run_pure_eq (ik, vk) tr).1 (run_pure_eq (ik, vk) tr).2).2

private theorem run_receiveSignalMsg_some {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (h : ((receiveSignalMsg msgIdx).run tr).1 = some msg) :
    (∃ raw, tr.getMessageSentAt msgIdx = some raw ∧
      parseTrSignalMsg raw = some msg ∧ msg.version = DY.Libsignal.TripleRatchet.messageVersion) ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg at h ⊢
  obtain ⟨raw, h1, h2, htr1⟩ := run_bind_some h
  obtain ⟨hraw, htr_r⟩ := run_receiveMessage_some h1
  rw [htr_r] at h2 htr1
  cases hp : parseTrSignalMsg raw with
  | none => rw [hp, DY.Traceful.run_failure] at h2; cases h2
  | some m =>
    rw [hp] at h2 htr1
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
    obtain ⟨hver, htr_g⟩ := run_guard_some h3
    rw [htr_g] at h4 htr2
    simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
    subst h4
    exact ⟨⟨raw, hraw, hp, hver⟩, by rw [htr1, htr2]⟩

private theorem run_receiveSignalMsg_of {msgIdx : Nat} {tr : ExecTrace} {raw : DY.Bytes}
    {msg : TRSignalMsg} (hraw : tr.getMessageSentAt msgIdx = some raw)
    (hp : parseTrSignalMsg raw = some msg)
    (hver : msg.version = DY.Libsignal.TripleRatchet.messageVersion) :
    ((receiveSignalMsg msgIdx).run tr).1 = some msg ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg
  have ⟨h1, h2⟩ := run_receiveMessage_of hraw
  refine run_bind_eq h1 h2 ?_ ?_
  · rw [hp]; dsimp only
    have ⟨hg1, hg2⟩ := run_guard_of hver tr
    exact (run_bind_eq hg1 hg2 (run_pure_eq msg tr).1 (run_pure_eq msg tr).2).1
  · rw [hp]; dsimp only
    have ⟨hg1, hg2⟩ := run_guard_of hver tr
    exact (run_bind_eq hg1 hg2 (run_pure_eq msg tr).1 (run_pure_eq msg tr).2).2

private theorem run_traceLength_eq (tr : ExecTrace) :
    ((DY.Libsignal.TripleRatchet.traceLength).run tr).1 = some tr.length ∧
    ((DY.Libsignal.TripleRatchet.traceLength).run tr).2.val = tr := by
  simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]

private theorem run_le {α : Type} (x : Traceful α) (tr : ExecTrace) : tr ≤ (x.run tr).2.val :=
  (x.run tr).2.property

private theorem traceRel_getLocalState_tr {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {me : Participant} {i : Nat} {st : TRState}
    (h : trN.getLocalStateAt TRState i = some ⟨me, st⟩) :
    tr0.getLocalStateAt TRState i = some ⟨me, projTRState cfg st⟩ := by
  rw [hr.trSt_eq i, h]; rfl

private theorem proj_getMessageSentAt_depth {M : Nat} {tr₁ tr₂ : ExecTrace}
    (_hle : tr₁ ≤ tr₂) (hd : TraceDepthLe M tr₂) {m : DY.Bytes}
    (h : tr₁.append (NetE m) ≤ tr₂) : termDepth m ≤ M := by
  have hd1 := traceDepthLe_of_le h hd
  exact hd1.1 tr₁.length m (by
    rw [DY.Trace.getMessageSentAt_eq_1]
    rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq tr₁ (NetE m)])

/-! ## 2. Shared `decryptInMemory` / `PendingDecrypt` Simulation -/

/-- Projection of `PendingDecrypt` through `projTerm cfg`. -/
@[expose] noncomputable def projPendingDecrypt (cfg : ProjCfg) (p : PendingDecrypt) :
    PendingDecrypt :=
  { st := projTRState cfg p.st
    msg := projTRSignalMsg cfg p.msg
    c := projRecvChain cfg p.c
    c' := projRecvChain cfg p.c'
    ratcheted := p.ratcheted
    spqr' := projTerm cfg p.spqr'
    pqSalt := projTerm cfg p.pqSalt
    seed := projTerm cfg p.seed
    plaintext := projTerm cfg p.plaintext }

@[expose] def PendingDecryptSafe (cfg : ProjCfg) (trN tr0 : ExecTrace) (p : PendingDecrypt) :
    Prop :=
  TRStateSafe cfg trN tr0 p.st ∧
  TermSafe cfg trN tr0 p.msg.wire ∧
  TermSafe cfg trN tr0 p.msg.mac ∧
  TermSafe cfg trN tr0 p.msg.ratchetKey ∧
  TermSafe cfg trN tr0 p.msg.ciphertext ∧
  TermSafe cfg trN tr0 p.msg.pqRatchet ∧
  RecvChainSafe cfg trN tr0 p.c ∧
  RecvChainSafe cfg trN tr0 p.c' ∧
  TermSafe cfg trN tr0 p.spqr' ∧
  TermSafe cfg trN tr0 p.pqSalt ∧
  TermSafe cfg trN tr0 p.seed ∧
  TermSafe cfg trN tr0 p.plaintext ∧
  (∀ c ∈ p.st.recv, termDepth c.ratchetKey ≤ cfg.M) ∧
  termDepth p.c'.ratchetKey ≤ cfg.M

private theorem sim_ensureReceiverChain {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    {st0 : TRState} {theirPk : DY.Bytes} {res : TRState × RecvChain × Bool}
    (hst0 : TRStateSafe cfg trN tr0 st0)
    (hdrecv0 : ∀ c ∈ st0.recv, termDepth c.ratchetKey ≤ cfg.M)
    (hpk : TermSafe cfg trN tr0 theirPk) (hdpk : termDepth theirPk ≤ cfg.M)
    (hrun : ((ensureReceiverChain st0 theirPk).run trN).1 = some res) :
    ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).1 =
      some (projTRState cfg res.1, projRecvChain cfg res.2.1, res.2.2) ∧
    TraceRel cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val ∧
    TRStateSafe cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val res.1 ∧
    RecvChainSafe cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val res.2.1 ∧
    (∀ c ∈ res.1.recv, termDepth c.ratchetKey ≤ cfg.M) ∧
    termDepth res.2.1.ratchetKey ≤ cfg.M := by
  have hfind := projTerm_findRecvChain cfg hM (recv := st0.recv) (theirPk := theirPk)
    (fun c hc => ⟨(hst0.2.2.2.2.2.2.2 c hc).1.1, hdrecv0 c hc⟩) ⟨hpk.1, hdpk⟩
  unfold ensureReceiverChain at hrun ⊢
  have hrecv_eq : (projTRState cfg st0).recv = st0.recv.map (projRecvChain cfg) := rfl
  rw [hrecv_eq, ← hfind]
  cases hf : findRecvChain st0.recv theirPk with
  | some c =>
    rw [hf] at hrun
    simp only [Option.map_some, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢
    subst hrun
    have hc_mem : c ∈ st0.recv := List.mem_of_find?_eq_some hf
    exact ⟨rfl, hr, hst0, hst0.2.2.2.2.2.2.2 c hc_mem, hdrecv0, hdrecv0 c hc_mem⟩
  | none =>
    rw [hf] at hrun
    simp only [Option.map_none]
    obtain ⟨⟨st', c⟩, hdh1, hdh2, hdh_tr⟩ := run_bind_some hrun
    simp only [DY.Traceful.run_pure, Option.some.injEq] at hdh2 hdh_tr
    subst hdh2
    unfold dhRatchetStep at hdh1 hdh_tr
    have hrh := projTerm_recvHalfStep cfg (st := st0.toDRState) (theirPk := theirPk)
      (safeTerm_ne_baseA cfg hst0.2.2.2.1.1)
    cases hrhs : recvHalfStep st0.toDRState theirPk with
    | none => rw [hrhs, DY.Traceful.run_failure] at hdh1; cases hdh1
    | some rc =>
      rcases rc with ⟨rk1, c0⟩
      rw [hrhs] at hdh1 hdh_tr
      dsimp only at hdh1 hdh_tr
      obtain ⟨dhs, hrnd1, hrnd2, hrnd_tr⟩ := run_bind_some hdh1
      have ⟨hr1N, hr2N⟩ := run_genRand_eq 32 trN
      rw [hr1N] at hrnd1; injection hrnd1 with hdhs; subst hdhs
      rw [hr2N] at hrnd2 hrnd_tr
      simp only [DY.Traceful.run_pure, Option.some.injEq] at hrnd2 hrnd_tr
      injection hrnd2 with hst_eq hc_eq
      subst hst_eq; subst hc_eq
      have htrN_val : ((do let (st', c) ← dhRatchetStep st0 theirPk; pure (st', c, true)).run trN).2.val =
          trN.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrhs]; dsimp only
        rw [hdh_tr, hrnd_tr]
      have hrh0 : recvHalfStep (projTRState cfg st0).toDRState (projTerm cfg theirPk) =
          some (projTerm cfg rk1, projRecvChain cfg c0) := by
        change recvHalfStep (projDRState cfg st0.toDRState) (projTerm cfg theirPk) = _
        rw [← hrh, hrhs]; rfl
      have ⟨hr10, hr20⟩ := run_genRand_eq 32 tr0
      rw [hr.len_eq] at hr10
      have hdhs_safe : TermSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32)) (randTerm trN.length 32) :=
        termSafe_randTerm_ge cfg _ _ hr.base_le
      have hcc := projTerm_createChain cfg (rk := rk1) (theirPk := theirPk)
        (safeTerm_ne_baseA cfg hdhs_safe.1)
      have hr0_res :
          ((do let (st', c) ← dhRatchetStep (projTRState cfg st0) (projTerm cfg theirPk)
               pure (st', c, true)).run tr0).1 =
            some (projTRState cfg { st0 with
              rk := (createChain rk1 theirPk (randTerm trN.length 32)).1,
              dhs := randTerm trN.length 32,
              cks := (createChain rk1 theirPk (randTerm trN.length 32)).2,
              ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
              recv := pushRecvChain st0.recv c0 }, projRecvChain cfg c0, true) ∧
          ((do let (st', c) ← dhRatchetStep (projTRState cfg st0) (projTerm cfg theirPk)
               pure (st', c, true)).run tr0).2.val = tr0.append (RndE 32) := by
        unfold dhRatchetStep
        rw [hrh0]; dsimp only
        let st0P := projTRState cfg st0
        let pair0 : TRState × RecvChain :=
          ({ st0P with
              rk := (createChain (projTerm cfg rk1) (projTerm cfg theirPk) (randTerm trN.length 32)).1,
              dhs := randTerm trN.length 32,
              cks := (createChain (projTerm cfg rk1) (projTerm cfg theirPk) (randTerm trN.length 32)).2,
              ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
              recv := pushRecvChain st0P.recv (projRecvChain cfg c0) },
            projRecvChain cfg c0)
        have hstep1 := run_bind_eq (f := fun dhs =>
            let cc := createChain (projTerm cfg rk1) (projTerm cfg theirPk) dhs
            pure ({ st0P with
              rk := cc.1, dhs := dhs, cks := cc.2,
              ns := 0, pn := if st0P.ns = 0 then 0 else st0P.ns - 1, rIdx := st0P.rIdx + 2,
              recv := pushRecvChain st0P.recv (projRecvChain cfg c0) },
              projRecvChain cfg c0))
          hr10 hr20 (run_pure_eq pair0 (tr0.append (RndE 32))).1 (run_pure_eq pair0 (tr0.append (RndE 32))).2
        have hstep2 := run_bind_eq (f := fun x : TRState × RecvChain => pure (x.1, x.2, true))
          hstep1.1 hstep1.2
          (run_pure_eq (pair0.1, pair0.2, true) (tr0.append (RndE 32))).1
          (run_pure_eq (pair0.1, pair0.2, true) (tr0.append (RndE 32))).2
        refine ⟨?_, hstep2.2⟩
        rw [hstep2.1]; congr 1; congr 1
        dsimp only [pair0, st0P]
        unfold projTRState projDRState
        simp only [projTerm_randTerm] at hcc ⊢
        congr 1; congr 1
        · exact (congrArg Prod.fst hcc).symm
        · exact (congrArg Prod.snd hcc).symm
        · exact (projTerm_pushRecvChain cfg st0.recv c0).symm
      have hr' := traceRel_append_rnd hr 32
      have hleN : trN ≤ trN.append (RndE 32) := DY.Trace.append_le trN _
      have hle0 : tr0 ≤ tr0.append (RndE 32) := DY.Trace.append_le tr0 _
      have hst0' := trStateSafe_mono cfg hleN hle0 hst0
      have hpk' := termSafe_mono cfg hleN hle0 hpk
      have hrk1_c0 : rk1 = (createChain st0.rk theirPk st0.dhs).1 ∧
          c0 = { ratchetKey := theirPk, chainKey := (createChain st0.rk theirPk st0.dhs).2,
                 index := 0, rIdx := st0.rIdx + 2 } := by
        unfold recvHalfStep at hrhs
        split at hrhs
        · cases hrhs
        · injection hrhs with h; exact ⟨congrArg Prod.fst h |>.symm, congrArg Prod.snd h |>.symm⟩
      have hcc1 := termSafe_createChain cfg hst0'.2.2.1 hpk' hst0'.2.2.2.1
      have hrk1_safe : TermSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32)) rk1 := by
        rw [hrk1_c0.1]; exact hcc1.1
      have hc0_safe : RecvChainSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32)) c0 := by
        rw [hrk1_c0.2]; exact ⟨hpk', hcc1.2⟩
      have hcc2 := termSafe_createChain cfg hrk1_safe hpk' hdhs_safe
      have hpush_safe : ∀ c ∈ pushRecvChain st0.recv c0,
          RecvChainSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32)) c := by
        intro c hc
        have hmem : c ∈ st0.recv ++ [c0] := List.mem_of_mem_drop hc
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hst0'.2.2.2.2.2.2.2 c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hc0_safe
      have hpush_depth : ∀ c ∈ pushRecvChain st0.recv c0, termDepth c.ratchetKey ≤ cfg.M := by
        intro c hc
        have hmem : c ∈ st0.recv ++ [c0] := List.mem_of_mem_drop hc
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hdrecv0 c h1
        · simp only [List.mem_singleton] at h2; subst h2; rw [hrk1_c0.2]; exact hdpk
      refine ⟨hr0_res.1, ?_, ?_, ?_, hpush_depth, by rw [hrk1_c0.2]; exact hdpk⟩
      · rw [htrN_val, hr0_res.2]; exact hr'
      · rw [htrN_val, hr0_res.2]
        exact ⟨hst0'.1, hst0'.2.1, hcc2.1, hdhs_safe, hcc2.2, hst0'.2.2.2.2.2.1, hst0'.2.2.2.2.2.2.1,
          hpush_safe⟩
      · rw [htrN_val, hr0_res.2]; exact hc0_safe

private theorem sim_verifyMacAndDecrypt {cfg : ProjCfg} {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {trN tr0 : ExecTrace}
    (hct_safe : TermSafe cfg trN tr0 msg.ciphertext)
    (hrun : ((verifyMacAndDecrypt st msg pqSalt seed).run trN).1 = some pt) :
    ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).1 = some (projTerm cfg pt) ∧
    ((verifyMacAndDecrypt st msg pqSalt seed).run trN).2.val = trN ∧
    ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).2.val = tr0 ∧
    TermSafe cfg trN tr0 pt ∧
    ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b) := by
  unfold verifyMacAndDecrypt at hrun ⊢
  obtain ⟨_, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hmac, htr_g⟩ := run_guard_some h1
  rw [htr_g] at h2 htr1
  have hdec : (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext : Option DY.Bytes) = some pt := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h2
    rw [DY.Traceful.run_mk] at h2
    exact h2
  have htrN_eq : ((verifyMacAndDecrypt st msg pqSalt seed).run trN).2.val = trN := by
    unfold verifyMacAndDecrypt; rw [htr1]
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]
  have hmk := projTerm_trMsgKeys cfg pqSalt seed
  have hmac0 : (projTRSignalMsg cfg msg).mac =
      computeMac (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).macKey
        (projTRState cfg st).peerIk (projTRState cfg st).myIk (projTRSignalMsg cfg msg).wire := by
    dsimp only [projTRSignalMsg, projTRState, projDRState]
    rw [hmac, projTerm_computeMac, ← hmk]
  have hdec0 : (DY.SymEnc.symDec
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv
      (projTRSignalMsg cfg msg).ciphertext : Option DY.Bytes) = some (projTerm cfg pt) := by
    dsimp only [projTRSignalMsg]
    rw [← hmk]; dsimp only
    exact projTerm_symDec_some cfg hdec
  have ⟨hg1, hg2⟩ := run_guard_of hmac0 tr0
  have hlift : ((liftM (DY.SymEnc.symDec
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv
      (projTRSignalMsg cfg msg).ciphertext) : Traceful DY.Bytes).run tr0).1 = some (projTerm cfg pt) ∧
      ((liftM (DY.SymEnc.symDec
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv
      (projTRSignalMsg cfg msg).ciphertext) : Traceful DY.Bytes).run tr0).2.val = tr0 := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]; exact ⟨hdec0, rfl⟩
  have hres := run_bind_eq (f := fun _ => (liftM (DY.SymEnc.symDec
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv
      (projTRSignalMsg cfg msg).ciphertext) : Traceful DY.Bytes)) hg1 hg2 hlift.1 hlift.2
  exact ⟨hres.1, htrN_eq, hres.2, termSafe_symDec cfg hct_safe hdec,
    ⟨_, _, hmac⟩⟩

private theorem sim_decryptInMemory {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PendingDecrypt}
    (hst0 : TRStateSafe cfg trN tr0 st0)
    (hdrecv0 : ∀ c ∈ st0.recv, termDepth c.ratchetKey ≤ cfg.M)
    (hmsg_safe : TermSafe cfg trN tr0 msg.wire ∧ TermSafe cfg trN tr0 msg.mac ∧
      TermSafe cfg trN tr0 msg.ratchetKey ∧ TermSafe cfg trN tr0 msg.ciphertext ∧
      TermSafe cfg trN tr0 msg.pqRatchet)
    (hdpk : termDepth msg.ratchetKey ≤ cfg.M)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).1 = some p)
    (hd_after : TraceDepthLe cfg.M ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val) :
    ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).1 =
      some (projPendingDecrypt cfg p) ∧
    TraceRel cfg ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
      ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val ∧
    PendingDecryptSafe cfg ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
      ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val p ∧
    ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b) := by
  unfold decryptInMemory at hrun hd_after ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have ⟨h1_0, hr1, hst1, hc1, hdrecv1, hdc1⟩ :=
    sim_ensureReceiverChain hM hr hst0 hdrecv0 hmsg_safe.2.2.1 hdpk h1
  set trN1 := ((ensureReceiverChain st0 msg.ratchetKey).run trN).2.val
  set tr01 := ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg msg.ratchetKey)).run tr0).2.val
  have hleN01 : trN ≤ trN1 := run_le _ trN
  have hle001 : tr0 ≤ tr01 := run_le _ tr0
  have hmsg1 : TermSafe cfg trN1 tr01 msg.wire ∧ TermSafe cfg trN1 tr01 msg.mac ∧
      TermSafe cfg trN1 tr01 msg.ratchetKey ∧ TermSafe cfg trN1 tr01 msg.ciphertext ∧
      TermSafe cfg trN1 tr01 msg.pqRatchet :=
    ⟨termSafe_mono cfg hleN01 hle001 hmsg_safe.1, termSafe_mono cfg hleN01 hle001 hmsg_safe.2.1,
     termSafe_mono cfg hleN01 hle001 hmsg_safe.2.2.1, termSafe_mono cfg hleN01 hle001 hmsg_safe.2.2.2.1,
     termSafe_mono cfg hleN01 hle001 hmsg_safe.2.2.2.2⟩
  dsimp only at h2 htr1
  cases hcmk : consumeMessageKey c msg.counter with
  | none => rw [hcmk, DY.Traceful.run_failure] at h2; cases h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩
    rw [hcmk] at h2 htr1; dsimp only at h2 htr1
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      rw [hspqr] at h2 htr1; dsimp only at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
      have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq key trN1
      rw [hsnd2] at h4 htr2
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some h4
      obtain ⟨hpq, htr_rcv⟩ := run_receiveMessage_some h5
      rw [htr_rcv] at h6 htr3
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some h6
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h8 htr4
      subst h8
      have htrN_final : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val =
          trN1.append (NetE key) := by
        unfold decryptInMemory
        rw [htr1, htr2, htr3, htr4]
        have hvd := (sim_verifyMacAndDecrypt (tr0 := tr01) (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.le_refl _) hmsg1.2.2.2.1) h7).2.1
        exact hvd
      have hd_after' : TraceDepthLe cfg.M (trN1.append (NetE key)) := by
        have htmp := htrN_final; unfold decryptInMemory at htmp; rwa [htmp] at hd_after
      have hd_key : termDepth key ≤ cfg.M :=
        hd_after'.1 trN1.length key (by
          rw [DY.Trace.getMessageSentAt_eq_1]
          rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN1 (NetE key)])
      have hspqr_safe := termSafe_spqrRecv cfg hst1.2.2.2.2.2.2.1 hmsg1.2.2.2.2 hspqr
      have hr2 := traceRel_append_net hr1 hspqr_safe.2 hd_key
      set trN2 := trN1.append (NetE key)
      set tr02 := tr01.append (NetE (projTerm cfg key))
      have hleN12 : trN1 ≤ trN2 := DY.Trace.append_le trN1 _
      have hle012 : tr01 ≤ tr02 := DY.Trace.append_le tr01 _
      have hpq_safe : TermSafe cfg trN2 tr02 pqSalt :=
        termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr2 hpq)
      have hmsg2_ct : TermSafe cfg trN2 tr02 msg.ciphertext :=
        termSafe_mono cfg hleN12 hle012 hmsg1.2.2.2.1
      have ⟨hv1, hv2N, hv20, hpt_safe, hmac_trunc⟩ := sim_verifyMacAndDecrypt (tr0 := tr02) hmsg2_ct h7
      have hcmk0 : consumeMessageKey (projRecvChain cfg c) msg.counter =
          some (projTerm cfg seed, projRecvChain cfg c') := by
        rw [← projTerm_consumeMessageKey, hcmk]; rfl
      have hspqr0 : DY.Spqr.spqrRecv (projTRState cfg st).spqr (projTRSignalMsg cfg msg).pqRatchet spqrMsgIdx =
          some (projTerm cfg spqr', projTerm cfg key) := by
        dsimp only [projTRState, projTRSignalMsg]
        rw [← projTerm_spqrRecv, hspqr]; rfl
      have ⟨hs0_1, hs0_2⟩ := run_sendMessage_eq (projTerm cfg key) tr01
      have ⟨hrcv0_1, hrcv0_2⟩ := run_receiveMessage_of (hr2.net_proj pqIdx pqSalt hpq)
      have h0_v := run_bind_eq (f := fun pt0 => pure ({
          st := projTRState cfg st, msg := projTRSignalMsg cfg msg,
          c := projRecvChain cfg c, c' := projRecvChain cfg c', ratcheted,
          spqr' := projTerm cfg spqr', pqSalt := projTerm cfg pqSalt,
          seed := projTerm cfg seed, plaintext := pt0 } : PendingDecrypt))
        hv1 hv20
        (run_pure_eq (projPendingDecrypt cfg { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) tr02).1
        (run_pure_eq (projPendingDecrypt cfg { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) tr02).2
      have h0_r := run_bind_eq (f := fun pqSalt0 => do
          let pt0 ← verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg) pqSalt0 (projTerm cfg seed)
          pure ({
            st := projTRState cfg st, msg := projTRSignalMsg cfg msg,
            c := projRecvChain cfg c, c' := projRecvChain cfg c', ratcheted,
            spqr' := projTerm cfg spqr', pqSalt := pqSalt0,
            seed := projTerm cfg seed, plaintext := pt0 } : PendingDecrypt))
        hrcv0_1 hrcv0_2 h0_v.1 h0_v.2
      have h0_tail := run_bind_eq (f := fun _ => do
          let pqSalt0 ← DY.Network.receiveMessage pqIdx
          let pt0 ← verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg) pqSalt0 (projTerm cfg seed)
          pure ({
            st := projTRState cfg st, msg := projTRSignalMsg cfg msg,
            c := projRecvChain cfg c, c' := projRecvChain cfg c', ratcheted,
            spqr' := projTerm cfg spqr', pqSalt := pqSalt0,
            seed := projTerm cfg seed, plaintext := pt0 } : PendingDecrypt))
        hs0_1 hs0_2 h0_r.1 h0_r.2
      have h0_full :
          ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).1 =
            some (projPendingDecrypt cfg { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) ∧
          ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val =
            tr02 := by
        unfold decryptInMemory
        exact run_bind_eq h1_0 rfl
          (by dsimp only [projTRSignalMsg] at hcmk0 hspqr0 ⊢; rw [hcmk0]; dsimp only; rw [hspqr0]; exact h0_tail.1)
          (by dsimp only [projTRSignalMsg] at hcmk0 hspqr0 ⊢; rw [hcmk0]; dsimp only; rw [hspqr0]; exact h0_tail.2)
      have hseed_c' : TermSafe cfg trN2 tr02 seed ∧ RecvChainSafe cfg trN2 tr02 c' ∧
          c'.ratchetKey = c.ratchetKey := by
        unfold consumeMessageKey at hcmk
        split at hcmk; cases hcmk
        split at hcmk; cases hcmk
        split at hcmk; cases hcmk
        injection hcmk with hsc
        have hck := termSafe_kdfCk cfg (termSafe_chainKeyAt cfg (termSafe_mono cfg hleN12 hle012 hc1.2)
          (msg.counter.toNat - c.index.toNat))
        have hsc1 : (kdfCk (chainKeyAt c.chainKey (msg.counter.toNat - c.index.toNat))).2 = seed :=
          congrArg Prod.fst hsc
        have hsc2 : ({ c with
            chainKey := (kdfCk (chainKeyAt c.chainKey (msg.counter.toNat - c.index.toNat))).1,
            index := msg.counter + 1 } : RecvChain) = c' := congrArg Prod.snd hsc
        refine ⟨by rw [← hsc1]; exact hck.2, ?_, ?_⟩
        · rw [← hsc2]; exact ⟨termSafe_mono cfg hleN12 hle012 hc1.1, hck.1⟩
        · rw [← hsc2]
      have htrN_unf := htrN_final; unfold decryptInMemory at htrN_unf
      have h0_unf1 := h0_full.1; unfold decryptInMemory at h0_unf1
      have h0_unf2 := h0_full.2; unfold decryptInMemory at h0_unf2
      refine ⟨h0_unf1, ?_, ?_, hmac_trunc⟩
      · rw [htrN_unf, h0_unf2]; exact hr2
      · rw [htrN_unf, h0_unf2]
        exact ⟨trStateSafe_mono cfg hleN12 hle012 hst1,
          termSafe_mono cfg hleN12 hle012 hmsg1.1,
          termSafe_mono cfg hleN12 hle012 hmsg1.2.1,
          termSafe_mono cfg hleN12 hle012 hmsg1.2.2.1,
          hmsg2_ct,
          termSafe_mono cfg hleN12 hle012 hmsg1.2.2.2.2,
          ⟨termSafe_mono cfg hleN12 hle012 hc1.1, termSafe_mono cfg hleN12 hle012 hc1.2⟩,
          hseed_c'.2.1,
          termSafe_mono cfg hleN12 hle012 hspqr_safe.1,
          hpq_safe, hseed_c'.1, hpt_safe, hdrecv1, by rw [hseed_c'.2.2]; exact hdc1⟩

private theorem sim_pendingLogRatchet {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (me : Participant) {p : PendingDecrypt}
    (hp : PendingDecryptSafe cfg trN tr0 p) :
    ((p.logRatchet me).run trN).1 = some () ∧
    (((projPendingDecrypt cfg p).logRatchet me).run tr0).1 = some () ∧
    TraceRel cfg ((p.logRatchet me).run trN).2.val
      (((projPendingDecrypt cfg p).logRatchet me).run tr0).2.val := by
  unfold PendingDecrypt.logRatchet
  dsimp only [projPendingDecrypt]
  by_cases hrat : p.ratcheted = true
  · simp only [hrat, ↓reduceIte]
    have ⟨e1N, e2N⟩ := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) trN
    have ⟨e3N, e4N⟩ := run_logEvent_eq (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
      (trN.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))))
    have hN := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2)))
      e1N e2N e3N e4N
    have hdhs_ne : p.st.dhs ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hp.1.2.2.2.1.1
    have hdhpk : projTerm cfg (DY.DiffieHellman.dhPk p.st.dhs) =
        DY.DiffieHellman.dhPk (projTerm cfg p.st.dhs) := by
      rw [projTerm_dhPk]; simp [hdhs_ne]
    have ⟨e10, e20⟩ := run_logEvent_eq
      (TREvent.DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey
        (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs)) tr0
    have ⟨e30, e40⟩ := run_logEvent_eq
      (TREvent.HonestDH ((projTRState cfg p.st).sessionInfo me) (projTRState cfg p.st).dhs
        ((projTRState cfg p.st).rIdx - 2))
      (tr0.append (TREvE (.DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey
        (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs))))
    have h0 := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent (TREvent.HonestDH ((projTRState cfg p.st).sessionInfo me) (projTRState cfg p.st).dhs ((projTRState cfg p.st).rIdx - 2)))
      e10 e20 e30 e40
    have hr1 : TraceRel cfg
        (trN.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))))
        (tr0.append (TREvE (.DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey
          (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs)))) := by
      have htmp := traceRel_append_trEv hr
        (ev := .DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))
        ⟨hp.2.2.2.1, termSafe_dhPk cfg hp.1.2.2.2.1.1 hp.1.2.2.2.1.2.2.1⟩
      have heq : projTREvent cfg (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) =
          .DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey
            (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs) := by
        simp [projTREvent, projTRState, projDRState, projTRSignalMsg, hdhpk]
      rw [heq] at htmp; exact htmp
    have hr2 : TraceRel cfg
        ((trN.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)))).append
          (TREvE (.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))))
        ((tr0.append (TREvE (.DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey
            (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs)))).append
          (TREvE (.HonestDH ((projTRState cfg p.st).sessionInfo me)
            (projTRState cfg p.st).dhs ((projTRState cfg p.st).rIdx - 2)))) := by
      have hleN := DY.Trace.append_le trN (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)))
      have hle0 := DY.Trace.append_le tr0 (TREvE (.DHRatchet me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs)))
      exact traceRel_append_trEv hr1
        (ev := .HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
        ⟨termSafe_mono cfg hleN hle0 hp.1.2.2.2.2.2.1, termSafe_mono cfg hleN hle0 hp.1.2.2.2.1⟩
    exact ⟨hN.1, h0.1, by rw [hN.2, h0.2]; exact hr2⟩
  · have hrf : p.ratcheted = false := Bool.eq_false_iff.mpr hrat
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, DY.Traceful.run_pure]
    exact ⟨trivial, trivial, hr⟩

private theorem sim_logSkippedKeys {cfg : ProjCfg} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (trN tr0 : ExecTrace),
      TraceRel cfg trN tr0 →
      TermSafe cfg trN tr0 s.sid →
      TermSafe cfg trN tr0 pk →
      TermSafe cfg trN tr0 ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run trN).1 = some () ∧
      ((logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (projTerm cfg ck) n k).run tr0).1 = some () ∧
      TraceRel cfg
        ((logSkippedKeys s pk rIdx srcIdx ck n k).run trN).2.val
        ((logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (projTerm cfg ck) n k).run tr0).2.val
  | 0, _, _, trN, tr0, hr, _, _, _ => by
    simp only [logSkippedKeys, DY.Traceful.run_pure]; exact ⟨trivial, trivial, hr⟩
  | k + 1, ck, n, trN, tr0, hr, hs, hpk, hck => by
    simp only [logSkippedKeys]
    have hkc := termSafe_kdfCk cfg hck
    have hpck := projTerm_kdfCk cfg ck
    have ⟨e1N, e2N⟩ := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) trN
    have ⟨e10, e20⟩ := run_logEvent_eq
      (TREvent.SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (kdfCk (projTerm cfg ck)).2 rIdx srcIdx) tr0
    have hr1 : TraceRel cfg (trN.append (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx)))
        (tr0.append (TREvE (.SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (kdfCk (projTerm cfg ck)).2 rIdx srcIdx))) := by
      have htmp := traceRel_append_trEv hr (ev := .SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) ⟨hs, hpk, hkc.2⟩
      have heq : projTREvent cfg (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) =
          .SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (kdfCk (projTerm cfg ck)).2 rIdx srcIdx := by
        dsimp only [projTREvent]
        rw [← congrArg Prod.snd hpck]
      rw [heq] at htmp; exact htmp
    have hleN := DY.Trace.append_le trN (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx))
    have hle0 := DY.Trace.append_le tr0 (TREvE (.SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (kdfCk (projTerm cfg ck)).2 rIdx srcIdx))
    have ⟨ih1, ih2, ih3⟩ := sim_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _ _ hr1
      (termSafe_mono cfg hleN hle0 hs) (termSafe_mono cfg hleN hle0 hpk) (termSafe_mono cfg hleN hle0 hkc.1)
    have hp1 : projTerm cfg (kdfCk ck).1 = (kdfCk (projTerm cfg ck)).1 := congrArg Prod.fst hpck
    rw [hp1] at ih2 ih3
    have hN := run_bind_eq (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) e1N e2N ih1 rfl
    have h0 := run_bind_eq (f := fun _ => logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (kdfCk (projTerm cfg ck)).1 (n + 1) k) e10 e20 ih2 rfl
    exact ⟨hN.1, h0.1, by rw [hN.2, h0.2]; exact ih3⟩

private theorem sim_pendingCommit {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (me : Participant)
    (parentStateIdx : Option Nat) {p : PendingDecrypt}
    (hp : PendingDecryptSafe cfg trN tr0 p) :
    ∃ idx : Nat,
      ((p.commit me parentStateIdx).run trN).1 = some idx ∧
      (((projPendingDecrypt cfg p).commit me parentStateIdx).run tr0).1 = some idx ∧
      TraceRel cfg ((p.commit me parentStateIdx).run trN).2.val
        (((projPendingDecrypt cfg p).commit me parentStateIdx).run tr0).2.val := by
  have htail : ∀ (lineageIdx : Nat),
      ∃ idx : Nat,
        ((do
          logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
            p.c.index (p.msg.counter.toNat - p.c.index.toNat)
          DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
          logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
            lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run trN).1 = some idx ∧
        ((do
          logSkippedKeys ((projTRState cfg p.st).sessionInfo me) (projTRSignalMsg cfg p.msg).ratchetKey
            (projRecvChain cfg p.c).rIdx lineageIdx (projRecvChain cfg p.c).chainKey
            (projRecvChain cfg p.c).index ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat)
          DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg p.st).peer
            (projTRSignalMsg cfg p.msg).ratchetKey (projTRSignalMsg cfg p.msg).counter (projTerm cfg p.plaintext))
          logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed)
            (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx
            lineageIdx { projTRState cfg p.st with
              recv := setRecvChain (projTRState cfg p.st).recv (projRecvChain cfg p.c'),
              spqr := projTerm cfg p.spqr' }).run tr0).1 = some idx ∧
        TraceRel cfg
          ((do
            logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
              p.c.index (p.msg.counter.toNat - p.c.index.toNat)
            DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
            logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
              lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run trN).2.val
          ((do
            logSkippedKeys ((projTRState cfg p.st).sessionInfo me) (projTRSignalMsg cfg p.msg).ratchetKey
              (projRecvChain cfg p.c).rIdx lineageIdx (projRecvChain cfg p.c).chainKey
              (projRecvChain cfg p.c).index ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat)
            DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg p.st).peer
              (projTRSignalMsg cfg p.msg).ratchetKey (projTRSignalMsg cfg p.msg).counter (projTerm cfg p.plaintext))
            logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed)
              (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx
              lineageIdx { projTRState cfg p.st with
                recv := setRecvChain (projTRState cfg p.st).recv (projRecvChain cfg p.c'),
                spqr := projTerm cfg p.spqr' }).run tr0).2.val := by
    intro lineageIdx
    have ⟨hsk1, hsk2, hr1⟩ := sim_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
      lineageIdx (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index trN tr0 hr
      hp.1.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.1.2
    set trN1 := ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
      p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run trN).2.val
    set tr01 := ((logSkippedKeys (projSessionInfo cfg (p.st.sessionInfo me)) (projTerm cfg p.msg.ratchetKey)
      p.c.rIdx lineageIdx (projTerm cfg p.c.chainKey) p.c.index
      (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
    have hleN01 : trN ≤ trN1 := run_le _ trN
    have hle001 : tr0 ≤ tr01 := run_le _ tr0
    have ⟨e1N, e2N⟩ := run_logEvent_eq (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext) trN1
    have ⟨e10, e20⟩ := run_logEvent_eq
      (projTREvent cfg (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)) tr01
    have hr2 := traceRel_append_trEv hr1
      (ev := .Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      ⟨termSafe_mono cfg hleN01 hle001 hp.2.2.2.1, termSafe_mono cfg hleN01 hle001 hp.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hleN02 := DY.Trace.le_trans _ _ _ hleN01
      (DY.Trace.append_le trN1 (TREvE (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)))
    have hle002 := DY.Trace.le_trans _ _ _ hle001
      (DY.Trace.append_le tr01 (TREvE (projTREvent cfg (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext))))
    have ⟨e3N, e4N⟩ := run_logEvent_eq
      (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)
      (trN1.append (TREvE (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)))
    have ⟨e30, e40⟩ := run_logEvent_eq
      (projTREvent cfg (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx))
      (tr01.append (TREvE (projTREvent cfg (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext))))
    have hr3 := traceRel_append_trEv hr2
      (ev := .MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)
      ⟨termSafe_mono cfg hleN02 hle002 hp.1.2.2.2.2.2.1,
       termSafe_mono cfg hleN02 hle002 hp.2.2.2.2.2.2.2.2.2.2.1,
       termSafe_mono cfg hleN02 hle002 hp.2.2.2.2.2.2.2.2.2.1⟩
    have hleN03 := DY.Trace.le_trans _ _ _ hleN02
      (DY.Trace.append_le _ (TREvE (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)))
    have hle003 := DY.Trace.le_trans _ _ _ hle002
      (DY.Trace.append_le _ (TREvE (projTREvent cfg (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx))))
    let stNext : TRState := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
    have hstNext_proj : projTRState cfg stNext =
        { projTRState cfg p.st with
          recv := setRecvChain (projTRState cfg p.st).recv (projRecvChain cfg p.c'),
          spqr := projTerm cfg p.spqr' } := by
      unfold stNext projTRState projDRState; dsimp only
      congr 1; congr 1
      exact projTerm_setRecvChain cfg hM
        (fun c hc => ⟨(hp.1.2.2.2.2.2.2.2 c hc).1.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc⟩)
        ⟨hp.2.2.2.2.2.2.2.1.1.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    set trN2 := trN1.append (TREvE (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext))
    set tr02 := tr01.append (TREvE (projTREvent cfg (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)))
    set trN3 := trN2.append (TREvE (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx))
    set tr03 := tr02.append (TREvE (projTREvent cfg (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)))
    have hstNext_safe : TRStateSafe cfg trN3 tr03 stNext := by
      have hst3 := trStateSafe_mono cfg hleN03 hle003 hp.1
      refine ⟨hst3.1, hst3.2.1, hst3.2.2.1, hst3.2.2.2.1, hst3.2.2.2.2.1, hst3.2.2.2.2.2.1,
        termSafe_mono cfg hleN03 hle003 hp.2.2.2.2.2.2.2.2.1, fun c hc => ?_⟩
      unfold setRecvChain at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      split
      · exact ⟨termSafe_mono cfg hleN03 hle003 hp.2.2.2.2.2.2.2.1.1,
               termSafe_mono cfg hleN03 hle003 hp.2.2.2.2.2.2.2.1.2⟩
      · exact hst3.2.2.2.2.2.2.2 c0 hc0
    have ⟨s1N, s2N⟩ := run_storeLocalState_eq me stNext trN3
    have ⟨s10, s20⟩ := run_storeLocalState_eq me (projTRState cfg stNext) tr03
    have hr4 := traceRel_append_trSt hr3 me hstNext_safe
    have hN_s := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me stNext) e3N e4N s1N s2N
    have hN_e := run_bind_eq (f := fun _ => logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx stNext) e1N e2N hN_s.1 hN_s.2
    have hN := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx stNext) hsk1 rfl hN_e.1 hN_e.2
    have h0_s := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me (projTRState cfg stNext)) e30 e40 s10 s20
    have h0_e := run_bind_eq (f := fun _ => logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed) (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx lineageIdx (projTRState cfg stNext)) e10 e20 h0_s.1 h0_s.2
    have h0 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg p.st).peer (projTRSignalMsg cfg p.msg).ratchetKey (projTRSignalMsg cfg p.msg).counter (projTerm cfg p.plaintext))
        logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed) (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx lineageIdx (projTRState cfg stNext)) hsk2 rfl h0_e.1 h0_e.2
    refine ⟨trN3.length, ?_, ?_, ?_⟩
    · exact hN.1
    · rw [← hstNext_proj, ← hr3.len_eq]; exact h0.1
    · rw [← hstNext_proj, hN.2]
      have h02 : ((do
        logSkippedKeys ((projTRState cfg p.st).sessionInfo me) (projTRSignalMsg cfg p.msg).ratchetKey
          (projRecvChain cfg p.c).rIdx lineageIdx (projRecvChain cfg p.c).chainKey
          (projRecvChain cfg p.c).index ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg p.st).peer
          (projTRSignalMsg cfg p.msg).ratchetKey (projTRSignalMsg cfg p.msg).counter (projTerm cfg p.plaintext))
        logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed)
          (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx
          lineageIdx (projTRState cfg stNext)).run tr0).2.val =
        tr03.append (TRStE me (projTRState cfg stNext)) := h0.2
      rw [h02]; exact hr4
  unfold PendingDecrypt.commit
  cases parentStateIdx with
  | some idx => exact htail idx
  | none =>
    dsimp only [projPendingDecrypt]
    have ⟨tl1N, tl2N⟩ := run_traceLength_eq trN
    have ⟨tl10, tl20⟩ := run_traceLength_eq tr0
    rw [hr.len_eq] at tl10
    obtain ⟨idx, h1, h2, h3⟩ := htail (trN.length + (p.msg.counter.toNat - p.c.index.toNat) + 2)
    have hN := run_bind_eq (f := fun l => do
      logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
        p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
      DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
        (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
        { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }) tl1N tl2N h1 rfl
    have h0 := run_bind_eq (f := fun l => do
      logSkippedKeys ((projTRState cfg p.st).sessionInfo me) (projTRSignalMsg cfg p.msg).ratchetKey
        (projRecvChain cfg p.c).rIdx (l + ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat) + 2)
        (projRecvChain cfg p.c).chainKey (projRecvChain cfg p.c).index
        ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat)
      DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg p.st).peer
        (projTRSignalMsg cfg p.msg).ratchetKey (projTRSignalMsg cfg p.msg).counter (projTerm cfg p.plaintext))
      logMessageKeyAndStore me ((projTRState cfg p.st).sessionInfo me) .receiver (projTerm cfg p.seed)
        (projTerm cfg p.pqSalt) (projTRSignalMsg cfg p.msg).counter (projRecvChain cfg p.c).rIdx
        (l + ((projTRSignalMsg cfg p.msg).counter.toNat - (projRecvChain cfg p.c).index.toNat) + 2)
        { (projTRState cfg p.st) with
          recv := setRecvChain (projTRState cfg p.st).recv (projRecvChain cfg p.c'),
          spqr := projTerm cfg p.spqr' }) tl10 tl20 h2 rfl
    exact ⟨idx, hN.1, h0.1, by rw [hN.2, h0.2]; exact h3⟩

/-! ## 3. All 9 Reachable Step Simulations + `messageEncryptAbort_ok_false` -/

/-- `messageEncryptAbort` always returns `none` (`ok = false`), so it never occurs in `RunMatchesKeygen`. -/
theorem messageEncryptAbort_ok_false (me : Participant) (stateIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, messageEncryptAbort]
  rw [DY.Traceful.run_bind]
  cases ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr) with
  | mk o tr1 =>
    cases o with
    | none => rfl
    | some _ =>
      dsimp only
      rw [DY.Traceful.run_bind]
      have ⟨h1, h2⟩ := run_genRand_eq 32 tr1.val
      cases hgr : (DY.Random.genRand 32).run tr1.val with
      | mk o2 tr2 =>
        cases o2 with
        | none => rfl
        | some _ => dsimp only; rw [DY.Traceful.run_failure]; rfl

/-- Step 1: `.network msg`. -/
theorem sim_network {cfg : ProjCfg} {trN tr0 : ExecTrace} {msg : DY.Bytes}
    (hr : TraceRel cfg trN tr0)
    (hpre : (Step.network msg).PreCond trN)
    (hd_next : TraceDepthLe cfg.M ((Step.network msg).next trN)) :
    (projStep cfg (.network msg)).PreCond tr0 ∧
    (projStep cfg (.network msg)).LocalOk tr0 ∧
    (projStep cfg (.network msg)).ok tr0 = true ∧
    TraceRel cfg ((Step.network msg).next trN) ((projStep cfg (.network msg)).next tr0) := by
  rw [step_network_preCond] at hpre
  have hinv := traceRel_attackerKnows_fwd hr hpre
  have hd_msg : termDepth msg ≤ cfg.M := by
    rw [step_network_next] at hd_next
    exact hd_next.1 trN.length msg (by
      rw [DY.Trace.getMessageSentAt_eq_1]
      rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN (NetE msg)])
  refine ⟨?_, trivial, step_network_ok _ _, ?_⟩
  · unfold projStep; rw [step_network_preCond]; exact hinv.2.2.2.2
  · unfold projStep; rw [step_network_next, step_network_next]
    exact traceRel_append_net hr (termSafe_of_projKnowsInv cfg hinv) hd_msg

private theorem encodeEC_ne_encodeKEM (a b : DY.Bytes) : encodeEC a ≠ encodeKEM b := by
  intro h
  have h1 := (concat_inj h).1
  dsimp only [DY.Libsignal.TripleRatchet.litByte, DY.Literal.literalToBytes] at h1
  have hlit := DY.BytesView.pack_inj.mp h1
  have h0 : DY.Libsignal.PQXDH.ecKeyType = DY.Libsignal.PQXDH.kemKeyType := by
    have := congrArg (fun x : DY.Literal.Literal.SubF DY.Bytes => x.lit.data[0]?) hlit
    simp at this; exact this
  exact absurd h0 (by decide)

/-- Step 2: `.aliceStart a b idStateIdx regIdxB h`. -/
theorem sim_aliceStart {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hr : TraceRel cfg trN tr0) (hNe : cfg.ks.alice ≠ cfg.ks.bob) (hb : b = cfg.ks.bob)
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok trN = true)
    (hNotOt : trN.getMessageSentAt h.pqpkSig ≠ some ProjCfg.extraSigOtB)
    (hd_next : TraceDepthLe cfg.M ((Step.aliceStart a b idStateIdx regIdxB h).next trN)) :
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).PreCond tr0 ∧
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).LocalOk tr0 ∧
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).ok tr0 = true ∧
    TraceRel cfg ((Step.aliceStart a b idStateIdx regIdxB h).next trN)
      ((projStep cfg (.aliceStart a b idStateIdx regIdxB h)).next tr0) ∧
    (∀ i ∈ [h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList, (trN.getMessageSentAt i).isSome = true) := by
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  have hok' : ((aliceStart a b idStateIdx regIdxB h).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.aliceStart a b idStateIdx regIdxB h).next trN =
      ((aliceStart a b idStateIdx regIdxB h).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) trN
  have hnext0_eq : (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).next tr0 =
      ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr0
  unfold aliceStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun
  unfold aliceHandshake at hhs1
  obtain ⟨ikA, hk1, hk2, hk_tr⟩ := run_bind_some hhs1
  obtain ⟨hStA, hStA_tr⟩ := run_getKey_some hk1
  rw [hStA_tr] at hk2 hk_tr
  obtain ⟨⟨ikB, vkB⟩, hl1, hl2, hl_tr⟩ := run_bind_some hk2
  obtain ⟨⟨hon, hIdB⟩, hIdB_tr⟩ := run_lookupIdentity_some hl1
  rw [hIdB_tr] at hl2 hl_tr
  obtain ⟨spk, hr1, hr2, hr_tr1⟩ := run_bind_some hl2
  obtain ⟨hspk_net, hspk_tr⟩ := run_receiveMessage_some hr1
  rw [hspk_tr] at hr2 hr_tr1
  obtain ⟨spkSig, hr3, hr4, hr_tr2⟩ := run_bind_some hr2
  obtain ⟨hspkSig_net, hspkSig_tr⟩ := run_receiveMessage_some hr3
  rw [hspkSig_tr] at hr4 hr_tr2
  obtain ⟨pqpk, hr5, hr6, hr_tr3⟩ := run_bind_some hr4
  obtain ⟨hpqpk_net, hpqpk_tr⟩ := run_receiveMessage_some hr5
  rw [hpqpk_tr] at hr6 hr_tr3
  obtain ⟨pqpkSig, hr7, hr8, hr_tr4⟩ := run_bind_some hr6
  obtain ⟨hpqpkSig_net, hpqpkSig_tr⟩ := run_receiveMessage_some hr7
  rw [hpqpkSig_tr] at hr8 hr_tr4
  obtain ⟨_, hv1, hv2, hv_tr1⟩ := run_bind_some hr8
  obtain ⟨hverSpk, hverSpk_tr⟩ := run_guard_some hv1
  rw [hverSpk_tr] at hv2 hv_tr1
  obtain ⟨_, hv3, hv4, hv_tr2⟩ := run_bind_some hv2
  obtain ⟨hverPq, hverPq_tr⟩ := run_guard_some hv3
  rw [hverPq_tr] at hv4 hv_tr2
  obtain ⟨opk, hopk_spec, hop2, hop_tr⟩ :
      ∃ opk : Option DY.Bytes,
        ((∀ i, h.opk = some i → ∃ o', opk = some o' ∧ trN.getMessageSentAt i = some o') ∧
        (h.opk = none → opk = none) ∧
        (∀ o', opk = some o' → ProjKnowsInv cfg trN tr0 o')) ∧
        ((do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run trN).1 = some o ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val =
          ((do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run trN).2.val := by
    have hbase : ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val =
        ((have __do_jp := fun opk : Option DY.Bytes => do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)
          match h.opk with
          | some i => do let o' ← DY.Network.receiveMessage i; let opk ← pure (some o'); __do_jp opk
          | none => do let opk ← pure none; __do_jp opk).run trN).2.val := by
      unfold aliceHandshake
      rw [hk_tr, hl_tr, hr_tr1, hr_tr2, hr_tr3, hr_tr4, hv_tr1, hv_tr2]; rfl
    cases hop : h.opk with
    | none =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hv4
      dsimp only at hv4
      refine ⟨none, ⟨fun _ hi => (by cases hi), fun _ => rfl, fun _ ho => (by cases ho)⟩, hv4, ?_⟩
      exact hbase.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure])
    | some i =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase
      obtain ⟨o', ho1, ho2, ho_tr⟩ := run_bind_some hv4
      obtain ⟨ho_net, ho_t⟩ := run_receiveMessage_some ho1
      rw [ho_t] at ho2 ho_tr
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at ho2
      dsimp only at ho2
      refine ⟨some o',
        ⟨fun _ hi => by injection hi with hi; subst hi; exact ⟨o', rfl, ho_net⟩,
         fun hi => (by cases hi),
         fun o'' ho => by injection ho with ho; subst ho; exact traceRel_getMessageSentAt_inv hr ho_net⟩,
        ho2, ?_⟩
      exact hbase.trans (ho_tr.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]))
  obtain ⟨ek, hek1, hek2, hek_tr⟩ := run_bind_some hop2
  have ⟨hek_v, hek_t⟩ := run_genRand_eq 32 trN
  rw [hek_v] at hek1; injection hek1 with hek_eq; subst hek_eq
  rw [hek_t] at hek2 hek_tr
  obtain ⟨_, hlo1, hlo2, hlo_tr1⟩ := run_bind_some hek2
  obtain ⟨hloSpk, hloSpk_tr⟩ := run_guard_some hlo1
  rw [hloSpk_tr] at hlo2 hlo_tr1
  obtain ⟨_, hlo3, hlo4, hlo_tr2⟩ := run_bind_some hlo2
  obtain ⟨hloOpk, hloOpk_tr⟩ := run_guard_some hlo3
  rw [hloOpk_tr] at hlo4 hlo_tr2
  obtain ⟨entropy, hent1, hent2, hent_tr⟩ := run_bind_some hlo4
  have ⟨hent_v, hent_t⟩ := run_genRand_eq 32 (trN.append (RndE 32))
  rw [hent_v] at hent1; injection hent1 with hent_eq; subst hent_eq
  rw [hent_t] at hent2 hent_tr
  simp only [DY.Traceful.run_pure, Option.some.injEq] at hent2 hent_tr
  subst hent2
  have htrN_hs : ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val =
      (trN.append (RndE 32)).append (RndE 32) := by
    rw [hop_tr, hek_tr, hlo_tr1, hlo_tr2, hent_tr]
  rw [htrN_hs] at hhs2 hhs_tr
  set trN2 := (trN.append (RndE 32)).append (RndE 32)
  obtain ⟨dhsA, hdhs1, hdhs2, hdhs_tr⟩ := run_bind_some hhs2
  have ⟨hdhs_v, hdhs_t⟩ := run_genRand_eq 32 trN2
  rw [hdhs_v] at hdhs1; injection hdhs1 with hdhs_eq; subst hdhs_eq
  rw [hdhs_t] at hdhs2 hdhs_tr
  -- Pin down idStateIdx, regIdxB, spk, spkSig, pqpk, pqpkSig
  have hidA_lt : idStateIdx < baseLen cfg.w.withOpk ∧
      (ikA = randTerm 0 32 ∨ ikA = randTerm 5 32) := by
    have hbl : 9 < baseLen cfg.w.withOpk := by unfold baseLen; cases cfg.w.withOpk <;> decide
    rcases hr.pqSt_trN idStateIdx _ hStA with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      injection h' with _ hst' <;> injection hst' with hkind hsk' <;> try cases hkind
    · exact ⟨by omega, Or.inl hsk'⟩
    · exact ⟨by omega, Or.inr hsk'⟩
  have hregB_eq : regIdxB = 6 ∧ ikB = DY.DiffieHellman.dhPk (randTerm 5 32) ∧
      vkB = DY.Signature.vk (randTerm 5 32) := by
    rcases hr.idReg_eq regIdxB b ikB vkB hon hIdB with ⟨_, hp, _, _, _⟩ | ⟨rfl, _, rfl, rfl, _⟩
    · exact absurd (hp.symm.trans hb) hNe
    · exact ⟨rfl, rfl, rfl⟩
  have hspk_eq : spkSig = ProjCfg.bobSpkSigTerm ∧ spk = DY.DiffieHellman.dhPk (randTerm 10 32) := by
    have hs := (traceRel_getMessageSentAt_inv hr hspkSig_net).1
    rw [hregB_eq.2.2] at hverSpk
    rcases safeTerm_verify_bob_eq_true cfg hs hverSpk with ⟨rfl, hm⟩ | ⟨_, hm⟩ | ⟨_, _, hm⟩
    · exact ⟨rfl, (concat_inj hm).2⟩
    · exact absurd hm (encodeEC_ne_encodeKEM _ _)
    · exact absurd hm (encodeEC_ne_encodeKEM _ _)
  have hpqpk_eq : pqpkSig = ProjCfg.bobLrPqSigTerm ∧ pqpk = DY.PQKem.kemPk (randTerm 16 64) := by
    have hs := (traceRel_getMessageSentAt_inv hr hpqpkSig_net).1
    rw [hregB_eq.2.2] at hverPq
    rcases safeTerm_verify_bob_eq_true cfg hs hverPq with ⟨_, hm⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, _⟩
    · exact absurd hm.symm (encodeEC_ne_encodeKEM _ _)
    · exact ⟨rfl, (concat_inj hm).2⟩
    · exact absurd hpqpkSig_net hNotOt
  -- Now trace the remaining 7 appends of aliceStart on trN and tr0
  set o_val : AliceHandshakeOut :=
    let ag := aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk opk
      (randTerm (trN.append (RndE 32)).length 32)
    { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk,
      ek := DY.DiffieHellman.dhPk (randTerm trN.length 32), ct := ag.1, keys := ag.2 }
  set stA := initAliceState b (serializedIk o_val.ikA) (serializedIk o_val.ikB)
    (randTerm trN2.length 32) o_val.spk o_val.keys.rk o_val.keys.ck o_val.keys.pqr
  set trN3 := trN2.append (RndE 32)
  set trN4 := trN3.append (NetE o_val.ek)
  set trN5 := trN4.append (NetE o_val.ct)
  set trN6 := trN5.append (EvE (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk
    o_val.ek o_val.ct o_val.keys))
  set trN7 := trN6.append (TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk))
  set trN8 := trN7.append (CEvE (.HandshakeSession (stA.sessionInfo a) trN5.length))
  set trN9 := trN8.append (TRStE a stA)
  have htrN_end : ((aliceStart a b idStateIdx regIdxB h).run trN).2.val = trN9 := by
    unfold aliceStart; rw [hhs_tr, hdhs_tr]
    have ⟨s1, s2⟩ := run_sendMessage_eq o_val.ek trN3
    have ⟨s3, s4⟩ := run_sendMessage_eq o_val.ct trN4
    have ⟨tl1, tl2⟩ := run_traceLength_eq trN5
    have ⟨e1, e2⟩ := run_logEvent_eq (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk
      o_val.ek o_val.ct o_val.keys) trN5
    have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk) trN6
    have ⟨e5, e6⟩ := run_logEvent_eq (ComposedEvent.HandshakeSession (stA.sessionInfo a) trN5.length) trN7
    have ⟨st1, st2⟩ := run_storeLocalState_eq a stA trN8
    have hr_st := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState a stA) e5 e6 st1 st2
    have hr_e3 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) trN5.length)
        DY.PersistentLocalState.storeLocalState a stA) e3 e4 hr_st.1 hr_st.2
    have hr_e1 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk)
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) trN5.length)
        DY.PersistentLocalState.storeLocalState a stA) e1 e2 hr_e3.1 hr_e3.2
    have hr_tl := run_bind_eq (f := fun doneIdx => do
        DY.ProtocolEvent.logEvent (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
        DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk)
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
        DY.PersistentLocalState.storeLocalState a stA) tl1 tl2 hr_e1.1 hr_e1.2
    have hr_s3 := run_bind_eq (f := fun _ => do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
        DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk)
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
        DY.PersistentLocalState.storeLocalState a stA) s3 s4 hr_tl.1 hr_tl.2
    have hrest := run_bind_eq (f := fun _ => do
        let _ ← DY.Network.sendMessage o_val.ct
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
        DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk)
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) doneIdx)
        DY.PersistentLocalState.storeLocalState a stA) s1 s2 hr_s3.1 hr_s3.2
    exact hrest.2
  -- Build tr0 run and TraceRel step by step
  have hr1 := traceRel_append_rnd hr 32
  have hr2 := traceRel_append_rnd hr1 32
  have hr3 := traceRel_append_rnd hr2 32
  set tr02 := (tr0.append (RndE 32)).append (RndE 32)
  set tr03 := tr02.append (RndE 32)
  have hleN03 : trN ≤ trN3 := DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
  have hle003 : tr0 ≤ tr03 := DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
  have hek_safe : TermSafe cfg trN3 tr03 (randTerm trN.length 32) :=
    termSafe_randTerm_ge cfg _ _ hr.base_le
  have hent_safe : TermSafe cfg trN3 tr03 (randTerm (trN.append (RndE 32)).length 32) :=
    termSafe_randTerm_ge cfg _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; have := hr.base_le; omega)
  have hdhs_safe : TermSafe cfg trN3 tr03 (randTerm trN2.length 32) :=
    termSafe_randTerm_ge cfg _ _ (by simp [trN2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; have := hr.base_le; omega)
  have hikA_sf : SafeTerm cfg ikA ∧ FillAllowed cfg (·.AttackerKnows trN3) ikA ∧ projTerm cfg ikA = ikA ∧
      ikA ≠ randTerm cfg.baseA 32 := by
    rcases hidA_lt.2 with rfl | rfl
    · exact ⟨(termSafe_randTerm_0 cfg trN3 tr03).1, (termSafe_randTerm_0 cfg trN3 tr03).2.2.1,
        projTerm_randTerm cfg 0 32, safeTerm_ne_baseA cfg (termSafe_randTerm_0 cfg trN3 tr03).1⟩
    · exact ⟨safeTerm_randTerm_5 cfg, (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial,
        projTerm_randTerm cfg 5 32, safeTerm_ne_baseA cfg (safeTerm_randTerm_5 cfg)⟩
  have ho_ek_safe : TermSafe cfg trN3 tr03 o_val.ek := termSafe_dhPk cfg hek_safe.1 hek_safe.2.2.1
  have hpqpk_safe : TermSafe cfg trN3 tr03 pqpk := by
    rw [hpqpk_eq.2]
    have hnf : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
    exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inl rfl), (noIkB_kemPk _).mpr trivial,
      (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial⟩,
      (encapKnown_kemPk cfg tr03 _).mpr trivial⟩
  have ho_ct_safe : TermSafe cfg trN3 tr03 o_val.ct := by
    change TermSafe cfg trN3 tr03 ({ pk := pqpk, entropy := randTerm (trN.append (RndE 32)).length 32 } :
      DY.PQKem.Encap.SubF DY.Bytes).pack
    refine ⟨(safeTerm_kemEncap cfg _).mpr ⟨hpqpk_safe.1, hent_safe.1⟩,
      (noIkB_kemEncap _).mpr trivial,
      (fillAllowed_kemEncap cfg _ _).mpr ⟨hpqpk_safe.2.2.1, hent_safe.2.2.1⟩,
      (encapKnown_kemEncap cfg tr03 _).mpr fun sk hpk hfill => ?_⟩
    exfalso; rw [hpqpk_eq.2] at hpk
    have hsk : sk = randTerm 16 64 := (congrArg DY.PQKem.Pk.SubF.sk (DY.BytesView.pack_inj.mp hpk)).symm
    exact hfill.1 hsk
  have hd_trN9 : TraceDepthLe cfg.M trN9 := by rwa [hnextN_eq, htrN_end] at hd_next
  have hle49 : trN4 ≤ trN9 :=
    DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
  have hle59 : trN5 ≤ trN9 :=
    DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
  have hd_ek : termDepth o_val.ek ≤ cfg.M := (traceDepthLe_of_le hle49 hd_trN9).1 trN3.length o_val.ek (by
    rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN3 (NetE o_val.ek)])
  have hd_ct : termDepth o_val.ct ≤ cfg.M := (traceDepthLe_of_le hle59 hd_trN9).1 trN4.length o_val.ct (by
    rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN4 (NetE o_val.ct)])
  have hr4 := traceRel_append_net hr3 ho_ek_safe hd_ek
  have hr5 := traceRel_append_net hr4 (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) ho_ct_safe) hd_ct
  set tr04 := tr03.append (NetE (projTerm cfg o_val.ek))
  set tr05 := tr04.append (NetE (projTerm cfg o_val.ct))
  have hleN05 : trN ≤ trN5 := DY.Trace.le_trans _ _ _ hleN03 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))
  have hle005 : tr0 ≤ tr05 := DY.Trace.le_trans _ _ _ hle003 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))
  have hleN35 : trN3 ≤ trN5 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)
  have hle035 : tr03 ≤ tr05 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)
  have hikA_pub_safe : TermSafe cfg trN5 tr05 o_val.ikA :=
    termSafe_mono cfg hleN35 hle035 (termSafe_dhPk cfg hikA_sf.1 hikA_sf.2.1)
  have hikB_pub_safe : TermSafe cfg trN5 tr05 o_val.ikB := by
    dsimp only [o_val]; rw [hregB_eq.2.1]
    exact termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial)
  have hspk_safe : TermSafe cfg trN5 tr05 o_val.spk := by
    dsimp only [o_val]; rw [hspk_eq.2]
    exact termSafe_dhPk cfg (termSafe_randTerm_10 cfg trN5 tr05).1 (termSafe_randTerm_10 cfg trN5 tr05).2.2.1
  have hopk_safe : ∀ x, o_val.opk = some x → TermSafe cfg trN5 tr05 x := fun x hx =>
    termSafe_mono cfg hleN05 hle005 (termSafe_of_projKnowsInv cfg (hopk_spec.2.2 x hx))
  have hss_safe : TermSafe cfg trN5 tr05 (DY.PQKem.kemEncap pqpk (randTerm (trN.append (RndE 32)).length 32)).2 := by
    change TermSafe cfg trN5 tr05 ({ pk := pqpk, entropy := randTerm (trN.append (RndE 32)).length 32 } :
      DY.PQKem.SharedSecret.SubF DY.Bytes).pack
    have hpq5 := termSafe_mono cfg hleN35 hle035 hpqpk_safe
    have hent5 := termSafe_mono cfg hleN35 hle035 hent_safe
    exact ⟨(safeTerm_kemSS cfg _).mpr ⟨hpq5.1, hent5.1⟩, (noIkB_kemSS _).mpr trivial,
      (fillAllowed_kemSS cfg _ _).mpr ⟨hpq5.2.2.1, hent5.2.2.1⟩, (encapKnown_kemSS cfg tr05 _).mpr trivial⟩
  have hkeys_safe : TermSafe cfg trN5 tr05 o_val.keys.rk ∧ TermSafe cfg trN5 tr05 o_val.keys.ck ∧
      TermSafe cfg trN5 tr05 o_val.keys.pqr := by
    have hek5 := termSafe_mono cfg hleN35 hle035 hek_safe
    have hikA5_f := fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ _ _ hleN35 hk) ikA hikA_sf.2.1
    refine termSafe_pqxdhKdf cfg (termSafe_pqxdhIkm cfg
      (termSafe_agree cfg hspk_safe.1 hikA_sf.1 hspk_safe.2.2.1 hikA5_f)
      (termSafe_agree cfg hikB_pub_safe.1 hek5.1 hikB_pub_safe.2.2.1 hek5.2.2.1)
      (termSafe_agree cfg hspk_safe.1 hek5.1 hspk_safe.2.2.1 hek5.2.2.1)
      (fun d hd => by
        cases ho : opk with
        | none => rw [ho] at hd; cases hd
        | some o' =>
          rw [ho, Option.map_some, Option.some.injEq] at hd; subst hd
          have ho5 := hopk_safe o' ho
          exact termSafe_agree cfg ho5.1 hek5.1 ho5.2.2.1 hek5.2.2.1)
      hss_safe)
  have hr6 := traceRel_append_pqEv hr5
    (ev := .AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
    ⟨hikA_pub_safe, hikB_pub_safe, hspk_safe, termSafe_mono cfg hleN35 hle035 hpqpk_safe,
     hopk_safe, termSafe_mono cfg hleN35 hle035 ho_ek_safe, termSafe_mono cfg hleN35 hle035 ho_ct_safe,
     hkeys_safe.1, hkeys_safe.2.1, hkeys_safe.2.2⟩
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
  let evAD : PQXDHEvent := .AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys
  let evIS : TREvent := .InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk
  set tr06 := tr05.append (EvE (projPQXDHEvent cfg evAD))
  set tr07 := tr06.append (TREvE (projTREvent cfg evIS))
  have hleN56 : trN5 ≤ trN6 := DY.Trace.append_le trN5 (EvE evAD)
  have hle056 : tr05 ≤ tr06 := DY.Trace.append_le tr05 (EvE (projPQXDHEvent cfg evAD))
  have hdhs6 := termSafe_mono cfg (DY.Trace.le_trans _ _ _ hleN35 hleN56)
    (DY.Trace.le_trans _ _ _ hle035 hle056) hdhs_safe
  have hr7 := traceRel_append_trEv hr6
    (ev := evIS)
    ⟨termSafe_dhPk cfg hdhs6.1 hdhs6.2.2.1,
     termSafe_mono cfg hleN56 hle056 hspk_safe⟩
  have hleN67 : trN6 ≤ trN7 := DY.Trace.append_le trN6 (TREvE evIS)
  have hle067 : tr06 ≤ tr07 := DY.Trace.append_le tr06 (TREvE (projTREvent cfg evIS))
  have hleN57 : trN5 ≤ trN7 := DY.Trace.le_trans _ _ _ hleN56 hleN67
  have hle057 : tr05 ≤ tr07 := DY.Trace.le_trans _ _ _ hle056 hle067
  have hdhs7 := termSafe_mono cfg hleN67 hle067 hdhs6
  have hstA_safe7 : TRStateSafe cfg trN7 tr07 stA := by
    have hcc := termSafe_createChain cfg (termSafe_mono cfg hleN57 hle057 hkeys_safe.1)
      (termSafe_mono cfg hleN57 hle057 hspk_safe) hdhs7
    refine ⟨termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) (termSafe_mono cfg hleN57 hle057 hikA_pub_safe),
      termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) (termSafe_mono cfg hleN57 hle057 hikB_pub_safe),
      hcc.1, hdhs7, hcc.2,
      termSafe_concat cfg (termSafe_dhPk cfg hdhs7.1 hdhs7.2.2.1) (termSafe_mono cfg hleN57 hle057 hkeys_safe.1),
      termSafe_spqrInit cfg (termSafe_mono cfg hleN57 hle057 hkeys_safe.2.2) (termSafe_literalToBytes cfg _ _ _),
      fun c hc => by
        dsimp only [stA, initAliceState] at hc
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨termSafe_mono cfg hleN57 hle057 hspk_safe, termSafe_mono cfg hleN57 hle057 hkeys_safe.2.1⟩⟩
  have hr8 := traceRel_append_cEv hr7 (ev := .HandshakeSession (stA.sessionInfo a) trN5.length)
    hstA_safe7.2.2.2.2.2.1
  have hr9 := traceRel_append_trSt hr8 a
    (trStateSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hstA_safe7)
  -- Show aliceStart on tr0 produces the exact projected trace tr09
  have ho_proj :
      let ag0 := aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk (opk.map (projTerm cfg))
        (randTerm (trN.append (RndE 32)).length 32)
      ag0.1 = projTerm cfg o_val.ct ∧ ag0.2 = projHandshakeKeys cfg o_val.keys := by
    dsimp only [aliceAgreement, o_val]
    have h1 := projTerm_pqxdhKdf cfg (pqxdhIkm (DY.X25519.agree spk ikA)
      (DY.X25519.agree ikB (randTerm trN.length 32)) (DY.X25519.agree spk (randTerm trN.length 32))
      (opk.map (DY.X25519.agree · (randTerm trN.length 32)))
      (DY.PQKem.kemEncap pqpk (randTerm (trN.append (RndE 32)).length 32)).2)
    have h2 := projTerm_pqxdhIkm cfg (DY.X25519.agree spk ikA)
      (DY.X25519.agree ikB (randTerm trN.length 32)) (DY.X25519.agree spk (randTerm trN.length 32))
      (opk.map (DY.X25519.agree · (randTerm trN.length 32)))
      (DY.PQKem.kemEncap pqpk (randTerm (trN.append (RndE 32)).length 32)).2
    have hp_spk : projTerm cfg spk = spk := by
      rw [hspk_eq.2, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 10 ≠ cfg.baseA), projTerm_randTerm]
    have hp_ikB : projTerm cfg ikB = ikB := by
      rw [hregB_eq.2.1, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 5 ≠ cfg.baseA), projTerm_randTerm]
    have hp_pqpk : projTerm cfg pqpk = pqpk := by
      rw [hpqpk_eq.2]; exact (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl
    have hek_ne : randTerm trN.length 32 ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hek_safe.1
    constructor
    · change (DY.PQKem.kemEncap pqpk (randTerm (trN.append (RndE 32)).length 32)).1 =
        projTerm cfg ({ pk := pqpk, entropy := randTerm (trN.append (RndE 32)).length 32 } :
          DY.PQKem.Encap.SubF DY.Bytes).pack
      rw [projTerm_kemEncap, hp_pqpk, projTerm_randTerm]; rfl
    · rw [h1, h2, projTerm_agree cfg hikA_sf.2.2.2, projTerm_agree cfg hek_ne,
          projTerm_agree cfg hek_ne, hp_spk, hp_ikB, hikA_sf.2.2.1, projTerm_randTerm]
      congr 1; congr 1
      · cases opk with
        | none => rfl
        | some o' => simp [projTerm_agree cfg hek_ne, projTerm_randTerm]
      · change _ = projTerm cfg ({ pk := pqpk, entropy := randTerm (trN.append (RndE 32)).length 32 } :
          DY.PQKem.SharedSecret.SubF DY.Bytes).pack
        rw [projTerm_kemSS, hp_pqpk, projTerm_randTerm]; rfl
  have htr0_run :
      ((aliceStart a b idStateIdx regIdxB h).run tr0).1 =
        some (tr07.append (CEvE (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)))).length ∧
      ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val =
        ((tr07.append (CEvE (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)))).append
          (TRStE a (projTRState cfg stA))) := by
    have hgk0 := run_getKey_of (by rw [hr.pqSt_lt idStateIdx hidA_lt.1]; exact hStA)
    have hreg_lt : regIdxB < baseLen cfg.w.withOpk := by
      rw [hregB_eq.1]; unfold baseLen; cases cfg.w.withOpk <;> decide
    have hIdB0 : tr0.getEventAt PQXDHEvent regIdxB = some (.IdentityRegistered b ikB vkB hon) := by
      rw [hr.pqEv_lt regIdxB hreg_lt, hIdB]
      simp only [Option.map_some, projPQXDHEvent, hregB_eq.2.1, hregB_eq.2.2, projTerm_vk, projTerm_randTerm]
      rw [projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 5 ≠ cfg.baseA), projTerm_randTerm]
    have hli0 := run_lookupIdentity_of hIdB0
    have hp_spk : projTerm cfg spk = spk := by
      rw [hspk_eq.2, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 10 ≠ cfg.baseA), projTerm_randTerm]
    have hp_pqpk : projTerm cfg pqpk = pqpk := by
      rw [hpqpk_eq.2]; exact (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl
    have hp_spkSig : projTerm cfg spkSig = spkSig := by
      classical
      rw [hspk_eq.1]
      have h1 : ProjCfg.bobSpkSigTerm ≠ cfg.extraSigSpkA := fun hm =>
        randTerm_ne_of_ts_ne (by omega : 11 ≠ cfg.baseA + 1)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h2 : ProjCfg.bobSpkSigTerm ≠ cfg.extraSigPqA := fun hm =>
        randTerm_ne_of_ts_ne (by omega : 11 ≠ cfg.baseA + 7)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h3 : ¬ (cfg.w.withOpk = true ∧ ProjCfg.bobSpkSigTerm = ProjCfg.extraSigOtB) := fun ⟨_, hm⟩ =>
        randTerm_ne_of_ts_ne (by omega : 11 ≠ 27)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h4 : ¬ isFillSign cfg (randTerm 11 64) := fun hm => hm.1 rfl
      let xSign : DY.Signature.Sign.SubF DY.Bytes :=
        ⟨randTerm 5 32, randTerm 11 64, encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))⟩
      change projTerm cfg xSign.pack = _
      rw [projTerm_sign]
      have hx1 : xSign.pack ≠ cfg.extraSigSpkA := h1
      have hx2 : xSign.pack ≠ cfg.extraSigPqA := h2
      have hx3 : ¬ (cfg.w.withOpk = true ∧ xSign.pack = ProjCfg.extraSigOtB) := h3
      simp only [hx1, hx2, hx3, ↓reduceIte]
      have hx4 : ¬ isFillSign cfg xSign.nonce := h4
      simp only [hx4, ↓reduceIte]
      dsimp only [xSign]
      unfold ProjCfg.bobSpkSigTerm encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes, projTerm_dhPk]
      simp [randTerm_ne_of_ts_ne (by omega : 10 ≠ cfg.baseA), projTerm_randTerm]
    have hp_pqSig : projTerm cfg pqpkSig = pqpkSig := by
      classical
      rw [hpqpk_eq.1]
      have h1 : ProjCfg.bobLrPqSigTerm ≠ cfg.extraSigSpkA := fun hm =>
        randTerm_ne_of_ts_ne (by omega : 17 ≠ cfg.baseA + 1)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h2 : ProjCfg.bobLrPqSigTerm ≠ cfg.extraSigPqA := fun hm =>
        randTerm_ne_of_ts_ne (by omega : 17 ≠ cfg.baseA + 7)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h3 : ¬ (cfg.w.withOpk = true ∧ ProjCfg.bobLrPqSigTerm = ProjCfg.extraSigOtB) := fun ⟨_, hm⟩ =>
        randTerm_ne_of_ts_ne (by omega : 17 ≠ 27)
          (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
      have h4 : ¬ isFillSign cfg (randTerm 17 64) := fun hm => hm.2.1 rfl
      let xSign : DY.Signature.Sign.SubF DY.Bytes :=
        ⟨randTerm 5 32, randTerm 17 64, encodeKEM (DY.PQKem.kemPk (randTerm 16 64))⟩
      change projTerm cfg xSign.pack = _
      rw [projTerm_sign]
      have hx1 : xSign.pack ≠ cfg.extraSigSpkA := h1
      have hx2 : xSign.pack ≠ cfg.extraSigPqA := h2
      have hx3 : ¬ (cfg.w.withOpk = true ∧ xSign.pack = ProjCfg.extraSigOtB) := h3
      simp only [hx1, hx2, hx3, ↓reduceIte]
      have hx4 : ¬ isFillSign cfg xSign.nonce := h4
      simp only [hx4, ↓reduceIte]
      dsimp only [xSign]
      unfold ProjCfg.bobLrPqSigTerm encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [projTerm_randTerm, projTerm_randTerm, projTerm_concat, projTerm_literalToBytes,
          (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl]
    have hrcv1 := run_receiveMessage_of (hp_spk ▸ hr.net_proj h.spk spk hspk_net)
    have hrcv2 := run_receiveMessage_of (hp_spkSig ▸ hr.net_proj h.spkSig spkSig hspkSig_net)
    have hrcv3 := run_receiveMessage_of (hp_pqpk ▸ hr.net_proj h.pqpk pqpk hpqpk_net)
    have hrcv4 := run_receiveMessage_of (hp_pqSig ▸ hr.net_proj h.pqpkSig pqpkSig hpqpkSig_net)
    have hloOpk0 : ((opk.map (projTerm cfg)).all fun o => !DY.X25519.x25519LowOrder o) = true := by
      cases opk with
      | none => rfl
      | some o' => simp only [Option.map_some, Option.all_some, projTerm_x25519LowOrder]; exact hloOpk
    have hrnd0_1 := run_genRand_eq 32 tr0
    rw [hr.len_eq] at hrnd0_1
    have hrnd0_2 := run_genRand_eq 32 (tr0.append (RndE 32))
    rw [hr1.len_eq] at hrnd0_2
    have hhs0 : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).1 =
        some { ikA := projTerm cfg o_val.ikA, ikB := projTerm cfg o_val.ikB,
               spk := projTerm cfg o_val.spk, pqpk := projTerm cfg o_val.pqpk,
               opk := o_val.opk.map (projTerm cfg), ek := projTerm cfg o_val.ek,
               ct := projTerm cfg o_val.ct, keys := projHandshakeKeys cfg o_val.keys } ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = tr02 := by
      have hp_ikA : projTerm cfg (DY.DiffieHellman.dhPk ikA) = DY.DiffieHellman.dhPk ikA := by
        rw [projTerm_dhPk]; simp [hikA_sf.2.2.2, hikA_sf.2.2.1]
      have hp_ikB : projTerm cfg ikB = ikB := by
        rw [hregB_eq.2.1, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 5 ≠ cfg.baseA), projTerm_randTerm]
      have hp_ek : projTerm cfg (DY.DiffieHellman.dhPk (randTerm trN.length 32)) =
          DY.DiffieHellman.dhPk (randTerm trN.length 32) := by
        rw [projTerm_dhPk]; simp [safeTerm_ne_baseA cfg hek_safe.1, projTerm_randTerm]
      have hhs0_raw :
          ((aliceHandshake a b idStateIdx regIdxB h).run tr0).1 =
            some { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk := opk.map (projTerm cfg),
                   ek := DY.DiffieHellman.dhPk (randTerm trN.length 32),
                   ct := (aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk (opk.map (projTerm cfg))
                     (randTerm (trN.append (RndE 32)).length 32)).1,
                   keys := (aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk (opk.map (projTerm cfg))
                     (randTerm (trN.append (RndE 32)).length 32)).2 } ∧
          ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = tr02 := by
        unfold aliceHandshake
        refine run_bind_pair hgk0 ?_
        refine run_bind_pair hli0 ?_
        refine run_bind_pair hrcv1 ?_
        refine run_bind_pair hrcv2 ?_
        refine run_bind_pair hrcv3 ?_
        refine run_bind_pair hrcv4 ?_
        refine run_bind_pair (run_guard_of hverSpk tr0) ?_
        refine run_bind_pair (run_guard_of hverPq tr0) ?_
        cases hop : h.opk with
        | none =>
          have hnone := hopk_spec.2.1 hop; subst hnone
          refine run_bind_pair (run_pure_eq none tr0) ?_
          refine run_bind_pair hrnd0_1 ?_
          refine run_bind_pair (run_guard_of hloSpk _) ?_
          refine run_bind_pair (run_guard_of hloOpk0 _) ?_
          refine run_bind_pair hrnd0_2 ?_
          exact run_pure_eq _ tr02
        | some i =>
          obtain ⟨o', rfl, ho_net⟩ := hopk_spec.1 i hop
          have hri := run_receiveMessage_of (hr.net_proj i o' ho_net)
          refine run_bind_pair hri ?_
          refine run_bind_pair (run_pure_eq (some (projTerm cfg o')) tr0) ?_
          refine run_bind_pair hrnd0_1 ?_
          refine run_bind_pair (run_guard_of hloSpk _) ?_
          refine run_bind_pair (run_guard_of hloOpk0 _) ?_
          refine run_bind_pair hrnd0_2 ?_
          exact run_pure_eq _ tr02
      refine ⟨?_, hhs0_raw.2⟩
      rw [hhs0_raw.1]; congr 1
      dsimp only [o_val]
      rw [hp_ikA, hp_ikB, hp_spk, hp_pqpk, hp_ek, ho_proj.1, ho_proj.2]
    have hrnd0_3 := run_genRand_eq 32 tr02
    rw [hr2.len_eq] at hrnd0_3
    have hdhs_ne : randTerm trN2.length 32 ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hdhs_safe.1
    have hstA_proj : initAliceState b (serializedIk (projTerm cfg o_val.ikA)) (serializedIk (projTerm cfg o_val.ikB))
        (randTerm trN2.length 32) (projTerm cfg o_val.spk)
        (projHandshakeKeys cfg o_val.keys).rk (projHandshakeKeys cfg o_val.keys).ck
        (projHandshakeKeys cfg o_val.keys).pqr = projTRState cfg stA := by
      unfold stA serializedIk encodeEC DY.Libsignal.TripleRatchet.litByte projHandshakeKeys
      rw [projTerm_initAliceState cfg b hdhs_ne, projTerm_concat, projTerm_concat,
          projTerm_literalToBytes, projTerm_randTerm]
    have hdhs_pk_eq : DY.DiffieHellman.dhPk (randTerm trN2.length 32) =
        projTerm cfg (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) := by
      rw [projTerm_dhPk]; simp [hdhs_ne, projTerm_randTerm]
    unfold aliceStart
    have hs1 := run_sendMessage_eq (projTerm cfg o_val.ek) tr03
    have hs2 := run_sendMessage_eq (projTerm cfg o_val.ct) tr04
    have htl := run_traceLength_eq tr05
    rw [hr5.len_eq] at htl
    have he1 := run_logEvent_eq (projPQXDHEvent cfg evAD) tr05
    have he3 := run_logEvent_eq (projTREvent cfg evIS) tr06
    have he5 := run_logEvent_eq (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)) tr07
    have hst1 := run_storeLocalState_eq a (projTRState cfg stA)
      (tr07.append (CEvE (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length))))
    refine run_bind_pair hhs0 ?_
    refine run_bind_pair hrnd0_3 ?_
    dsimp only; rw [hstA_proj]
    refine run_bind_pair hs1 ?_
    refine run_bind_pair hs2 ?_
    refine run_bind_pair htl ?_
    refine run_bind_pair he1 ?_
    have he3' : ((DY.ProtocolEvent.logEvent (TREvent.InitSession a b
        (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) (projTerm cfg o_val.spk))).run tr06).1 = some () ∧
        ((DY.ProtocolEvent.logEvent (TREvent.InitSession a b
        (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) (projTerm cfg o_val.spk))).run tr06).2.val = tr07 := by
      have htr07_eq : tr06.append (TREvE (TREvent.InitSession a b
          (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) (projTerm cfg o_val.spk))) = tr07 := by
        dsimp only [tr07, evIS, projTREvent]; rw [← hdhs_pk_eq]
      dsimp only [evIS, projTREvent] at he3
      rw [← hdhs_pk_eq] at he3
      exact ⟨he3.1, he3.2.trans htr07_eq⟩
    refine run_bind_pair he3' ?_
    refine run_bind_pair he5 ?_
    exact hst1
  refine ⟨by
      dsimp only [Step.PreCond, Step.toInput, projStep]
      rw [stepIn_preCond_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h)]
      trivial,
    trivial, ?_, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, projStep]
    exact (stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idStateIdx, regIdxB, h) tr0).trans (by
      dsimp only [DY.Libsignal.Composed.aliceStart.reachability]; rw [htr0_run.1]; rfl)
  · rw [hnextN_eq, hnext0_eq, htrN_end, htr0_run.2]; exact hr9
  · intro i hi
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | rfl | rfl) | hop
    · simp [hspk_net]
    · simp [hspkSig_net]
    · simp [hpqpk_net]
    · simp [hpqpkSig_net]
    · cases hm : h.opk with
      | none => rw [hm] at hop; cases hop
      | some j =>
        rw [hm, Option.toList_some, List.mem_singleton] at hop; subst hop
        obtain ⟨o', _, ho_net⟩ := hopk_spec.1 i hm
        simp [ho_net]

/-- Step 3: `.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx`. -/
theorem sim_bobStart {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hM : 2 ≤ cfg.M)
    (hr : TraceRel cfg trN tr0) (hNe : cfg.ks.alice ≠ cfg.ks.bob) (hb : b = cfg.ks.bob)
    (hpqLr : ((getKey cfg.ks.bob kh.pqspk .pqPrekey).run trN).1 = some (randTerm 16 64))
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next tr0) ∧
    (∀ i ∈ [mh.ek, mh.ct, mh.msg], (trN.getMessageSentAt i).isSome = true) ∧
    (∃ rawMsg msg, trN.getMessageSentAt mh.msg = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  have hM1 : 1 ≤ cfg.M := by omega
  have hba : 22 ≤ cfg.baseA := by unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide
  have hok' : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next tr0 =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr0
  have hd_trN : TraceDepthLe cfg.M trN :=
    traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  unfold bobStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun
  unfold bobHandshake at hhs1
  obtain ⟨ikB, hk1, hk2, hk_tr1⟩ := run_bind_some hhs1
  obtain ⟨hStIk, hStIk_tr⟩ := run_getKey_some hk1; rw [hStIk_tr] at hk2 hk_tr1
  obtain ⟨spkSk, hk3, hk4, hk_tr2⟩ := run_bind_some hk2
  obtain ⟨hStSpk, hStSpk_tr⟩ := run_getKey_some hk3; rw [hStSpk_tr] at hk4 hk_tr2
  obtain ⟨pqsk, hk5, hk6, hk_tr3⟩ := run_bind_some hk4
  obtain ⟨hStPq, hStPq_tr⟩ := run_getKey_some hk5; rw [hStPq_tr] at hk6 hk_tr3
  obtain ⟨opkSk, hopk_spec, hop2, hop_tr⟩ :
      ∃ opkSk : Option DY.Bytes,
        ((∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧
          i = 24 ∧ cfg.w.withOpk = true ∧ s = randTerm 22 32 ∧
          trN.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩) ∧
        (kh.opk = none → opkSk = none)) ∧
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
          pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                  pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                  ek, ct, spkSk, keys } : BobHandshakeOut)).run trN).1 = some o ∧
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val =
          ((do
            let (ikA, _) ← lookupIdentity a regIdxA
            let ek ← DY.Network.receiveMessage mh.ek
            let ct ← DY.Network.receiveMessage mh.ct
            guard (DY.X25519.isCanonicalKey ek)
            let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
            pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                    pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                    ek, ct, spkSk, keys } : BobHandshakeOut)).run trN).2.val := by
    have hbase : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val =
        ((have __do_jp := fun opkSk => do
            let (ikA, _) ← lookupIdentity a regIdxA
            let ek ← DY.Network.receiveMessage mh.ek
            let ct ← DY.Network.receiveMessage mh.ct
            guard (DY.X25519.isCanonicalKey ek)
            let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
            pure ({ ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                    pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                    ek, ct, spkSk, keys } : BobHandshakeOut)
          match kh.opk with
          | some i => do let s ← getKey b i .oneTimePrekey; let opkSk ← pure (some s); __do_jp opkSk
          | none => do let opkSk ← pure none; __do_jp opkSk).run trN).2.val := by
      unfold bobHandshake; rw [hk_tr1, hk_tr2, hk_tr3]; rfl
    cases hop : kh.opk with
    | none =>
      rw [hop] at hk6 hbase
      dsimp only at hk6 hbase
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hk6
      dsimp only at hk6
      refine ⟨none, ⟨fun _ hi => (by cases hi), fun _ => rfl⟩, hk6, ?_⟩
      exact hbase.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure])
    | some i =>
      rw [hop] at hk6 hbase
      dsimp only at hk6 hbase
      obtain ⟨s, hs1, hs2, hs_tr⟩ := run_bind_some hk6
      obtain ⟨hStOpk, hStOpk_tr⟩ := run_getKey_some hs1
      rw [hStOpk_tr] at hs2 hs_tr
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hs2
      dsimp only at hs2
      have ⟨hi24, hw, hs22⟩ : i = 24 ∧ cfg.w.withOpk = true ∧ s = randTerm 22 32 := by
        rcases hr.pqSt_trN i _ hStOpk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
          ⟨hw, rfl, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          injection h' with _ hst' <;> injection hst' with hknd hsk' <;> try cases hknd
        exact ⟨rfl, hw, hsk'⟩
      refine ⟨some s, ⟨fun _ hi => by injection hi with hi; subst hi; exact ⟨s, rfl, hi24, hw, hs22, hStOpk⟩,
        fun hi => (by cases hi)⟩, hs2, ?_⟩
      exact hbase.trans (hs_tr.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]; rfl))
  obtain ⟨⟨ikA, vkA⟩, hl1, hl2, hl_tr⟩ := run_bind_some hop2
  obtain ⟨⟨hon, hIdA⟩, hIdA_tr⟩ := run_lookupIdentity_some hl1; rw [hIdA_tr] at hl2 hl_tr
  obtain ⟨ek, hek1, hek2, hek_tr⟩ := run_bind_some hl2
  obtain ⟨hek_net, hek_t⟩ := run_receiveMessage_some hek1; rw [hek_t] at hek2 hek_tr
  obtain ⟨ct, hct1, hct2, hct_tr⟩ := run_bind_some hek2
  obtain ⟨hct_net, hct_t⟩ := run_receiveMessage_some hct1; rw [hct_t] at hct2 hct_tr
  obtain ⟨_, hcan1, hcan2, hcan_tr⟩ := run_bind_some hct2
  obtain ⟨hcan, hcan_t⟩ := run_guard_some hcan1; rw [hcan_t] at hcan2 hcan_tr
  cases hba_res : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
  | none => rw [hba_res, DY.Traceful.run_failure] at hcan2; cases hcan2
  | some keys =>
    rw [hba_res] at hcan2 hcan_tr; simp only [DY.Traceful.run_pure, Option.some.injEq] at hcan2 hcan_tr
    subst hcan2
    have hhs_tr_eq : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val = trN := by
      rw [hop_tr, hl_tr, hek_tr, hct_tr]; rw [hba_res]; exact hcan_tr
    rw [hhs_tr_eq] at hhs2 hhs_tr
    -- Pin down Bob's key handles
    have hikB_eq : kh.ik = 9 ∧ ikB = randTerm 5 32 := by
      rcases hr.pqSt_trN kh.ik _ hStIk with ⟨_, h'⟩ | ⟨hik, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact absurd (hp'.symm.trans hb) hNe
      · exact ⟨hik, hsk'⟩
    have hspk_eq : kh.spk = 13 ∧ spkSk = randTerm 10 32 := by
      rcases hr.pqSt_trN kh.spk _ hStSpk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hspk, h'⟩ | ⟨_, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact ⟨hspk, hsk'⟩
      · exact absurd (hp'.symm.trans hb) hNe
    have hpqsk_eq : kh.pqspk = 19 ∧ pqsk = randTerm 16 64 := by
      have h1 : pqsk = randTerm 16 64 := by
        rw [hb] at hk5; rw [hpqLr] at hk5; injection hk5 with h; exact h.symm
      rcases hr.pqSt_trN kh.pqspk _ hStPq with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hpq, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact ⟨hpq, h1⟩
      · exact absurd (hsk'.symm.trans h1) (randTerm_ne_of_ts_ne (by decide))
      · exact absurd (hp'.symm.trans hb) hNe
    have hregA_eq : regIdxA < baseLen cfg.w.withOpk ∧
        (ikA = DY.DiffieHellman.dhPk (randTerm 0 32) ∨ ikA = DY.DiffieHellman.dhPk (randTerm 5 32)) ∧
        projTerm cfg ikA = ikA := by
      have hbl : 6 < baseLen cfg.w.withOpk := by unfold baseLen; cases cfg.w.withOpk <;> decide
      rcases hr.idReg_eq regIdxA a ikA vkA hon hIdA with ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩
      · exact ⟨by omega, Or.inl rfl, by rw [projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 0 ≠ cfg.baseA), projTerm_randTerm]⟩
      · exact ⟨by omega, Or.inr rfl, by rw [projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 5 ≠ cfg.baseA), projTerm_randTerm]⟩
    -- Unpack remaining bobStart steps on trN
    obtain ⟨msg, hrm1, hrm2, hrm_tr⟩ := run_bind_some hhs2
    obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some hrm1
    rw [hrm_t] at hrm2 hrm_tr
    set st0 := initBobState a (serializedIk (DY.DiffieHellman.dhPk ikB)) (serializedIk ikA)
      spkSk msg.ratchetKey keys.rk keys.ck keys.pqr
    obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some hrm2
    -- Safety of st0 and msg
    have hraw_inv := traceRel_getMessageSentAt_inv hr hraw_net
    have hmsg_safe := termSafe_parseTrSignalMsg cfg hp_msg (termSafe_of_projKnowsInv cfg hraw_inv)
    have hmsg_dep := parseTrSignalMsg_termDepth_lt hp_msg
    have hraw_dep : termDepth rawMsg ≤ cfg.M := hd_trN.1 mh.msg rawMsg hraw_net
    have hdpk : termDepth msg.ratchetKey ≤ cfg.M := by omega
    have hek_safe := termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hek_net)
    have hct_safe := termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hct_net)
    have hikB_pub_safe : TermSafe cfg trN tr0 (DY.DiffieHellman.dhPk ikB) := by
      rw [hikB_eq.2]; exact termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial)
    have hikA_pub_safe : TermSafe cfg trN tr0 ikA := by
      rcases hregA_eq.2.1 with rfl | rfl
      · exact termSafe_dhPk cfg (termSafe_randTerm_0 cfg trN tr0).1 (termSafe_randTerm_0 cfg trN tr0).2.2.1
      · exact termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial)
    have hspk_safe : TermSafe cfg trN tr0 spkSk := by
      rw [hspk_eq.2]; exact termSafe_randTerm_10 cfg trN tr0
    have hkeys_safe : TermSafe cfg trN tr0 keys.rk ∧ TermSafe cfg trN tr0 keys.ck ∧ TermSafe cfg trN tr0 keys.pqr := by
      unfold bobAgreement at hba_res
      simp only [Option.pure_def, Option.some.injEq] at hba_res
      subst hba_res
      have hss_safe : TermSafe cfg trN tr0
          ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD (DY.PQKem.kemRejKey pqsk ct)) := by
        rw [hpqsk_eq.2]; exact termSafe_bobKemSS cfg hct_safe
      refine termSafe_pqxdhKdf cfg (termSafe_pqxdhIkm cfg
        (termSafe_agree cfg hikA_pub_safe.1 hspk_safe.1 hikA_pub_safe.2.2.1 hspk_safe.2.2.1)
        (termSafe_agree cfg hek_safe.1 (by rw [hikB_eq.2]; exact safeTerm_randTerm_5 cfg)
          hek_safe.2.2.1 (by rw [hikB_eq.2]; exact (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial))
        (termSafe_agree cfg hek_safe.1 hspk_safe.1 hek_safe.2.2.1 hspk_safe.2.2.1)
        (fun d hd => by
          cases hop : kh.opk with
          | none => rw [hopk_spec.2 hop] at hd; cases hd
          | some i =>
            obtain ⟨s, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
            rw [hs_eq, Option.map_some, Option.some.injEq] at hd; subst hd
            have h22 := termSafe_randTerm_22 cfg trN tr0 hw
            exact termSafe_agree cfg hek_safe.1 h22.1 hek_safe.2.2.1 h22.2.2.1)
        hss_safe)
    have hst0_safe : TRStateSafe cfg trN tr0 st0 :=
      ⟨termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) hikB_pub_safe,
       termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) hikA_pub_safe,
       hkeys_safe.1, hspk_safe, hkeys_safe.2.1,
       termSafe_concat cfg (termSafe_normalizeX25519Key cfg hmsg_safe.2.2.1) hkeys_safe.1,
       termSafe_spqrInit cfg hkeys_safe.2.2 (termSafe_literalToBytes cfg _ _ _),
       fun _ hc => by cases hc⟩
    have hd_after_dec : TraceDepthLe cfg.M ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val := by
      have hle : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val ≤
          (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN := by
        rw [hnextN_eq]; unfold bobStart
        rw [hhs_tr, hrm_tr, hdec_tr]; exact run_le _ _
      exact traceDepthLe_of_le hle hd_next
    have ⟨hdec0_1, hr_dec, hpend_safe, hmac_trunc⟩ :=
      sim_decryptInMemory hM1 hr hst0_safe (fun _ hc => by cases hc) hmsg_safe hdpk hdec1 hd_after_dec
    set trN_d := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
    set tr0_d := ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val
    -- Unpack opkUsed check + BobDone + logRatchet + HandshakeSession + commit
    have hd_trN_d : TraceDepthLe cfg.M trN_d := hd_after_dec
    have hopu_sim :
        ((match opkSk.map DY.DiffieHellman.dhPk with
          | some opk => do
            DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
            DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
          | none => pure ()).run trN_d).1 = some () ∧
        ((match (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) with
          | some opk => do
            DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
            DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
          | none => pure ()).run tr0_d).1 = some () ∧
        TraceRel cfg
          ((match opkSk.map DY.DiffieHellman.dhPk with
            | some opk => do
              DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
              DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
            | none => pure ()).run trN_d).2.val
          ((match (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) with
            | some opk => do
              DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
              DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
            | none => pure ()).run tr0_d).2.val := by
      cases hop : kh.opk with
      | none =>
        rw [hopk_spec.2 hop]; simp only [Option.map_none, DY.Traceful.run_pure]
        exact ⟨trivial, trivial, hr_dec⟩
      | some i =>
        obtain ⟨s, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
        rw [hs_eq] at hdec2 ⊢
        simp only [Option.map_some] at hdec2 ⊢
        obtain ⟨_, hg1, hg2, _⟩ := run_bind_some hdec2
        obtain ⟨hnotused, _⟩ := run_guardTrace_some hg1
        have ⟨he1N, he2N⟩ := run_logEvent_eq (PQXDHEvent.OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32))) trN_d
        have h22_safe := termSafe_randTerm_22 cfg trN_d tr0_d hw
        have hopk_pk_safe : TermSafe cfg trN_d tr0_d (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
          termSafe_dhPk cfg h22_safe.1 h22_safe.2.2.1
        have hnotused0 : (!DY.Libsignal.PQXDH.opkUsedB tr0_d b
            (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))) = true := by
          rw [traceRel_opkUsedB hM1 hr_dec hd_trN_d b hopk_pk_safe.1
            (by unfold randTerm; rw [termDepth_dhPk, termDepth_rand]; omega)]
          exact hnotused
        have ⟨hg10, hg20⟩ := run_guardTrace_of
          (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32))))
          hnotused0
        have ⟨he10, he20⟩ := run_logEvent_eq (PQXDHEvent.OPKUsed b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))) tr0_d
        have hr_opu := traceRel_append_pqEv hr_dec
          (ev := .OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32))) hopk_pk_safe
          (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        have ⟨hg1N, hg2N⟩ := run_guardTrace_of
          (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (DY.DiffieHellman.dhPk (randTerm 22 32)))
          hnotused
        have hN := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent
          (PQXDHEvent.OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32)))) hg1N hg2N he1N he2N
        have h0 := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent
          (PQXDHEvent.OPKUsed b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32))))) hg10 hg20 he10 he20
        exact ⟨hN.1, h0.1, by rw [hN.2, h0.2]; exact hr_opu⟩
    set trN_o := ((match opkSk.map DY.DiffieHellman.dhPk with
      | some opk => do
        DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
        DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
      | none => pure ()).run trN_d).2.val
    set tr0_o := ((match (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) with
      | some opk => do
        DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b opk
        DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b opk)
      | none => pure ()).run tr0_d).2.val
    have hleNd_o : trN_d ≤ trN_o := run_le _ trN_d
    have hle0d_o : tr0_d ≤ tr0_o := run_le _ tr0_d
    have hleN0_o : trN ≤ trN_o := DY.Trace.le_trans _ _ _ (run_le _ trN) hleNd_o
    have hle00_o : tr0 ≤ tr0_o := DY.Trace.le_trans _ _ _ (run_le _ tr0) hle0d_o
    -- BobDone
    have hbd_safe : PQXDHEventSafe cfg trN_o tr0_o
        (.BobDone b a (DY.DiffieHellman.dhPk ikB) ikA (DY.DiffieHellman.dhPk spkSk)
          (DY.PQKem.kemPk pqsk) (opkSk.map DY.DiffieHellman.dhPk) ek ct keys) := by
      have hpq_s : TermSafe cfg trN_o tr0_o (DY.PQKem.kemPk pqsk) := by
        rw [hpqsk_eq.2]
        have hnf : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
        exact ⟨(safeTerm_kemPk cfg _).mpr (Or.inl rfl), (noIkB_kemPk _).mpr trivial,
          (fillAllowed_kemPk cfg _ _).mpr ⟨fun hf => absurd hf hnf, (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial⟩,
          (encapKnown_kemPk cfg tr0_o _).mpr trivial⟩
      refine ⟨termSafe_mono cfg hleN0_o hle00_o hikB_pub_safe,
        termSafe_mono cfg hleN0_o hle00_o hikA_pub_safe,
        termSafe_dhPk cfg (termSafe_mono cfg hleN0_o hle00_o hspk_safe).1
          (termSafe_mono cfg hleN0_o hle00_o hspk_safe).2.2.1,
        hpq_s,
        fun x hx => by
          cases hop : kh.opk with
          | none => rw [hopk_spec.2 hop] at hx; cases hx
          | some i =>
            obtain ⟨s, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
            rw [hs_eq, Option.map_some, Option.some.injEq] at hx; subst hx
            have h22 := termSafe_randTerm_22 cfg trN_o tr0_o hw
            exact termSafe_dhPk cfg h22.1 h22.2.2.1,
        termSafe_mono cfg hleN0_o hle00_o hek_safe,
        termSafe_mono cfg hleN0_o hle00_o hct_safe,
        termSafe_mono cfg hleN0_o hle00_o hkeys_safe.1,
        termSafe_mono cfg hleN0_o hle00_o hkeys_safe.2.1,
        termSafe_mono cfg hleN0_o hle00_o hkeys_safe.2.2⟩
    let evBD : PQXDHEvent :=
      .BobDone b a (DY.DiffieHellman.dhPk ikB) ikA (DY.DiffieHellman.dhPk spkSk)
        (DY.PQKem.kemPk pqsk) (opkSk.map DY.DiffieHellman.dhPk) ek ct keys
    have hr_bd := traceRel_append_pqEv hopu_sim.2.2 (ev := evBD) hbd_safe
      (fun _ _ _ _ h => by dsimp only [evBD] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ h => by dsimp only [evBD] at h; injection h with _ _ _ _ _ hpq; rw [← hpq, hpqsk_eq.2])
    have hpend_bd : PendingDecryptSafe cfg (trN_o.append (EvE evBD)) (tr0_o.append (EvE (projPQXDHEvent cfg evBD))) pending := by
      have hleN := DY.Trace.le_trans _ _ _ hleNd_o (DY.Trace.append_le trN_o (EvE evBD))
      have hle0 := DY.Trace.le_trans _ _ _ hle0d_o (DY.Trace.append_le tr0_o (EvE (projPQXDHEvent cfg evBD)))
      exact ⟨trStateSafe_mono cfg hleN hle0 hpend_safe.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.1,
        ⟨termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.1.1,
         termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.1.2⟩,
        ⟨termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.1.1,
         termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.1.2⟩,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_safe.2.2.2.2.2.2.2.2.2.2.2.1,
        hpend_safe.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hpend_safe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have ⟨hrat1, hrat2, hr_rat⟩ := sim_pendingLogRatchet hr_bd b hpend_bd
    set trN_bd := trN_o.append (EvE evBD)
    set tr0_bd := tr0_o.append (EvE (projPQXDHEvent cfg evBD))
    have hle_ratN : trN_bd ≤ ((pending.logRatchet b).run trN_bd).2.val := run_le _ _
    have hle_rat0 : tr0_bd ≤ (((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val := run_le _ _
    let evHS : ComposedEvent := .HandshakeSession (pending.st.sessionInfo b) trN_o.length
    have hr_hs := traceRel_append_cEv hr_rat (ev := evHS)
      (termSafe_mono cfg hle_ratN hle_rat0 hpend_bd.1.2.2.2.2.2.1)
    have hpend_hs : PendingDecryptSafe cfg
        (((pending.logRatchet b).run trN_bd).2.val.append (CEvE evHS))
        ((((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val.append
          (CEvE (projComposedEvent cfg evHS))) pending := by
      have hleN := DY.Trace.le_trans _ _ _ hle_ratN (DY.Trace.append_le _ (CEvE evHS))
      have hle0 := DY.Trace.le_trans _ _ _ hle_rat0 (DY.Trace.append_le _ (CEvE (projComposedEvent cfg evHS)))
      exact ⟨trStateSafe_mono cfg hleN hle0 hpend_bd.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.1,
        ⟨termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.1.1,
         termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.1.2⟩,
        ⟨termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.1.1,
         termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.1.2⟩,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.2.2.2.1,
        termSafe_mono cfg hleN hle0 hpend_bd.2.2.2.2.2.2.2.2.2.2.2.1,
        hpend_bd.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hpend_bd.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨cIdx, hc1, hc2, hr_fin⟩ := sim_pendingCommit hM1 hr_hs b none hpend_hs
    -- Assemble bobHandshake on tr0
    have hhs0 :
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).1 =
          some { ikB := projTerm cfg (DY.DiffieHellman.dhPk ikB),
                 ikA := projTerm cfg ikA,
                 spk := projTerm cfg (DY.DiffieHellman.dhPk spkSk),
                 pqpk := projTerm cfg (DY.PQKem.kemPk pqsk),
                 opk := (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg),
                 ek := projTerm cfg ek, ct := projTerm cfg ct,
                 spkSk := projTerm cfg spkSk,
                 keys := projHandshakeKeys cfg keys } ∧
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
      have hbl19 : 19 < baseLen cfg.w.withOpk := by unfold baseLen; cases cfg.w.withOpk <;> decide
      have hgk1 := run_getKey_of (by rw [hr.pqSt_lt kh.ik (by omega)]; exact hStIk)
      have hgk2 := run_getKey_of (by rw [hr.pqSt_lt kh.spk (by omega)]; exact hStSpk)
      have hgk3 := run_getKey_of (by rw [hr.pqSt_lt kh.pqspk (by omega)]; exact hStPq)
      have hIdA0 : tr0.getEventAt PQXDHEvent regIdxA = some (.IdentityRegistered a ikA (projTerm cfg vkA) hon) := by
        rw [hr.pqEv_lt regIdxA hregA_eq.1, hIdA]; simp [projPQXDHEvent, hregA_eq.2.2]
      have hli0 := run_lookupIdentity_of hIdA0
      have hek0 := run_receiveMessage_of (hr.net_proj mh.ek ek hek_net)
      have hct0 := run_receiveMessage_of (hr.net_proj mh.ct ct hct_net)
      have hcan0 : DY.X25519.isCanonicalKey (projTerm cfg ek) = true := by
        rw [projTerm_isCanonicalKey]; exact hcan
      have hba0 : bobAgreement ikB spkSk pqsk opkSk ikA (projTerm cfg ek) (projTerm cfg ct) =
          some (projHandshakeKeys cfg keys) := by
        unfold bobAgreement at hba_res ⊢
        simp only [Option.pure_def, Option.some.injEq] at hba_res ⊢
        rw [← hba_res, projTerm_pqxdhKdf, projTerm_pqxdhIkm]
        have hne5 : ikB ≠ randTerm cfg.baseA 32 := by rw [hikB_eq.2]; exact safeTerm_ne_baseA cfg (safeTerm_randTerm_5 cfg)
        have hne10 : spkSk ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hspk_safe.1
        rw [projTerm_agree cfg hne10, projTerm_agree cfg hne5, projTerm_agree cfg hne10,
            hregA_eq.2.2, show projTerm cfg ikB = ikB by rw [hikB_eq.2, projTerm_randTerm],
            show projTerm cfg spkSk = spkSk by rw [hspk_eq.2, projTerm_randTerm]]
        congr 1; congr 1
        · cases hop : kh.opk with
          | none => rw [hopk_spec.2 hop]; rfl
          | some i =>
            obtain ⟨s, rfl, _, hw, rfl, _⟩ := hopk_spec.1 i hop
            have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
            have hne22 : randTerm 22 32 ≠ randTerm cfg.baseA 32 := randTerm_ne_of_ts_ne (by omega)
            simp [projTerm_agree cfg hne22, projTerm_randTerm]
        · rw [hpqsk_eq.2]
          have hdec := projTerm_kemDecap_bob cfg ct
          have hnf16 : ¬ isFillKemRej cfg (randTerm 16 64) := fun hm => hm.1 rfl
          have hrej : projTerm cfg (DY.PQKem.kemRejKey (randTerm 16 64) ct) =
              DY.PQKem.kemRejKey (randTerm 16 64) (projTerm cfg ct) := by
            change projTerm cfg ({ sk := randTerm 16 64, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack = _
            rw [projTerm_kemRej]; simp [hnf16, projTerm_randTerm]; rfl
          cases hd_c : (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes) with
          | none =>
            rw [hd_c] at hdec; simp only [Option.map_none] at hdec
            simp [DY.Libsignal.PQXDH.errToOption, ← hdec, hrej]
          | some ss =>
            rw [hd_c] at hdec; simp only [Option.map_some] at hdec
            simp [DY.Libsignal.PQXDH.errToOption, ← hdec]
      have hp_ikB : projTerm cfg (DY.DiffieHellman.dhPk ikB) = DY.DiffieHellman.dhPk ikB := by
        rw [hikB_eq.2, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 5 ≠ cfg.baseA), projTerm_randTerm]
      have hp_spk : projTerm cfg (DY.DiffieHellman.dhPk spkSk) = DY.DiffieHellman.dhPk spkSk := by
        rw [hspk_eq.2, projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 10 ≠ cfg.baseA), projTerm_randTerm]
      have hp_spkSk : projTerm cfg spkSk = spkSk := by rw [hspk_eq.2, projTerm_randTerm]
      have hp_pqpk : projTerm cfg (DY.PQKem.kemPk pqsk) = DY.PQKem.kemPk pqsk := by
        rw [hpqsk_eq.2]; exact (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl
      have hp_opk : (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) = opkSk.map DY.DiffieHellman.dhPk := by
        cases hop : kh.opk with
        | none => rw [hopk_spec.2 hop]; rfl
        | some i =>
          obtain ⟨s, rfl, _, hw, rfl, _⟩ := hopk_spec.1 i hop
          have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
          simp only [Option.map_some, Option.some.injEq]
          rw [projTerm_dhPk]; simp [randTerm_ne_of_ts_ne (by omega : 22 ≠ cfg.baseA), projTerm_randTerm]
      have hhs0_raw :
          ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).1 =
            some { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
                   pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                   ek := projTerm cfg ek, ct := projTerm cfg ct, spkSk,
                   keys := projHandshakeKeys cfg keys } ∧
          ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
        unfold bobHandshake
        refine run_bind_pair hgk1 ?_
        refine run_bind_pair hgk2 ?_
        refine run_bind_pair hgk3 ?_
        cases hop : kh.opk with
        | none =>
          have hnone := hopk_spec.2 hop; subst hnone
          refine run_bind_pair (run_pure_eq none tr0) ?_
          refine run_bind_pair hli0 ?_
          refine run_bind_pair hek0 ?_
          refine run_bind_pair hct0 ?_
          refine run_bind_pair (run_guard_of hcan0 tr0) ?_
          rw [hba0]; exact run_pure_eq _ tr0
        | some i =>
          obtain ⟨s, rfl, rfl, hw, rfl, hStOpk⟩ := hopk_spec.1 i hop
          have hlt24 : 24 < baseLen cfg.w.withOpk := by unfold baseLen; simp [hw]
          have hg := run_getKey_of (by rw [hr.pqSt_lt 24 hlt24]; exact hStOpk)
          refine run_bind_pair hg ?_
          refine run_bind_pair (run_pure_eq (some (randTerm 22 32)) tr0) ?_
          refine run_bind_pair hli0 ?_
          refine run_bind_pair hek0 ?_
          refine run_bind_pair hct0 ?_
          refine run_bind_pair (run_guard_of hcan0 tr0) ?_
          rw [hba0]; exact run_pure_eq _ tr0
      refine ⟨?_, hhs0_raw.2⟩
      rw [hhs0_raw.1]; congr 1
      rw [hp_ikB, hregA_eq.2.2, hp_spk, hp_pqpk, hp_opk, hp_spkSk]
    -- Combine the full bobStart runs on trN and tr0
    have hrm0 := run_receiveSignalMsg_of (hr.net_proj mh.msg rawMsg hraw_net)
      (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg
    have hst0_proj : initBobState a (serializedIk (projTerm cfg (DY.DiffieHellman.dhPk ikB)))
        (serializedIk (projTerm cfg ikA)) (projTerm cfg spkSk) (projTRSignalMsg cfg msg).ratchetKey
        (projHandshakeKeys cfg keys).rk (projHandshakeKeys cfg keys).ck (projHandshakeKeys cfg keys).pqr =
        projTRState cfg st0 := by
      unfold st0 serializedIk encodeEC DY.Libsignal.TripleRatchet.litByte projHandshakeKeys projTRSignalMsg
      rw [projTerm_initBobState, projTerm_concat, projTerm_concat, projTerm_literalToBytes]
    have ⟨tl1N, tl2N⟩ := run_traceLength_eq trN_o
    have ⟨tl10, tl20⟩ := run_traceLength_eq tr0_o
    rw [hopu_sim.2.2.len_eq] at tl10
    have hbdN := run_logEvent_eq evBD trN_o
    have hbd0 := run_logEvent_eq (projPQXDHEvent cfg evBD) tr0_o
    have hhsN := run_logEvent_eq evHS ((pending.logRatchet b).run trN_bd).2.val
    have hhs0_ev := run_logEvent_eq (projComposedEvent cfg evHS)
      (((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val
    have hN_tail :
        ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent evBD
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b none).run trN_o).1 = some cIdx ∧
        ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent evBD
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b none).run trN_o).2.val =
          ((pending.commit b none).run (((pending.logRatchet b).run trN_bd).2.val.append (CEvE evHS))).2.val := by
      refine run_bind_pair ⟨tl1N, tl2N⟩ ?_
      refine run_bind_pair hbdN ?_
      refine run_bind_pair ⟨hrat1, rfl⟩ ?_
      refine run_bind_pair hhsN ?_
      exact ⟨hc1, rfl⟩
    have h0_tail :
        ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (projPQXDHEvent cfg evBD)
          (projPendingDecrypt cfg pending).logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((projPendingDecrypt cfg pending).st.sessionInfo b) doneIdx)
          (projPendingDecrypt cfg pending).commit b none).run tr0_o).1 = some cIdx ∧
        ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (projPQXDHEvent cfg evBD)
          (projPendingDecrypt cfg pending).logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((projPendingDecrypt cfg pending).st.sessionInfo b) doneIdx)
          (projPendingDecrypt cfg pending).commit b none).run tr0_o).2.val =
          (((projPendingDecrypt cfg pending).commit b none).run
            ((((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val.append
              (CEvE (projComposedEvent cfg evHS)))).2.val := by
      refine run_bind_pair ⟨tl10, tl20⟩ ?_
      refine run_bind_pair hbd0 ?_
      refine run_bind_pair ⟨hrat2, rfl⟩ ?_
      refine run_bind_pair hhs0_ev ?_
      exact ⟨hc2, rfl⟩
    have hN_full :
        ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run trN).2.val =
          ((pending.commit b none).run (((pending.logRatchet b).run trN_bd).2.val.append (CEvE evHS))).2.val := by
      unfold bobStart
      rw [hhs_tr, hrm_tr, hdec_tr]
      cases hop : kh.opk with
      | none =>
        have hnone := hopk_spec.2 hop
        have htrNo : trN_o = trN_d := by
          dsimp only [trN_o]; rw [hnone, Option.map_none]; exact (run_pure_eq () trN_d).2
        rw [htrNo] at hN_tail
        dsimp only [evBD] at hN_tail
        simp only [hnone, Option.map_none] at hN_tail ⊢
        exact hN_tail.2
      | some i =>
        obtain ⟨s, hs_eq, _, _, rfl, _⟩ := hopk_spec.1 i hop
        have hnotused : (!DY.Libsignal.PQXDH.opkUsedB trN_d b (DY.DiffieHellman.dhPk (randTerm 22 32))) = true := by
          rw [hs_eq] at hdec2; simp only [Option.map_some] at hdec2
          exact (run_guardTrace_some (run_bind_some hdec2).choose_spec.1).1
        have hgt := run_guardTrace_of
          (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (DY.DiffieHellman.dhPk (randTerm 22 32)))
          hnotused
        have he1 := run_logEvent_eq (PQXDHEvent.OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32))) trN_d
        have htrNo : trN_o = trN_d.append (EvE (PQXDHEvent.OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32)))) := by
          dsimp only [trN_o]; rw [hs_eq, Option.map_some]
          exact (run_bind_pair hgt he1).2
        rw [htrNo] at hN_tail
        dsimp only [evBD] at hN_tail
        simp only [hs_eq, Option.map_some] at hN_tail ⊢
        exact (run_bind_pair hgt (run_bind_pair he1 hN_tail)).2
    have h0_full :
        ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).1 = some cIdx ∧
        ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val =
          (((projPendingDecrypt cfg pending).commit b none).run
            ((((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val.append
              (CEvE (projComposedEvent cfg evHS)))).2.val := by
      unfold bobStart
      refine run_bind_pair hhs0 ?_
      refine run_bind_pair hrm0 ?_
      dsimp only; rw [hst0_proj]
      refine run_bind_pair ⟨hdec0_1, rfl⟩ ?_
      cases hop : kh.opk with
      | none =>
        have hnone := hopk_spec.2 hop
        have htr0o : tr0_o = tr0_d := by
          dsimp only [tr0_o]; rw [hnone, Option.map_none, Option.map_none]; exact (run_pure_eq () tr0_d).2
        rw [htr0o] at h0_tail
        dsimp only [evBD, projPQXDHEvent] at h0_tail
        simp only [hnone, Option.map_none] at h0_tail ⊢
        exact h0_tail
      | some i =>
        obtain ⟨s, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
        have hnotused : (!DY.Libsignal.PQXDH.opkUsedB trN_d b (DY.DiffieHellman.dhPk (randTerm 22 32))) = true := by
          rw [hs_eq] at hdec2; simp only [Option.map_some] at hdec2
          exact (run_guardTrace_some (run_bind_some hdec2).choose_spec.1).1
        have h22_safe := termSafe_randTerm_22 cfg trN_d tr0_d hw
        have hopk_pk_safe : TermSafe cfg trN_d tr0_d (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
          termSafe_dhPk cfg h22_safe.1 h22_safe.2.2.1
        have hnotused0 : (!DY.Libsignal.PQXDH.opkUsedB tr0_d b
            (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))) = true := by
          rw [traceRel_opkUsedB hM1 hr_dec hd_trN_d b hopk_pk_safe.1
            (by unfold randTerm; rw [termDepth_dhPk, termDepth_rand]; omega)]
          exact hnotused
        have hgt0 := run_guardTrace_of
          (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32))))
          hnotused0
        have he10 := run_logEvent_eq (PQXDHEvent.OPKUsed b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))) tr0_d
        have htr0o : tr0_o = tr0_d.append (EvE (PQXDHEvent.OPKUsed b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32))))) := by
          dsimp only [tr0_o]; rw [hs_eq, Option.map_some, Option.map_some]
          exact (run_bind_pair hgt0 he10).2
        rw [htr0o] at h0_tail
        dsimp only [evBD, projPQXDHEvent] at h0_tail
        simp only [hs_eq, Option.map_some] at h0_tail ⊢
        exact run_bind_pair hgt0 (run_bind_pair he10 h0_tail)
    refine ⟨by
        dsimp only [Step.PreCond, Step.toInput, projStep]
        rw [stepIn_preCond_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx)]
        trivial,
      trivial, ?_, ?_, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, projStep]
      exact (stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability
        (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr0).trans (by
        dsimp only [DY.Libsignal.Composed.bobStart.reachability]; rw [h0_full.1]; rfl)
    · rw [hnextN_eq, hnext0_eq, hN_full, h0_full.2]; exact hr_fin
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [hek_net, hct_net, hraw_net]
    · exact ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩

/-- Parsing an honest `trHonestWireMsg ++ computeMac` frame recovers its fields verbatim. -/
theorem parseTrSignalMsg_trHonestWireMsg_computeMac
    (rk_s : DY.Bytes) (ns_s pn_s : UInt32) (ct_s pqMsg_s macKey myIk peerIk : DY.Bytes) :
    let wire_s := trHonestWireMsg rk_s ns_s pn_s ct_s pqMsg_s
    let mac_s := computeMac macKey myIk peerIk wire_s
    parseTrSignalMsg (DY.Concat.concat wire_s mac_s) =
      some { wire := wire_s
             mac := mac_s
             version := messageVersion
             ratchetKey := rk_s
             counter := ns_s
             ciphertext := ct_s
             pqRatchet := pqMsg_s } := by
  intro wire_s mac_s
  unfold parseTrSignalMsg
  have hmac_len : mac_s.length = DY.Trunc.trunc8Length := by
    simp only [mac_s, computeMac, DY.Libsignal.TripleRatchet.hmac, DY.Trunc.length_trunc8,
      kdfExtract_length, DY.Trunc.trunc8Length]; rfl
  have hlen : (DY.Concat.concat wire_s mac_s).length - DY.Trunc.trunc8Length = wire_s.length := by
    rw [DY.Concat.length_concat, hmac_len]; omega
  rw [hlen, DY.Concat.split_concat]
  dsimp only [wire_s, trHonestWireMsg]
  simp only [Bind.bind, Pure.pure, Option.bind_some, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

/-- Step 4: `.messageEncrypt me stateIdx coinsLen pqIdx`. -/
theorem sim_messageEncrypt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr : TraceRel cfg trN tr0)
    (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond trN)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk trN)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)) :
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).PreCond tr0 ∧
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
      ((projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0) ∧
    (∃ wire mac msg,
      lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) =
        some (DY.Concat.concat wire mac) ∧
      parseTrSignalMsg (DY.Concat.concat wire mac) = some msg ∧
      parseTrSignalMsg (projTerm cfg (DY.Concat.concat wire mac)) = some (projTRSignalMsg cfg msg) ∧
      msg.wire = wire ∧ SafeTerm cfg wire ∧ termDepth wire ≤ cfg.M) := by
  have hok' : ((messageEncrypt me stateIdx coinsLen pqIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) trN
  have hnext0_eq : (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0 =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
  unfold messageEncrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hns, hns_t⟩ := run_guard_some h3; rw [hns_t] at h4 htr2
  obtain ⟨m, h5, h6, htr3⟩ := run_bind_some h4
  have ⟨hm1, hm2⟩ := run_genRand_eq 32 trN; rw [hm1] at h5; injection h5 with hm_eq; subst hm_eq
  rw [hm2] at h6 htr3
  obtain ⟨coins, h7, h8, htr4⟩ := run_bind_some h6
  have ⟨hc1, hc2⟩ := run_genRand_eq coinsLen (trN.append (RndE 32))
  rw [hc1] at h7; injection h7 with hc_eq; subst hc_eq
  rw [hc2] at h8 htr4
  set trN2 := (trN.append (RndE 32)).append (RndE coinsLen)
  set spqrOut := DY.Spqr.spqrSend st.spqr (randTerm (trN.append (RndE 32)).length coinsLen)
  have hspqr_eta : spqrOut = (spqrOut.1, spqrOut.2.1, spqrOut.2.2) := rfl
  rw [hspqr_eta] at h8 htr4; dsimp only at h8 htr4
  obtain ⟨_, h9, h10, htr5⟩ := run_bind_some h8
  have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq spqrOut.2.1 trN2
  have hkdf_eta : kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) := rfl
  rw [hkdf_eta] at h10 htr5; dsimp only at h10 htr5
  rw [hsnd2] at h10 htr5
  set trN3 := trN2.append (NetE spqrOut.2.1)
  obtain ⟨pqSalt, h11, h12, htr6⟩ := run_bind_some h10
  obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some h11; rw [hpq_t] at h12 htr6
  set ck' := (kdfCk st.cks).1
  set seed := (kdfCk st.cks).2
  set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  set trN4 := trN3.append (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32)))
  set trN5 := trN4.append (TREvE (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx))
  set trN6 := trN5.append (TRStE me st')
  set trN7 := trN6.append (NetE (DY.Concat.concat wire mac))
  have htrN_end : ((messageEncrypt me stateIdx coinsLen pqIdx).run trN).2.val = trN7 := by
    unfold messageEncrypt; rw [htr1, htr2, htr3, htr4, htr5, htr6]
    have ⟨e1, e2⟩ := run_logEvent_eq (TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32)) trN3
    have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx) trN4
    have ⟨s1, s2⟩ := run_storeLocalState_eq me st' trN5
    have ⟨n1, n2⟩ := run_sendMessage_eq (DY.Concat.concat wire mac) trN6
    have h_st := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me st') e3 e4 s1 s2
    have h_msg := run_bind_eq (f := fun _ => DY.Network.sendMessage (DY.Concat.concat wire mac)) h_st.1 h_st.2 n1 n2
    exact (run_bind_eq (f := fun _ => do
      let _ ← logMessageKeyAndStore me (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx st'
      DY.Network.sendMessage (DY.Concat.concat wire mac)) e1 e2 h_msg.1 h_msg.2).2
  -- Build TraceRel along the 7 appends
  have hr1 := traceRel_append_rnd hr 32
  have hr2 := traceRel_append_rnd hr1 coinsLen
  set tr02 := (tr0.append (RndE 32)).append (RndE coinsLen)
  have hleN02 : trN ≤ trN2 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)
  have hle002 : tr0 ≤ tr02 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)
  have hst2 := trStateSafe_mono cfg hleN02 hle002 (hr.trSt_safe stateIdx ⟨me, st⟩ hst_at)
  have hm_safe : TermSafe cfg trN2 tr02 (randTerm trN.length 32) := termSafe_randTerm_ge cfg _ _ hr.base_le
  have hcoins_safe : TermSafe cfg trN2 tr02 (randTerm (trN.append (RndE 32)).length coinsLen) :=
    termSafe_randTerm_ge cfg _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; have := hr.base_le; omega)
  have hspqr_safe := termSafe_spqrSend cfg hst2.2.2.2.2.2.2.1 hcoins_safe
  have hd_trN7 : TraceDepthLe cfg.M trN7 := by rwa [hnextN_eq, htrN_end] at hd_next
  have hle37 : trN3 ≤ trN7 :=
    DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
  have hd_key : termDepth spqrOut.2.1 ≤ cfg.M :=
    (traceDepthLe_of_le hle37 hd_trN7).1 trN2.length spqrOut.2.1 (by
      rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN2 (NetE _)])
  have hd_wm : termDepth (DY.Concat.concat wire mac) ≤ cfg.M :=
    hd_trN7.1 trN6.length (DY.Concat.concat wire mac) (by
      rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN6 (NetE _)])
  have hr3 := traceRel_append_net hr2 hspqr_safe.2.1 hd_key
  set tr03 := tr02.append (NetE (projTerm cfg spqrOut.2.1))
  have hleN23 : trN2 ≤ trN3 := DY.Trace.append_le _ _
  have hle023 : tr02 ≤ tr03 := DY.Trace.append_le _ _
  have hst3 := trStateSafe_mono cfg hleN23 hle023 hst2
  have hpq3 := termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr3 hpq_net)
  have hkc3 := termSafe_kdfCk cfg hst3.2.2.2.2.1
  have hdhpk3 : TermSafe cfg trN3 tr03 (DY.DiffieHellman.dhPk st.dhs) :=
    termSafe_dhPk cfg hst3.2.2.2.1.1 hst3.2.2.2.1.2.2.1
  have hr4 := traceRel_append_trEv hr3
    (ev := .Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32))
    ⟨hdhpk3, termSafe_mono cfg hleN23 hle023 hm_safe⟩
  have hleN34 := DY.Trace.append_le trN3 (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32)))
  have hle034 := DY.Trace.append_le tr03 (TREvE (projTREvent cfg (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32))))
  set tr04 := tr03.append (TREvE (projTREvent cfg (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32))))
  have hr5 := traceRel_append_trEv hr4
    (ev := .MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)
    ⟨termSafe_mono cfg hleN34 hle034 hst3.2.2.2.2.2.1,
     termSafe_mono cfg hleN34 hle034 hkc3.2,
     termSafe_mono cfg hleN34 hle034 hpq3⟩
  set tr05 := tr04.append (TREvE (projTREvent cfg (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)))
  have hleN35 := DY.Trace.le_trans _ _ _ hleN34
    (DY.Trace.append_le trN4 (TREvE (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)))
  have hle035 := DY.Trace.le_trans _ _ _ hle034
    (DY.Trace.append_le tr04 (TREvE (projTREvent cfg (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx))))
  have hst5 := trStateSafe_mono cfg hleN35 hle035 hst3
  have hst'_safe5 : TRStateSafe cfg trN5 tr05 st' :=
    ⟨hst5.1, hst5.2.1, hst5.2.2.1, hst5.2.2.2.1,
     termSafe_mono cfg hleN35 hle035 hkc3.1, hst5.2.2.2.2.2.1,
     termSafe_mono cfg (DY.Trace.le_trans _ _ _ hleN23 hleN35) (DY.Trace.le_trans _ _ _ hle023 hle035) hspqr_safe.1,
     hst5.2.2.2.2.2.2.2⟩
  have hr6 := traceRel_append_trSt hr5 me hst'_safe5
  set tr06 := tr05.append (TRStE me (projTRState cfg st'))
  have hleN36 := DY.Trace.le_trans _ _ _ hleN35 (DY.Trace.append_le trN5 (TRStE me st'))
  have hle036 := DY.Trace.le_trans _ _ _ hle035 (DY.Trace.append_le tr05 (TRStE me (projTRState cfg st')))
  have hkeys6 := termSafe_trMsgKeys cfg (termSafe_mono cfg hleN36 hle036 hpq3)
    (termSafe_mono cfg hleN36 hle036 hkc3.2)
  have hm6 := termSafe_mono cfg (DY.Trace.le_trans _ _ _ hleN23 hleN36) (DY.Trace.le_trans _ _ _ hle023 hle036) hm_safe
  have hsym6 : TermSafe cfg trN6 tr06
      (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32)) :=
    ⟨(safeTerm_sym cfg _ _ _).mpr ⟨hkeys6.1.1, hkeys6.2.2.1, hm6.1⟩,
     (noIkB_sym _ _ _).mpr hm6.2.1,
     (fillAllowed_sym cfg _ _ _ _).mpr ⟨hkeys6.1.2.2.1, hkeys6.2.2.2.2.1, hm6.2.2.1⟩,
     (encapKnown_sym cfg _ _ _ _).mpr hm6.2.2.2⟩
  have hspqrMsg6 := termSafe_mono cfg (DY.Trace.le_trans _ _ _ hleN23 hleN36)
    (DY.Trace.le_trans _ _ _ hle023 hle036) hspqr_safe.2.2
  have hwire6 : TermSafe cfg trN6 tr06 wire :=
    ⟨(safeTerm_trWire cfg _).mpr ⟨(termSafe_mono cfg hleN36 hle036 hdhpk3).1, hsym6.1, hspqrMsg6.1⟩,
     (noIkB_trWire _).mpr ⟨(termSafe_mono cfg hleN36 hle036 hdhpk3).2.1, hsym6.2.1, hspqrMsg6.2.1⟩,
     (fillAllowed_trWire cfg _ _).mpr ⟨(termSafe_mono cfg hleN36 hle036 hdhpk3).2.2.1, hsym6.2.2.1, hspqrMsg6.2.2.1⟩,
     (encapKnown_trWire cfg _ _).mpr ⟨(termSafe_mono cfg hleN36 hle036 hdhpk3).2.2.2, hsym6.2.2.2, hspqrMsg6.2.2.2⟩⟩
  have hst6 := trStateSafe_mono cfg hleN36 hle036 hst3
  have hmac6 := termSafe_computeMac cfg hkeys6.2.1 hst6.1 hst6.2.1 hwire6
  have hr7 := traceRel_append_net hr6 (termSafe_concat cfg hwire6 hmac6) hd_wm
  -- Run messageEncrypt on tr0
  have hdhs_ne : st.dhs ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hst2.2.2.2.1.1
  have hdhpk_proj : projTerm cfg (DY.DiffieHellman.dhPk st.dhs) =
      DY.DiffieHellman.dhPk (projTerm cfg st.dhs) := by
    rw [projTerm_dhPk]; simp [hdhs_ne]
  have hspqr_proj := projTerm_spqrSend cfg st.spqr (randTerm (trN.append (RndE 32)).length coinsLen)
  rw [projTerm_randTerm] at hspqr_proj
  have hkdf_proj := projTerm_kdfCk cfg st.cks
  have hmk_proj := projTerm_trMsgKeys cfg pqSalt seed
  have hwire_proj : projTerm cfg wire =
      trHonestWireMsg (DY.DiffieHellman.dhPk (projTRState cfg st).dhs) st.ns st.pn
        (DY.SymEnc.symEnc (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
          (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv (randTerm trN.length 32))
        (projTerm cfg spqrOut.2.2) := by
    unfold wire
    rw [projTerm_trHonestWireMsg, hdhpk_proj, projTerm_sym, projTerm_randTerm, ← hmk_proj]
    rfl
  have hmac_proj : projTerm cfg mac =
      computeMac (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).macKey
        (projTRState cfg st).myIk (projTRState cfg st).peerIk (projTerm cfg wire) := by
    unfold mac; rw [projTerm_computeMac, ← hmk_proj]; rfl
  have hst'_proj : projTRState cfg st' =
      let stP := projTRState cfg st
      { stP with
        cks := (kdfCk stP.cks).1,
        ns := st.ns + 1,
        spqr := projTerm cfg spqrOut.1 } := by
    unfold st' projTRState projDRState; dsimp only
    rw [← congrArg Prod.fst hkdf_proj]
  have h0_run :
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1 = some tr06.length ∧
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val =
        tr06.append (NetE (projTerm cfg (DY.Concat.concat wire mac))) := by
    unfold messageEncrypt
    have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
    have hgd0 := run_guard_of hns tr0
    have hrnd10 := run_genRand_eq 32 tr0; rw [hr.len_eq] at hrnd10
    have hrnd20 := run_genRand_eq coinsLen (tr0.append (RndE 32)); rw [hr1.len_eq] at hrnd20
    have hsnd0 := run_sendMessage_eq (projTerm cfg spqrOut.2.1) tr02
    have hrcv0 := run_receiveMessage_of (hr3.net_proj pqIdx pqSalt hpq_net)
    have he10 := run_logEvent_eq (projTREvent cfg (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32))) tr03
    have he20 := run_logEvent_eq (projTREvent cfg (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)) tr04
    have hst0 := run_storeLocalState_eq me (projTRState cfg st') tr05
    have hsndF0 := run_sendMessage_eq (projTerm cfg (DY.Concat.concat wire mac)) tr06
    refine run_bind_pair hg0 ?_
    refine run_bind_pair hgd0 ?_
    refine run_bind_pair hrnd10 ?_
    refine run_bind_pair hrnd20 ?_
    dsimp only
    have hspqr_eq0 : DY.Spqr.spqrSend (projTRState cfg st).spqr (randTerm (trN.append (RndE 32)).length coinsLen) =
        (projTerm cfg spqrOut.1, projTerm cfg spqrOut.2.1, projTerm cfg spqrOut.2.2) := by
      dsimp only [projTRState]; exact hspqr_proj.symm
    rw [hspqr_eq0]; dsimp only
    refine run_bind_pair hsnd0 ?_
    refine run_bind_pair hrcv0 ?_
    have hkdf_eq0 : kdfCk (projTRState cfg st).cks = (projTerm cfg ck', projTerm cfg seed) := by
      dsimp only [projTRState, projDRState]; exact hkdf_proj.symm
    rw [hkdf_eq0]; dsimp only
    have hst'_eq : { projTRState cfg st with cks := projTerm cfg ck', ns := st.ns + 1, spqr := projTerm cfg spqrOut.1 } =
        projTRState cfg st' := by
      unfold st' projTRState projDRState; rfl
    have he10' : ((DY.ProtocolEvent.logEvent (TREvent.Sent me (projTRState cfg st).peer
        (DY.DiffieHellman.dhPk (projTRState cfg st).dhs) (projTRState cfg st).ns
        (randTerm trN.length 32))).run tr03).1 = some () ∧
        ((DY.ProtocolEvent.logEvent (TREvent.Sent me (projTRState cfg st).peer
        (DY.DiffieHellman.dhPk (projTRState cfg st).dhs) (projTRState cfg st).ns
        (randTerm trN.length 32))).run tr03).2.val = tr04 := by
      have htr04_eq : tr03.append (TREvE (TREvent.Sent me st.peer (DY.DiffieHellman.dhPk (projTerm cfg st.dhs)) st.ns
          (randTerm trN.length 32))) = tr04 := by
        dsimp only [tr04, projTREvent]; rw [hdhpk_proj, projTerm_randTerm]
      dsimp only [projTREvent, projTRState, projDRState] at he10 ⊢
      rw [hdhpk_proj, projTerm_randTerm] at he10
      exact ⟨he10.1, he10.2.trans htr04_eq⟩
    refine run_bind_pair he10' ?_
    have hlogSt0 : ((logMessageKeyAndStore me ((projTRState cfg st).sessionInfo me) .sender
        (projTerm cfg seed) (projTerm cfg pqSalt) (projTRState cfg st).ns (projTRState cfg st).rIdx stateIdx
        { projTRState cfg st with cks := projTerm cfg ck', ns := st.ns + 1, spqr := projTerm cfg spqrOut.1 }).run tr04).1 =
          some tr05.length ∧
        ((logMessageKeyAndStore me ((projTRState cfg st).sessionInfo me) .sender
        (projTerm cfg seed) (projTerm cfg pqSalt) (projTRState cfg st).ns (projTRState cfg st).rIdx stateIdx
        { projTRState cfg st with cks := projTerm cfg ck', ns := st.ns + 1, spqr := projTerm cfg spqrOut.1 }).run tr04).2.val =
          tr06 := by
      unfold logMessageKeyAndStore
      refine run_bind_pair he20 ?_
      rw [hst'_eq]; exact hst0
    refine run_bind_pair hlogSt0 ?_
    have hns_eq : (projTRState cfg st).ns = st.ns := rfl
    have hpn_eq : (projTRState cfg st).pn = st.pn := rfl
    rw [hns_eq, hpn_eq, ← hwire_proj, ← hmac_proj, ← projTerm_concat]
    exact hsndF0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
    rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx)] at hpre ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hpre ⊢
    rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  · dsimp only [Step.LocalOk, projStep] at hloc ⊢
    unfold encryptOwnSpqrKeyIdx encryptAbortAfterSpqrIdx at hloc ⊢
    rw [hr.len_eq]; exact hloc
  · dsimp only [Step.ok, Step.toInput, projStep]
    exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, coinsLen, pqIdx) tr0).trans (by
      dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability]; rw [h0_run.1]; rfl)
  · rw [hnextN_eq, hnext0_eq, htrN_end, h0_run.2]; exact hr7
  · have hparse := parseTrSignalMsg_trHonestWireMsg_computeMac
      (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
      (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32))
      spqrOut.2.2 keys.macKey st.myIk st.peerIk
    have hlast : lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) =
        some (DY.Concat.concat wire mac) := by
      rw [hnextN_eq, htrN_end]
      unfold lastSent
      have hlt : trN.length < trN7.length := by
        simp only [trN7, trN6, trN5, trN4, trN3, trN2, DY.Trace.append_eq_1,
          DY.Trace.length_eq_2]; omega
      simp only [hlt, ↓reduceIte]
      have hsub : trN7.length - 1 = trN6.length := by
        simp only [trN7, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      rw [hsub, DY.Trace.getMessageSentAt_eq_1,
        Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN6 (NetE (DY.Concat.concat wire mac))]
    have hmac_t : ∃ a b, mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b) :=
      ⟨_, _, rfl⟩
    refine ⟨wire, mac, _, hlast, hparse,
      projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hparse hmac_t, rfl, hwire6.1, ?_⟩
    rw [termDepth_concat] at hd_wm; omega

/-- Step 5: `.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecrypt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hM : 1 ≤ cfg.M)
    (hr : TraceRel cfg trN tr0)
    (hpre : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond trN)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next tr0) ∧
    (trN.getMessageSentAt msgIdx).isSome = true ∧
    (∃ rawMsg msg, trN.getMessageSentAt msgIdx = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  have hok' : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next tr0 =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
  have hd_trN : TraceDepthLe cfg.M trN :=
    traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  unfold messageDecrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3
  rw [hrm_t] at h4 htr2
  obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some h4
  have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have hdrecv := fun c hc => (trState_field_depths (hd_trN.2.1 stateIdx ⟨me, st⟩ hst_at)).2.2.2.2.2.2.2 c hc |>.1
  have hmsg_safe := termSafe_parseTrSignalMsg cfg hp_msg
    (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hraw_net))
  have hmsg_dep := parseTrSignalMsg_termDepth_lt hp_msg
  have hraw_dep : termDepth rawMsg ≤ cfg.M := hd_trN.1 msgIdx rawMsg hraw_net
  have hd_after_dec : TraceDepthLe cfg.M ((decryptInMemory st msg pqIdx spqrMsgIdx).run trN).2.val := by
    have hle : ((decryptInMemory st msg pqIdx spqrMsgIdx).run trN).2.val ≤
        (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN := by
      rw [hnextN_eq]; unfold messageDecrypt; rw [htr1, htr2, hdec_tr]; exact run_le _ _
    exact traceDepthLe_of_le hle hd_next
  have ⟨hdec0_1, hr_dec, hpend_safe, hmac_trunc⟩ :=
    sim_decryptInMemory hM hr hst_safe hdrecv hmsg_safe (by omega) hdec1 hd_after_dec
  have ⟨hrat1, hrat2, hr_rat⟩ := sim_pendingLogRatchet hr_dec me hpend_safe
  have hle_ratN := run_le (pending.logRatchet me) ((decryptInMemory st msg pqIdx spqrMsgIdx).run trN).2.val
  have hle_rat0 := run_le ((projPendingDecrypt cfg pending).logRatchet me)
    ((decryptInMemory (projTRState cfg st) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val
  have hpend_rat : PendingDecryptSafe cfg _ _ pending :=
    ⟨trStateSafe_mono cfg hle_ratN hle_rat0 hpend_safe.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.1,
     ⟨termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.1.1,
      termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.1.2⟩,
     ⟨termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.1.1,
      termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.1.2⟩,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.2.2.2.1,
     termSafe_mono cfg hle_ratN hle_rat0 hpend_safe.2.2.2.2.2.2.2.2.2.2.2.1,
     hpend_safe.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hpend_safe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨cIdx, hc1, hc2, hr_fin⟩ := sim_pendingCommit hM hr_rat me (some stateIdx) hpend_rat
  have hN_end : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run trN).2.val =
      ((pending.commit me (some stateIdx)).run
        ((pending.logRatchet me).run ((decryptInMemory st msg pqIdx spqrMsgIdx).run trN).2.val).2.val).2.val := by
    unfold messageDecrypt; rw [htr1, htr2, hdec_tr]
    exact (run_bind_eq hrat1 rfl hc1 rfl).2
  have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
  have hrm0 := run_receiveSignalMsg_of (hr.net_proj msgIdx rawMsg hraw_net)
    (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg
  have h0_rat := run_bind_eq (f := fun _ => (projPendingDecrypt cfg pending).commit me (some stateIdx))
    hrat2 rfl hc2 rfl
  have h0_dec := run_bind_eq (f := fun pend => do pend.logRatchet me; pend.commit me (some stateIdx))
    hdec0_1 rfl h0_rat.1 h0_rat.2
  have h0_rm := run_bind_eq (f := fun m => do
      let pend ← decryptInMemory (projTRState cfg st) m pqIdx spqrMsgIdx
      pend.logRatchet me
      pend.commit me (some stateIdx))
    hrm0.1 hrm0.2 h0_dec.1 h0_dec.2
  have h0_full := run_bind_eq (f := fun st0 => do
      let m ← receiveSignalMsg msgIdx
      let pend ← decryptInMemory st0 m pqIdx spqrMsgIdx
      pend.logRatchet me
      pend.commit me (some stateIdx))
    hg0.1 hg0.2 h0_rm.1 h0_rm.2
  refine ⟨?_, trivial, ?_, ?_, by simp [hraw_net],
    ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩⟩
  · dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
    rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx)] at hpre ⊢
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hpre ⊢
    rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  · dsimp only [Step.ok, Step.toInput, projStep]
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx)]
    dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability, messageDecrypt]
    rw [h0_full.1]; rfl
  · rw [hnextN_eq, hnext0_eq, hN_end]
    dsimp only [messageDecrypt]; rw [h0_full.2]; exact hr_fin

/-- Step 6: `.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecryptSkipped {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : TraceRel cfg trN tr0)
    (hpre : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond trN)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next tr0) ∧
    (trN.getMessageSentAt msgIdx).isSome = true ∧
    (∃ rawMsg msg, trN.getMessageSentAt msgIdx = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  have hok' : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next tr0 =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
  have hd_trN : TraceDepthLe cfg.M trN :=
    traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  unfold messageDecryptSkipped at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3
  rw [hrm_t] at h4 htr2
  obtain ⟨e, h5, h6, htr3⟩ := run_bind_some h4
  have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h6 htr3
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h5
  have hev_at : trN.getEventAt TREvent skIdx = some e.ev := by
    rw [DY.Trace.getEventAt_eq_1]
    cases hat : (trN.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at h5; cases h5
    | some e0 => rw [hat] at h5; injection h5 with h; subst h; rfl
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h6 htr3 hev_at
    obtain ⟨_, h7, h8, htr4⟩ := run_bind_some h6
    obtain ⟨⟨hs_eq, hpk_eq, hn_eq, hfind⟩, hg1_t⟩ := run_guard_some h7
    rw [hg1_t] at h8 htr4
    obtain ⟨_, h9, h10, htr5⟩ := run_bind_some h8
    obtain ⟨hnotused, hg2_t⟩ := run_guardTrace_some h9
    rw [hg2_t] at h10 htr5
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h10; cases h10
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      rw [hspqr] at h10 htr5; dsimp only at h10 htr5
      obtain ⟨_, h11, h12, htr6⟩ := run_bind_some h10
      have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq key trN
      rw [hsnd2] at h12 htr6
      set trN1 := trN.append (NetE key)
      obtain ⟨pqSalt, h13, h14, htr7⟩ := run_bind_some h12
      obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some h13; rw [hpq_t] at h14 htr7
      obtain ⟨m, h15, h16, htr8⟩ := run_bind_some h14
      have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
      have hmsg_safe := termSafe_parseTrSignalMsg cfg hp_msg
        (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hraw_net))
      have hev_safe := hr.trEv_safe skIdx _ hev_at
      simp only [TREventSafe] at hev_safe
      have hspqr_safe := termSafe_spqrRecv cfg hst_safe.2.2.2.2.2.2.1 hmsg_safe.2.2.2.2 hspqr
      set trN2 := trN1.append (TREvE (.SkippedKeyUsed s skIdx))
      set trN3 := trN2.append (TREvE (.Received me st.peer pk n m))
      set trN4 := trN3.append (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))
      set trN5 := trN4.append (TRStE me { st with spqr := spqr' })
      have htrN_end : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run trN).2.val = trN5 := by
        unfold messageDecryptSkipped
        rw [htr1, htr2, htr3, htr4]; rw [hspqr]; dsimp only
        rw [htr5, htr6, htr7, htr8]
        have hvd := (sim_verifyMacAndDecrypt (tr0 := tr0) (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.le_refl _) hmsg_safe.2.2.2.1) h15).2.1
        rw [hvd]
        have ⟨e1, e2⟩ := run_logEvent_eq (TREvent.SkippedKeyUsed s skIdx) trN1
        have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.Received me st.peer pk n m) trN2
        have ⟨e5, e6⟩ := run_logEvent_eq (TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx) trN3
        have ⟨s1, s2⟩ := run_storeLocalState_eq me { st with spqr := spqr' } trN4
        have h_st := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me { st with spqr := spqr' }) e5 e6 s1 s2
        have h_e3 := run_bind_eq (f := fun _ => do
            DY.ProtocolEvent.logEvent (TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx)
            DY.PersistentLocalState.storeLocalState me { st with spqr := spqr' }) e3 e4 h_st.1 h_st.2
        exact (run_bind_eq (f := fun _ => do
            DY.ProtocolEvent.logEvent (TREvent.Received me st.peer pk n m)
            DY.ProtocolEvent.logEvent (TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx)
            DY.PersistentLocalState.storeLocalState me { st with spqr := spqr' }) e1 e2 h_e3.1 h_e3.2).2
      have hd_trN5 : TraceDepthLe cfg.M trN5 := by rwa [hnextN_eq, htrN_end] at hd_next
      have hle15 : trN1 ≤ trN5 :=
        DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
          (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)
      have hd_key : termDepth key ≤ cfg.M :=
        (traceDepthLe_of_le hle15 hd_trN5).1 trN.length key (by
          rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq trN (NetE key)])
      have hr1 := traceRel_append_net hr hspqr_safe.2 hd_key
      set tr01 := tr0.append (NetE (projTerm cfg key))
      have hleN01 := DY.Trace.append_le trN (NetE key)
      have hle001 := DY.Trace.append_le tr0 (NetE (projTerm cfg key))
      have hpq1 := termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr1 hpq_net)
      have ⟨hv1, hv2N, hv20, hm_safe1, hmac_trunc⟩ :=
        sim_verifyMacAndDecrypt (tr0 := tr01) (termSafe_mono cfg hleN01 hle001 hmsg_safe.2.2.2.1) h15
      have hr2 := traceRel_append_trEv hr1 (ev := .SkippedKeyUsed s skIdx) (termSafe_mono cfg hleN01 hle001 hev_safe.1)
      have hleN02 := DY.Trace.le_trans _ _ _ hleN01 (DY.Trace.append_le trN1 (TREvE (.SkippedKeyUsed s skIdx)))
      have hle002 := DY.Trace.le_trans _ _ _ hle001 (DY.Trace.append_le tr01 (TREvE (projTREvent cfg (.SkippedKeyUsed s skIdx))))
      have hr3 := traceRel_append_trEv hr2 (ev := .Received me st.peer pk n m)
        ⟨termSafe_mono cfg hleN02 hle002 hev_safe.2.1,
         termSafe_mono cfg (DY.Trace.append_le trN1 (TREvE (.SkippedKeyUsed s skIdx)))
           (DY.Trace.append_le tr01 (TREvE (projTREvent cfg (.SkippedKeyUsed s skIdx)))) hm_safe1⟩
      have hleN03 := DY.Trace.le_trans _ _ _ hleN02 (DY.Trace.append_le trN2 (TREvE (.Received me st.peer pk n m)))
      have hle003 := DY.Trace.le_trans _ _ _ hle002 (DY.Trace.append_le _ (TREvE (projTREvent cfg (.Received me st.peer pk n m))))
      have hr4 := traceRel_append_trEv hr3 (ev := .MessageKey s .receiver seed pqSalt n rIdx stateIdx)
        ⟨termSafe_mono cfg hleN03 hle003 hev_safe.1,
         termSafe_mono cfg hleN03 hle003 hev_safe.2.2,
         termSafe_mono cfg (DY.Trace.le_trans _ _ _ (DY.Trace.append_le trN1 (TREvE (.SkippedKeyUsed s skIdx))) (DY.Trace.append_le trN2 (TREvE (.Received me st.peer pk n m))))
           (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr01 (TREvE (projTREvent cfg (.SkippedKeyUsed s skIdx)))) (DY.Trace.append_le _ (TREvE (projTREvent cfg (.Received me st.peer pk n m))))) hpq1⟩
      have hleN04 := DY.Trace.le_trans _ _ _ hleN03 (DY.Trace.append_le trN3 (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stateIdx)))
      have hle004 := DY.Trace.le_trans _ _ _ hle003 (DY.Trace.append_le _ (TREvE (projTREvent cfg (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))))
      have hst4 := trStateSafe_mono cfg hleN04 hle004 hst_safe
      have hr5 := traceRel_append_trSt hr4 me (st := { st with spqr := spqr' })
        ⟨hst4.1, hst4.2.1, hst4.2.2.1, hst4.2.2.2.1, hst4.2.2.2.2.1, hst4.2.2.2.2.2.1,
         termSafe_mono cfg hleN04 hle004 hspqr_safe.1, hst4.2.2.2.2.2.2.2⟩
      -- Run on tr0
      have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
      have hrm0 := run_receiveSignalMsg_of (hr.net_proj msgIdx rawMsg hraw_net)
        (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg
      have hat0 : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
          some ⟨projTREvent cfg (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ := by
        have := hr.trEv_eq skIdx
        rw [hev_at, Option.map_some] at this
        rw [DY.Trace.getEventAt_eq_1] at this
        cases h0 : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
        | none => rw [h0] at this; cases this
        | some e0 => rw [h0, Option.some.injEq] at this; cases e0; dsimp only at this; subst this; rfl
      have hfind0 : (findRecvChain (projTRState cfg st).toDRState.recv (projTerm cfg pk)).isSome = true := by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
        have hmem := List.mem_of_find?_eq_some hc
        have hpr : c.ratchetKey = pk := beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hc)
        exact List.find?_isSome.mpr ⟨projRecvChain cfg c, List.mem_map.mpr ⟨c, hmem, rfl⟩,
          by simp [projRecvChain, hpr]⟩
      have hguard0 : projSessionInfo cfg s = (projTRState cfg st).sessionInfo me ∧
          projTerm cfg pk = (projTRSignalMsg cfg msg).ratchetKey ∧
          n = (projTRSignalMsg cfg msg).counter ∧
          (findRecvChain (projTRState cfg st).toDRState.recv (projTerm cfg pk)).isSome = true :=
        ⟨by rw [hs_eq]; rfl, by rw [hpk_eq]; rfl, hn_eq, hfind0⟩
      have hnotused0 : (!skippedKeyUsedB tr0 skIdx) = true := by
        rw [traceRel_skippedKeyUsedB hr skIdx]; exact hnotused
      have hspqr0 : DY.Spqr.spqrRecv (projTRState cfg st).spqr (projTRSignalMsg cfg msg).pqRatchet spqrMsgIdx =
          some (projTerm cfg spqr', projTerm cfg key) := by
        dsimp only [projTRState, projTRSignalMsg]; rw [← projTerm_spqrRecv, hspqr]; rfl
      set tr02 := tr01.append (TREvE (projTREvent cfg (.SkippedKeyUsed s skIdx)))
      set tr03 := tr02.append (TREvE (projTREvent cfg (.Received me st.peer pk n m)))
      set tr04 := tr03.append (TREvE (projTREvent cfg (.MessageKey s .receiver seed pqSalt n rIdx stateIdx)))
      have ⟨hs0_1, hs0_2⟩ := run_sendMessage_eq (projTerm cfg key) tr0
      have ⟨hrcv0_1, hrcv0_2⟩ := run_receiveMessage_of (hr1.net_proj pqIdx pqSalt hpq_net)
      have ⟨e10, e20⟩ := run_logEvent_eq (projTREvent cfg (.SkippedKeyUsed s skIdx)) tr01
      have ⟨e30, e40⟩ := run_logEvent_eq (projTREvent cfg (.Received me st.peer pk n m)) tr02
      have ⟨e50, e60⟩ := run_logEvent_eq (projTREvent cfg (.MessageKey s .receiver seed pqSalt n rIdx stateIdx)) tr03
      have ⟨st10, st20⟩ := run_storeLocalState_eq me (projTRState cfg { st with spqr := spqr' }) tr04
      have h0_st := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me (projTRState cfg { st with spqr := spqr' })) e50 e60 st10 st20
      have h0_e3 := run_bind_eq (f := fun _ => do
          DY.ProtocolEvent.logEvent (projTREvent cfg (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))
          DY.PersistentLocalState.storeLocalState me (projTRState cfg { st with spqr := spqr' })) e30 e40 h0_st.1 h0_st.2
      have h0_e1 := run_bind_eq (f := fun _ => do
          DY.ProtocolEvent.logEvent (projTREvent cfg (.Received me st.peer pk n m))
          DY.ProtocolEvent.logEvent (projTREvent cfg (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))
          DY.PersistentLocalState.storeLocalState me (projTRState cfg { st with spqr := spqr' })) e10 e20 h0_e3.1 h0_e3.2
      have h0_v := run_bind_eq (f := fun m0 => do
          DY.ProtocolEvent.logEvent (projTREvent cfg (.SkippedKeyUsed s skIdx))
          DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg st).peer (projTerm cfg pk) n m0)
          logMessageKeyAndStore me (projSessionInfo cfg s) .receiver (projTerm cfg seed) (projTerm cfg pqSalt) n rIdx stateIdx
            (projTRState cfg { st with spqr := spqr' })) hv1 hv20 h0_e1.1 h0_e1.2
      have h0_rcv := run_bind_eq (f := fun pqSalt0 => do
          let m0 ← verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg) pqSalt0 (projTerm cfg seed)
          DY.ProtocolEvent.logEvent (projTREvent cfg (.SkippedKeyUsed s skIdx))
          DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg st).peer (projTerm cfg pk) n m0)
          logMessageKeyAndStore me (projSessionInfo cfg s) .receiver (projTerm cfg seed) pqSalt0 n rIdx stateIdx
            (projTRState cfg { st with spqr := spqr' })) hrcv0_1 hrcv0_2 h0_v.1 h0_v.2
      have h0_tail := run_bind_eq (f := fun _ => do
          let pqSalt0 ← DY.Network.receiveMessage pqIdx
          let m0 ← verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg) pqSalt0 (projTerm cfg seed)
          DY.ProtocolEvent.logEvent (projTREvent cfg (.SkippedKeyUsed s skIdx))
          DY.ProtocolEvent.logEvent (TREvent.Received me (projTRState cfg st).peer (projTerm cfg pk) n m0)
          logMessageKeyAndStore me (projSessionInfo cfg s) .receiver (projTerm cfg seed) pqSalt0 n rIdx stateIdx
            (projTRState cfg { st with spqr := spqr' })) hs0_1 hs0_2 h0_rcv.1 h0_rcv.2
      have hge0 : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).1 =
            some ⟨projTREvent cfg (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ ∧
          ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
        simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat0]
      have h0_full :
          ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1 = some tr04.length ∧
          ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val =
            tr04.append (TRStE me (projTRState cfg { st with spqr := spqr' })) := by
        unfold messageDecryptSkipped
        refine run_bind_pair hg0 ?_
        refine run_bind_pair hrm0 ?_
        refine run_bind_pair hge0 ?_
        dsimp only [projTREvent]
        refine run_bind_pair (run_guard_of hguard0 tr0) ?_
        refine run_bind_pair (run_guardTrace_of (p := fun tr => !skippedKeyUsedB tr skIdx) hnotused0) ?_
        rw [hspqr0]; exact h0_tail
      refine ⟨?_, trivial, ?_, ?_, by simp [hraw_net],
        ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩⟩
      · dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
        rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx)] at hpre ⊢
        dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hpre ⊢
        rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre
      · dsimp only [Step.ok, Step.toInput, projStep]
        exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0).trans
          (by dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability]; rw [h0_full.1]; rfl)
      · rw [hnextN_eq, hnext0_eq, htrN_end, h0_full.2]; exact hr5
  | _ => rw [hev, DY.Traceful.run_failure] at h6; cases h6

/-- Step 7: `.exposeKey me stateIdx k`. -/
theorem sim_exposeKey {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx : Nat} {k : KeyComponent}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeKey me stateIdx k).LocalOk trN)
    (hok : (Step.exposeKey me stateIdx k).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeKey me stateIdx k).next trN)) :
    (projStep cfg (.exposeKey me stateIdx k)).PreCond tr0 ∧
    (projStep cfg (.exposeKey me stateIdx k)).LocalOk tr0 ∧
    (projStep cfg (.exposeKey me stateIdx k)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeKey me stateIdx k).next trN)
      ((projStep cfg (.exposeKey me stateIdx k)).next tr0) := by
  have hok' : ((exposeKey me stateIdx k).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.exposeKey me stateIdx k).next trN = ((exposeKey me stateIdx k).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) trN
  have hnext0_eq : (projStep cfg (.exposeKey me stateIdx k)).next tr0 =
      ((exposeKey me stateIdx (projKeyComponent cfg k)).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, projKeyComponent cfg k) tr0
  have hd_trN : TraceDepthLe cfg.M trN :=
    traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  unfold exposeKey at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
  have hpre0 : (projStep cfg (.exposeKey me stateIdx k)).PreCond tr0 := by
    dsimp only [Step.PreCond, Step.toInput, projStep]
    exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeKey.reachability
      (me, stateIdx, projKeyComponent cfg k) tr0).mpr trivial
  have hloc0 : (projStep cfg (.exposeKey me stateIdx k)).LocalOk tr0 := by
    dsimp only [Step.LocalOk, projStep] at hloc ⊢
    rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hloc
  have hdoPair : ∀ (ev : TREvent) (val : DY.Bytes),
      TREventSafe cfg trN tr0 ev → TermSafe cfg trN tr0 val →
      ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run trN).2.val =
        (trN.append (TREvE ev)).append (NetE val) ∧
      ((do DY.ProtocolEvent.logEvent (projTREvent cfg ev); DY.Network.sendMessage (projTerm cfg val)).run tr0).1 =
        some (tr0.append (TREvE (projTREvent cfg ev))).length ∧
      ((do DY.ProtocolEvent.logEvent (projTREvent cfg ev); DY.Network.sendMessage (projTerm cfg val)).run tr0).2.val =
        (tr0.append (TREvE (projTREvent cfg ev))).append (NetE (projTerm cfg val)) ∧
      (TraceDepthLe cfg.M ((trN.append (TREvE ev)).append (NetE val)) →
        TraceRel cfg ((trN.append (TREvE ev)).append (NetE val))
          ((tr0.append (TREvE (projTREvent cfg ev))).append (NetE (projTerm cfg val)))) := by
    intro ev val hevs hvs
    have ⟨e1N, e2N⟩ := run_logEvent_eq ev trN
    have ⟨s1N, s2N⟩ := run_sendMessage_eq val (trN.append (TREvE ev))
    have ⟨e10, e20⟩ := run_logEvent_eq (projTREvent cfg ev) tr0
    have ⟨s10, s20⟩ := run_sendMessage_eq (projTerm cfg val) (tr0.append (TREvE (projTREvent cfg ev)))
    have hN := run_bind_eq (f := fun _ => DY.Network.sendMessage val) e1N e2N s1N s2N
    have h0 := run_bind_eq (f := fun _ => DY.Network.sendMessage (projTerm cfg val)) e10 e20 s10 s20
    refine ⟨hN.2, h0.1, h0.2, fun hd2 => ?_⟩
    have hr1 := traceRel_append_trEv hr hevs
    have hd_val : termDepth val ≤ cfg.M := hd2.1 (trN.append (TREvE ev)).length val (by
      rw [DY.Trace.getMessageSentAt_eq_1]
      rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq (trN.append (TREvE ev)) (NetE val)])
    exact traceRel_append_net hr1
      (termSafe_mono cfg (DY.Trace.append_le trN (TREvE ev)) (DY.Trace.append_le tr0 (TREvE (projTREvent cfg ev))) hvs) hd_val
  cases k with
  | rk =>
    obtain ⟨hN2, h01, h02, hr2⟩ := hdoPair (.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk
      ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.1⟩ hst_safe.2.2.1
    have hN_end : ((exposeKey me stateIdx .rk).run trN).2.val =
        (trN.append (TREvE (.ExposedRK (st.sessionInfo me) st.rk st.rIdx))).append (NetE st.rk) := by
      unfold exposeKey; rw [htr1]; exact hN2
    have h0_full := run_bind_eq (f := fun st0 : TRState => do
        DY.ProtocolEvent.logEvent (TREvent.ExposedRK (st0.sessionInfo me) st0.rk st0.rIdx)
        DY.Network.sendMessage st0.rk) hg0.1 hg0.2 h01 h02
    refine ⟨hpre0, hloc0, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, projStep, projKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, .rk) tr0).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, exposeKey]; rw [h0_full.1]; rfl)
    · rw [hnextN_eq, hnext0_eq, hN_end]
      dsimp only [exposeKey, projKeyComponent]; rw [h0_full.2]
      exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)
  | dhs =>
    obtain ⟨hN2, h01, h02, hr2⟩ := hdoPair (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs
      ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.1⟩ hst_safe.2.2.2.1
    have hN_end : ((exposeKey me stateIdx .dhs).run trN).2.val =
        (trN.append (TREvE (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx))).append (NetE st.dhs) := by
      unfold exposeKey; rw [htr1]; exact hN2
    have h0_full := run_bind_eq (f := fun st0 : TRState => do
        DY.ProtocolEvent.logEvent (TREvent.ExposedDHs (st0.sessionInfo me) st0.dhs st0.rIdx)
        DY.Network.sendMessage st0.dhs) hg0.1 hg0.2 h01 h02
    refine ⟨hpre0, hloc0, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, projStep, projKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, .dhs) tr0).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, exposeKey]; rw [h0_full.1]; rfl)
    · rw [hnextN_eq, hnext0_eq, hN_end]
      dsimp only [exposeKey, projKeyComponent]; rw [h0_full.2]
      exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)
  | cks =>
    obtain ⟨hN2, h01, h02, hr2⟩ := hdoPair (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks
      ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.2.1⟩ hst_safe.2.2.2.2.1
    have hN_end : ((exposeKey me stateIdx .cks).run trN).2.val =
        (trN.append (TREvE (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx))).append (NetE st.cks) := by
      unfold exposeKey; rw [htr1]; exact hN2
    have h0_full := run_bind_eq (f := fun st0 : TRState => do
        DY.ProtocolEvent.logEvent (TREvent.ExposedCKs (st0.sessionInfo me) st0.cks st0.ns st0.rIdx)
        DY.Network.sendMessage st0.cks) hg0.1 hg0.2 h01 h02
    refine ⟨hpre0, hloc0, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, projStep, projKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, .cks) tr0).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, exposeKey]; rw [h0_full.1]; rfl)
    · rw [hnextN_eq, hnext0_eq, hN_end]
      dsimp only [exposeKey, projKeyComponent]; rw [h0_full.2]
      exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)
  | ckr pk =>
    dsimp only at h2 htr1
    cases hf : findRecvChain st.recv pk with
    | none => rw [hf, DY.Traceful.run_failure] at h2; cases h2
    | some c =>
      rw [hf] at h2 htr1
      have hc_mem : c ∈ st.recv := List.mem_of_find?_eq_some hf
      have hpk_eq : c.ratchetKey = pk := by
        unfold findRecvChain at hf
        exact beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hf)
      have hc_safe := hst_safe.2.2.2.2.2.2.2 c hc_mem
      have hdrecv := fun c' hc' => (trState_field_depths (hd_trN.2.1 stateIdx ⟨me, st⟩ hst_at)).2.2.2.2.2.2.2 c' hc' |>.1
      have hfind0 : findRecvChain (projTRState cfg st).recv (projTerm cfg pk) = some (projRecvChain cfg c) := by
        change findRecvChain (st.recv.map (projRecvChain cfg)) (projTerm cfg pk) = _
        rw [← projTerm_findRecvChain cfg hM (fun c' hc' => ⟨(hst_safe.2.2.2.2.2.2.2 c' hc').1.1, hdrecv c' hc'⟩)
          ⟨by rw [← hpk_eq]; exact hc_safe.1.1, by rw [← hpk_eq]; exact hdrecv c hc_mem⟩, hf]
        rfl
      obtain ⟨hN2, h01, h02, hr2⟩ := hdoPair (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey
        ⟨hst_safe.2.2.2.2.2.1, hc_safe.2⟩ hc_safe.2
      have hN_end : ((exposeKey me stateIdx (.ckr pk)).run trN).2.val =
          (trN.append (TREvE (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx))).append (NetE c.chainKey) := by
        unfold exposeKey; rw [htr1]; exact hN2
      have h0_full :
          ((exposeKey me stateIdx (.ckr (projTerm cfg pk))).run tr0).1 =
            some (tr0.append (TREvE (projTREvent cfg (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx)))).length ∧
          ((exposeKey me stateIdx (.ckr (projTerm cfg pk))).run tr0).2.val =
            (tr0.append (TREvE (projTREvent cfg (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx)))).append
              (NetE (projTerm cfg c.chainKey)) := by
        unfold exposeKey
        exact run_bind_eq hg0.1 hg0.2 (by dsimp only; rw [hfind0]; exact h01) (by dsimp only; rw [hfind0]; exact h02)
      refine ⟨hpre0, hloc0, ?_, ?_⟩
      · dsimp only [Step.ok, Step.toInput, projStep, projKeyComponent]
        exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, .ckr (projTerm cfg pk)) tr0).trans
          (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; rw [h0_full.1]; rfl)
      · rw [hnextN_eq, hnext0_eq, hN_end]
        dsimp only [projKeyComponent]; rw [h0_full.2]
        exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)

/-- Step 8: `.exposeSpqr me stateIdx`. -/
theorem sim_exposeSpqr {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx : Nat}
    (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeSpqr me stateIdx).LocalOk trN)
    (hok : (Step.exposeSpqr me stateIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeSpqr me stateIdx).next trN)) :
    (projStep cfg (.exposeSpqr me stateIdx)).PreCond tr0 ∧
    (projStep cfg (.exposeSpqr me stateIdx)).LocalOk tr0 ∧
    (projStep cfg (.exposeSpqr me stateIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeSpqr me stateIdx).next trN)
      ((projStep cfg (.exposeSpqr me stateIdx)).next tr0) := by
  have hok' : ((exposeSpqr me stateIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.exposeSpqr me stateIdx).next trN = ((exposeSpqr me stateIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) trN
  have hnext0_eq : (projStep cfg (.exposeSpqr me stateIdx)).next tr0 = ((exposeSpqr me stateIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0
  unfold exposeSpqr at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have ⟨e1N, e2N⟩ := run_logEvent_eq (TREvent.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) trN
  have ⟨s1N, s2N⟩ := run_sendMessage_eq st.spqr (trN.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))
  have hN_end : ((exposeSpqr me stateIdx).run trN).2.val =
      (trN.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))).append (NetE st.spqr) := by
    unfold exposeSpqr; rw [htr1]; exact (run_bind_eq (f := fun _ => DY.Network.sendMessage st.spqr) e1N e2N s1N s2N).2
  have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
  have ⟨e10, e20⟩ := run_logEvent_eq (projTREvent cfg (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)) tr0
  have ⟨s10, s20⟩ := run_sendMessage_eq (projTerm cfg st.spqr)
    (tr0.append (TREvE (projTREvent cfg (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))))
  have h0_inner := run_bind_eq (f := fun _ => DY.Network.sendMessage (projTerm cfg st.spqr)) e10 e20 s10 s20
  have h0_full := run_bind_eq (f := fun st0 : TRState => do
      DY.ProtocolEvent.logEvent (TREvent.ExposedSpqr (st0.sessionInfo me) st0.spqr st0.rIdx)
      DY.Network.sendMessage st0.spqr) hg0.1 hg0.2 h0_inner.1 h0_inner.2
  have hr1 := traceRel_append_trEv hr (ev := .ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)
    ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.2.2.2.1⟩
  have hd_spqr : termDepth st.spqr ≤ cfg.M := by
    rw [hnextN_eq, hN_end] at hd_next
    exact hd_next.1 (trN.append _).length st.spqr (by
      rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq _ (NetE st.spqr)])
  have hr2 := traceRel_append_net hr1
    (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hst_safe.2.2.2.2.2.2.1) hd_spqr
  refine ⟨by
      dsimp only [Step.PreCond, Step.toInput, projStep]
      exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0).mpr trivial,
    by dsimp only [Step.LocalOk, projStep] at hloc ⊢; rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hloc, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, projStep]
    exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0).trans
      (by dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, exposeSpqr]; rw [h0_full.1]; rfl)
  · rw [hnextN_eq, hnext0_eq, hN_end]
    dsimp only [exposeSpqr]; rw [h0_full.2]; exact hr2

/-- Step 9: `.exposeSkipped skIdx`. -/
theorem sim_exposeSkipped {cfg : ProjCfg} {trN tr0 : ExecTrace} {skIdx : Nat}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeSkipped skIdx).LocalOk trN)
    (hok : (Step.exposeSkipped skIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeSkipped skIdx).next trN)) :
    (projStep cfg (.exposeSkipped skIdx)).PreCond tr0 ∧
    (projStep cfg (.exposeSkipped skIdx)).LocalOk tr0 ∧
    (projStep cfg (.exposeSkipped skIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeSkipped skIdx).next trN)
      ((projStep cfg (.exposeSkipped skIdx)).next tr0) := by
  have hok' : ((exposeSkipped skIdx).run trN).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx trN] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnextN_eq : (Step.exposeSkipped skIdx).next trN = ((exposeSkipped skIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx trN
  have hnext0_eq : (projStep cfg (.exposeSkipped skIdx)).next tr0 = ((exposeSkipped skIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0
  have hd_trN : TraceDepthLe cfg.M trN :=
    traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  unfold exposeSkipped at hrun
  obtain ⟨e, h1, h2, htr1⟩ := run_bind_some hrun
  have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h2 htr1
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h1
  have hev_at : trN.getEventAt TREvent skIdx = some e.ev := by
    rw [DY.Trace.getEventAt_eq_1]
    cases hat : (trN.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at h1; cases h1
    | some e0 => rw [hat] at h1; injection h1 with h; subst h; rfl
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h2 htr1 hev_at
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
    obtain ⟨hnotused, hg_t⟩ := run_guardTrace_some h3; rw [hg_t] at h4 htr2
    have hev_safe := hr.trEv_safe skIdx _ hev_at
    simp only [TREventSafe] at hev_safe
    have hev_dep := hd_trN.2.2.1 skIdx _ hev_at
    simp only [StepSim.maxDepthTREvent] at hev_dep
    have ⟨e1N, e2N⟩ := run_logEvent_eq (TREvent.ExposedMK s seed n rIdx) trN
    have ⟨s1N, s2N⟩ := run_sendMessage_eq seed (trN.append (TREvE (.ExposedMK s seed n rIdx)))
    have hN_end : ((exposeSkipped skIdx).run trN).2.val =
        (trN.append (TREvE (.ExposedMK s seed n rIdx))).append (NetE seed) := by
      unfold exposeSkipped; rw [htr1, htr2]; exact (run_bind_eq e1N e2N s1N s2N).2
    have hat0 : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨projTREvent cfg (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ := by
      have := hr.trEv_eq skIdx
      rw [hev_at, Option.map_some] at this
      rw [DY.Trace.getEventAt_eq_1] at this
      cases h0 : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
      | none => rw [h0] at this; cases this
      | some e0 => rw [h0, Option.some.injEq] at this; cases e0; dsimp only at this; subst this; rfl
    have hnotused0 : (!receiverKeyUsedB tr0 (projSessionInfo cfg s) (projTerm cfg seed) n rIdx) = true := by
      rw [traceRel_receiverKeyUsedB hM hr hd_trN hev_safe.1.1 (Nat.le_trans (Nat.le_max_left _ _) hev_dep)
        hev_safe.2.2.1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hev_dep)) n rIdx]
      exact hnotused
    have hge0 : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).1 =
          some ⟨projTREvent cfg (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ ∧
        ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat0]
    have ⟨e10, e20⟩ := run_logEvent_eq (projTREvent cfg (.ExposedMK s seed n rIdx)) tr0
    have ⟨s10, s20⟩ := run_sendMessage_eq (projTerm cfg seed)
      (tr0.append (TREvE (projTREvent cfg (.ExposedMK s seed n rIdx))))
    have h0_es := run_bind_eq (f := fun _ => DY.Network.sendMessage (projTerm cfg seed)) e10 e20 s10 s20
    have h0_gd := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (projTREvent cfg (.ExposedMK s seed n rIdx))
        DY.Network.sendMessage (projTerm cfg seed))
      (run_guardTrace_of (p := fun tr => !receiverKeyUsedB tr (projSessionInfo cfg s) (projTerm cfg seed) n rIdx) hnotused0).1
      (run_guardTrace_of (p := fun tr => !receiverKeyUsedB tr (projSessionInfo cfg s) (projTerm cfg seed) n rIdx) hnotused0).2
      h0_es.1 h0_es.2
    have h0_full :
        ((exposeSkipped skIdx).run tr0).1 =
          some (tr0.append (TREvE (projTREvent cfg (.ExposedMK s seed n rIdx)))).length ∧
        ((exposeSkipped skIdx).run tr0).2.val =
          (tr0.append (TREvE (projTREvent cfg (.ExposedMK s seed n rIdx)))).append (NetE (projTerm cfg seed)) := by
      unfold exposeSkipped
      exact run_bind_eq hge0.1 hge0.2 (by dsimp only [projTREvent]; exact h0_gd.1) (by dsimp only [projTREvent]; exact h0_gd.2)
    have hr1 := traceRel_append_trEv hr (ev := .ExposedMK s seed n rIdx) ⟨hev_safe.1, hev_safe.2.2⟩
    have hd_seed : termDepth seed ≤ cfg.M := by
      rw [hnextN_eq, hN_end] at hd_next
      exact hd_next.1 (trN.append _).length seed (by
        rw [DY.Trace.getMessageSentAt_eq_1]; rw [Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq _ (NetE seed)])
    have hr2 := traceRel_append_net hr1
      (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hev_safe.2.2) hd_seed
    refine ⟨by
        dsimp only [Step.PreCond, Step.toInput, projStep]
        exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0).mpr trivial,
      by dsimp only [Step.LocalOk, projStep] at hloc ⊢; exact traceRel_isSkippedChainCurrent hr skIdx hloc, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, projStep]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]; rw [h0_full.1]; rfl)
    · rw [hnextN_eq, hnext0_eq, hN_end, h0_full.2]; exact hr2
  | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
