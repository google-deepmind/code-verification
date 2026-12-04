/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Per-Step Forward Simulation under `+Δ` Timestamp Shift (`ShiftLiftStep`)

Proves lockstep forward simulation (`PreCond`, `LocalOk`, `ok`, `next`, `ShiftTraceRel`) from any
legacy composed-model trace `tr0` to its `+Δ`-shifted `keygen` trace `trN` across all 17 reachable
post-setup steps (`network`, `aliceStart`, `bobStart`, `messageEncrypt`, `messageDecrypt`,
`messageDecryptSkipped`, `exposeKey`, `exposeSpqr`, `exposeSkipped`, `compromiseIK`,
`compromiseSPK`, `compromisePQSPK`, `compromiseOPK`, `breakDH`, `breakKEM`, `invertDH`,
`invertKEM`), and derives `runSteps_shiftStep`, `stepsWF_shiftStep`, `modelRunWFN_of_shift`, and
`honestSaltsOfKeygen_shiftStep`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BobHandshakeOut BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent
   PQXDHState PreKeyMsgHandles aliceAgreement aliceHandshake bobAgreement bobHandshake breakDH
   breakKEM brokenDHB brokenKEMB compromiseIK compromiseOPK compromisePQSPK compromiseSPK encodeEC
   encodeKEM extractDhSecretKey getKey invertDH invertKEM lookupIdentity pqxdhIkm pqxdhKdf
   serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent KeyDir MessageKeys PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg
   TRState chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain exposeKey exposeSkipped exposeSpqr findRecvChain initAliceState initBobState
   isCurrentSnapshot isSkippedChainCurrent kdfCk logMessageKeyAndStore logSkippedKeys messageDecrypt
   messageDecryptSkipped messageEncrypt messageVersion parseTrSignalMsg pushRecvChain
   receiveSignalMsg receiverKeyUsedB recvHalfStep setRecvChain skippedKeyUsedB trHonestWireMsg
   trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (ModelRunWF ProtocolSetup Step StepsStateFaithful StepsWF encryptAbortAfterSpqrIdx
   encryptOwnSpqrKeyIdx honestKeysOf honestSaltsOf randTerm runSteps runTrace setupTrace stepIn
   stepView)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup KeygenSetupWF ModelRunWFN StepsStateFaithfulN honestKeysOfKg honestSaltsOfKeygen
   runTraceN setupTraceN)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen extraDelta)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized dhNormalized_concat dhNormalized_dhPk dhNormalized_kemEncap dhNormalized_kemPk
   dhNormalized_kemRej dhNormalized_kemSS dhNormalized_randTerm dhNormalized_sym
   dhNormalized_trWire mapRandIdx_agree mapRandIdx_computeMac mapRandIdx_concat
   mapRandIdx_createChain mapRandIdx_dhPk mapRandIdx_encodeEC mapRandIdx_encodeKEM
   mapRandIdx_isCanonicalKey mapRandIdx_kdfCk mapRandIdx_kemEncap mapRandIdx_kemPk
   mapRandIdx_kemRej mapRandIdx_kemSS mapRandIdx_normalizeX25519Key mapRandIdx_pqxdhIkm
   mapRandIdx_randTerm mapRandIdx_serializedIk mapRandIdx_spqrRecv mapRandIdx_spqrSend
   mapRandIdx_sym mapRandIdx_trHonestWireMsg mapRandIdx_trMsgKeys mapRandIdx_view?_dhPk
   mapRandIdx_view?_kemPk mapRandIdx_vk mapRandIdx_x25519LowOrder shiftDRState shiftHandshakeKeys
   shiftIdx shiftIdx_inj shiftIdx_of_ge shiftRecvChain shiftSessionInfo shiftTRSignalMsg
   shiftTRState shiftTerm shiftTerm_kemDecap shiftTerm_parseTrSignalMsg_of_computeMac
   shiftTerm_pqxdhKdf shiftTerm_symDec shiftTerm_verify)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ComposedEventDhNorm HandshakeKeysDhNorm PQXDHEventDhNorm RecvChainDhNorm ShiftTraceRel
   TREventDhNorm TRStateDhNorm dhNormalized_agree dhNormalized_chainKeyAt dhNormalized_computeMac
   dhNormalized_createChain dhNormalized_encodeEC dhNormalized_encodeKEM dhNormalized_kdfCk
   dhNormalized_normalizeX25519Key dhNormalized_of_attackerKnows dhNormalized_parseTrSignalMsg
   dhNormalized_pqxdhIkm dhNormalized_pqxdhKdf dhNormalized_serializedIk dhNormalized_spqrRecv
   dhNormalized_spqrSend dhNormalized_trMsgKeys range_any_shift shiftBobKeyHandles
   shiftBundleHandles shiftComposedEvent shiftKeyComponent shiftLocalPQXDH shiftLocalTR
   shiftPQXDHEvent shiftPreKeyMsgHandles shiftStep shiftStep_cls shiftStep_stateLoad?
   shiftTREvent shiftTRState_sessionInfo shiftTerm_attackerKnows shiftTerm_consumeMessageKey
   shiftTerm_findRecvChain shiftTerm_initAliceState shiftTerm_initBobState shiftTerm_pushRecvChain
   shiftTerm_recvHalfStep shiftTerm_setRecvChain shiftTraceRel_append_cEv shiftTraceRel_append_net
   shiftTraceRel_append_pqEv shiftTraceRel_append_rnd shiftTraceRel_append_trEv
   shiftTraceRel_append_trSt shiftTraceRel_isCurrentSnapshot shiftTraceRel_isSkippedChainCurrent
   shiftTraceRel_opkUsedB shiftTraceRel_receiverKeyUsedB shiftTraceRel_setup
   shiftTraceRel_skippedKeyUsedB)

/-! ## 1. `Traceful` Monad Helpers & Auxiliary Commutation Lemmas -/

private abbrev TREvE (ev : TREvent) : DY.ProtocolEvent.ExecEntryT TREvent := ⟨ev⟩
private abbrev CEvE (ev : ComposedEvent) : DY.ProtocolEvent.ExecEntryT ComposedEvent := ⟨ev⟩
private abbrev TRStE (me : Participant) (st : TRState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) :=
  ⟨⟨me, st⟩⟩

private theorem stepIn_preCond_eq (c : ReachabilityConfig)
    {inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability}
    (x : c.Input) (tr : ExecTrace) :
    DY.Libsignal.Composed.reachability.PreCond (stepIn c x) tr = c.PreCond x tr :=
  (inst.pf_pre x tr).symm

private theorem stepIn_next_eq (c : ReachabilityConfig)
    {inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability}
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig)
    {inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability}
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
    rw [hx] at hx1 hx2; dsimp only at hx1 hx2
    subst hx1; subst hx2
    exact ⟨hf1, hf2⟩

private theorem run_bind_pair {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1)
    (hf : ((f a).run tr1).1 = some b ∧ ((f a).run tr1).2.val = tr2) :
    ((x >>= f).run tr).1 = some b ∧ ((x >>= f).run tr).2.val = tr2 :=
  run_bind_eq hx.1 hx.2 hf.1 hf.2

private theorem run_seq_pair {α β : Type} {x : Traceful α} {y : Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1)
    (hy : (y.run tr1).1 = some b ∧ (y.run tr1).2.val = tr2) :
    ((x >>= fun _ => y).run tr).1 = some b ∧ ((x >>= fun _ => y).run tr).2.val = tr2 :=
  run_bind_eq (f := fun _ => y) hx.1 hx.2 hy.1 hy.2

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
  rw [DY.Traceful.run_mk]; simp [hp]

private theorem run_pqGuardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  cases hp : p tr
  · simp [hp] at h
  · exact ⟨rfl, rfl⟩

private theorem run_pqGuardTrace_of {p : ExecTrace → Bool} {tr : ExecTrace} (hp : p tr = true) :
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 = some () ∧
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace
  rw [DY.Traceful.run_mk]; simp [hp]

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
      parseTrSignalMsg raw = some msg ∧ msg.version = messageVersion) ∧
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
    (hver : msg.version = messageVersion) :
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

private theorem shiftTerm_rand_len {L₀ Δ n : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    shiftTerm L₀ Δ (randTerm tr0.length n) = randTerm trN.length n := by
  unfold shiftTerm
  rw [mapRandIdx_randTerm, shiftIdx_of_ge hr.len0_ge, hr.lenN_eq]

private theorem dhNormalized_symDec_some {k iv ct pt : DY.Bytes}
    (hct : DhNormalized ct) (h : DY.SymEnc.symDec k iv ct = some pt) : DhNormalized pt := by
  simp only [DY.SymEnc.symDec] at h
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp; rw [← hp] at hct
    change DhNormalized (DY.SymEnc.symEnc x.key x.iv x.msg) at hct
    rw [dhNormalized_sym] at hct
    dsimp only at h
    split at h
    · injection h with hpt; subst hpt; exact hct.2.2
    · cases h

private theorem dhNormalized_kemDecap_some {sk ct ss : DY.Bytes}
    (hct : DhNormalized ct) (h : (DY.PQKem.kemDecap sk ct : Option DY.Bytes) = some ss) :
    DhNormalized ss := by
  simp only [DY.PQKem.kemDecap] at h
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp, dhNormalized_kemEncap] at hct
    dsimp only at h
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at h; cases h
    | some y =>
      rw [hv2] at h; dsimp only at h
      split at h
      · injection h with hss; subst hss
        exact dhNormalized_kemSS.mpr ⟨hct.1, hct.2⟩
      · cases h

private theorem dhNormalized_extractDhSecretKey {pk sk : DY.Bytes}
    (hpk : DhNormalized pk) (h : extractDhSecretKey pk = some sk) : DhNormalized sk := by
  unfold extractDhSecretKey at h
  cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h; injection h with hsk; subst hsk
    have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
    rw [hv] at hp; rw [← hp] at hpk
    exact dhNormalized_dhPk.mp hpk

private theorem shiftTerm_extractDhSecretKey (L₀ Δ : Nat) (pk : DY.Bytes) :
    extractDhSecretKey (shiftTerm L₀ Δ pk) = (extractDhSecretKey pk).map (shiftTerm L₀ Δ) := by
  unfold extractDhSecretKey shiftTerm
  rw [mapRandIdx_view?_dhPk]
  cases pk.view? DY.DiffieHellman.DhPk.SubF <;> rfl

private theorem dhNormalized_invertKemPublicKey {pk sk : DY.Bytes}
    (hpk : DhNormalized pk) (h : DY.PQKem.invertKemPublicKey pk = some sk) : DhNormalized sk := by
  unfold DY.PQKem.invertKemPublicKey at h
  cases hv : pk.view? DY.PQKem.Pk.SubF with
  | none => rw [hv] at h; cases h
  | some x =>
    rw [hv] at h; injection h with hsk; subst hsk
    have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
    rw [hv] at hp; rw [← hp] at hpk
    exact dhNormalized_kemPk.mp hpk

private theorem shiftTerm_invertKemPublicKey (L₀ Δ : Nat) (pk : DY.Bytes) :
    DY.PQKem.invertKemPublicKey (shiftTerm L₀ Δ pk) =
      (DY.PQKem.invertKemPublicKey pk).map (shiftTerm L₀ Δ) := by
  unfold DY.PQKem.invertKemPublicKey shiftTerm
  rw [mapRandIdx_view?_kemPk]
  cases pk.view? DY.PQKem.Pk.SubF <;> rfl

private theorem shiftTraceRel_brokenDHB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    brokenDHB trN = brokenDHB tr0 := by
  unfold brokenDHB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.lenN_eq]
  refine range_any_shift hr.len0_ge _ _ (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : (trN.at? j : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some e =>
      dsimp only
      have hm := hr.pqEv_mid j e.ev hj1 hj2 (by rw [DY.Trace.getEventAt_eq_1, hev])
      rcases hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  · have heq := hr.pqEv_eq i
    rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1] at heq
    cases h0 : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none =>
      rw [h0] at heq
      cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rfl
      | some e => rw [hN] at heq; cases heq
    | some e0 =>
      rw [h0] at heq
      cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rw [hN] at heq; cases heq
      | some eN =>
        rw [hN] at heq; dsimp only [Option.map_some] at heq; injection heq with heq
        simp only [heq]; cases e0.ev <;> rfl

private theorem shiftTraceRel_brokenKEMB {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    brokenKEMB trN = brokenKEMB tr0 := by
  unfold brokenKEMB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hr.lenN_eq]
  refine range_any_shift hr.len0_ge _ _ (fun j hj1 hj2 => ?_) (fun i _ => ?_)
  · cases hev : (trN.at? j : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some e =>
      dsimp only
      have hm := hr.pqEv_mid j e.ev hj1 hj2 (by rw [DY.Trace.getEventAt_eq_1, hev])
      rcases hm with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]
  · have heq := hr.pqEv_eq i
    rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1] at heq
    cases h0 : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none =>
      rw [h0] at heq
      cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rfl
      | some e => rw [hN] at heq; cases heq
    | some e0 =>
      rw [h0] at heq
      cases hN : (trN.at? (shiftIdx L₀ Δ i) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rw [hN] at heq; cases heq
      | some eN =>
        rw [hN] at heq; dsimp only [Option.map_some] at heq; injection heq with heq
        simp only [heq]; cases e0.ev <;> rfl

private theorem shiftTerm_aliceAgreement (L₀ Δ : Nat)
    (ikA ek ikBPk spkPk pqPk : DY.Bytes) (opkPk : Option DY.Bytes) (entropy : DY.Bytes) :
    aliceAgreement (shiftTerm L₀ Δ ikA) (shiftTerm L₀ Δ ek) (shiftTerm L₀ Δ ikBPk)
        (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ pqPk) (opkPk.map (shiftTerm L₀ Δ))
        (shiftTerm L₀ Δ entropy) =
      let r := aliceAgreement ikA ek ikBPk spkPk pqPk opkPk entropy
      (shiftTerm L₀ Δ r.1, shiftHandshakeKeys L₀ Δ r.2) := by
  unfold aliceAgreement shiftTerm
  have h1 : DY.PQKem.kemEncap (shiftTerm L₀ Δ pqPk) (shiftTerm L₀ Δ entropy) =
      (shiftTerm L₀ Δ (DY.PQKem.kemEncap pqPk entropy).1,
       shiftTerm L₀ Δ (DY.PQKem.kemEncap pqPk entropy).2) := by
    dsimp only [DY.PQKem.kemEncap, DY.PQKem.instCanPQKemBytes, shiftTerm]
    exact Prod.ext
      (mapRandIdx_kemEncap (shiftIdx L₀ Δ) ({ pk := pqPk, entropy := entropy } : DY.PQKem.Encap.SubF DY.Bytes)).symm
      (mapRandIdx_kemSS (shiftIdx L₀ Δ) ({ pk := pqPk, entropy := entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes)).symm
  dsimp only [shiftTerm] at h1
  rw [h1]; dsimp only
  congr 1
  have hopk : (Option.map (shiftTerm L₀ Δ) opkPk).map (DY.Libsignal.PQXDH.agree · (shiftTerm L₀ Δ ek)) =
      (opkPk.map (DY.Libsignal.PQXDH.agree · ek)).map (shiftTerm L₀ Δ) := by
    cases opkPk with
    | none => rfl
    | some o => simp only [Option.map_some, shiftTerm, mapRandIdx_agree]
  have hikm : pqxdhIkm (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ikA))
        (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ikBPk) (shiftTerm L₀ Δ ek))
        (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ek))
        ((Option.map (shiftTerm L₀ Δ) opkPk).map (DY.Libsignal.PQXDH.agree · (shiftTerm L₀ Δ ek)))
        (shiftTerm L₀ Δ (DY.PQKem.kemEncap pqPk entropy).2) =
      shiftTerm L₀ Δ (pqxdhIkm (DY.Libsignal.PQXDH.agree spkPk ikA)
        (DY.Libsignal.PQXDH.agree ikBPk ek) (DY.Libsignal.PQXDH.agree spkPk ek)
        (opkPk.map (DY.Libsignal.PQXDH.agree · ek)) (DY.PQKem.kemEncap pqPk entropy).2) := by
    rw [hopk]; unfold shiftTerm
    rw [← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_pqxdhIkm]
  change pqxdhKdf (pqxdhIkm (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ikA))
      (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ikBPk) (shiftTerm L₀ Δ ek))
      (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ spkPk) (shiftTerm L₀ Δ ek))
      ((Option.map (shiftTerm L₀ Δ) opkPk).map (DY.Libsignal.PQXDH.agree · (shiftTerm L₀ Δ ek)))
      (shiftTerm L₀ Δ (DY.PQKem.kemEncap pqPk entropy).2)) = _
  rw [hikm, shiftTerm_pqxdhKdf]

private theorem shiftTerm_bobAgreement (L₀ Δ : Nat)
    {ikB spk pqsk ikAPk ekPk ct : DY.Bytes} {opk : Option DY.Bytes}
    (hpqsk : DhNormalized pqsk) (hct : DhNormalized ct) :
    bobAgreement (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spk) (shiftTerm L₀ Δ pqsk)
        (opk.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ ikAPk) (shiftTerm L₀ Δ ekPk)
        (shiftTerm L₀ Δ ct) =
      (bobAgreement ikB spk pqsk opk ikAPk ekPk ct).map (shiftHandshakeKeys L₀ Δ) := by
  unfold bobAgreement
  have hdec := shiftTerm_kemDecap L₀ Δ hpqsk hct
  have hss : (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (shiftTerm L₀ Δ pqsk) (shiftTerm L₀ Δ ct))).getD
        (DY.PQKem.kemRejKey (shiftTerm L₀ Δ pqsk) (shiftTerm L₀ Δ ct)) =
      shiftTerm L₀ Δ ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
        (DY.PQKem.kemRejKey pqsk ct)) := by
    unfold DY.Libsignal.PQXDH.errToOption
    rw [← hdec]
    cases (DY.PQKem.kemDecap pqsk ct : Option DY.Bytes) with
    | none =>
      dsimp only [Option.map_none, Option.getD_none, DY.PQKem.kemRejKey, DY.PQKem.instCanPQKemBytes, shiftTerm]
      exact (mapRandIdx_kemRej (shiftIdx L₀ Δ) ({ sk := pqsk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes)).symm
    | some ss => rfl
  have hopk : (opk.map (shiftTerm L₀ Δ)).map (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ekPk) ·) =
      (opk.map (DY.Libsignal.PQXDH.agree ekPk ·)).map (shiftTerm L₀ Δ) := by
    cases opk with
    | none => rfl
    | some o => simp only [Option.map_some, shiftTerm, mapRandIdx_agree]
  have hikm : pqxdhIkm (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ikAPk) (shiftTerm L₀ Δ spk))
        (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ekPk) (shiftTerm L₀ Δ ikB))
        (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ekPk) (shiftTerm L₀ Δ spk))
        ((opk.map (shiftTerm L₀ Δ)).map (DY.Libsignal.PQXDH.agree (shiftTerm L₀ Δ ekPk) ·))
        (shiftTerm L₀ Δ ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
          (DY.PQKem.kemRejKey pqsk ct))) =
      shiftTerm L₀ Δ (pqxdhIkm (DY.Libsignal.PQXDH.agree ikAPk spk)
        (DY.Libsignal.PQXDH.agree ekPk ikB) (DY.Libsignal.PQXDH.agree ekPk spk)
        (opk.map (DY.Libsignal.PQXDH.agree ekPk ·))
        ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
          (DY.PQKem.kemRejKey pqsk ct))) := by
    rw [hopk]; unfold shiftTerm
    rw [← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_agree, ← mapRandIdx_pqxdhIkm]
  simp only [pure, Option.map_some, hss, hikm, shiftTerm_pqxdhKdf]

/-! ## 2. Shared `decryptInMemory` / `PendingDecrypt` Forward Shift Simulation -/

@[expose] noncomputable def shiftPendingDecrypt (L₀ Δ : Nat) (p : PendingDecrypt) :
    PendingDecrypt :=
  { st := shiftTRState L₀ Δ p.st
    msg := shiftTRSignalMsg L₀ Δ p.msg
    c := shiftRecvChain L₀ Δ p.c
    c' := shiftRecvChain L₀ Δ p.c'
    ratcheted := p.ratcheted
    spqr' := shiftTerm L₀ Δ p.spqr'
    pqSalt := shiftTerm L₀ Δ p.pqSalt
    seed := shiftTerm L₀ Δ p.seed
    plaintext := shiftTerm L₀ Δ p.plaintext }

@[expose] def PendingDecryptDhNorm (p : PendingDecrypt) : Prop :=
  TRStateDhNorm p.st ∧
  DhNormalized p.msg.wire ∧ DhNormalized p.msg.mac ∧ DhNormalized p.msg.ratchetKey ∧
  DhNormalized p.msg.ciphertext ∧ DhNormalized p.msg.pqRatchet ∧
  RecvChainDhNorm p.c ∧ RecvChainDhNorm p.c' ∧
  DhNormalized p.spqr' ∧ DhNormalized p.pqSalt ∧ DhNormalized p.seed ∧ DhNormalized p.plaintext

private theorem sim_ensureReceiverChain {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    {st0 : TRState} {theirPk : DY.Bytes} {res : TRState × RecvChain × Bool}
    (hst0 : TRStateDhNorm st0) (hpk : DhNormalized theirPk)
    (hrun : ((ensureReceiverChain st0 theirPk).run tr0).1 = some res) :
    ((ensureReceiverChain (shiftTRState L₀ Δ st0) (shiftTerm L₀ Δ theirPk)).run trN).1 =
      some (shiftTRState L₀ Δ res.1, shiftRecvChain L₀ Δ res.2.1, res.2.2) ∧
    ShiftTraceRel L₀ Δ
      ((ensureReceiverChain st0 theirPk).run tr0).2.val
      ((ensureReceiverChain (shiftTRState L₀ Δ st0) (shiftTerm L₀ Δ theirPk)).run trN).2.val ∧
    TRStateDhNorm res.1 ∧ RecvChainDhNorm res.2.1 := by
  have hfind := shiftTerm_findRecvChain L₀ Δ
    (fun c hc => (hst0.2.2.2.2.2.2.2 c hc).1) hpk
  unfold ensureReceiverChain at hrun ⊢
  have hrecv_eq : (shiftTRState L₀ Δ st0).recv = st0.recv.map (shiftRecvChain L₀ Δ) := rfl
  rw [hrecv_eq, ← hfind]
  cases hf : findRecvChain st0.recv theirPk with
  | some c =>
    rw [hf] at hrun
    simp only [Option.map_some, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢
    subst hrun
    exact ⟨rfl, hr, hst0, hst0.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)⟩
  | none =>
    rw [hf] at hrun
    simp only [Option.map_none]
    obtain ⟨⟨st', c⟩, hdh1, hdh2, hdh_tr⟩ := run_bind_some hrun
    simp only [DY.Traceful.run_pure, Option.some.injEq] at hdh2 hdh_tr
    subst hdh2
    unfold dhRatchetStep at hdh1 hdh_tr
    have hrh := shiftTerm_recvHalfStep L₀ Δ st0.toDRState theirPk
    cases hrhs : recvHalfStep st0.toDRState theirPk with
    | none => rw [hrhs, DY.Traceful.run_failure] at hdh1; cases hdh1
    | some rc =>
      rcases rc with ⟨rk1, c0⟩
      rw [hrhs] at hdh1 hdh_tr; dsimp only at hdh1 hdh_tr
      obtain ⟨dhs, hrnd1, hrnd2, hrnd_tr⟩ := run_bind_some hdh1
      have ⟨hr10, hr20⟩ := run_genRand_eq 32 tr0
      rw [hr10] at hrnd1; injection hrnd1 with hdhs; subst hdhs
      rw [hr20] at hrnd2 hrnd_tr
      simp only [DY.Traceful.run_pure, Option.some.injEq] at hrnd2 hrnd_tr
      injection hrnd2 with hst_eq hc_eq; subst hst_eq; subst hc_eq
      have htr0_val : ((do let (st', c) ← dhRatchetStep st0 theirPk; pure (st', c, true)).run tr0).2.val =
          tr0.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrhs]; dsimp only; rw [hdh_tr, hrnd_tr]
      have hrhN : recvHalfStep (shiftTRState L₀ Δ st0).toDRState (shiftTerm L₀ Δ theirPk) =
          some (shiftTerm L₀ Δ rk1, shiftRecvChain L₀ Δ c0) := by
        change recvHalfStep (shiftDRState L₀ Δ st0.toDRState) (shiftTerm L₀ Δ theirPk) = _
        rw [← hrh, hrhs]; rfl
      have ⟨hr1N, hr2N⟩ := run_genRand_eq 32 trN
      rw [← shiftTerm_rand_len hr] at hr1N
      have hcc : createChain (shiftTerm L₀ Δ rk1) (shiftTerm L₀ Δ theirPk)
            (shiftTerm L₀ Δ (randTerm tr0.length 32)) =
          (shiftTerm L₀ Δ (createChain rk1 theirPk (randTerm tr0.length 32)).1,
           shiftTerm L₀ Δ (createChain rk1 theirPk (randTerm tr0.length 32)).2) := by
        unfold shiftTerm; exact (mapRandIdx_createChain _ _ _ _).symm
      have hrN_res :
          ((do let (st', c) ← dhRatchetStep (shiftTRState L₀ Δ st0) (shiftTerm L₀ Δ theirPk)
               pure (st', c, true)).run trN).1 =
            some (shiftTRState L₀ Δ { st0 with
              rk := (createChain rk1 theirPk (randTerm tr0.length 32)).1,
              dhs := randTerm tr0.length 32,
              cks := (createChain rk1 theirPk (randTerm tr0.length 32)).2,
              ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
              recv := pushRecvChain st0.recv c0 }, shiftRecvChain L₀ Δ c0, true) ∧
          ((do let (st', c) ← dhRatchetStep (shiftTRState L₀ Δ st0) (shiftTerm L₀ Δ theirPk)
               pure (st', c, true)).run trN).2.val = trN.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrhN]; dsimp only
        let stNP := shiftTRState L₀ Δ st0
        let pairN : TRState × RecvChain :=
          ({ stNP with
              rk := (createChain (shiftTerm L₀ Δ rk1) (shiftTerm L₀ Δ theirPk)
                (shiftTerm L₀ Δ (randTerm tr0.length 32))).1,
              dhs := shiftTerm L₀ Δ (randTerm tr0.length 32),
              cks := (createChain (shiftTerm L₀ Δ rk1) (shiftTerm L₀ Δ theirPk)
                (shiftTerm L₀ Δ (randTerm tr0.length 32))).2,
              ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
              recv := pushRecvChain stNP.recv (shiftRecvChain L₀ Δ c0) },
            shiftRecvChain L₀ Δ c0)
        have hstep1 := run_bind_eq (f := fun dhs =>
            let cc := createChain (shiftTerm L₀ Δ rk1) (shiftTerm L₀ Δ theirPk) dhs
            pure ({ stNP with
              rk := cc.1, dhs := dhs, cks := cc.2,
              ns := 0, pn := if stNP.ns = 0 then 0 else stNP.ns - 1, rIdx := stNP.rIdx + 2,
              recv := pushRecvChain stNP.recv (shiftRecvChain L₀ Δ c0) },
              shiftRecvChain L₀ Δ c0))
          hr1N hr2N (run_pure_eq pairN _).1 (run_pure_eq pairN _).2
        have hstep2 := run_bind_eq (f := fun x : TRState × RecvChain => pure (x.1, x.2, true))
          hstep1.1 hstep1.2 (run_pure_eq (pairN.1, pairN.2, true) _).1 (run_pure_eq (pairN.1, pairN.2, true) _).2
        refine ⟨?_, hstep2.2⟩
        rw [hstep2.1]; congr 1; congr 1
        dsimp only [pairN, stNP]; unfold shiftTRState shiftDRState
        congr 1; congr 1
        · exact congrArg Prod.fst hcc
        · exact congrArg Prod.snd hcc
        · exact (shiftTerm_pushRecvChain L₀ Δ st0.recv c0).symm
      have hrk1_c0 : rk1 = (createChain st0.rk theirPk st0.dhs).1 ∧
          c0 = { ratchetKey := theirPk, chainKey := (createChain st0.rk theirPk st0.dhs).2,
                 index := 0, rIdx := st0.rIdx + 2 } := by
        unfold recvHalfStep at hrhs
        split at hrhs
        · cases hrhs
        · injection hrhs with h; exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      have hcc1 := dhNormalized_createChain hst0.2.2.1 hpk hst0.2.2.2.1
      have hrk1_dh : DhNormalized rk1 := hrk1_c0.1 ▸ hcc1.1
      have hcc2 := dhNormalized_createChain hrk1_dh hpk
        (dhNormalized_randTerm tr0.length 32)
      have hc0_dh : RecvChainDhNorm c0 := by rw [hrk1_c0.2]; exact ⟨hpk, hcc1.2⟩
      have hpush_dh : ∀ c ∈ pushRecvChain st0.recv c0, RecvChainDhNorm c := by
        intro c hc
        rcases List.mem_append.mp (List.mem_of_mem_drop hc) with h1 | h2
        · exact hst0.2.2.2.2.2.2.2 c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hc0_dh
      refine ⟨hrN_res.1, by rw [htr0_val, hrN_res.2]; exact shiftTraceRel_append_rnd hr 32,
        ⟨hst0.1, hst0.2.1, hcc2.1, dhNormalized_randTerm _ _, hcc2.2, hst0.2.2.2.2.2.1,
         hst0.2.2.2.2.2.2.1, hpush_dh⟩, hc0_dh⟩

private theorem sim_verifyMacAndDecrypt {L₀ Δ : Nat} {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {tr0 trN : ExecTrace}
    (hpq : DhNormalized pqSalt) (hseed : DhNormalized seed) (hct : DhNormalized msg.ciphertext)
    (hrun : ((verifyMacAndDecrypt st msg pqSalt seed).run tr0).1 = some pt) :
    ((verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg)
        (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).run trN).1 = some (shiftTerm L₀ Δ pt) ∧
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr0).2.val = tr0 ∧
    ((verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg)
        (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).run trN).2.val = trN ∧
    DhNormalized pt ∧
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  unfold verifyMacAndDecrypt at hrun ⊢
  obtain ⟨_, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hmac, htr_g⟩ := run_guard_some h1
  rw [htr_g] at h2 htr1
  have hdec : (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext : Option DY.Bytes) = some pt := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h2
    rw [DY.Traceful.run_mk] at h2; exact h2
  have htr0_eq : ((verifyMacAndDecrypt st msg pqSalt seed).run tr0).2.val = tr0 := by
    unfold verifyMacAndDecrypt; rw [htr1]
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]
  have hmk : trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed) =
      { cipherKey := shiftTerm L₀ Δ (trMsgKeys pqSalt seed).cipherKey
        macKey := shiftTerm L₀ Δ (trMsgKeys pqSalt seed).macKey
        iv := shiftTerm L₀ Δ (trMsgKeys pqSalt seed).iv } := by
    unfold shiftTerm; exact (mapRandIdx_trMsgKeys _ _ _).symm
  have hmacN : (shiftTRSignalMsg L₀ Δ msg).mac =
      computeMac (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).macKey
        (shiftTRState L₀ Δ st).peerIk (shiftTRState L₀ Δ st).myIk
        (shiftTRSignalMsg L₀ Δ msg).wire := by
    dsimp only [shiftTRSignalMsg, shiftTRState, shiftDRState]
    rw [hmac, hmk]; dsimp only; unfold shiftTerm; exact mapRandIdx_computeMac _ _ _ _ _
  have hmk_dh := dhNormalized_trMsgKeys hpq hseed
  have hdecN : (DY.SymEnc.symDec
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
      (shiftTRSignalMsg L₀ Δ msg).ciphertext : Option DY.Bytes) = some (shiftTerm L₀ Δ pt) := by
    dsimp only [shiftTRSignalMsg]
    rw [hmk]; dsimp only
    rw [← shiftTerm_symDec L₀ Δ hmk_dh.1 hmk_dh.2.2 hct, hdec]; rfl
  have ⟨hg1, hg2⟩ := run_guard_of hmacN trN
  have hlift : ((liftM (DY.SymEnc.symDec
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
      (shiftTRSignalMsg L₀ Δ msg).ciphertext) : Traceful DY.Bytes).run trN).1 = some (shiftTerm L₀ Δ pt) ∧
      ((liftM (DY.SymEnc.symDec
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
      (shiftTRSignalMsg L₀ Δ msg).ciphertext) : Traceful DY.Bytes).run trN).2.val = trN := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]; exact ⟨hdecN, rfl⟩
  have hres := run_bind_eq (f := fun _ => (liftM (DY.SymEnc.symDec
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
      (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
      (shiftTRSignalMsg L₀ Δ msg).ciphertext) : Traceful DY.Bytes)) hg1 hg2 hlift.1 hlift.2
  exact ⟨hres.1, htr0_eq, hres.2, dhNormalized_symDec_some hct hdec, hmac⟩

private theorem sim_decryptInMemory {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PendingDecrypt}
    (hst0 : TRStateDhNorm st0)
    (hmsg : DhNormalized msg.wire ∧ DhNormalized msg.mac ∧ DhNormalized msg.ratchetKey ∧
      DhNormalized msg.ciphertext ∧ DhNormalized msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).1 = some p) :
    ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg)
        (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).1 = some (shiftPendingDecrypt L₀ Δ p) ∧
    ShiftTraceRel L₀ Δ
      ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
      ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg)
        (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val ∧
    PendingDecryptDhNorm p ∧
    ∃ mk sIk rIk w, msg.mac = computeMac mk sIk rIk w := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have ⟨h1_N, hr1, hst1, hc1⟩ := sim_ensureReceiverChain hr hst0 hmsg.2.2.1 h1
  set tr01 := ((ensureReceiverChain st0 msg.ratchetKey).run tr0).2.val
  set trN1 := ((ensureReceiverChain (shiftTRState L₀ Δ st0) (shiftTerm L₀ Δ msg.ratchetKey)).run trN).2.val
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
      have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq key tr01
      rw [hsnd2] at h4 htr2
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some h4
      obtain ⟨hpq, htr_rcv⟩ := run_receiveMessage_some h5
      rw [htr_rcv] at h6 htr3
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some h6
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h8 htr4
      subst h8
      have hspqr_dh := dhNormalized_spqrRecv hst1.2.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      have hr2 := shiftTraceRel_append_net hr1 hspqr_dh.2
      set tr02 := tr01.append (NetE key)
      set trN2 := trN1.append (NetE (shiftTerm L₀ Δ key))
      have hpq_dh : DhNormalized pqSalt := hr2.net_dh pqIdx pqSalt hpq
      have hseed_c' : DhNormalized seed ∧ RecvChainDhNorm c' := by
        unfold consumeMessageKey at hcmk
        split at hcmk; cases hcmk
        split at hcmk; cases hcmk
        split at hcmk; cases hcmk
        injection hcmk with hsc
        have hck := dhNormalized_kdfCk (dhNormalized_chainKeyAt hc1.2 (msg.counter.toNat - c.index.toNat))
        have h1' : (kdfCk (chainKeyAt c.chainKey (msg.counter.toNat - c.index.toNat))).2 = seed :=
          congrArg Prod.fst hsc
        have h2' : (({ c with
            chainKey := (kdfCk (chainKeyAt c.chainKey (msg.counter.toNat - c.index.toNat))).1,
            index := msg.counter + 1 } : RecvChain)) = c' := congrArg Prod.snd hsc
        exact ⟨h1' ▸ hck.2, h2' ▸ ⟨hc1.1, hck.1⟩⟩
      have ⟨hv1, hv20, hv2N, hpt_dh, hmac_eq⟩ :=
        sim_verifyMacAndDecrypt (L₀ := L₀) (Δ := Δ) (trN := trN2) hpq_dh hseed_c'.1 hmsg.2.2.2.1 h7
      have htr0_final : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val = tr02 := by
        unfold decryptInMemory; rw [htr1, htr2, htr3, htr4]; exact hv20
      have hcmkN : consumeMessageKey (shiftRecvChain L₀ Δ c) msg.counter =
          some (shiftTerm L₀ Δ seed, shiftRecvChain L₀ Δ c') := by
        rw [← shiftTerm_consumeMessageKey, hcmk]; rfl
      have hspqrN : DY.Spqr.spqrRecv (shiftTRState L₀ Δ st).spqr (shiftTRSignalMsg L₀ Δ msg).pqRatchet spqrMsgIdx =
          some (shiftTerm L₀ Δ spqr', shiftTerm L₀ Δ key) := by
        dsimp only [shiftTRState, shiftTRSignalMsg]
        have h := mapRandIdx_spqrRecv (shiftIdx L₀ Δ) st.spqr msg.pqRatchet spqrMsgIdx
        change DY.Spqr.spqrRecv (shiftTerm L₀ Δ st.spqr) (shiftTerm L₀ Δ msg.pqRatchet) spqrMsgIdx = _
        unfold shiftTerm; rw [← h, hspqr]; rfl
      have ⟨hsN_1, hsN_2⟩ := run_sendMessage_eq (shiftTerm L₀ Δ key) trN1
      have hpqN : trN2.getMessageSentAt (shiftIdx L₀ Δ pqIdx) = some (shiftTerm L₀ Δ pqSalt) := by
        rw [hr2.net_eq pqIdx, hpq]; rfl
      have ⟨hrcvN_1, hrcvN_2⟩ := run_receiveMessage_of hpqN
      have hN_v := run_bind_eq (f := fun ptN => pure ({
          st := shiftTRState L₀ Δ st, msg := shiftTRSignalMsg L₀ Δ msg,
          c := shiftRecvChain L₀ Δ c, c' := shiftRecvChain L₀ Δ c', ratcheted,
          spqr' := shiftTerm L₀ Δ spqr', pqSalt := shiftTerm L₀ Δ pqSalt,
          seed := shiftTerm L₀ Δ seed, plaintext := ptN } : PendingDecrypt))
        hv1 hv2N
        (run_pure_eq (shiftPendingDecrypt L₀ Δ { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) trN2).1
        (run_pure_eq (shiftPendingDecrypt L₀ Δ { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) trN2).2
      have hN_r := run_bind_eq (f := fun pqSaltN => do
          let ptN ← verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg) pqSaltN (shiftTerm L₀ Δ seed)
          pure ({
            st := shiftTRState L₀ Δ st, msg := shiftTRSignalMsg L₀ Δ msg,
            c := shiftRecvChain L₀ Δ c, c' := shiftRecvChain L₀ Δ c', ratcheted,
            spqr' := shiftTerm L₀ Δ spqr', pqSalt := pqSaltN,
            seed := shiftTerm L₀ Δ seed, plaintext := ptN } : PendingDecrypt))
        hrcvN_1 hrcvN_2 hN_v.1 hN_v.2
      have hN_tail := run_bind_eq (f := fun _ => do
          let pqSaltN ← DY.Network.receiveMessage (shiftIdx L₀ Δ pqIdx)
          let ptN ← verifyMacAndDecrypt (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg) pqSaltN (shiftTerm L₀ Δ seed)
          pure ({
            st := shiftTRState L₀ Δ st, msg := shiftTRSignalMsg L₀ Δ msg,
            c := shiftRecvChain L₀ Δ c, c' := shiftRecvChain L₀ Δ c', ratcheted,
            spqr' := shiftTerm L₀ Δ spqr', pqSalt := pqSaltN,
            seed := shiftTerm L₀ Δ seed, plaintext := ptN } : PendingDecrypt))
        hsN_1 hsN_2 hN_r.1 hN_r.2
      have hN_full :
          ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
            some (shiftPendingDecrypt L₀ Δ { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) ∧
          ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
            trN2 := by
        unfold decryptInMemory
        exact run_bind_eq h1_N rfl
          (by dsimp only [shiftTRSignalMsg] at hcmkN hspqrN ⊢; rw [hcmkN]; dsimp only; rw [hspqrN]; exact hN_tail.1)
          (by dsimp only [shiftTRSignalMsg] at hcmkN hspqrN ⊢; rw [hcmkN]; dsimp only; rw [hspqrN]; exact hN_tail.2)
      have htr0_unf := htr0_final; unfold decryptInMemory at htr0_unf
      have hN_unf1 := hN_full.1; unfold decryptInMemory at hN_unf1
      have hN_unf2 := hN_full.2; unfold decryptInMemory at hN_unf2
      exact ⟨hN_unf1, by rw [htr0_unf, hN_unf2]; exact hr2,
        ⟨hst1, hmsg.1, hmsg.2.1, hmsg.2.2.1, hmsg.2.2.2.1, hmsg.2.2.2.2, hc1, hseed_c'.2,
         hspqr_dh.1, hpq_dh, hseed_c'.1, hpt_dh⟩,
        ⟨_, _, _, _, hmac_eq⟩⟩

private theorem sim_pendingLogRatchet {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (me : Participant) {p : PendingDecrypt}
    (hp : PendingDecryptDhNorm p) :
    ((p.logRatchet me).run tr0).1 = some () ∧
    (((shiftPendingDecrypt L₀ Δ p).logRatchet me).run trN).1 = some () ∧
    ShiftTraceRel L₀ Δ ((p.logRatchet me).run tr0).2.val
      (((shiftPendingDecrypt L₀ Δ p).logRatchet me).run trN).2.val := by
  unfold PendingDecrypt.logRatchet
  dsimp only [shiftPendingDecrypt]
  by_cases hrat : p.ratcheted = true
  · simp only [hrat, ↓reduceIte]
    have ⟨e10, e20⟩ := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) tr0
    have ⟨e30, e40⟩ := run_logEvent_eq (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
      (tr0.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))))
    have h0 := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2)))
      e10 e20 e30 e40
    have hdhpk : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk p.st.dhs) =
        DY.DiffieHellman.dhPk (shiftTerm L₀ Δ p.st.dhs) := by
      unfold shiftTerm; exact mapRandIdx_dhPk _ _
    have ⟨e1N, e2N⟩ := run_logEvent_eq
      (TREvent.DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
        (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ p.st).dhs)) trN
    have ⟨e3N, e4N⟩ := run_logEvent_eq
      (TREvent.HonestDH ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRState L₀ Δ p.st).dhs
        ((shiftTRState L₀ Δ p.st).rIdx - 2))
      (trN.append (TREvE (.DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
        (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ p.st).dhs))))
    have hN := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent
        (TREvent.HonestDH ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRState L₀ Δ p.st).dhs
          ((shiftTRState L₀ Δ p.st).rIdx - 2))) e1N e2N e3N e4N
    have hr1 : ShiftTraceRel L₀ Δ
        (tr0.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))))
        (trN.append (TREvE (.DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
          (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ p.st).dhs)))) := by
      have htmp := shiftTraceRel_append_trEv hr
        (ev := .DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs))
        ⟨hp.2.2.2.1, dhNormalized_dhPk.mpr hp.1.2.2.2.1⟩
      have heq : shiftTREvent L₀ Δ (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) =
          .DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
            (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ p.st).dhs) := by
        simp [shiftTREvent, shiftTRState, shiftDRState, shiftTRSignalMsg, hdhpk]
      rw [heq] at htmp; exact htmp
    have hr2 : ShiftTraceRel L₀ Δ
        ((tr0.append (TREvE (.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)))).append
          (TREvE (.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))))
        ((trN.append (TREvE (.DHRatchet me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
            (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ p.st).dhs)))).append
          (TREvE (.HonestDH ((shiftTRState L₀ Δ p.st).sessionInfo me)
            (shiftTRState L₀ Δ p.st).dhs ((shiftTRState L₀ Δ p.st).rIdx - 2)))) := by
      have htmp := shiftTraceRel_append_trEv hr1
        (ev := .HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
        ⟨hp.1.2.2.2.2.2.1, hp.1.2.2.2.1⟩
      have heq : shiftTREvent L₀ Δ (.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2)) =
          .HonestDH ((shiftTRState L₀ Δ p.st).sessionInfo me)
            (shiftTRState L₀ Δ p.st).dhs ((shiftTRState L₀ Δ p.st).rIdx - 2) := by
        rw [shiftTRState_sessionInfo]; rfl
      rw [heq] at htmp; exact htmp
    exact ⟨h0.1, hN.1, by rw [h0.2, hN.2]; exact hr2⟩
  · have hrf : p.ratcheted = false := Bool.eq_false_iff.mpr hrat
    simp only [hrf, Bool.false_eq_true, ↓reduceIte, DY.Traceful.run_pure]
    exact ⟨trivial, trivial, hr⟩

private theorem sim_logSkippedKeys {L₀ Δ : Nat} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr0 trN : ExecTrace),
      ShiftTraceRel L₀ Δ tr0 trN →
      DhNormalized s.sid → DhNormalized pk → DhNormalized ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr0).1 = some () ∧
      ((logSkippedKeys (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) rIdx (shiftIdx L₀ Δ srcIdx)
          (shiftTerm L₀ Δ ck) n k).run trN).1 = some () ∧
      ShiftTraceRel L₀ Δ
        ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr0).2.val
        ((logSkippedKeys (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) rIdx (shiftIdx L₀ Δ srcIdx)
          (shiftTerm L₀ Δ ck) n k).run trN).2.val
  | 0, _, _, tr0, trN, hr, _, _, _ => by
    simp only [logSkippedKeys, DY.Traceful.run_pure]; exact ⟨trivial, trivial, hr⟩
  | k + 1, ck, n, tr0, trN, hr, hs, hpk, hck => by
    simp only [logSkippedKeys]
    have hkc := dhNormalized_kdfCk hck
    have hpck : kdfCk (shiftTerm L₀ Δ ck) = (shiftTerm L₀ Δ (kdfCk ck).1, shiftTerm L₀ Δ (kdfCk ck).2) := by
      unfold shiftTerm; exact (mapRandIdx_kdfCk _ _).symm
    have ⟨e10, e20⟩ := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) tr0
    have ⟨e1N, e2N⟩ := run_logEvent_eq
      (TREvent.SkippedKeyStored (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) n
        (kdfCk (shiftTerm L₀ Δ ck)).2 rIdx (shiftIdx L₀ Δ srcIdx)) trN
    have hr1 : ShiftTraceRel L₀ Δ
        (tr0.append (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx)))
        (trN.append (TREvE (.SkippedKeyStored (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) n
          (kdfCk (shiftTerm L₀ Δ ck)).2 rIdx (shiftIdx L₀ Δ srcIdx)))) := by
      have htmp := shiftTraceRel_append_trEv hr
        (ev := .SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) ⟨hs, hpk, hkc.2⟩
      have heq : shiftTREvent L₀ Δ (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) =
          .SkippedKeyStored (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk) n
            (kdfCk (shiftTerm L₀ Δ ck)).2 rIdx (shiftIdx L₀ Δ srcIdx) := by
        dsimp only [shiftTREvent]; rw [hpck]
      rw [heq] at htmp; exact htmp
    have ⟨ih1, ih2, ih3⟩ := sim_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _ _ hr1
      hs hpk hkc.1
    have hp1 : (kdfCk (shiftTerm L₀ Δ ck)).1 = shiftTerm L₀ Δ (kdfCk ck).1 := congrArg Prod.fst hpck
    rw [← hp1] at ih2 ih3
    have h0 := run_bind_eq (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) e10 e20 ih1 rfl
    have hN := run_bind_eq (f := fun _ => logSkippedKeys (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ pk)
        rIdx (shiftIdx L₀ Δ srcIdx) (kdfCk (shiftTerm L₀ Δ ck)).1 (n + 1) k) e1N e2N ih2 rfl
    exact ⟨h0.1, hN.1, by rw [h0.2, hN.2]; exact ih3⟩

private theorem sim_pendingCommit {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (me : Participant)
    (parentStateIdx : Option Nat) {p : PendingDecrypt}
    (hp : PendingDecryptDhNorm p) :
    ∃ idx0 : Nat,
      ((p.commit me parentStateIdx).run tr0).1 = some idx0 ∧
      (((shiftPendingDecrypt L₀ Δ p).commit me (parentStateIdx.map (shiftIdx L₀ Δ))).run trN).1 =
        some (shiftIdx L₀ Δ idx0) ∧
      ShiftTraceRel L₀ Δ
        ((p.commit me parentStateIdx).run tr0).2.val
        (((shiftPendingDecrypt L₀ Δ p).commit me (parentStateIdx.map (shiftIdx L₀ Δ))).run trN).2.val := by
  have htail : ∀ (lineageIdx : Nat),
      ∃ idx0 : Nat,
        ((do
          logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
            p.c.index (p.msg.counter.toNat - p.c.index.toNat)
          DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
          logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
            lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).1 = some idx0 ∧
        ((do
          logSkippedKeys ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
            (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftRecvChain L₀ Δ p.c).chainKey
            (shiftRecvChain L₀ Δ p.c).index ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat)
          DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer
            (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
          logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed)
            (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx
            (shiftIdx L₀ Δ lineageIdx) { shiftTRState L₀ Δ p.st with
              recv := setRecvChain (shiftTRState L₀ Δ p.st).recv (shiftRecvChain L₀ Δ p.c'),
              spqr := shiftTerm L₀ Δ p.spqr' }).run trN).1 = some (shiftIdx L₀ Δ idx0) ∧
        ShiftTraceRel L₀ Δ
          ((do
            logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
              p.c.index (p.msg.counter.toNat - p.c.index.toNat)
            DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
            logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
              lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).2.val
          ((do
            logSkippedKeys ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
              (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftRecvChain L₀ Δ p.c).chainKey
              (shiftRecvChain L₀ Δ p.c).index ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat)
            DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer
              (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
            logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed)
              (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx
              (shiftIdx L₀ Δ lineageIdx) { shiftTRState L₀ Δ p.st with
                recv := setRecvChain (shiftTRState L₀ Δ p.st).recv (shiftRecvChain L₀ Δ p.c'),
                spqr := shiftTerm L₀ Δ p.spqr' }).run trN).2.val := by
    intro lineageIdx
    have ⟨hsk1, hsk2, hr1⟩ := sim_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
      lineageIdx (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0 trN hr
      hp.1.2.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.2.1.2
    set tr01 := ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
      p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
    set trN1 := ((logSkippedKeys (shiftSessionInfo L₀ Δ (p.st.sessionInfo me)) (shiftTerm L₀ Δ p.msg.ratchetKey)
      p.c.rIdx (shiftIdx L₀ Δ lineageIdx) (shiftTerm L₀ Δ p.c.chainKey) p.c.index
      (p.msg.counter.toNat - p.c.index.toNat)).run trN).2.val
    have ⟨e10, e20⟩ := run_logEvent_eq (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext) tr01
    have ⟨e1N, e2N⟩ := run_logEvent_eq
      (shiftTREvent L₀ Δ (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)) trN1
    have hr2 := shiftTraceRel_append_trEv hr1
      (ev := .Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      ⟨hp.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩
    set tr02 := tr01.append (TREvE (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext))
    set trN2 := trN1.append (TREvE (shiftTREvent L₀ Δ (.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)))
    have ⟨e30, e40⟩ := run_logEvent_eq
      (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx) tr02
    have ⟨e3N, e4N⟩ := run_logEvent_eq
      (shiftTREvent L₀ Δ (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)) trN2
    have hr3 := shiftTraceRel_append_trEv hr2
      (ev := .MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)
      ⟨hp.1.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩
    set tr03 := tr02.append (TREvE (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx))
    set trN3 := trN2.append (TREvE (shiftTREvent L₀ Δ (.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx)))
    let stNext : TRState := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
    have hstNext_shift : shiftTRState L₀ Δ stNext =
        { shiftTRState L₀ Δ p.st with
          recv := setRecvChain (shiftTRState L₀ Δ p.st).recv (shiftRecvChain L₀ Δ p.c'),
          spqr := shiftTerm L₀ Δ p.spqr' } := by
      unfold stNext shiftTRState shiftDRState; dsimp only
      congr 1; congr 1
      exact shiftTerm_setRecvChain L₀ Δ
        (fun c hc => (hp.1.2.2.2.2.2.2.2 c hc).1) hp.2.2.2.2.2.2.2.1.1
    have hstNext_dh : TRStateDhNorm stNext := by
      refine ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.2.1, fun c hc => ?_⟩
      unfold setRecvChain at hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      split
      · exact hp.2.2.2.2.2.2.2.1
      · exact hp.1.2.2.2.2.2.2.2 c0 hc0
    have ⟨s10, s20⟩ := run_storeLocalState_eq me stNext tr03
    have ⟨s1N, s2N⟩ := run_storeLocalState_eq me (shiftTRState L₀ Δ stNext) trN3
    have hr4 := shiftTraceRel_append_trSt hr3 (ls := ⟨me, stNext⟩) hstNext_dh
    have h0_s := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me stNext) e30 e40 s10 s20
    have h0_e := run_bind_eq (f := fun _ => logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx stNext) e10 e20 h0_s.1 h0_s.2
    have h0 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx stNext) hsk1 rfl h0_e.1 h0_e.2
    have hN_s := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me (shiftTRState L₀ Δ stNext)) e3N e4N s1N s2N
    have hN_e : ((do
        DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
        logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed) (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftTRState L₀ Δ stNext)).run trN1).1 = some trN3.length ∧
      ((do
        DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
        logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed) (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftTRState L₀ Δ stNext)).run trN1).2.val = trN3.append (TRStE me (shiftTRState L₀ Δ stNext)) := by
      refine run_bind_eq e1N e2N ?_ ?_
      · unfold logMessageKeyAndStore; rw [shiftTRState_sessionInfo]; exact hN_s.1
      · unfold logMessageKeyAndStore; rw [shiftTRState_sessionInfo]; exact hN_s.2
    have hsk2' : ((logSkippedKeys ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
        (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftRecvChain L₀ Δ p.c).chainKey
        (shiftRecvChain L₀ Δ p.c).index ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat)).run trN).1 = some () := by
      rw [shiftTRState_sessionInfo]; exact hsk2
    have hsk2_tr : ((logSkippedKeys ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
        (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftRecvChain L₀ Δ p.c).chainKey
        (shiftRecvChain L₀ Δ p.c).index ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat)).run trN).2.val = trN1 := by
      rw [shiftTRState_sessionInfo]; rfl
    have hN := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
        logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed) (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx (shiftIdx L₀ Δ lineageIdx) (shiftTRState L₀ Δ stNext))
      hsk2' hsk2_tr hN_e.1 hN_e.2
    refine ⟨tr03.length, h0.1, ?_, ?_⟩
    · rw [← hstNext_shift, shiftIdx_of_ge hr3.len0_ge, ← hr3.lenN_eq]; exact hN.1
    · rw [← hstNext_shift, h0.2, hN.2]; exact hr4
  unfold PendingDecrypt.commit
  cases parentStateIdx with
  | some idx => exact htail idx
  | none =>
    dsimp only [Option.map_none, shiftPendingDecrypt]
    have ⟨tl10, tl20⟩ := run_traceLength_eq tr0
    have ⟨tl1N, tl2N⟩ := run_traceLength_eq trN
    have hlin : trN.length + (p.msg.counter.toNat - p.c.index.toNat) + 2 =
        shiftIdx L₀ Δ (tr0.length + (p.msg.counter.toNat - p.c.index.toNat) + 2) := by
      rw [hr.lenN_eq, shiftIdx_of_ge (by have := hr.len0_ge; omega)]; omega
    obtain ⟨idx0, h1, h2, h3⟩ := htail (tr0.length + (p.msg.counter.toNat - p.c.index.toNat) + 2)
    have h0 := run_bind_eq (f := fun l => do
      logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
        p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
      DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
        (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
        { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }) tl10 tl20 h1 rfl
    have hN := run_bind_eq (f := fun l => do
      logSkippedKeys ((shiftTRState L₀ Δ p.st).sessionInfo me) (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey
        (shiftRecvChain L₀ Δ p.c).rIdx (l + ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat) + 2)
        (shiftRecvChain L₀ Δ p.c).chainKey (shiftRecvChain L₀ Δ p.c).index
        ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat)
      DY.ProtocolEvent.logEvent (TREvent.Received me (shiftTRState L₀ Δ p.st).peer
        (shiftTRSignalMsg L₀ Δ p.msg).ratchetKey (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftTerm L₀ Δ p.plaintext))
      logMessageKeyAndStore me ((shiftTRState L₀ Δ p.st).sessionInfo me) .receiver (shiftTerm L₀ Δ p.seed)
        (shiftTerm L₀ Δ p.pqSalt) (shiftTRSignalMsg L₀ Δ p.msg).counter (shiftRecvChain L₀ Δ p.c).rIdx
        (l + ((shiftTRSignalMsg L₀ Δ p.msg).counter.toNat - (shiftRecvChain L₀ Δ p.c).index.toNat) + 2)
        { (shiftTRState L₀ Δ p.st) with
          recv := setRecvChain (shiftTRState L₀ Δ p.st).recv (shiftRecvChain L₀ Δ p.c'),
          spqr := shiftTerm L₀ Δ p.spqr' })
      tl1N tl2N (by dsimp only [shiftTRSignalMsg, shiftRecvChain]; rw [hlin]; exact h2) rfl
    refine ⟨idx0, h0.1, hN.1, ?_⟩
    rw [h0.2, hN.2]; dsimp only [shiftTRSignalMsg, shiftRecvChain]; rw [hlin]; exact h3

/-! ## 3. Per-Step Forward Simulation Across All 17 Shiftable Steps -/

private theorem step_network_preCond (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).PreCond tr ↔ msg.AttackerKnows tr := by
  unfold Step.PreCond Step.toInput
  rw [stepIn_preCond_eq DY.Network.reachability msg tr]

private theorem step_network_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  unfold Step.next Step.toInput
  rw [stepIn_next_eq DY.Network.reachability msg tr]
  exact (run_sendMessage_eq msg tr).2

private theorem step_network_ok (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).ok tr = true := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok_eq DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]
  rw [(run_sendMessage_eq msg tr).1]; rfl

/-- Step 1: `.network msg` (unconditional!). -/
theorem sim_network {L₀ Δ : Nat} {tr0 trN : ExecTrace} {msg : DY.Bytes}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.network msg).PreCond tr0) :
    (shiftStep L₀ Δ (.network msg)).PreCond trN ∧
    (shiftStep L₀ Δ (.network msg)).LocalOk trN ∧
    (shiftStep L₀ Δ (.network msg)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.network msg).next tr0)
      ((shiftStep L₀ Δ (.network msg)).next trN) := by
  rw [step_network_preCond] at hpre
  have hdh : DhNormalized msg :=
    dhNormalized_of_attackerKnows (fun b hb => let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi) hpre
  refine ⟨?_, trivial, step_network_ok _ _, ?_⟩
  · unfold shiftStep; rw [step_network_preCond]; exact shiftTerm_attackerKnows hr hpre
  · unfold shiftStep; rw [step_network_next, step_network_next]
    exact shiftTraceRel_append_net hr hdh

/-- Step 2: `.aliceStart a b idStateIdx regIdxB h`. -/
theorem sim_aliceStart {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr0 = true) :
    (shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).PreCond trN ∧
    (shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).LocalOk trN ∧
    (shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.aliceStart a b idStateIdx regIdxB h).next tr0)
      ((shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).next trN) := by
  have hok' : ((aliceStart a b idStateIdx regIdxB h).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.aliceStart a b idStateIdx regIdxB h).next tr0 =
      ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.aliceStart a b idStateIdx regIdxB h)).next trN =
      ((aliceStart a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability
      (a, b, shiftIdx L₀ Δ idStateIdx, shiftIdx L₀ Δ regIdxB, shiftBundleHandles L₀ Δ h) trN
  unfold aliceStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun
  unfold aliceHandshake at hhs1
  obtain ⟨ikA, hk1, hk2, hk_tr⟩ := run_bind_some hhs1
  obtain ⟨hStA, hStA_tr⟩ := run_getKey_some hk1; rw [hStA_tr] at hk2 hk_tr
  obtain ⟨⟨ikB, vkB⟩, hl1, hl2, hl_tr⟩ := run_bind_some hk2
  obtain ⟨⟨hon, hIdB⟩, hIdB_tr⟩ := run_lookupIdentity_some hl1; rw [hIdB_tr] at hl2 hl_tr
  obtain ⟨spk, hr1, hr2, hr_tr1⟩ := run_bind_some hl2
  obtain ⟨hspk_net, hspk_tr⟩ := run_receiveMessage_some hr1; rw [hspk_tr] at hr2 hr_tr1
  obtain ⟨spkSig, hr3, hr4, hr_tr2⟩ := run_bind_some hr2
  obtain ⟨hspkSig_net, hspkSig_tr⟩ := run_receiveMessage_some hr3; rw [hspkSig_tr] at hr4 hr_tr2
  obtain ⟨pqpk, hr5, hr6, hr_tr3⟩ := run_bind_some hr4
  obtain ⟨hpqpk_net, hpqpk_tr⟩ := run_receiveMessage_some hr5; rw [hpqpk_tr] at hr6 hr_tr3
  obtain ⟨pqpkSig, hr7, hr8, hr_tr4⟩ := run_bind_some hr6
  obtain ⟨hpqpkSig_net, hpqpkSig_tr⟩ := run_receiveMessage_some hr7; rw [hpqpkSig_tr] at hr8 hr_tr4
  obtain ⟨_, hv1, hv2, hv_tr1⟩ := run_bind_some hr8
  obtain ⟨hverSpk, hverSpk_tr⟩ := run_guard_some hv1; rw [hverSpk_tr] at hv2 hv_tr1
  obtain ⟨_, hv3, hv4, hv_tr2⟩ := run_bind_some hv2
  obtain ⟨hverPq, hverPq_tr⟩ := run_guard_some hv3; rw [hverPq_tr] at hv4 hv_tr2
  obtain ⟨opk, hopk_spec, hop2, hop_tr⟩ :
      ∃ opk : Option DY.Bytes,
        ((∀ i, h.opk = some i → ∃ o', opk = some o' ∧ tr0.getMessageSentAt i = some o') ∧
        (h.opk = none → opk = none) ∧
        (∀ o', opk = some o' → DhNormalized o')) ∧
        ((do
          let ek ← DY.Random.genRand 32
          guard (!DY.X25519.x25519LowOrder spk)
          guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
          let entropy ← DY.Random.genRand 32
          let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
          pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run tr0).1 = some o ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val =
          ((do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run tr0).2.val := by
    have hbase : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val =
        ((have __do_jp := fun opk : Option DY.Bytes => do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure ({ ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)
          match h.opk with
          | some i => do let o' ← DY.Network.receiveMessage i; let opk ← pure (some o'); __do_jp opk
          | none => do let opk ← pure none; __do_jp opk).run tr0).2.val := by
      unfold aliceHandshake
      rw [hk_tr, hl_tr, hr_tr1, hr_tr2, hr_tr3, hr_tr4, hv_tr1, hv_tr2]; rfl
    cases hop : h.opk with
    | none =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hv4; dsimp only at hv4
      refine ⟨none, ⟨fun _ hi => (by cases hi), fun _ => rfl, fun _ ho => (by cases ho)⟩, hv4, ?_⟩
      exact hbase.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure])
    | some i =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase
      obtain ⟨o', ho1, ho2, ho_tr⟩ := run_bind_some hv4
      obtain ⟨ho_net, ho_t⟩ := run_receiveMessage_some ho1
      rw [ho_t] at ho2 ho_tr
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at ho2; dsimp only at ho2
      refine ⟨some o',
        ⟨fun _ hi => by injection hi with hi; subst hi; exact ⟨o', rfl, ho_net⟩,
         fun hi => (by cases hi),
         fun o'' ho => by injection ho with ho; subst ho; exact hr.net_dh i o' ho_net⟩,
        ho2, ?_⟩
      exact hbase.trans (ho_tr.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]))
  obtain ⟨ek, hek1, hek2, hek_tr⟩ := run_bind_some hop2
  have ⟨hek_v, hek_t⟩ := run_genRand_eq 32 tr0
  rw [hek_v] at hek1; injection hek1 with hek_eq; subst hek_eq; rw [hek_t] at hek2 hek_tr
  obtain ⟨_, hlo1, hlo2, hlo_tr1⟩ := run_bind_some hek2
  obtain ⟨hloSpk, hloSpk_tr⟩ := run_guard_some hlo1; rw [hloSpk_tr] at hlo2 hlo_tr1
  obtain ⟨_, hlo3, hlo4, hlo_tr2⟩ := run_bind_some hlo2
  obtain ⟨hloOpk, hloOpk_tr⟩ := run_guard_some hlo3; rw [hloOpk_tr] at hlo4 hlo_tr2
  obtain ⟨entropy, hent1, hent2, hent_tr⟩ := run_bind_some hlo4
  have ⟨hent_v, hent_t⟩ := run_genRand_eq 32 (tr0.append (RndE 32))
  rw [hent_v] at hent1; injection hent1 with hent_eq; subst hent_eq; rw [hent_t] at hent2 hent_tr
  simp only [DY.Traceful.run_pure, Option.some.injEq] at hent2 hent_tr; subst hent2
  have htr0_hs : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val =
      (tr0.append (RndE 32)).append (RndE 32) := by
    rw [hop_tr, hek_tr, hlo_tr1, hlo_tr2, hent_tr]
  rw [htr0_hs] at hhs2 hhs_tr
  set tr01 := tr0.append (RndE 32)
  set tr02 := tr01.append (RndE 32)
  obtain ⟨dhsA, hdhs1, hdhs2, hdhs_tr⟩ := run_bind_some hhs2
  have ⟨hdhs_v, hdhs_t⟩ := run_genRand_eq 32 tr02
  rw [hdhs_v] at hdhs1; injection hdhs1 with hdhs_eq; subst hdhs_eq; rw [hdhs_t] at hdhs2 hdhs_tr
  set o_val : AliceHandshakeOut :=
    let ag := aliceAgreement ikA (randTerm tr0.length 32) ikB spk pqpk opk (randTerm tr01.length 32)
    { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk,
      ek := DY.DiffieHellman.dhPk (randTerm tr0.length 32), ct := ag.1, keys := ag.2 }
  set stA := initAliceState b (serializedIk o_val.ikA) (serializedIk o_val.ikB)
    (randTerm tr02.length 32) o_val.spk o_val.keys.rk o_val.keys.ck o_val.keys.pqr
  set tr03 := tr02.append (RndE 32)
  set tr04 := tr03.append (NetE o_val.ek)
  set tr05 := tr04.append (NetE o_val.ct)
  set tr06 := tr05.append (EvE (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk
    o_val.ek o_val.ct o_val.keys))
  set tr07 := tr06.append (TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk))
  set tr08 := tr07.append (CEvE (.HandshakeSession (stA.sessionInfo a) tr05.length))
  set tr09 := tr08.append (TRStE a stA)
  have htr0_end : ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val = tr09 := by
    unfold aliceStart; rw [hhs_tr, hdhs_tr]
    have ⟨s1, s2⟩ := run_sendMessage_eq o_val.ek tr03
    have ⟨s3, s4⟩ := run_sendMessage_eq o_val.ct tr04
    have ⟨tl1, tl2⟩ := run_traceLength_eq tr05
    have ⟨e1, e2⟩ := run_logEvent_eq (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys) tr05
    have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk) tr06
    have ⟨e5, e6⟩ := run_logEvent_eq (ComposedEvent.HandshakeSession (stA.sessionInfo a) tr05.length) tr07
    have ⟨st1, st2⟩ := run_storeLocalState_eq a stA tr08
    have r1 := run_seq_pair ⟨e5, e6⟩ ⟨st1, st2⟩
    have r2 := run_seq_pair ⟨e3, e4⟩ r1
    have r3 := run_seq_pair ⟨e1, e2⟩ r2
    have r4 := run_bind_pair (f := fun l => do
      DY.ProtocolEvent.logEvent (PQXDHEvent.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
      DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk)
      DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (stA.sessionInfo a) l)
      DY.PersistentLocalState.storeLocalState a stA) ⟨tl1, tl2⟩ r3
    have r5 := run_seq_pair ⟨s3, s4⟩ r4
    exact (run_seq_pair ⟨s1, s2⟩ r5).2
  -- DhNormalized facts
  have hikA_dh : DhNormalized ikA := hr.pqSt_dh idStateIdx _ hStA
  have hIdB_dh := hr.pqEv_dh regIdxB _ hIdB
  have hspk_dh := hr.net_dh h.spk _ hspk_net
  have hspkSig_dh := hr.net_dh h.spkSig _ hspkSig_net
  have hpqpk_dh := hr.net_dh h.pqpk _ hpqpk_net
  have hpqpkSig_dh := hr.net_dh h.pqpkSig _ hpqpkSig_net
  have hek_dh : DhNormalized (randTerm tr0.length 32) := dhNormalized_randTerm _ _
  have hent_dh : DhNormalized (randTerm tr01.length 32) := dhNormalized_randTerm _ _
  have hdhsA_dh : DhNormalized (randTerm tr02.length 32) := dhNormalized_randTerm _ _
  have ho_ct_dh : DhNormalized o_val.ct := dhNormalized_kemEncap.mpr ⟨hpqpk_dh, hent_dh⟩
  have ho_keys_dh : HandshakeKeysDhNorm o_val.keys := by
    have hss_dh : DhNormalized (DY.PQKem.kemEncap pqpk (randTerm tr01.length 32)).2 :=
      dhNormalized_kemSS.mpr ⟨hpqpk_dh, hent_dh⟩
    exact dhNormalized_pqxdhKdf (dhNormalized_pqxdhIkm
      (dhNormalized_agree hspk_dh hikA_dh) (dhNormalized_agree hIdB_dh.1 hek_dh)
      (dhNormalized_agree hspk_dh hek_dh)
      (fun d hd => by
        obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.mp hd
        exact dhNormalized_agree (hopk_spec.2.2 o' ho') hek_dh) hss_dh)
  have hstA_dh : TRStateDhNorm stA := by
    have hcc := dhNormalized_createChain ho_keys_dh.1 hspk_dh hdhsA_dh
    dsimp only [TRStateDhNorm, stA, initAliceState, TRState.toDRState, o_val]
    refine ⟨dhNormalized_serializedIk (dhNormalized_dhPk.mpr hikA_dh),
      dhNormalized_serializedIk hIdB_dh.1, hcc.1, hdhsA_dh, hcc.2,
      dhNormalized_concat.mpr ⟨dhNormalized_dhPk.mpr hdhsA_dh, ho_keys_dh.1⟩,
      ShiftLiftCore.dhNormalized_spqrInit.mpr ⟨ho_keys_dh.2.2, ShiftLiftCore.dhNormalized_lit _⟩,
      fun c hc => by
        simp only [List.mem_singleton] at hc; subst hc
        exact ⟨hspk_dh, ho_keys_dh.2.1⟩⟩
  -- Build ShiftTraceRel along the 9 appends
  have hr1 := shiftTraceRel_append_rnd hr 32
  have hr2 := shiftTraceRel_append_rnd hr1 32
  have hr3 := shiftTraceRel_append_rnd hr2 32
  have hr4 := shiftTraceRel_append_net hr3 (dhNormalized_dhPk.mpr hek_dh)
  have hr5 := shiftTraceRel_append_net hr4 ho_ct_dh
  have hr6 := shiftTraceRel_append_pqEv hr5
    (ev := .AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
    ⟨dhNormalized_dhPk.mpr hikA_dh, hIdB_dh.1, hspk_dh, hpqpk_dh, hopk_spec.2.2,
     dhNormalized_dhPk.mpr hek_dh, ho_ct_dh, ho_keys_dh⟩
  have hr7 := shiftTraceRel_append_trEv hr6
    (ev := .InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk)
    ⟨dhNormalized_dhPk.mpr hdhsA_dh, hspk_dh⟩
  have hr8 := shiftTraceRel_append_cEv hr7
    (ev := .HandshakeSession (stA.sessionInfo a) tr05.length) hstA_dh.2.2.2.2.2.1
  have hr9 := shiftTraceRel_append_trSt hr8 (ls := ⟨a, stA⟩) hstA_dh
  -- Run shifted aliceStart on trN
  set trN1 := trN.append (RndE 32)
  set trN2 := trN1.append (RndE 32)
  set trN3 := trN2.append (RndE 32)
  set oN_val : AliceHandshakeOut :=
    { ikA := shiftTerm L₀ Δ o_val.ikA, ikB := shiftTerm L₀ Δ o_val.ikB,
      spk := shiftTerm L₀ Δ o_val.spk, pqpk := shiftTerm L₀ Δ o_val.pqpk,
      opk := o_val.opk.map (shiftTerm L₀ Δ), ek := shiftTerm L₀ Δ o_val.ek,
      ct := shiftTerm L₀ Δ o_val.ct, keys := shiftHandshakeKeys L₀ Δ o_val.keys }
  have hhsN : ((aliceHandshake a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB)
        (shiftBundleHandles L₀ Δ h)).run trN).1 = some oN_val ∧
      ((aliceHandshake a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB)
        (shiftBundleHandles L₀ Δ h)).run trN).2.val = trN2 := by
    unfold aliceHandshake
    have hkN := run_getKey_of (p := a) (i := shiftIdx L₀ Δ idStateIdx) (k := .identity)
      (sk := shiftTerm L₀ Δ ikA) (by rw [hr.pqSt_eq idStateIdx, hStA]; rfl)
    have hlN := run_lookupIdentity_of (p := b) (i := shiftIdx L₀ Δ regIdxB)
      (ik := shiftTerm L₀ Δ ikB) (vk := shiftTerm L₀ Δ vkB) (hon := hon)
      (by rw [hr.pqEv_eq regIdxB, hIdB]; rfl)
    have hr1N := run_receiveMessage_of (by rw [hr.net_eq h.spk, hspk_net]; rfl)
    have hr2N := run_receiveMessage_of (by rw [hr.net_eq h.spkSig, hspkSig_net]; rfl)
    have hr3N := run_receiveMessage_of (by rw [hr.net_eq h.pqpk, hpqpk_net]; rfl)
    have hr4N := run_receiveMessage_of (by rw [hr.net_eq h.pqpkSig, hpqpkSig_net]; rfl)
    have hverSpkN : DY.Signature.verify (shiftTerm L₀ Δ vkB) (encodeEC (shiftTerm L₀ Δ spk))
        (shiftTerm L₀ Δ spkSig) = true := by
      have h1 : encodeEC (shiftTerm L₀ Δ spk) = shiftTerm L₀ Δ (encodeEC spk) := by
        unfold shiftTerm; exact (mapRandIdx_encodeEC _ _).symm
      rw [h1, shiftTerm_verify L₀ Δ hIdB_dh.2 (dhNormalized_encodeEC hspk_dh) hspkSig_dh]; exact hverSpk
    have hverPqN : DY.Signature.verify (shiftTerm L₀ Δ vkB) (encodeKEM (shiftTerm L₀ Δ pqpk))
        (shiftTerm L₀ Δ pqpkSig) = true := by
      have h1 : encodeKEM (shiftTerm L₀ Δ pqpk) = shiftTerm L₀ Δ (encodeKEM pqpk) := by
        unfold shiftTerm; exact (mapRandIdx_encodeKEM _ _).symm
      rw [h1, shiftTerm_verify L₀ Δ hIdB_dh.2 (dhNormalized_encodeKEM hpqpk_dh) hpqpkSig_dh]; exact hverPq
    have hloSpkN : (!DY.X25519.x25519LowOrder (shiftTerm L₀ Δ spk)) = true := by
      unfold shiftTerm; rw [mapRandIdx_x25519LowOrder]; exact hloSpk
    have hloOpkN : ((opk.map (shiftTerm L₀ Δ)).all fun o => !DY.X25519.x25519LowOrder o) = true := by
      cases opk with
      | none => rfl
      | some o' =>
        simp only [Option.map_some, Option.all_some] at hloOpk ⊢
        unfold shiftTerm; rw [mapRandIdx_x25519LowOrder]; exact hloOpk
    have htail_hs : ((do
        let ek ← DY.Random.genRand 32
        guard (!DY.X25519.x25519LowOrder (shiftTerm L₀ Δ spk))
        guard ((opk.map (shiftTerm L₀ Δ)).all fun o => !DY.X25519.x25519LowOrder o)
        let entropy ← DY.Random.genRand 32
        let (ct, keys) := aliceAgreement (shiftTerm L₀ Δ ikA) ek (shiftTerm L₀ Δ ikB)
          (shiftTerm L₀ Δ spk) (shiftTerm L₀ Δ pqpk) (opk.map (shiftTerm L₀ Δ)) entropy
        pure ({
            ikA := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikA), ikB := shiftTerm L₀ Δ ikB,
            spk := shiftTerm L₀ Δ spk, pqpk := shiftTerm L₀ Δ pqpk, opk := opk.map (shiftTerm L₀ Δ),
            ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run trN).1 = some oN_val ∧
      ((do
        let ek ← DY.Random.genRand 32
        guard (!DY.X25519.x25519LowOrder (shiftTerm L₀ Δ spk))
        guard ((opk.map (shiftTerm L₀ Δ)).all fun o => !DY.X25519.x25519LowOrder o)
        let entropy ← DY.Random.genRand 32
        let (ct, keys) := aliceAgreement (shiftTerm L₀ Δ ikA) ek (shiftTerm L₀ Δ ikB)
          (shiftTerm L₀ Δ spk) (shiftTerm L₀ Δ pqpk) (opk.map (shiftTerm L₀ Δ)) entropy
        pure ({
            ikA := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikA), ikB := shiftTerm L₀ Δ ikB,
            spk := shiftTerm L₀ Δ spk, pqpk := shiftTerm L₀ Δ pqpk, opk := opk.map (shiftTerm L₀ Δ),
            ek := DY.DiffieHellman.dhPk ek, ct, keys } : AliceHandshakeOut)).run trN).2.val = trN2 := by
      have hgr1 := run_genRand_eq 32 trN; rw [← shiftTerm_rand_len hr] at hgr1
      have hgr2 := run_genRand_eq 32 trN1; rw [← shiftTerm_rand_len hr1] at hgr2
      refine run_bind_pair hgr1 (run_bind_pair (run_guard_of hloSpkN _)
        (run_bind_pair (run_guard_of hloOpkN _) (run_bind_pair hgr2 ?_)))
      rw [shiftTerm_aliceAgreement]; dsimp only
      have hpure := run_pure_eq oN_val trN2
      have hdh_ikA : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikA) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk ikA) := by
        unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
      have hdh_ek : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ (randTerm tr0.length 32)) =
          shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm tr0.length 32)) := by
        unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
      rw [hdh_ikA, hdh_ek]; exact hpure
    refine run_bind_pair hkN (run_bind_pair hlN (run_bind_pair hr1N (run_bind_pair hr2N
      (run_bind_pair hr3N (run_bind_pair hr4N (run_bind_pair (run_guard_of hverSpkN _)
      (run_bind_pair (run_guard_of hverPqN _) ?_)))))))
    cases hop : h.opk with
    | none =>
      have hnone := hopk_spec.2.1 hop; subst hnone
      dsimp only [shiftBundleHandles]
      simp only [hop, Option.map_none]
      exact htail_hs
    | some i =>
      obtain ⟨o', rfl, ho_net⟩ := hopk_spec.1 i hop
      dsimp only [shiftBundleHandles]
      simp only [hop, Option.map_some]
      have hoN := run_receiveMessage_of (by rw [hr.net_eq i, ho_net]; rfl)
      exact run_bind_pair hoN htail_hs
  have hstA_shift : initAliceState b (serializedIk oN_val.ikA) (serializedIk oN_val.ikB)
      (shiftTerm L₀ Δ (randTerm tr02.length 32)) oN_val.spk oN_val.keys.rk oN_val.keys.ck oN_val.keys.pqr =
      shiftTRState L₀ Δ stA := by
    dsimp only [oN_val, stA, shiftHandshakeKeys]
    have hs1 : serializedIk (shiftTerm L₀ Δ o_val.ikA) = shiftTerm L₀ Δ (serializedIk o_val.ikA) := by
      unfold shiftTerm; exact (mapRandIdx_serializedIk _ _).symm
    have hs2 : serializedIk (shiftTerm L₀ Δ o_val.ikB) = shiftTerm L₀ Δ (serializedIk o_val.ikB) := by
      unfold shiftTerm; exact (mapRandIdx_serializedIk _ _).symm
    rw [hs1, hs2, ← shiftTerm_initAliceState]
  have hN_full :
      ((aliceStart a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).1 =
        some ((((trN3.append (NetE (shiftTerm L₀ Δ o_val.ek))).append (NetE (shiftTerm L₀ Δ o_val.ct))).append
          (EvE (shiftPQXDHEvent L₀ Δ (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)))).append
          (TREvE (shiftTREvent L₀ Δ (.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk))) |>.append
          (CEvE (shiftComposedEvent L₀ Δ (.HandshakeSession (stA.sessionInfo a) tr05.length)))).length ∧
      ((aliceStart a b (shiftIdx L₀ Δ idStateIdx) (shiftIdx L₀ Δ regIdxB) (shiftBundleHandles L₀ Δ h)).run trN).2.val =
        (((((trN3.append (NetE (shiftTerm L₀ Δ o_val.ek))).append (NetE (shiftTerm L₀ Δ o_val.ct))).append
          (EvE (shiftPQXDHEvent L₀ Δ (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)))).append
          (TREvE (shiftTREvent L₀ Δ (.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk)))).append
          (CEvE (shiftComposedEvent L₀ Δ (.HandshakeSession (stA.sessionInfo a) tr05.length)))).append
          (TRStE a (shiftTRState L₀ Δ stA)) := by
    unfold aliceStart
    refine run_bind_pair hhsN ?_
    have hgr3 := run_genRand_eq 32 trN2; rw [← shiftTerm_rand_len hr2] at hgr3
    refine run_bind_pair hgr3 ?_
    dsimp only
    rw [hstA_shift]
    set trN4 := trN3.append (NetE (shiftTerm L₀ Δ o_val.ek))
    set trN5 := trN4.append (NetE (shiftTerm L₀ Δ o_val.ct))
    set trN6 := trN5.append (EvE (shiftPQXDHEvent L₀ Δ (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)))
    set trN7 := trN6.append (TREvE (shiftTREvent L₀ Δ (.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk)))
    set trN8 := trN7.append (CEvE (shiftComposedEvent L₀ Δ (.HandshakeSession (stA.sessionInfo a) tr05.length)))
    have hs1N := run_sendMessage_eq (shiftTerm L₀ Δ o_val.ek) trN3
    have hs2N := run_sendMessage_eq (shiftTerm L₀ Δ o_val.ct) trN4
    have htlN := run_traceLength_eq trN5
    have hlen5 : trN5.length = shiftIdx L₀ Δ tr05.length := by
      rw [hr5.lenN_eq, shiftIdx_of_ge hr5.len0_ge]
    rw [hlen5] at htlN
    have he1N := run_logEvent_eq (shiftPQXDHEvent L₀ Δ (.AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)) trN5
    have hdh_dhsA : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ (randTerm tr02.length 32)) =
        shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) := by
      unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
    have he2N := run_logEvent_eq (shiftTREvent L₀ Δ (.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr02.length 32)) o_val.spk)) trN6
    have he3N := run_logEvent_eq (shiftComposedEvent L₀ Δ (.HandshakeSession (stA.sessionInfo a) tr05.length)) trN7
    have hstN := run_storeLocalState_eq a (shiftTRState L₀ Δ stA) trN8
    have he2N' : ((DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ (randTerm tr02.length 32))) oN_val.spk)).run trN6).1 = some () ∧
        ((DY.ProtocolEvent.logEvent (TREvent.InitSession a b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ (randTerm tr02.length 32))) oN_val.spk)).run trN6).2.val = trN7 := by
      dsimp only [oN_val]; rw [hdh_dhsA]; exact he2N
    have he3N' : ((DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((shiftTRState L₀ Δ stA).sessionInfo a) (shiftIdx L₀ Δ tr05.length))).run trN7).1 = some () ∧
        ((DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((shiftTRState L₀ Δ stA).sessionInfo a) (shiftIdx L₀ Δ tr05.length))).run trN7).2.val = trN8 := by
      rw [shiftTRState_sessionInfo]; exact he3N
    refine run_seq_pair hs1N (run_seq_pair hs2N (run_bind_pair htlN ?_))
    exact run_seq_pair he1N (run_seq_pair he2N' (run_seq_pair he3N' hstN))
  refine ⟨by
      dsimp only [Step.PreCond, Step.toInput, shiftStep]
      exact (stepIn_preCond_eq DY.Libsignal.Composed.aliceStart.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.Composed.aliceStart.reachability]; rw [hN_full.1]; rfl)
  · rw [hnext0_eq, hnextN_eq, htr0_end, hN_full.2]; exact hr9

/-- Step 3: `.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx`. -/
theorem sim_bobStart {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr0)
      ((shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next trN) := by
  have hok' : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr0 =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next trN =
      ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
        (shiftPreKeyMsgHandles L₀ Δ mh) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability
      (b, a, shiftBobKeyHandles L₀ Δ kh, shiftIdx L₀ Δ regIdxA, shiftPreKeyMsgHandles L₀ Δ mh,
       shiftIdx L₀ Δ pqIdx, spqrMsgIdx) trN
  unfold bobStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun
  -- Decompose bobHandshake on tr0
  unfold bobHandshake at hhs1
  obtain ⟨ikB, h1, h2, ht1⟩ := run_bind_some hhs1
  obtain ⟨hStIkB, ht1'⟩ := run_getKey_some h1; rw [ht1'] at h2 ht1
  obtain ⟨spkSk, h3, h4, ht2⟩ := run_bind_some h2
  obtain ⟨hStSpk, ht2'⟩ := run_getKey_some h3; rw [ht2'] at h4 ht2
  obtain ⟨pqsk, h5, h6, ht3⟩ := run_bind_some h4
  obtain ⟨hStPq, ht3'⟩ := run_getKey_some h5; rw [ht3'] at h6 ht3
  obtain ⟨opkSk, hopk_spec, hop2, hop_tr⟩ :
      ∃ opkSk : Option DY.Bytes,
        ((∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧
            tr0.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩) ∧
         (kh.opk = none → opkSk = none) ∧
         (∀ s, opkSk = some s → DhNormalized s)) ∧
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
          pure ({
              ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
              pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
              ek, ct, spkSk, keys } : BobHandshakeOut)).run tr0).1 = some o ∧
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
    have htail_tr : ∀ opkSk' : Option DY.Bytes,
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk' ikA ek ct | failure
          pure ({
              ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
              pqpk := DY.PQKem.kemPk pqsk, opk := opkSk'.map DY.DiffieHellman.dhPk,
              ek, ct, spkSk, keys } : BobHandshakeOut)).run tr0).1 = some o →
        ((do
          let (ikA, _) ← lookupIdentity a regIdxA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spkSk pqsk opkSk' ikA ek ct | failure
          pure ({
              ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
              pqpk := DY.PQKem.kemPk pqsk, opk := opkSk'.map DY.DiffieHellman.dhPk,
              ek, ct, spkSk, keys } : BobHandshakeOut)).run tr0).2.val = tr0 := by
      intro opkSk' hok_t
      obtain ⟨⟨ikA, _⟩, ha1, ha2, ha_t⟩ := run_bind_some hok_t
      obtain ⟨_, ha_t'⟩ := run_lookupIdentity_some ha1; rw [ha_t'] at ha2 ha_t
      obtain ⟨ek, hb1, hb2, hb_t⟩ := run_bind_some ha2
      obtain ⟨_, hb_t'⟩ := run_receiveMessage_some hb1; rw [hb_t'] at hb2 hb_t
      obtain ⟨ct, hc1, hc2, hc_t⟩ := run_bind_some hb2
      obtain ⟨_, hc_t'⟩ := run_receiveMessage_some hc1; rw [hc_t'] at hc2 hc_t
      obtain ⟨_, hd1, hd2, hd_t⟩ := run_bind_some hc2
      obtain ⟨_, hd_t'⟩ := run_guard_some hd1; rw [hd_t'] at hd2 hd_t
      rw [ha_t, hb_t, hc_t, hd_t]
      cases hag : bobAgreement ikB spkSk pqsk opkSk' ikA ek ct with
      | none => rw [hag, DY.Traceful.run_failure] at hd2; cases hd2
      | some keys => simp [DY.Traceful.run_pure]
    cases hop : kh.opk with
    | none =>
      rw [hop] at h6 ht1 ht2 ht3; dsimp only at h6 ht1 ht2 ht3
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h6; dsimp only at h6
      have htr_eq : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
        unfold bobHandshake; rw [hop]
        exact ht1.trans (ht2.trans (ht3.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]; exact htail_tr none h6)))
      exact ⟨none, ⟨(fun _ hi => by cases hi), (fun _ => rfl), (fun _ hs => by cases hs)⟩, h6, htr_eq⟩
    | some i =>
      rw [hop] at h6 ht1 ht2 ht3; dsimp only at h6 ht1 ht2 ht3
      obtain ⟨s, hs1, hs2, hs_t⟩ := run_bind_some h6
      obtain ⟨hStOpk, hs_t'⟩ := run_getKey_some hs1; rw [hs_t'] at hs2 hs_t
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hs2; dsimp only at hs2
      have htr_eq : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
        unfold bobHandshake; rw [hop]
        exact ht1.trans (ht2.trans (ht3.trans (hs_t.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]; exact htail_tr (some s) hs2))))
      exact ⟨some s, ⟨(fun _ hi => by injection hi with hi; subst hi; exact ⟨s, rfl, hStOpk⟩),
        (fun hi => by cases hi),
        (fun s' hs => by injection hs with hs; subst hs; exact hr.pqSt_dh i _ hStOpk)⟩, hs2, htr_eq⟩
  obtain ⟨⟨ikA, vkA⟩, hl1, hl2, _⟩ := run_bind_some hop2
  obtain ⟨⟨honA, hIdA⟩, hl_t⟩ := run_lookupIdentity_some hl1; rw [hl_t] at hl2
  obtain ⟨ek, hek1, hek2, _⟩ := run_bind_some hl2
  obtain ⟨hek_net, hek_t⟩ := run_receiveMessage_some hek1; rw [hek_t] at hek2
  obtain ⟨ct, hct1, hct2, _⟩ := run_bind_some hek2
  obtain ⟨hct_net, hct_t⟩ := run_receiveMessage_some hct1; rw [hct_t] at hct2
  obtain ⟨_, hcan1, hcan2, _⟩ := run_bind_some hct2
  obtain ⟨hcan, hcan_t⟩ := run_guard_some hcan1; rw [hcan_t] at hcan2
  cases hag : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
  | none => rw [hag, DY.Traceful.run_failure] at hcan2; cases hcan2
  | some keys =>
    rw [hag] at hcan2; simp only [DY.Traceful.run_pure, Option.some.injEq] at hcan2; subst hcan2
    rw [hop_tr] at hhs2 hhs_tr
    obtain ⟨msg, hrm1, hrm2, hrm_tr⟩ := run_bind_some hhs2
    obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some hrm1
    rw [hrm_t] at hrm2 hrm_tr
    set o_val : BobHandshakeOut :=
      { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
        pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk, ek, ct, spkSk, keys }
    set st0 := initBobState a (serializedIk o_val.ikB) (serializedIk o_val.ikA)
      o_val.spkSk msg.ratchetKey o_val.keys.rk o_val.keys.ck o_val.keys.pqr
    obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some hrm2
    -- DhNormalized facts
    have hikB_dh := hr.pqSt_dh kh.ik _ hStIkB
    have hspkSk_dh := hr.pqSt_dh kh.spk _ hStSpk
    have hpqsk_dh := hr.pqSt_dh kh.pqspk _ hStPq
    have hIdA_dh := hr.pqEv_dh regIdxA _ hIdA
    have hek_dh := hr.net_dh mh.ek _ hek_net
    have hct_dh := hr.net_dh mh.ct _ hct_net
    have hraw_dh := hr.net_dh mh.msg _ hraw_net
    have hmsg_dh := dhNormalized_parseTrSignalMsg hraw_dh hp_msg
    have hkeys_dh : HandshakeKeysDhNorm keys := by
      unfold bobAgreement at hag; injection hag with hkeq; rw [← hkeq]
      have hss_dh : DhNormalized ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct)).getD
          (DY.PQKem.kemRejKey pqsk ct)) := by
        unfold DY.Libsignal.PQXDH.errToOption
        cases hkd : (DY.PQKem.kemDecap pqsk ct : Option DY.Bytes) with
        | none => exact dhNormalized_kemRej.mpr ⟨hpqsk_dh, hct_dh⟩
        | some ss => exact dhNormalized_kemDecap_some hct_dh hkd
      exact dhNormalized_pqxdhKdf (dhNormalized_pqxdhIkm
        (dhNormalized_agree hIdA_dh.1 hspkSk_dh) (dhNormalized_agree hek_dh hikB_dh)
        (dhNormalized_agree hek_dh hspkSk_dh)
        (fun d hd => by
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
          exact dhNormalized_agree hek_dh (hopk_spec.2.2 s hs)) hss_dh)
    have hst0_dh : TRStateDhNorm st0 := by
      dsimp only [TRStateDhNorm, st0, initBobState, TRState.toDRState, o_val]
      exact ⟨dhNormalized_serializedIk (dhNormalized_dhPk.mpr hikB_dh),
        dhNormalized_serializedIk hIdA_dh.1, hkeys_dh.1, hspkSk_dh, hkeys_dh.2.1,
        dhNormalized_concat.mpr ⟨dhNormalized_normalizeX25519Key hmsg_dh.2.2.1, hkeys_dh.1⟩,
        ShiftLiftCore.dhNormalized_spqrInit.mpr ⟨hkeys_dh.2.2, ShiftLiftCore.dhNormalized_lit _⟩,
        fun c hc => by cases hc⟩
    -- Simulate decryptInMemory
    have ⟨hdecN, hr_dec, hpend_dh, ⟨mk, sIk, rIk, w, hmac_eq⟩⟩ :=
      sim_decryptInMemory hr hst0_dh hmsg_dh hdec1
    set tr0_d := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
    set trN_d := ((decryptInMemory (shiftTRState L₀ Δ st0) (shiftTRSignalMsg L₀ Δ msg)
        (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val
    -- OPKUsed branch (tr0_o / trN_o)
    let opkTr (tr : ExecTrace) : Option DY.Bytes → ExecTrace
      | some pk => tr.append (EvE (.OPKUsed b pk))
      | none => tr
    set tr0_o : ExecTrace := opkTr tr0_d o_val.opk
    set trN_o : ExecTrace := opkTr trN_d (o_val.opk.map (shiftTerm L₀ Δ))
    have hopk_cond : (∀ pk, o_val.opk = some pk → (!DY.Libsignal.PQXDH.opkUsedB tr0_d b pk) = true) ∧
        ShiftTraceRel L₀ Δ tr0_o trN_o := by
      cases hs : opkSk with
      | none =>
        have hoop : o_val.opk = none := by dsimp only [o_val]; rw [hs]; rfl
        refine ⟨(fun _ h => by rw [hoop] at h; cases h), ?_⟩
        dsimp only [tr0_o, trN_o]; rw [hoop]; exact hr_dec
      | some s =>
        have hoop : o_val.opk = some (DY.DiffieHellman.dhPk s) := by dsimp only [o_val]; rw [hs]; rfl
        have hdec2' : ((do
            DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (DY.DiffieHellman.dhPk s)
            DY.ProtocolEvent.logEvent (PQXDHEvent.OPKUsed b (DY.DiffieHellman.dhPk s))
            let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
            DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
            pending.logRatchet b
            DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
            pending.commit b).run tr0_d).1 = some retIdx := by
          dsimp only [o_val] at hdec2 ⊢; rw [hs] at hdec2 ⊢; exact hdec2
        obtain ⟨_, hg1, _, _⟩ := run_bind_some hdec2'
        obtain ⟨hnotused, _⟩ := run_guardTrace_some hg1
        have hs_dh := dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs)
        refine ⟨(fun pk h' => by rw [hoop] at h'; injection h' with h'; subst h'; exact hnotused), ?_⟩
        dsimp only [tr0_o, trN_o]; rw [hoop]
        exact shiftTraceRel_append_pqEv hr_dec (ev := .OPKUsed b _) hs_dh
    -- BobDone + logRatchet + HandshakeSession + commit
    have hbd_dh : PQXDHEventDhNorm (.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk
        o_val.ek o_val.ct o_val.keys) :=
      ⟨dhNormalized_dhPk.mpr hikB_dh, hIdA_dh.1, dhNormalized_dhPk.mpr hspkSk_dh,
       dhNormalized_kemPk.mpr hpqsk_dh,
       fun x hx => by obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hx; exact dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs),
       hek_dh, hct_dh, hkeys_dh⟩
    have hr_bd := shiftTraceRel_append_pqEv hopk_cond.2 hbd_dh
    set tr0_bd := tr0_o.append (EvE (.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys))
    set trN_bd := trN_o.append (EvE (shiftPQXDHEvent L₀ Δ (.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)))
    have ⟨hlr0, hlrN, hr_lr⟩ := sim_pendingLogRatchet hr_bd b hpend_dh
    set tr0_lr := ((pending.logRatchet b).run tr0_bd).2.val
    set trN_lr := (((shiftPendingDecrypt L₀ Δ pending).logRatchet b).run trN_bd).2.val
    have hr_hs := shiftTraceRel_append_cEv hr_lr (ev := .HandshakeSession (pending.st.sessionInfo b) tr0_o.length)
      hpend_dh.1.2.2.2.2.2.1
    set tr0_hs := tr0_lr.append (CEvE (.HandshakeSession (pending.st.sessionInfo b) tr0_o.length))
    set trN_hs := trN_lr.append (CEvE (shiftComposedEvent L₀ Δ (.HandshakeSession (pending.st.sessionInfo b) tr0_o.length)))
    obtain ⟨idx0, hcm0, hcmN, hr_fin⟩ := sim_pendingCommit hr_hs b none hpend_dh
    have h0_end : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val =
        ((pending.commit b).run tr0_hs).2.val := by
      unfold bobStart; rw [hhs_tr, hrm_tr, hdec_tr]
      have htl0 := run_traceLength_eq tr0_o
      have he10 := run_logEvent_eq (PQXDHEvent.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys) tr0_o
      have he20 := run_logEvent_eq (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) tr0_o.length) tr0_lr
      have r1 := run_seq_pair he20 ⟨hcm0, rfl⟩
      have r2 := run_seq_pair ⟨hlr0, rfl⟩ r1
      have r3 := run_seq_pair he10 r2
      have r4 := run_bind_pair (f := fun l => do
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)
        pending.logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) l)
        pending.commit b) htl0 r3
      cases hop : o_val.opk with
      | none =>
        have htr_o : tr0_o = tr0_d := by dsimp only [tr0_o]; rw [hop]
        rw [htr_o] at r4
        have hr4_eq := r4.2
        rw [hop] at hr4_eq
        dsimp only [tr0_hs]; rw [htr_o]; exact hr4_eq
      | some pk =>
        have hnotused := hopk_cond.1 pk hop
        have htr_o : tr0_o = tr0_d.append (EvE (.OPKUsed b pk)) := by dsimp only [tr0_o]; rw [hop]
        rw [htr_o] at r4
        have he0 := run_logEvent_eq (PQXDHEvent.OPKUsed b pk) tr0_d
        have hstep := (run_seq_pair (run_guardTrace_of (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b pk) hnotused) (run_seq_pair he0 r4)).2
        rw [hop] at hstep
        dsimp only [tr0_hs]; rw [htr_o]; exact hstep
    -- Run shifted bobStart on trN
    set oN_val : BobHandshakeOut :=
      { ikB := shiftTerm L₀ Δ o_val.ikB, ikA := shiftTerm L₀ Δ o_val.ikA,
        spk := shiftTerm L₀ Δ o_val.spk, pqpk := shiftTerm L₀ Δ o_val.pqpk,
        opk := o_val.opk.map (shiftTerm L₀ Δ), ek := shiftTerm L₀ Δ o_val.ek,
        ct := shiftTerm L₀ Δ o_val.ct, spkSk := shiftTerm L₀ Δ o_val.spkSk,
        keys := shiftHandshakeKeys L₀ Δ o_val.keys }
    have hhsN : ((bobHandshake b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
          (shiftIdx L₀ Δ mh.ek) (shiftIdx L₀ Δ mh.ct)).run trN).1 = some oN_val ∧
        ((bobHandshake b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
          (shiftIdx L₀ Δ mh.ek) (shiftIdx L₀ Δ mh.ct)).run trN).2.val = trN := by
      unfold bobHandshake
      have hk1N := run_getKey_of (p := b) (i := shiftIdx L₀ Δ kh.ik) (k := .identity)
        (sk := shiftTerm L₀ Δ ikB) (by rw [hr.pqSt_eq kh.ik, hStIkB]; rfl)
      have hk2N := run_getKey_of (p := b) (i := shiftIdx L₀ Δ kh.spk) (k := .signedPrekey)
        (sk := shiftTerm L₀ Δ spkSk) (by rw [hr.pqSt_eq kh.spk, hStSpk]; rfl)
      have hk3N := run_getKey_of (p := b) (i := shiftIdx L₀ Δ kh.pqspk) (k := .pqPrekey)
        (sk := shiftTerm L₀ Δ pqsk) (by rw [hr.pqSt_eq kh.pqspk, hStPq]; rfl)
      have hlN := run_lookupIdentity_of (p := a) (i := shiftIdx L₀ Δ regIdxA)
        (ik := shiftTerm L₀ Δ ikA) (vk := shiftTerm L₀ Δ vkA) (hon := honA)
        (by rw [hr.pqEv_eq regIdxA, hIdA]; rfl)
      have hekN := run_receiveMessage_of (by rw [hr.net_eq mh.ek, hek_net]; rfl)
      have hctN := run_receiveMessage_of (by rw [hr.net_eq mh.ct, hct_net]; rfl)
      have hcanN : DY.X25519.isCanonicalKey (shiftTerm L₀ Δ ek) = true := by
        unfold shiftTerm; rw [mapRandIdx_isCanonicalKey]; exact hcan
      have hagN : bobAgreement (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spkSk) (shiftTerm L₀ Δ pqsk)
          (opkSk.map (shiftTerm L₀ Δ)) (shiftTerm L₀ Δ ikA) (shiftTerm L₀ Δ ek) (shiftTerm L₀ Δ ct) =
          some (shiftHandshakeKeys L₀ Δ keys) := by
        rw [shiftTerm_bobAgreement L₀ Δ hpqsk_dh hct_dh, hag]; rfl
      have htail_bh : ((do
          let (ikA, _) ← lookupIdentity a (shiftIdx L₀ Δ regIdxA)
          let ek ← DY.Network.receiveMessage (shiftIdx L₀ Δ mh.ek)
          let ct ← DY.Network.receiveMessage (shiftIdx L₀ Δ mh.ct)
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spkSk) (shiftTerm L₀ Δ pqsk)
            (opkSk.map (shiftTerm L₀ Δ)) ikA ek ct | failure
          pure ({
              ikB := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikB), ikA,
              spk := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spkSk),
              pqpk := DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk),
              opk := (opkSk.map (shiftTerm L₀ Δ)).map DY.DiffieHellman.dhPk,
              ek, ct, spkSk := shiftTerm L₀ Δ spkSk, keys } : BobHandshakeOut)).run trN).1 = some oN_val ∧
        ((do
          let (ikA, _) ← lookupIdentity a (shiftIdx L₀ Δ regIdxA)
          let ek ← DY.Network.receiveMessage (shiftIdx L₀ Δ mh.ek)
          let ct ← DY.Network.receiveMessage (shiftIdx L₀ Δ mh.ct)
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement (shiftTerm L₀ Δ ikB) (shiftTerm L₀ Δ spkSk) (shiftTerm L₀ Δ pqsk)
            (opkSk.map (shiftTerm L₀ Δ)) ikA ek ct | failure
          pure ({
              ikB := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikB), ikA,
              spk := DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spkSk),
              pqpk := DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk),
              opk := (opkSk.map (shiftTerm L₀ Δ)).map DY.DiffieHellman.dhPk,
              ek, ct, spkSk := shiftTerm L₀ Δ spkSk, keys } : BobHandshakeOut)).run trN).2.val = trN := by
        refine run_bind_pair hlN (run_bind_pair hekN (run_bind_pair hctN
          (run_bind_pair (run_guard_of hcanN _) ?_)))
        rw [hagN]; dsimp only
        have h1 : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ikB) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk ikB) := by
          unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
        have h2 : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spkSk) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk spkSk) := by
          unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
        have h3 : DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk) = shiftTerm L₀ Δ (DY.PQKem.kemPk pqsk) := by
          unfold shiftTerm; exact (mapRandIdx_kemPk _ _).symm
        have h4 : (opkSk.map (shiftTerm L₀ Δ)).map DY.DiffieHellman.dhPk =
            (opkSk.map DY.DiffieHellman.dhPk).map (shiftTerm L₀ Δ) := by
          cases opkSk with
          | none => rfl
          | some s => simp only [Option.map_some, shiftTerm, mapRandIdx_dhPk]
        rw [h1, h2, h3, h4]; exact run_pure_eq oN_val trN
      refine run_bind_pair hk1N (run_bind_pair hk2N (run_bind_pair hk3N ?_))
      cases hop : kh.opk with
      | none =>
        have hnone := hopk_spec.2.1 hop; subst hnone
        dsimp only [shiftBobKeyHandles]
        simp only [hop, Option.map_none]
        exact htail_bh
      | some i =>
        obtain ⟨s, rfl, hStOpk⟩ := hopk_spec.1 i hop
        dsimp only [shiftBobKeyHandles]
        simp only [hop, Option.map_some]
        have hk4N := run_getKey_of (p := b) (i := shiftIdx L₀ Δ i) (k := .oneTimePrekey)
          (sk := shiftTerm L₀ Δ s) (by rw [hr.pqSt_eq i, hStOpk]; rfl)
        exact run_bind_pair hk4N htail_bh
    have hrmN := run_receiveSignalMsg_of (msgIdx := shiftIdx L₀ Δ mh.msg)
      (by rw [hr.net_eq mh.msg, hraw_net]; rfl)
      (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg
    have hst0_shift : initBobState a (serializedIk oN_val.ikB) (serializedIk oN_val.ikA)
        oN_val.spkSk (shiftTRSignalMsg L₀ Δ msg).ratchetKey oN_val.keys.rk oN_val.keys.ck oN_val.keys.pqr =
        shiftTRState L₀ Δ st0 := by
      dsimp only [oN_val, st0, shiftTRSignalMsg, shiftHandshakeKeys]
      have hs1 : serializedIk (shiftTerm L₀ Δ o_val.ikB) = shiftTerm L₀ Δ (serializedIk o_val.ikB) := by
        unfold shiftTerm; exact (mapRandIdx_serializedIk _ _).symm
      have hs2 : serializedIk (shiftTerm L₀ Δ o_val.ikA) = shiftTerm L₀ Δ (serializedIk o_val.ikA) := by
        unfold shiftTerm; exact (mapRandIdx_serializedIk _ _).symm
      rw [hs1, hs2, ← shiftTerm_initBobState]
    have hN_full :
        ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
            (shiftPreKeyMsgHandles L₀ Δ mh) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
          some (shiftIdx L₀ Δ idx0) ∧
        ((bobStart b a (shiftBobKeyHandles L₀ Δ kh) (shiftIdx L₀ Δ regIdxA)
            (shiftPreKeyMsgHandles L₀ Δ mh) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
          (((shiftPendingDecrypt L₀ Δ pending).commit b).run trN_hs).2.val := by
      unfold bobStart
      refine run_bind_pair hhsN (run_bind_pair hrmN ?_)
      dsimp only; rw [hst0_shift]
      refine run_bind_pair ⟨hdecN, rfl⟩ ?_
      have htlN := run_traceLength_eq trN_o
      have hlen_o : trN_o.length = shiftIdx L₀ Δ tr0_o.length := by
        rw [hopk_cond.2.lenN_eq, shiftIdx_of_ge hopk_cond.2.len0_ge]
      rw [hlen_o] at htlN
      have he1N := run_logEvent_eq (shiftPQXDHEvent L₀ Δ (.BobDone b a o_val.ikB o_val.ikA o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys)) trN_o
      have he2N := run_logEvent_eq (shiftComposedEvent L₀ Δ (.HandshakeSession (pending.st.sessionInfo b) tr0_o.length)) trN_lr
      have he2N' : ((DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) (shiftIdx L₀ Δ tr0_o.length))).run trN_lr).1 = some () ∧
          ((DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) (shiftIdx L₀ Δ tr0_o.length))).run trN_lr).2.val = trN_hs := by
        dsimp only [shiftPendingDecrypt]; rw [shiftTRState_sessionInfo]; exact he2N
      have rN1 := run_seq_pair he2N' ⟨hcmN, rfl⟩
      have rN2 := run_seq_pair ⟨hlrN, rfl⟩ rN1
      have rN3 := run_seq_pair he1N rN2
      have rN4 := run_bind_pair (f := fun l => do
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a oN_val.ikB oN_val.ikA oN_val.spk oN_val.pqpk oN_val.opk oN_val.ek oN_val.ct oN_val.keys)
        (shiftPendingDecrypt L₀ Δ pending).logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((shiftPendingDecrypt L₀ Δ pending).st.sessionInfo b) l)
        (shiftPendingDecrypt L₀ Δ pending).commit b) htlN rN3
      cases hop : o_val.opk with
      | none =>
        have htr_o : trN_o = trN_d := by dsimp only [trN_o]; rw [hop]; rfl
        rw [htr_o] at rN4
        have hopN : oN_val.opk = none := by dsimp only [oN_val]; rw [hop]; rfl
        rw [hopN] at rN4 ⊢; exact rN4
      | some pk =>
        have hnotused := hopk_cond.1 pk hop
        have hpk_dh : DhNormalized pk := by
          dsimp only [o_val] at hop
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hop
          exact dhNormalized_dhPk.mpr (hopk_spec.2.2 s hs)
        have hnotusedN : (!DY.Libsignal.PQXDH.opkUsedB trN_d b (shiftTerm L₀ Δ pk)) = true := by
          rw [shiftTraceRel_opkUsedB hr_dec b hpk_dh]; exact hnotused
        have htr_o : trN_o = trN_d.append (EvE (.OPKUsed b (shiftTerm L₀ Δ pk))) := by
          dsimp only [trN_o]; rw [hop]; rfl
        rw [htr_o] at rN4
        have heN := run_logEvent_eq (PQXDHEvent.OPKUsed b (shiftTerm L₀ Δ pk)) trN_d
        have hstepN := run_seq_pair (run_guardTrace_of (p := fun tr => !DY.Libsignal.PQXDH.opkUsedB tr b (shiftTerm L₀ Δ pk)) hnotusedN) (run_seq_pair heN rN4)
        have hopN : oN_val.opk = some (shiftTerm L₀ Δ pk) := by dsimp only [oN_val]; rw [hop]; rfl
        rw [hopN] at hstepN ⊢; exact hstepN
    refine ⟨by
        dsimp only [Step.PreCond, Step.toInput, shiftStep]
        exact (stepIn_preCond_eq DY.Libsignal.Composed.bobStart.reachability _ trN).mpr trivial,
      trivial, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep]
      exact (stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.Composed.bobStart.reachability]; rw [hN_full.1]; rfl)
    · rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr_fin

/-- Step 4: `.messageEncrypt me stateIdx coinsLen pqIdx`. -/
theorem sim_messageEncrypt {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr0)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk tr0)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0)
      ((shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).next trN) := by
  have hok' : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).next trN =
      ((messageEncrypt me (shiftIdx L₀ Δ stateIdx) coinsLen (shiftIdx L₀ Δ pqIdx)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, shiftIdx L₀ Δ stateIdx, coinsLen, shiftIdx L₀ Δ pqIdx) trN
  unfold messageEncrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hns, hns_t⟩ := run_guard_some h3; rw [hns_t] at h4 htr2
  obtain ⟨m, h5, h6, htr3⟩ := run_bind_some h4
  have ⟨hm1, hm2⟩ := run_genRand_eq 32 tr0; rw [hm1] at h5; injection h5 with hm_eq; subst hm_eq
  rw [hm2] at h6 htr3
  obtain ⟨coins, h7, h8, htr4⟩ := run_bind_some h6
  have ⟨hc1, hc2⟩ := run_genRand_eq coinsLen (tr0.append (RndE 32))
  rw [hc1] at h7; injection h7 with hc_eq; subst hc_eq; rw [hc2] at h8 htr4
  set tr01 := tr0.append (RndE 32)
  set tr02 := tr01.append (RndE coinsLen)
  set spqrOut := DY.Spqr.spqrSend st.spqr (randTerm tr01.length coinsLen)
  have hspqr_eta : spqrOut = (spqrOut.1, spqrOut.2.1, spqrOut.2.2) := rfl
  rw [hspqr_eta] at h8 htr4; dsimp only at h8 htr4
  obtain ⟨_, h9, h10, htr5⟩ := run_bind_some h8
  have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq spqrOut.2.1 tr02
  have hkdf_eta : kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) := rfl
  rw [hkdf_eta] at h10 htr5; dsimp only at h10 htr5; rw [hsnd2] at h10 htr5
  set tr03 := tr02.append (NetE spqrOut.2.1)
  obtain ⟨pqSalt, h11, h12, htr6⟩ := run_bind_some h10
  obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some h11; rw [hpq_t] at h12 htr6
  set ck' := (kdfCk st.cks).1
  set seed := (kdfCk st.cks).2
  set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr0.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  set tr04 := tr03.append (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32)))
  set tr05 := tr04.append (TREvE (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx))
  set tr06 := tr05.append (TRStE me st')
  set tr07 := tr06.append (NetE (DY.Concat.concat wire mac))
  have htr0_end : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val = tr07 := by
    unfold messageEncrypt; rw [htr1, htr2, htr3, htr4, htr5, htr6]
    have ⟨e1, e2⟩ := run_logEvent_eq (TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32)) tr03
    have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx) tr04
    have ⟨s1, s2⟩ := run_storeLocalState_eq me st' tr05
    have ⟨n1, n2⟩ := run_sendMessage_eq (DY.Concat.concat wire mac) tr06
    exact (run_seq_pair ⟨e1, e2⟩ (run_seq_pair (run_seq_pair ⟨e3, e4⟩ ⟨s1, s2⟩) ⟨n1, n2⟩)).2
  -- Build ShiftTraceRel along the 7 appends
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  have hr1 := shiftTraceRel_append_rnd hr 32
  have hr2 := shiftTraceRel_append_rnd hr1 coinsLen
  have hspqr_dh := dhNormalized_spqrSend hst_dh.2.2.2.2.2.2.1 (dhNormalized_randTerm tr01.length coinsLen)
  have hr3 := shiftTraceRel_append_net hr2 hspqr_dh.2.1
  have hpq_dh := hr3.net_dh pqIdx pqSalt hpq_net
  have hkc_dh := dhNormalized_kdfCk hst_dh.2.2.2.2.1
  have hdhpk_dh := dhNormalized_dhPk.mpr hst_dh.2.2.2.1
  have hr4 := shiftTraceRel_append_trEv hr3
    (ev := .Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32))
    ⟨hdhpk_dh, dhNormalized_randTerm _ _⟩
  have hr5 := shiftTraceRel_append_trEv hr4
    (ev := .MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)
    ⟨hst_dh.2.2.2.2.2.1, hkc_dh.2, hpq_dh⟩
  have hst'_dh : TRStateDhNorm st' :=
    ⟨hst_dh.1, hst_dh.2.1, hst_dh.2.2.1, hst_dh.2.2.2.1, hkc_dh.1, hst_dh.2.2.2.2.2.1,
     hspqr_dh.1, hst_dh.2.2.2.2.2.2.2⟩
  have hr6 := shiftTraceRel_append_trSt hr5 (ls := ⟨me, st'⟩) hst'_dh
  have hkeys_dh := dhNormalized_trMsgKeys hpq_dh hkc_dh.2
  have hwire_dh : DhNormalized wire :=
    dhNormalized_trWire.mpr ⟨hdhpk_dh,
      dhNormalized_sym.mpr ⟨hkeys_dh.1, hkeys_dh.2.2, dhNormalized_randTerm _ _⟩,
      hspqr_dh.2.2⟩
  have hmac_dh := dhNormalized_computeMac hkeys_dh.2.1 hst_dh.1 hst_dh.2.1 hwire_dh
  have hr7 := shiftTraceRel_append_net hr6 (dhNormalized_concat.mpr ⟨hwire_dh, hmac_dh⟩)
  -- Run shifted messageEncrypt on trN
  set trN1 := trN.append (RndE 32)
  set trN2 := trN1.append (RndE coinsLen)
  set trN3 := trN2.append (NetE (shiftTerm L₀ Δ spqrOut.2.1))
  set trN4 := trN3.append (TREvE (shiftTREvent L₀ Δ (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32))))
  set trN5 := trN4.append (TREvE (shiftTREvent L₀ Δ (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)))
  set trN6 := trN5.append (TRStE me (shiftTRState L₀ Δ st'))
  have hdhpk_sh : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ st.dhs) =
      shiftTerm L₀ Δ (DY.DiffieHellman.dhPk st.dhs) := by
    unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
  have hspqr_sh : DY.Spqr.spqrSend (shiftTRState L₀ Δ st).spqr (shiftTerm L₀ Δ (randTerm tr01.length coinsLen)) =
      (shiftTerm L₀ Δ spqrOut.1, shiftTerm L₀ Δ spqrOut.2.1, shiftTerm L₀ Δ spqrOut.2.2) := by
    dsimp only [shiftTRState, spqrOut]; unfold shiftTerm; exact (mapRandIdx_spqrSend _ _ _).symm
  have hkdf_sh : kdfCk (shiftTRState L₀ Δ st).cks = (shiftTerm L₀ Δ ck', shiftTerm L₀ Δ seed) := by
    dsimp only [shiftTRState, shiftDRState, ck', seed]; unfold shiftTerm; exact (mapRandIdx_kdfCk _ _).symm
  have hmk_sh : trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed) =
      { cipherKey := shiftTerm L₀ Δ keys.cipherKey, macKey := shiftTerm L₀ Δ keys.macKey,
        iv := shiftTerm L₀ Δ keys.iv } := by
    dsimp only [keys]; unfold shiftTerm; exact (mapRandIdx_trMsgKeys _ _ _).symm
  have hwire_sh : trHonestWireMsg (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ st).dhs) st.ns st.pn
      (DY.SymEnc.symEnc (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
        (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
        (shiftTerm L₀ Δ (randTerm tr0.length 32))) (shiftTerm L₀ Δ spqrOut.2.2) =
      shiftTerm L₀ Δ wire := by
    dsimp only [wire, shiftTRState, shiftDRState]
    rw [hmk_sh]; dsimp only
    rw [hdhpk_sh]; unfold shiftTerm
    rw [← mapRandIdx_sym, ← mapRandIdx_trHonestWireMsg]
  have hmac_sh : computeMac (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).macKey
      (shiftTRState L₀ Δ st).myIk (shiftTRState L₀ Δ st).peerIk (shiftTerm L₀ Δ wire) =
      shiftTerm L₀ Δ mac := by
    dsimp only [mac, shiftTRState, shiftDRState]; rw [hmk_sh]; dsimp only
    unfold shiftTerm; exact (mapRandIdx_computeMac _ _ _ _ _).symm
  have hN_run :
      ((messageEncrypt me (shiftIdx L₀ Δ stateIdx) coinsLen (shiftIdx L₀ Δ pqIdx)).run trN).1 = some trN6.length ∧
      ((messageEncrypt me (shiftIdx L₀ Δ stateIdx) coinsLen (shiftIdx L₀ Δ pqIdx)).run trN).2.val =
        trN6.append (NetE (shiftTerm L₀ Δ (DY.Concat.concat wire mac))) := by
    unfold messageEncrypt
    have hgN := run_getLocalState_of (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
    have hgdN := run_guard_of hns trN
    have hrnd1N := run_genRand_eq 32 trN; rw [← shiftTerm_rand_len hr] at hrnd1N
    have hrnd2N := run_genRand_eq coinsLen trN1; rw [← shiftTerm_rand_len hr1] at hrnd2N
    have hsndN := run_sendMessage_eq (shiftTerm L₀ Δ spqrOut.2.1) trN2
    have hrcvN := run_receiveMessage_of (by rw [hr3.net_eq pqIdx, hpq_net]; rfl)
    have he1N := run_logEvent_eq (shiftTREvent L₀ Δ (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32))) trN3
    have he2N := run_logEvent_eq (shiftTREvent L₀ Δ (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx)) trN4
    have hstN := run_storeLocalState_eq me (shiftTRState L₀ Δ st') trN5
    have hsndFN := run_sendMessage_eq (shiftTerm L₀ Δ (DY.Concat.concat wire mac)) trN6
    refine run_bind_pair hgN (run_bind_pair hgdN (run_bind_pair hrnd1N (run_bind_pair hrnd2N ?_)))
    dsimp only; rw [hspqr_sh]; dsimp only
    refine run_bind_pair hsndN (run_bind_pair hrcvN ?_)
    rw [hkdf_sh]; dsimp only
    refine run_bind_pair (by dsimp only [shiftTREvent, shiftTRState, shiftDRState] at he1N ⊢; rw [hdhpk_sh]; exact he1N) ?_
    have hst'_eq : { shiftTRState L₀ Δ st with
        cks := shiftTerm L₀ Δ ck', ns := (shiftTRState L₀ Δ st).ns + 1,
        spqr := shiftTerm L₀ Δ spqrOut.1 } = shiftTRState L₀ Δ st' := rfl
    have hlogStN : ((logMessageKeyAndStore me ((shiftTRState L₀ Δ st).sessionInfo me) .sender
        (shiftTerm L₀ Δ seed) (shiftTerm L₀ Δ pqSalt) (shiftTRState L₀ Δ st).ns
        (shiftTRState L₀ Δ st).rIdx (shiftIdx L₀ Δ stateIdx)
        { shiftTRState L₀ Δ st with
          cks := shiftTerm L₀ Δ ck', ns := (shiftTRState L₀ Δ st).ns + 1,
          spqr := shiftTerm L₀ Δ spqrOut.1 }).run trN4).1 = some trN5.length ∧
      ((logMessageKeyAndStore me ((shiftTRState L₀ Δ st).sessionInfo me) .sender
        (shiftTerm L₀ Δ seed) (shiftTerm L₀ Δ pqSalt) (shiftTRState L₀ Δ st).ns
        (shiftTRState L₀ Δ st).rIdx (shiftIdx L₀ Δ stateIdx)
        { shiftTRState L₀ Δ st with
          cks := shiftTerm L₀ Δ ck', ns := (shiftTRState L₀ Δ st).ns + 1,
          spqr := shiftTerm L₀ Δ spqrOut.1 }).run trN4).2.val = trN6 := by
      unfold logMessageKeyAndStore; rw [hst'_eq, shiftTRState_sessionInfo]
      exact run_seq_pair he2N hstN
    refine run_seq_pair hlogStN ?_
    have hwire_sh' : trHonestWireMsg (DY.DiffieHellman.dhPk (shiftTRState L₀ Δ st).dhs)
        (shiftTRState L₀ Δ st).ns (shiftTRState L₀ Δ st).pn
        (DY.SymEnc.symEnc (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).cipherKey
          (trMsgKeys (shiftTerm L₀ Δ pqSalt) (shiftTerm L₀ Δ seed)).iv
          (shiftTerm L₀ Δ (randTerm tr0.length 32))) (shiftTerm L₀ Δ spqrOut.2.2) =
        shiftTerm L₀ Δ wire := hwire_sh
    rw [hwire_sh', hmac_sh]
    have hcc : DY.Concat.concat (shiftTerm L₀ Δ wire) (shiftTerm L₀ Δ mac) =
        shiftTerm L₀ Δ (DY.Concat.concat wire mac) := by
      unfold shiftTerm; exact (mapRandIdx_concat _ _ _).symm
    rw [hcc]; exact hsndFN
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp0 : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond tr0 =
        (isCurrentSnapshot tr0 stateIdx = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
    have hpN : (shiftStep L₀ Δ (.messageEncrypt me stateIdx coinsLen pqIdx)).PreCond trN =
        (isCurrentSnapshot trN (shiftIdx L₀ Δ stateIdx) = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, shiftIdx L₀ Δ stateIdx, coinsLen, shiftIdx L₀ Δ pqIdx) trN
    rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  · dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
    refine ⟨hloc.1, ?_⟩
    unfold encryptOwnSpqrKeyIdx encryptAbortAfterSpqrIdx at hloc ⊢
    rcases hloc.2 with hown | habort
    · left; rw [hown, shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    · right; rw [habort, shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability]; rw [hN_run.1]; rfl)
  · rw [hnext0_eq, hnextN_eq, htr0_end, hN_run.2]; exact hr7

/-- Step 5: `.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecrypt {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond tr0)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0)
      ((shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next trN) := by
  have hok' : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next trN =
      ((messageDecrypt me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability
      (me, shiftIdx L₀ Δ stateIdx, shiftIdx L₀ Δ msgIdx, shiftIdx L₀ Δ pqIdx, spqrMsgIdx) trN
  unfold messageDecrypt at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3
  rw [hrm_t] at h4 htr2
  obtain ⟨pending, h5, h6, htr3⟩ := run_bind_some h4
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  have hmsg_dh := dhNormalized_parseTrSignalMsg (hr.net_dh msgIdx rawMsg hraw_net) hp_msg
  have ⟨hdecN, hr_dec, hpend_dh, ⟨mk, sIk, rIk, w, hmac_eq⟩⟩ :=
    sim_decryptInMemory hr hst_dh hmsg_dh h5
  set tr0_d := ((decryptInMemory st msg pqIdx spqrMsgIdx).run tr0).2.val
  set trN_d := ((decryptInMemory (shiftTRState L₀ Δ st) (shiftTRSignalMsg L₀ Δ msg) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val
  have ⟨hlr0, hlrN, hr_lr⟩ := sim_pendingLogRatchet hr_dec me hpend_dh
  set tr0_lr := ((pending.logRatchet me).run tr0_d).2.val
  set trN_lr := (((shiftPendingDecrypt L₀ Δ pending).logRatchet me).run trN_d).2.val
  obtain ⟨idx0, hcm0, hcmN, hr_fin⟩ := sim_pendingCommit hr_lr me (some stateIdx) hpend_dh
  have h0_end : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val =
      ((pending.commit me (some stateIdx)).run tr0_lr).2.val := by
    unfold messageDecrypt; rw [htr1, htr2, htr3]
    exact (run_bind_pair ⟨hlr0, rfl⟩ ⟨hcm0, rfl⟩).2
  have hgN := run_getLocalState_of (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
  have hrmN := run_receiveSignalMsg_of (msgIdx := shiftIdx L₀ Δ msgIdx)
    (by rw [hr.net_eq msgIdx, hraw_net]; rfl)
    (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg
  have hN_full :
      ((messageDecrypt me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).1 =
        some (shiftIdx L₀ Δ idx0) ∧
      ((messageDecrypt me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
        (((shiftPendingDecrypt L₀ Δ pending).commit me (some (shiftIdx L₀ Δ stateIdx))).run trN_lr).2.val := by
    unfold messageDecrypt
    exact run_bind_pair hgN (run_bind_pair hrmN (run_bind_pair ⟨hdecN, rfl⟩
      (run_bind_pair ⟨hlrN, rfl⟩ ⟨hcmN, rfl⟩)))
  refine ⟨?_, trivial, ?_, ?_⟩
  · have hp0 : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond tr0 =
        (isCurrentSnapshot tr0 stateIdx = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
    have hpN : (shiftStep L₀ Δ (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).PreCond trN =
        (isCurrentSnapshot trN (shiftIdx L₀ Δ stateIdx) = true) :=
      stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, shiftIdx L₀ Δ stateIdx, shiftIdx L₀ Δ msgIdx, shiftIdx L₀ Δ pqIdx, spqrMsgIdx) trN
    rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability]; rw [hN_full.1]; rfl)
  · rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr_fin

/-- Step 6: `.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecryptSkipped {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hpre : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond tr0)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0)
      ((shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next trN) := by
  have hok' : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next trN =
      ((messageDecryptSkipped me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx) (shiftIdx L₀ Δ skIdx)
        (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, shiftIdx L₀ Δ stateIdx, shiftIdx L₀ Δ msgIdx, shiftIdx L₀ Δ skIdx, shiftIdx L₀ Δ pqIdx, spqrMsgIdx) trN
  unfold messageDecryptSkipped at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3
  rw [hrm_t] at h4 htr2
  obtain ⟨e, h5, h6, htr3⟩ := run_bind_some h4
  have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h6 htr3
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h5
  have hev_at : tr0.getEventAt TREvent skIdx = some e.ev := by
    rw [DY.Trace.getEventAt_eq_1]
    cases hat : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at h5; cases h5
    | some e0 => rw [hat] at h5; injection h5 with h; subst h; rfl
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h6 htr3 hev_at
    obtain ⟨_, h7, h8, htr4⟩ := run_bind_some h6
    obtain ⟨⟨hs_eq, hpk_eq, hn_eq, hfind_some⟩, hgd_t⟩ := run_guard_some h7
    rw [hgd_t] at h8 htr4
    obtain ⟨_, h9, h10, htr5⟩ := run_bind_some h8
    obtain ⟨hnotused, hgt_t⟩ := run_guardTrace_some h9; rw [hgt_t] at h10 htr5
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h10; cases h10
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      rw [hspqr] at h10 htr5; dsimp only at h10 htr5
      obtain ⟨_, h11, h12, htr6⟩ := run_bind_some h10
      have ⟨hsnd1, hsnd2⟩ := run_sendMessage_eq key tr0; rw [hsnd2] at h12 htr6
      set tr01 := tr0.append (NetE key)
      obtain ⟨pqSalt, h13, h14, htr7⟩ := run_bind_some h12
      obtain ⟨hpq_net, hpq_t⟩ := run_receiveMessage_some h13; rw [hpq_t] at h14 htr7
      obtain ⟨pt, h15, h16, htr8⟩ := run_bind_some h14
      have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
      have hmsg_dh := dhNormalized_parseTrSignalMsg (hr.net_dh msgIdx rawMsg hraw_net) hp_msg
      have hev_dh := hr.trEv_dh skIdx _ hev_at
      have hspqr_dh := dhNormalized_spqrRecv hst_dh.2.2.2.2.2.2.1 hmsg_dh.2.2.2.2 hspqr
      have hr1 := shiftTraceRel_append_net hr hspqr_dh.2
      set trN1 := trN.append (NetE (shiftTerm L₀ Δ key))
      have hpq_dh := hr1.net_dh pqIdx pqSalt hpq_net
      have ⟨hv1, hv20, hv2N, hpt_dh, hmac_eq⟩ :=
        sim_verifyMacAndDecrypt (L₀ := L₀) (Δ := Δ) (trN := trN1) hpq_dh hev_dh.2.2 hmsg_dh.2.2.2.1 h15
      rw [hv20] at h16 htr8
      set tr02 := tr01.append (TREvE (.SkippedKeyUsed s skIdx))
      set tr03 := tr02.append (TREvE (.Received me st.peer pk n pt))
      set tr04 := tr03.append (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))
      have htr0_end : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val =
          tr04.append (TRStE me { st with spqr := spqr' }) := by
        unfold messageDecryptSkipped; rw [htr1, htr2, htr3, htr4, hspqr, htr5, htr6, htr7, htr8]
        have ⟨e1, e2⟩ := run_logEvent_eq (TREvent.SkippedKeyUsed s skIdx) tr01
        have ⟨e3, e4⟩ := run_logEvent_eq (TREvent.Received me st.peer pk n pt) tr02
        have ⟨e5, e6⟩ := run_logEvent_eq (TREvent.MessageKey s .receiver seed pqSalt n rIdx stateIdx) tr03
        have ⟨s1, s2⟩ := run_storeLocalState_eq me { st with spqr := spqr' } tr04
        exact (run_seq_pair ⟨e1, e2⟩ (run_seq_pair ⟨e3, e4⟩ (run_seq_pair ⟨e5, e6⟩ ⟨s1, s2⟩))).2
      have hr2 := shiftTraceRel_append_trEv hr1 (ev := .SkippedKeyUsed s skIdx) hev_dh.1
      have hr3 := shiftTraceRel_append_trEv hr2 (ev := .Received me st.peer pk n pt) ⟨hev_dh.2.1, hpt_dh⟩
      have hr4 := shiftTraceRel_append_trEv hr3
        (ev := .MessageKey s .receiver seed pqSalt n rIdx stateIdx) ⟨hev_dh.1, hev_dh.2.2, hpq_dh⟩
      have hst'_dh : TRStateDhNorm { st with spqr := spqr' } :=
        ⟨hst_dh.1, hst_dh.2.1, hst_dh.2.2.1, hst_dh.2.2.2.1, hst_dh.2.2.2.2.1, hst_dh.2.2.2.2.2.1,
         hspqr_dh.1, hst_dh.2.2.2.2.2.2.2⟩
      have hr5 := shiftTraceRel_append_trSt hr4 (ls := ⟨me, { st with spqr := spqr' }⟩) hst'_dh
      set trN2 := trN1.append (TREvE (shiftTREvent L₀ Δ (.SkippedKeyUsed s skIdx)))
      set trN3 := trN2.append (TREvE (shiftTREvent L₀ Δ (.Received me st.peer pk n pt)))
      set trN4 := trN3.append (TREvE (shiftTREvent L₀ Δ (.MessageKey s .receiver seed pqSalt n rIdx stateIdx)))
      have hgN := run_getLocalState_of (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
      have hrmN := run_receiveSignalMsg_of (msgIdx := shiftIdx L₀ Δ msgIdx)
        (by rw [hr.net_eq msgIdx, hraw_net]; rfl)
        (shiftTerm_parseTrSignalMsg_of_computeMac L₀ Δ hp_msg hmac_eq) hver_msg
      have hatN : (trN.at? (shiftIdx L₀ Δ skIdx) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
          some ⟨shiftTREvent L₀ Δ (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ := by
        have h := hr.trEv_eq skIdx
        rw [hev_at, Option.map_some, DY.Trace.getEventAt_eq_1] at h
        cases hN' : (trN.at? (shiftIdx L₀ Δ skIdx) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
        | none => rw [hN'] at h; cases h
        | some eN => rw [hN'] at h; dsimp only at h; injection h with heq; cases eN; dsimp only at heq; subst heq; rfl
      have hgeN : ((DY.getEntry (shiftIdx L₀ Δ skIdx) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).1 =
            some ⟨shiftTREvent L₀ Δ (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ ∧
          ((DY.getEntry (shiftIdx L₀ Δ skIdx) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
        simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hatN]
      have hguardN : shiftSessionInfo L₀ Δ s = (shiftTRState L₀ Δ st).sessionInfo me ∧
          shiftTerm L₀ Δ pk = (shiftTRSignalMsg L₀ Δ msg).ratchetKey ∧ n = (shiftTRSignalMsg L₀ Δ msg).counter ∧
          (findRecvChain (shiftTRState L₀ Δ st).toDRState.recv (shiftTerm L₀ Δ pk)).isSome = true := by
        refine ⟨by rw [shiftTRState_sessionInfo, hs_eq], by dsimp only [shiftTRSignalMsg]; rw [hpk_eq], hn_eq, ?_⟩
        change (findRecvChain (st.toDRState.recv.map (shiftRecvChain L₀ Δ)) (shiftTerm L₀ Δ pk)).isSome = true
        rw [← shiftTerm_findRecvChain L₀ Δ (fun c hc => (hst_dh.2.2.2.2.2.2.2 c hc).1) hev_dh.2.1]
        cases hf : findRecvChain st.toDRState.recv pk with
        | none => rw [hf] at hfind_some; cases hfind_some
        | some _ => rfl
      have hnotusedN : (!skippedKeyUsedB trN (shiftIdx L₀ Δ skIdx)) = true := by
        rw [shiftTraceRel_skippedKeyUsedB hr skIdx]; exact hnotused
      have hspqrN : DY.Spqr.spqrRecv (shiftTRState L₀ Δ st).spqr (shiftTRSignalMsg L₀ Δ msg).pqRatchet spqrMsgIdx =
          some (shiftTerm L₀ Δ spqr', shiftTerm L₀ Δ key) := by
        dsimp only [shiftTRState, shiftTRSignalMsg]
        have h := mapRandIdx_spqrRecv (shiftIdx L₀ Δ) st.spqr msg.pqRatchet spqrMsgIdx
        unfold shiftTerm; rw [← h, hspqr]; rfl
      have hsndN := run_sendMessage_eq (shiftTerm L₀ Δ key) trN
      have hrcvN := run_receiveMessage_of (by rw [hr1.net_eq pqIdx, hpq_net]; rfl)
      have he1N := run_logEvent_eq (shiftTREvent L₀ Δ (.SkippedKeyUsed s skIdx)) trN1
      have he2N := run_logEvent_eq (shiftTREvent L₀ Δ (.Received me st.peer pk n pt)) trN2
      have he3N := run_logEvent_eq (shiftTREvent L₀ Δ (.MessageKey s .receiver seed pqSalt n rIdx stateIdx)) trN3
      have hstN := run_storeLocalState_eq me (shiftTRState L₀ Δ { st with spqr := spqr' }) trN4
      have hN_full :
          ((messageDecryptSkipped me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx)
              (shiftIdx L₀ Δ skIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).1 = some trN4.length ∧
          ((messageDecryptSkipped me (shiftIdx L₀ Δ stateIdx) (shiftIdx L₀ Δ msgIdx)
              (shiftIdx L₀ Δ skIdx) (shiftIdx L₀ Δ pqIdx) spqrMsgIdx).run trN).2.val =
            trN4.append (TRStE me (shiftTRState L₀ Δ { st with spqr := spqr' })) := by
        unfold messageDecryptSkipped
        refine run_bind_pair hgN (run_bind_pair hrmN (run_bind_pair hgeN ?_))
        dsimp only [shiftTREvent]
        refine run_bind_pair (run_guard_of hguardN trN) ?_
        refine run_bind_pair (run_guardTrace_of hnotusedN) ?_
        rw [hspqrN]; dsimp only
        refine run_bind_pair hsndN (run_bind_pair hrcvN (run_bind_pair ⟨hv1, hv2N⟩ ?_))
        exact run_bind_pair he1N (run_bind_pair he2N (run_bind_pair he3N hstN))
      refine ⟨?_, trivial, ?_, ?_⟩
      · have hp0 : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond tr0 =
            (isCurrentSnapshot tr0 stateIdx = true) :=
          stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
            (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
        have hpN : (shiftStep L₀ Δ (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).PreCond trN =
            (isCurrentSnapshot trN (shiftIdx L₀ Δ stateIdx) = true) :=
          stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
            (me, shiftIdx L₀ Δ stateIdx, shiftIdx L₀ Δ msgIdx, shiftIdx L₀ Δ skIdx, shiftIdx L₀ Δ pqIdx, spqrMsgIdx) trN
        rw [hp0] at hpre; rw [hpN, shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hpre
      · dsimp only [Step.ok, Step.toInput, shiftStep]
        exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ trN).trans
          (by dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability]; rw [hN_full.1]; rfl)
      · rw [hnext0_eq, hnextN_eq, htr0_end, hN_full.2]; exact hr5
  | _ => rw [hev, DY.Traceful.run_failure] at h6; cases h6

/-- Step 7: `.exposeKey me stateIdx k`. -/
theorem sim_exposeKey {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx : Nat} {k : KeyComponent}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hloc : (Step.exposeKey me stateIdx k).LocalOk tr0)
    (hok : (Step.exposeKey me stateIdx k).ok tr0 = true) :
    (shiftStep L₀ Δ (.exposeKey me stateIdx k)).PreCond trN ∧
    (shiftStep L₀ Δ (.exposeKey me stateIdx k)).LocalOk trN ∧
    (shiftStep L₀ Δ (.exposeKey me stateIdx k)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.exposeKey me stateIdx k).next tr0)
      ((shiftStep L₀ Δ (.exposeKey me stateIdx k)).next trN) := by
  have hok' : ((exposeKey me stateIdx k).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0] at hok
    exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.exposeKey me stateIdx k).next tr0 = ((exposeKey me stateIdx k).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.exposeKey me stateIdx k)).next trN =
      ((exposeKey me (shiftIdx L₀ Δ stateIdx) (shiftKeyComponent L₀ Δ k)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability
      (me, shiftIdx L₀ Δ stateIdx, shiftKeyComponent L₀ Δ k) trN
  unfold exposeKey at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  have hgN := run_getLocalState_of (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
  have hpreN : (shiftStep L₀ Δ (.exposeKey me stateIdx k)).PreCond trN := by
    dsimp only [Step.PreCond, Step.toInput, shiftStep]
    exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN).mpr trivial
  have hlocN : (shiftStep L₀ Δ (.exposeKey me stateIdx k)).LocalOk trN := by
    dsimp only [Step.LocalOk, shiftStep] at hloc ⊢
    rw [shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hloc
  have hdoPair : ∀ (ev : TREvent) (val : DY.Bytes), TREventDhNorm ev → DhNormalized val →
      ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run tr0).2.val =
        (tr0.append (TREvE ev)).append (NetE val) ∧
      ((do DY.ProtocolEvent.logEvent (shiftTREvent L₀ Δ ev); DY.Network.sendMessage (shiftTerm L₀ Δ val)).run trN).1 =
        some (trN.append (TREvE (shiftTREvent L₀ Δ ev))).length ∧
      ((do DY.ProtocolEvent.logEvent (shiftTREvent L₀ Δ ev); DY.Network.sendMessage (shiftTerm L₀ Δ val)).run trN).2.val =
        (trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val)) ∧
      ShiftTraceRel L₀ Δ ((tr0.append (TREvE ev)).append (NetE val))
        ((trN.append (TREvE (shiftTREvent L₀ Δ ev))).append (NetE (shiftTerm L₀ Δ val))) := by
    intro ev val hevd hvd
    have h0 := run_seq_pair (run_logEvent_eq ev tr0) (run_sendMessage_eq val _)
    have hN := run_seq_pair (run_logEvent_eq (shiftTREvent L₀ Δ ev) trN) (run_sendMessage_eq (shiftTerm L₀ Δ val) _)
    exact ⟨h0.2, hN.1, hN.2, shiftTraceRel_append_net (shiftTraceRel_append_trEv hr hevd) hvd⟩
  cases k with
  | rk =>
    obtain ⟨h02, hN1, hN2, hr2⟩ := hdoPair (.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk
      ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.1⟩ hst_dh.2.2.1
    have h0_end : ((exposeKey me stateIdx .rk).run tr0).2.val =
        (tr0.append (TREvE (.ExposedRK (st.sessionInfo me) st.rk st.rIdx))).append (NetE st.rk) := by
      unfold exposeKey; rw [htr1]; exact h02
    have hN_full : ((exposeKey me (shiftIdx L₀ Δ stateIdx) .rk).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedRK (st.sessionInfo me) st.rk st.rIdx)))).length ∧
        ((exposeKey me (shiftIdx L₀ Δ stateIdx) .rk).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedRK (st.sessionInfo me) st.rk st.rIdx)))).append
            (NetE (shiftTerm L₀ Δ st.rk)) := by
      unfold exposeKey
      exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact ⟨hN1, hN2⟩)
    refine ⟨hpreN, hlocN, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep, shiftKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; rw [hN_full.1]; rfl)
    · rw [hnext0_eq, hnextN_eq, h0_end]; dsimp only [shiftKeyComponent]; rw [hN_full.2]; exact hr2
  | dhs =>
    obtain ⟨h02, hN1, hN2, hr2⟩ := hdoPair (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs
      ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.1⟩ hst_dh.2.2.2.1
    have h0_end : ((exposeKey me stateIdx .dhs).run tr0).2.val =
        (tr0.append (TREvE (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx))).append (NetE st.dhs) := by
      unfold exposeKey; rw [htr1]; exact h02
    have hN_full : ((exposeKey me (shiftIdx L₀ Δ stateIdx) .dhs).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)))).length ∧
        ((exposeKey me (shiftIdx L₀ Δ stateIdx) .dhs).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)))).append
            (NetE (shiftTerm L₀ Δ st.dhs)) := by
      unfold exposeKey
      exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact ⟨hN1, hN2⟩)
    refine ⟨hpreN, hlocN, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep, shiftKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; rw [hN_full.1]; rfl)
    · rw [hnext0_eq, hnextN_eq, h0_end]; dsimp only [shiftKeyComponent]; rw [hN_full.2]; exact hr2
  | cks =>
    obtain ⟨h02, hN1, hN2, hr2⟩ := hdoPair (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks
      ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.2.1⟩ hst_dh.2.2.2.2.1
    have h0_end : ((exposeKey me stateIdx .cks).run tr0).2.val =
        (tr0.append (TREvE (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx))).append (NetE st.cks) := by
      unfold exposeKey; rw [htr1]; exact h02
    have hN_full : ((exposeKey me (shiftIdx L₀ Δ stateIdx) .cks).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx)))).length ∧
        ((exposeKey me (shiftIdx L₀ Δ stateIdx) .cks).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx)))).append
            (NetE (shiftTerm L₀ Δ st.cks)) := by
      unfold exposeKey
      exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact ⟨hN1, hN2⟩)
    refine ⟨hpreN, hlocN, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep, shiftKeyComponent]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; rw [hN_full.1]; rfl)
    · rw [hnext0_eq, hnextN_eq, h0_end]; dsimp only [shiftKeyComponent]; rw [hN_full.2]; exact hr2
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
      have hc_dh := hst_dh.2.2.2.2.2.2.2 c hc_mem
      have hfindN : findRecvChain (shiftTRState L₀ Δ st).recv (shiftTerm L₀ Δ pk) = some (shiftRecvChain L₀ Δ c) := by
        change findRecvChain (st.recv.map (shiftRecvChain L₀ Δ)) (shiftTerm L₀ Δ pk) = _
        rw [← shiftTerm_findRecvChain L₀ Δ (fun c' hc' => (hst_dh.2.2.2.2.2.2.2 c' hc').1) (hpk_eq ▸ hc_dh.1), hf]; rfl
      obtain ⟨h02, hN1, hN2, hr2⟩ := hdoPair (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey
        ⟨hst_dh.2.2.2.2.2.1, hc_dh.2⟩ hc_dh.2
      have h0_end : ((exposeKey me stateIdx (.ckr pk)).run tr0).2.val =
          (tr0.append (TREvE (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx))).append (NetE c.chainKey) := by
        unfold exposeKey; rw [htr1]; exact h02
      have hN_full :
          ((exposeKey me (shiftIdx L₀ Δ stateIdx) (.ckr (shiftTerm L₀ Δ pk))).run trN).1 =
            some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx)))).length ∧
          ((exposeKey me (shiftIdx L₀ Δ stateIdx) (.ckr (shiftTerm L₀ Δ pk))).run trN).2.val =
            (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx)))).append
              (NetE (shiftTerm L₀ Δ c.chainKey)) := by
        unfold exposeKey
        exact run_bind_pair hgN (by dsimp only; rw [hfindN]; dsimp only [shiftRecvChain, shiftTREvent] at hN1 hN2 ⊢; rw [shiftTRState_sessionInfo]; exact ⟨hN1, hN2⟩)
      refine ⟨hpreN, hlocN, ?_, ?_⟩
      · dsimp only [Step.ok, Step.toInput, shiftStep, shiftKeyComponent]
        exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability _ trN).trans
          (by dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; rw [hN_full.1]; rfl)
      · rw [hnext0_eq, hnextN_eq, h0_end]; dsimp only [shiftKeyComponent]; rw [hN_full.2]; exact hr2

/-- Step 8: `.exposeSpqr me stateIdx`. -/
theorem sim_exposeSpqr {L₀ Δ : Nat} {tr0 trN : ExecTrace}
    {me : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hloc : (Step.exposeSpqr me stateIdx).LocalOk tr0)
    (hok : (Step.exposeSpqr me stateIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.exposeSpqr me stateIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.exposeSpqr me stateIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.exposeSpqr me stateIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.exposeSpqr me stateIdx).next tr0)
      ((shiftStep L₀ Δ (.exposeSpqr me stateIdx)).next trN) := by
  have hok' : ((exposeSpqr me stateIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0] at hok; exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.exposeSpqr me stateIdx).next tr0 = ((exposeSpqr me stateIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0
  have hnextN_eq : (shiftStep L₀ Δ (.exposeSpqr me stateIdx)).next trN =
      ((exposeSpqr me (shiftIdx L₀ Δ stateIdx)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, shiftIdx L₀ Δ stateIdx) trN
  unfold exposeSpqr at hrun
  obtain ⟨st, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hst_at, hst_t⟩ := run_getLocalState_some h1; rw [hst_t] at h2 htr1
  have hst_dh := hr.trSt_dh stateIdx ⟨me, st⟩ hst_at
  have h0_end : ((exposeSpqr me stateIdx).run tr0).2.val =
      (tr0.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))).append (NetE st.spqr) := by
    unfold exposeSpqr; rw [htr1]
    exact (run_seq_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq st.spqr _)).2
  have hgN := run_getLocalState_of (by rw [hr.trSt_eq stateIdx, hst_at]; rfl)
  have hN_inner := run_seq_pair
    (run_logEvent_eq (shiftTREvent L₀ Δ (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)) trN)
    (run_sendMessage_eq (shiftTerm L₀ Δ st.spqr) _)
  have hN_full : ((exposeSpqr me (shiftIdx L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).length ∧
      ((exposeSpqr me (shiftIdx L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).append
          (NetE (shiftTerm L₀ Δ st.spqr)) := by
    unfold exposeSpqr
    exact run_bind_pair hgN (by rw [shiftTRState_sessionInfo]; exact hN_inner)
  have hr2 := shiftTraceRel_append_net
    (shiftTraceRel_append_trEv hr (ev := .ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)
      ⟨hst_dh.2.2.2.2.2.1, hst_dh.2.2.2.2.2.2.1⟩) hst_dh.2.2.2.2.2.2.1
  refine ⟨by
      dsimp only [Step.PreCond, Step.toInput, shiftStep]
      exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability _ trN).mpr trivial,
    by dsimp only [Step.LocalOk, shiftStep] at hloc ⊢; rw [shiftTraceRel_isCurrentSnapshot hr stateIdx]; exact hloc,
    ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability]; rw [hN_full.1]; rfl)
  · rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr2

/-- Step 9: `.exposeSkipped skIdx`. -/
theorem sim_exposeSkipped {L₀ Δ : Nat} {tr0 trN : ExecTrace} {skIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hloc : (Step.exposeSkipped skIdx).LocalOk tr0)
    (hok : (Step.exposeSkipped skIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.exposeSkipped skIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.exposeSkipped skIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.exposeSkipped skIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.exposeSkipped skIdx).next tr0)
      ((shiftStep L₀ Δ (.exposeSkipped skIdx)).next trN) := by
  have hok' : ((exposeSkipped skIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0] at hok; exact hok
  obtain ⟨retIdx, hrun⟩ := Option.isSome_iff_exists.mp hok'
  have hnext0_eq : (Step.exposeSkipped skIdx).next tr0 = ((exposeSkipped skIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0
  have hnextN_eq : (shiftStep L₀ Δ (.exposeSkipped skIdx)).next trN =
      ((exposeSkipped (shiftIdx L₀ Δ skIdx)).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability (shiftIdx L₀ Δ skIdx) trN
  unfold exposeSkipped at hrun
  obtain ⟨e, h1, h2, htr1⟩ := run_bind_some hrun
  have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h2 htr1
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h1
  have hev_at : tr0.getEventAt TREvent skIdx = some e.ev := by
    rw [DY.Trace.getEventAt_eq_1]
    cases hat : (tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => rw [hat] at h1; cases h1
    | some e0 => rw [hat] at h1; injection h1 with h; subst h; rfl
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h2 htr1 hev_at
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
    obtain ⟨hnotused, hg_t⟩ := run_guardTrace_some h3; rw [hg_t] at h4 htr2
    have hev_dh := hr.trEv_dh skIdx _ hev_at
    have h0_end : ((exposeSkipped skIdx).run tr0).2.val =
        (tr0.append (TREvE (.ExposedMK s seed n rIdx))).append (NetE seed) := by
      unfold exposeSkipped; rw [htr1, htr2]
      exact (run_bind_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq seed _)).2
    have hatN : (trN.at? (shiftIdx L₀ Δ skIdx) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨shiftTREvent L₀ Δ (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ := by
      have h := hr.trEv_eq skIdx; rw [hev_at, Option.map_some, DY.Trace.getEventAt_eq_1] at h
      cases hN' : (trN.at? (shiftIdx L₀ Δ skIdx) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
      | none => rw [hN'] at h; cases h
      | some eN => rw [hN'] at h; dsimp only at h; injection h with heq; cases eN; dsimp only at heq; subst heq; rfl
    have hgeN : ((DY.getEntry (shiftIdx L₀ Δ skIdx) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).1 =
          some ⟨shiftTREvent L₀ Δ (.SkippedKeyStored s pk n seed rIdx srcIdx)⟩ ∧
        ((DY.getEntry (shiftIdx L₀ Δ skIdx) : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hatN]
    have hnotusedN : (!receiverKeyUsedB trN (shiftSessionInfo L₀ Δ s) (shiftTerm L₀ Δ seed) n rIdx) = true := by
      rw [shiftTraceRel_receiverKeyUsedB hr hev_dh.1 hev_dh.2.2 n rIdx]; exact hnotused
    have hN_full :
        ((exposeSkipped (shiftIdx L₀ Δ skIdx)).run trN).1 =
          some (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedMK s seed n rIdx)))).length ∧
        ((exposeSkipped (shiftIdx L₀ Δ skIdx)).run trN).2.val =
          (trN.append (TREvE (shiftTREvent L₀ Δ (.ExposedMK s seed n rIdx)))).append (NetE (shiftTerm L₀ Δ seed)) := by
      unfold exposeSkipped
      refine run_bind_pair hgeN ?_
      dsimp only [shiftTREvent]
      exact run_bind_pair (run_guardTrace_of hnotusedN)
        (run_bind_pair (run_logEvent_eq _ trN) (run_sendMessage_eq (shiftTerm L₀ Δ seed) _))
    have hr2 := shiftTraceRel_append_net
      (shiftTraceRel_append_trEv hr (ev := .ExposedMK s seed n rIdx) ⟨hev_dh.1, hev_dh.2.2⟩) hev_dh.2.2
    refine ⟨by
        dsimp only [Step.PreCond, Step.toInput, shiftStep]
        exact (stepIn_preCond_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability _ trN).mpr trivial,
      by dsimp only [Step.LocalOk, shiftStep] at hloc ⊢; rw [shiftTraceRel_isSkippedChainCurrent hr skIdx]; exact hloc,
      ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep]
      exact (stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]; rw [hN_full.1]; rfl)
    · rw [hnext0_eq, hnextN_eq, h0_end, hN_full.2]; exact hr2
  | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

/-- Steps 10–13: `.compromiseIK`, `.compromiseSPK`, `.compromisePQSPK`, `.compromiseOPK`. -/
theorem sim_compromiseIK {L₀ Δ : Nat} {tr0 trN : ExecTrace} {p : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.compromiseIK p stateIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.compromiseIK p stateIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.compromiseIK p stateIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.compromiseIK p stateIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.compromiseIK p stateIdx).next tr0)
      ((shiftStep L₀ Δ (.compromiseIK p stateIdx)).next trN) := by
  have hok' : ((compromiseIK p stateIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, stateIdx) tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold compromiseIK at hrun
  obtain ⟨ik, h1, _, htr1⟩ := run_bind_some hrun
  obtain ⟨hSt, hSt_t⟩ := run_getKey_some h1; rw [hSt_t] at htr1
  have hik_dh := hr.pqSt_dh stateIdx _ hSt
  have h0_end : (Step.compromiseIK p stateIdx).next tr0 =
      (tr0.append (EvE (.CompromisedIK p (DY.DiffieHellman.dhPk ik)))).append (NetE ik) := by
    have hn : (Step.compromiseIK p stateIdx).next tr0 = ((compromiseIK p stateIdx).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, stateIdx) tr0
    rw [hn]; dsimp only [compromiseIK]; rw [htr1]
    exact (run_seq_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq ik _)).2
  have hkN := run_getKey_of (p := p) (i := shiftIdx L₀ Δ stateIdx) (k := .identity)
    (sk := shiftTerm L₀ Δ ik) (by rw [hr.pqSt_eq stateIdx, hSt]; rfl)
  have hdh_sh : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ik) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk ik) := by
    unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
  have hN_full : ((compromiseIK p (shiftIdx L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (EvE (.CompromisedIK p (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ik))))).length ∧
      ((compromiseIK p (shiftIdx L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (EvE (.CompromisedIK p (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ik))))).append
          (NetE (shiftTerm L₀ Δ ik)) := by
    unfold compromiseIK
    exact run_bind_pair hkN (run_seq_pair
      (run_logEvent_eq (PQXDHEvent.CompromisedIK p (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ ik))) trN)
      (run_sendMessage_eq (shiftTerm L₀ Δ ik) _))
  have hr2 := shiftTraceRel_append_net
    (shiftTraceRel_append_pqEv hr (ev := .CompromisedIK p (DY.DiffieHellman.dhPk ik)) (dhNormalized_dhPk.mpr hik_dh))
    hik_dh
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.compromiseIK.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.compromiseIK.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability]; rw [hN_full.1]; rfl)
  · have hnN : (shiftStep L₀ Δ (.compromiseIK p stateIdx)).next trN = ((compromiseIK p (shiftIdx L₀ Δ stateIdx)).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, shiftIdx L₀ Δ stateIdx) trN
    rw [h0_end, hnN, hN_full.2, hdh_sh]; exact hr2

theorem sim_compromiseSPK {L₀ Δ : Nat} {tr0 trN : ExecTrace} {b : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.compromiseSPK b stateIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.compromiseSPK b stateIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.compromiseSPK b stateIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.compromiseSPK b stateIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.compromiseSPK b stateIdx).next tr0)
      ((shiftStep L₀ Δ (.compromiseSPK b stateIdx)).next trN) := by
  have hok' : ((compromiseSPK b stateIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stateIdx) tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold compromiseSPK at hrun
  obtain ⟨spk, h1, _, htr1⟩ := run_bind_some hrun
  obtain ⟨hSt, hSt_t⟩ := run_getKey_some h1; rw [hSt_t] at htr1
  have hspk_dh := hr.pqSt_dh stateIdx _ hSt
  have h0_end : (Step.compromiseSPK b stateIdx).next tr0 =
      (tr0.append (EvE (.CompromisedSPK b (DY.DiffieHellman.dhPk spk)))).append (NetE spk) := by
    have hn : (Step.compromiseSPK b stateIdx).next tr0 = ((compromiseSPK b stateIdx).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stateIdx) tr0
    rw [hn]; dsimp only [compromiseSPK]; rw [htr1]
    exact (run_seq_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq spk _)).2
  have hkN := run_getKey_of (p := b) (i := shiftIdx L₀ Δ stateIdx) (k := .signedPrekey)
    (sk := shiftTerm L₀ Δ spk) (by rw [hr.pqSt_eq stateIdx, hSt]; rfl)
  have hdh_sh : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spk) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk spk) := by
    unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
  have hN_full : ((compromiseSPK b (shiftIdx L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (EvE (.CompromisedSPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spk))))).length ∧
      ((compromiseSPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (EvE (.CompromisedSPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spk))))).append
          (NetE (shiftTerm L₀ Δ spk)) := by
    unfold compromiseSPK
    exact run_bind_pair hkN (run_seq_pair
      (run_logEvent_eq (PQXDHEvent.CompromisedSPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ spk))) trN)
      (run_sendMessage_eq (shiftTerm L₀ Δ spk) _))
  have hr2 := shiftTraceRel_append_net
    (shiftTraceRel_append_pqEv hr (ev := .CompromisedSPK b (DY.DiffieHellman.dhPk spk)) (dhNormalized_dhPk.mpr hspk_dh))
    hspk_dh
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.compromiseSPK.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.compromiseSPK.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability]; rw [hN_full.1]; rfl)
  · have hnN : (shiftStep L₀ Δ (.compromiseSPK b stateIdx)).next trN = ((compromiseSPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, shiftIdx L₀ Δ stateIdx) trN
    rw [h0_end, hnN, hN_full.2, hdh_sh]; exact hr2

theorem sim_compromisePQSPK {L₀ Δ : Nat} {tr0 trN : ExecTrace} {b : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.compromisePQSPK b stateIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.compromisePQSPK b stateIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.compromisePQSPK b stateIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.compromisePQSPK b stateIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.compromisePQSPK b stateIdx).next tr0)
      ((shiftStep L₀ Δ (.compromisePQSPK b stateIdx)).next trN) := by
  have hok' : ((compromisePQSPK b stateIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stateIdx) tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold compromisePQSPK at hrun
  obtain ⟨pqsk, h1, _, htr1⟩ := run_bind_some hrun
  obtain ⟨hSt, hSt_t⟩ := run_getKey_some h1; rw [hSt_t] at htr1
  have hpq_dh := hr.pqSt_dh stateIdx _ hSt
  have h0_end : (Step.compromisePQSPK b stateIdx).next tr0 =
      (tr0.append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk pqsk)))).append (NetE pqsk) := by
    have hn : (Step.compromisePQSPK b stateIdx).next tr0 = ((compromisePQSPK b stateIdx).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stateIdx) tr0
    rw [hn]; dsimp only [compromisePQSPK]; rw [htr1]
    exact (run_seq_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq pqsk _)).2
  have hkN := run_getKey_of (p := b) (i := shiftIdx L₀ Δ stateIdx) (k := .pqPrekey)
    (sk := shiftTerm L₀ Δ pqsk) (by rw [hr.pqSt_eq stateIdx, hSt]; rfl)
  have hkem_sh : DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk) = shiftTerm L₀ Δ (DY.PQKem.kemPk pqsk) := by
    unfold shiftTerm; exact (mapRandIdx_kemPk _ _).symm
  have hN_full : ((compromisePQSPK b (shiftIdx L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk))))).length ∧
      ((compromisePQSPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk))))).append
          (NetE (shiftTerm L₀ Δ pqsk)) := by
    unfold compromisePQSPK
    exact run_bind_pair hkN (run_seq_pair
      (run_logEvent_eq (PQXDHEvent.CompromisedPQSPK b (DY.PQKem.kemPk (shiftTerm L₀ Δ pqsk))) trN)
      (run_sendMessage_eq (shiftTerm L₀ Δ pqsk) _))
  have hr2 := shiftTraceRel_append_net
    (shiftTraceRel_append_pqEv hr (ev := .CompromisedPQSPK b (DY.PQKem.kemPk pqsk)) (dhNormalized_kemPk.mpr hpq_dh))
    hpq_dh
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability]; rw [hN_full.1]; rfl)
  · have hnN : (shiftStep L₀ Δ (.compromisePQSPK b stateIdx)).next trN = ((compromisePQSPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, shiftIdx L₀ Δ stateIdx) trN
    rw [h0_end, hnN, hN_full.2, hkem_sh]; exact hr2

theorem sim_compromiseOPK {L₀ Δ : Nat} {tr0 trN : ExecTrace} {b : Participant} {stateIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.compromiseOPK b stateIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.compromiseOPK b stateIdx)).PreCond trN ∧
    (shiftStep L₀ Δ (.compromiseOPK b stateIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.compromiseOPK b stateIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.compromiseOPK b stateIdx).next tr0)
      ((shiftStep L₀ Δ (.compromiseOPK b stateIdx)).next trN) := by
  have hok' : ((compromiseOPK b stateIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stateIdx) tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold compromiseOPK at hrun
  obtain ⟨opk, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hSt, hSt_t⟩ := run_getKey_some h1; rw [hSt_t] at h2 htr1
  obtain ⟨_, h3, _, htr2⟩ := run_bind_some h2
  obtain ⟨hnotused, hgt_t⟩ := run_pqGuardTrace_some h3; rw [hgt_t] at htr2
  have hopk_dh := hr.pqSt_dh stateIdx _ hSt
  have h0_end : (Step.compromiseOPK b stateIdx).next tr0 =
      (tr0.append (EvE (.CompromisedOPK b (DY.DiffieHellman.dhPk opk)))).append (NetE opk) := by
    have hn : (Step.compromiseOPK b stateIdx).next tr0 = ((compromiseOPK b stateIdx).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stateIdx) tr0
    rw [hn]; dsimp only [compromiseOPK]; rw [htr1, htr2]
    exact (run_seq_pair (run_logEvent_eq _ tr0) (run_sendMessage_eq opk _)).2
  have hkN := run_getKey_of (p := b) (i := shiftIdx L₀ Δ stateIdx) (k := .oneTimePrekey)
    (sk := shiftTerm L₀ Δ opk) (by rw [hr.pqSt_eq stateIdx, hSt]; rfl)
  have hdh_sh : DY.DiffieHellman.dhPk (shiftTerm L₀ Δ opk) = shiftTerm L₀ Δ (DY.DiffieHellman.dhPk opk) := by
    unfold shiftTerm; exact (mapRandIdx_dhPk _ _).symm
  have hnotusedN : (!DY.Libsignal.PQXDH.opkUsedB trN b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ opk))) = true := by
    rw [hdh_sh, shiftTraceRel_opkUsedB hr b (dhNormalized_dhPk.mpr hopk_dh)]; exact hnotused
  have hN_full : ((compromiseOPK b (shiftIdx L₀ Δ stateIdx)).run trN).1 =
        some (trN.append (EvE (.CompromisedOPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ opk))))).length ∧
      ((compromiseOPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val =
        (trN.append (EvE (.CompromisedOPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ opk))))).append
          (NetE (shiftTerm L₀ Δ opk)) := by
    unfold compromiseOPK
    exact run_bind_pair hkN (run_seq_pair (run_pqGuardTrace_of hnotusedN) (run_seq_pair
      (run_logEvent_eq (PQXDHEvent.CompromisedOPK b (DY.DiffieHellman.dhPk (shiftTerm L₀ Δ opk))) trN)
      (run_sendMessage_eq (shiftTerm L₀ Δ opk) _)))
  have hr2 := shiftTraceRel_append_net
    (shiftTraceRel_append_pqEv hr (ev := .CompromisedOPK b (DY.DiffieHellman.dhPk opk)) (dhNormalized_dhPk.mpr hopk_dh))
    hopk_dh
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.compromiseOPK.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.compromiseOPK.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability]; rw [hN_full.1]; rfl)
  · have hnN : (shiftStep L₀ Δ (.compromiseOPK b stateIdx)).next trN = ((compromiseOPK b (shiftIdx L₀ Δ stateIdx)).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, shiftIdx L₀ Δ stateIdx) trN
    rw [h0_end, hnN, hN_full.2, hdh_sh]; exact hr2

/-- Steps 14–17: `.breakDH`, `.breakKEM`, `.invertDH`, `.invertKEM`. -/
theorem sim_breakDH {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    (shiftStep L₀ Δ .breakDH).PreCond trN ∧ (shiftStep L₀ Δ .breakDH).LocalOk trN ∧
    (shiftStep L₀ Δ .breakDH).ok trN = true ∧
    ShiftTraceRel L₀ Δ (Step.breakDH.next tr0) ((shiftStep L₀ Δ .breakDH).next trN) := by
  have h0 := run_logEvent_eq PQXDHEvent.BrokenDH tr0
  have hN := run_logEvent_eq PQXDHEvent.BrokenDH trN
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.breakDH.reachability () trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakDH.reachability () trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, breakDH]; rw [hN.1]; rfl)
  · have hn0 : Step.breakDH.next tr0 = ((breakDH).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0
    have hnN : (shiftStep L₀ Δ .breakDH).next trN = ((breakDH).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () trN
    rw [hn0, hnN]; dsimp only [breakDH]; rw [h0.2, hN.2]
    exact shiftTraceRel_append_pqEv hr (ev := .BrokenDH) trivial

theorem sim_breakKEM {L₀ Δ : Nat} {tr0 trN : ExecTrace} (hr : ShiftTraceRel L₀ Δ tr0 trN) :
    (shiftStep L₀ Δ .breakKEM).PreCond trN ∧ (shiftStep L₀ Δ .breakKEM).LocalOk trN ∧
    (shiftStep L₀ Δ .breakKEM).ok trN = true ∧
    ShiftTraceRel L₀ Δ (Step.breakKEM.next tr0) ((shiftStep L₀ Δ .breakKEM).next trN) := by
  have h0 := run_logEvent_eq PQXDHEvent.BrokenKEM tr0
  have hN := run_logEvent_eq PQXDHEvent.BrokenKEM trN
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.breakKEM.reachability () trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakKEM.reachability () trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, breakKEM]; rw [hN.1]; rfl)
  · have hn0 : Step.breakKEM.next tr0 = ((breakKEM).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0
    have hnN : (shiftStep L₀ Δ .breakKEM).next trN = ((breakKEM).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () trN
    rw [hn0, hnN]; dsimp only [breakKEM]; rw [h0.2, hN.2]
    exact shiftTraceRel_append_pqEv hr (ev := .BrokenKEM) trivial

theorem sim_invertDH {L₀ Δ : Nat} {tr0 trN : ExecTrace} {pkIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.invertDH pkIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.invertDH pkIdx)).PreCond trN ∧ (shiftStep L₀ Δ (.invertDH pkIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.invertDH pkIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.invertDH pkIdx).next tr0)
      ((shiftStep L₀ Δ (.invertDH pkIdx)).next trN) := by
  have hok' : ((invertDH pkIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold invertDH at hrun
  obtain ⟨_, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hbrk, hbrk_t⟩ := run_pqGuardTrace_some h1; rw [hbrk_t] at h2 htr1
  obtain ⟨pk, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hpk_net, hpk_t⟩ := run_receiveMessage_some h3; rw [hpk_t] at h4 htr2
  cases hex : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with
  | none => rw [hex, DY.Traceful.run_failure] at h4; cases h4
  | some sk =>
    rw [hex] at h4 htr2
    have hsk_dh := dhNormalized_extractDhSecretKey (dhNormalized_normalizeX25519Key (hr.net_dh pkIdx pk hpk_net)) hex
    have h0_end : (Step.invertDH pkIdx).next tr0 = tr0.append (NetE sk) := by
      have hn : (Step.invertDH pkIdx).next tr0 = ((invertDH pkIdx).run tr0).2.val :=
        stepIn_next_eq DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr0
      rw [hn]; dsimp only [invertDH]
      rw [htr1, htr2]; exact (run_sendMessage_eq sk tr0).2
    have hbrkN : brokenDHB trN = true := by rw [shiftTraceRel_brokenDHB hr]; exact hbrk
    have hrcvN := run_receiveMessage_of (by rw [hr.net_eq pkIdx, hpk_net]; rfl)
    have hexN : extractDhSecretKey (DY.X25519.normalizeX25519Key (shiftTerm L₀ Δ pk)) =
        some (shiftTerm L₀ Δ sk) := by
      have hnorm : DY.X25519.normalizeX25519Key (shiftTerm L₀ Δ pk) =
          shiftTerm L₀ Δ (DY.X25519.normalizeX25519Key pk) := by
        unfold shiftTerm; exact (mapRandIdx_normalizeX25519Key _ _).symm
      rw [hnorm, shiftTerm_extractDhSecretKey, hex]; rfl
    have hN_full : ((invertDH (shiftIdx L₀ Δ pkIdx)).run trN).1 = some trN.length ∧
        ((invertDH (shiftIdx L₀ Δ pkIdx)).run trN).2.val = trN.append (NetE (shiftTerm L₀ Δ sk)) := by
      unfold invertDH
      refine run_bind_pair (run_pqGuardTrace_of hbrkN) (run_bind_pair hrcvN ?_)
      rw [hexN]; exact run_sendMessage_eq (shiftTerm L₀ Δ sk) trN
    refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.invertDH.reachability _ trN).mpr trivial,
      trivial, ?_, ?_⟩
    · dsimp only [Step.ok, Step.toInput, shiftStep]
      exact (stepIn_ok_eq DY.Libsignal.PQXDH.invertDH.reachability _ trN).trans
        (by dsimp only [DY.Libsignal.PQXDH.invertDH.reachability]; rw [hN_full.1]; rfl)
    · have hnN : (shiftStep L₀ Δ (.invertDH pkIdx)).next trN = ((invertDH (shiftIdx L₀ Δ pkIdx)).run trN).2.val :=
        stepIn_next_eq DY.Libsignal.PQXDH.invertDH.reachability (shiftIdx L₀ Δ pkIdx) trN
      rw [h0_end, hnN, hN_full.2]
      exact shiftTraceRel_append_net hr hsk_dh

theorem sim_invertKEM {L₀ Δ : Nat} {tr0 trN : ExecTrace} {pkIdx : Nat}
    (hr : ShiftTraceRel L₀ Δ tr0 trN) (hok : (Step.invertKEM pkIdx).ok tr0 = true) :
    (shiftStep L₀ Δ (.invertKEM pkIdx)).PreCond trN ∧ (shiftStep L₀ Δ (.invertKEM pkIdx)).LocalOk trN ∧
    (shiftStep L₀ Δ (.invertKEM pkIdx)).ok trN = true ∧
    ShiftTraceRel L₀ Δ ((Step.invertKEM pkIdx).next tr0)
      ((shiftStep L₀ Δ (.invertKEM pkIdx)).next trN) := by
  have hok' : ((invertKEM pkIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rw [stepIn_ok_eq DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr0] at hok; exact hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
  unfold invertKEM at hrun
  obtain ⟨_, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hbrk, hbrk_t⟩ := run_pqGuardTrace_some h1; rw [hbrk_t] at h2 htr1
  obtain ⟨pk, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨hpk_net, hpk_t⟩ := run_receiveMessage_some h3; rw [hpk_t] at h4 htr2
  obtain ⟨sk, h5, h6, htr3⟩ := run_bind_some h4
  have hinv : DY.PQKem.invertKemPublicKey pk = some sk := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h5
    rw [DY.Traceful.run_mk] at h5; exact h5
  have hinv_t : ((liftM (DY.PQKem.invertKemPublicKey pk) : Traceful DY.Bytes).run tr0).2.val = tr0 := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk]
  rw [hinv_t] at h6 htr3
  have hsk_dh := dhNormalized_invertKemPublicKey (hr.net_dh pkIdx pk hpk_net) hinv
  have h0_end : (Step.invertKEM pkIdx).next tr0 = tr0.append (NetE sk) := by
    have hn : (Step.invertKEM pkIdx).next tr0 = ((invertKEM pkIdx).run tr0).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr0
    rw [hn]; dsimp only [invertKEM]
    rw [htr1, htr2, htr3]; exact (run_sendMessage_eq sk tr0).2
  have hbrkN : brokenKEMB trN = true := by rw [shiftTraceRel_brokenKEMB hr]; exact hbrk
  have hrcvN := run_receiveMessage_of (by rw [hr.net_eq pkIdx, hpk_net]; rfl)
  have hinvN : ((liftM (DY.PQKem.invertKemPublicKey (shiftTerm L₀ Δ pk)) : Traceful DY.Bytes).run trN).1 =
        some (shiftTerm L₀ Δ sk) ∧
      ((liftM (DY.PQKem.invertKemPublicKey (shiftTerm L₀ Δ pk)) : Traceful DY.Bytes).run trN).2.val = trN := by
    dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_mk, shiftTerm_invertKemPublicKey, hinv]; exact ⟨rfl, rfl⟩
  have hN_full : ((invertKEM (shiftIdx L₀ Δ pkIdx)).run trN).1 = some trN.length ∧
      ((invertKEM (shiftIdx L₀ Δ pkIdx)).run trN).2.val = trN.append (NetE (shiftTerm L₀ Δ sk)) := by
    unfold invertKEM
    exact run_bind_pair (run_pqGuardTrace_of hbrkN) (run_bind_pair hrcvN
      (run_bind_pair hinvN (run_sendMessage_eq (shiftTerm L₀ Δ sk) trN)))
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, shiftStep]; exact (stepIn_preCond_eq DY.Libsignal.PQXDH.invertKEM.reachability _ trN).mpr trivial,
    trivial, ?_, ?_⟩
  · dsimp only [Step.ok, Step.toInput, shiftStep]
    exact (stepIn_ok_eq DY.Libsignal.PQXDH.invertKEM.reachability _ trN).trans
      (by dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability]; rw [hN_full.1]; rfl)
  · have hnN : (shiftStep L₀ Δ (.invertKEM pkIdx)).next trN = ((invertKEM (shiftIdx L₀ Δ pkIdx)).run trN).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.invertKEM.reachability (shiftIdx L₀ Δ pkIdx) trN
    rw [h0_end, hnN, hN_full.2]
    exact shiftTraceRel_append_net hr hsk_dh

/-! ## 4. Unified `sim_step`, `ModelRunWFN`, and `honestSaltsOfKeygen` Lift -/

/-- Steps that can be shifted forward by `+Δ` (all 17 reachable post-setup steps). -/
@[expose] def IsShiftableStep : Step → Prop
  | .registerIdentity .. | .registerCorruptIdentity ..
  | .genSignedPrekey .. | .genPQPrekey .. | .genOneTimePrekey ..
  | .messageEncryptAbort .. => False
  | _ => True

/-- Unified single-step forward simulation for all 17 shiftable steps. -/
theorem sim_step {L₀ Δ : Nat} {tr0 trN : ExecTrace} {s : Step}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hs : IsShiftableStep s)
    (hpre : s.PreCond tr0) (hloc : s.LocalOk tr0)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    (shiftStep L₀ Δ s).PreCond trN ∧
    (shiftStep L₀ Δ s).LocalOk trN ∧
    (shiftStep L₀ Δ s).ok trN = s.ok tr0 ∧
    ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN) := by
  cases s with
  | network msg =>
    have h := sim_network hr hpre
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, step_network_ok], h.2.2.2⟩
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hs
  | aliceStart _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_aliceStart hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | bobStart _ _ _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_bobStart hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | messageEncrypt _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_messageEncrypt hr hpre hloc ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | messageDecrypt _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_messageDecrypt hr hpre ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | messageDecryptSkipped _ _ _ _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_messageDecryptSkipped hr hpre ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | exposeKey _ _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_exposeKey hr hloc ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | exposeSpqr _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_exposeSpqr hr hloc ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | exposeSkipped _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_exposeSkipped hr hloc ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | compromiseIK _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_compromiseIK hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | compromiseSPK _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_compromiseSPK hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | compromisePQSPK _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_compromisePQSPK hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | compromiseOPK _ _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_compromiseOPK hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | breakDH =>
    have h := sim_breakDH hr
    have ho : Step.breakDH.ok tr0 = true := by
      dsimp only [Step.ok, Step.toInput]
      exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0).trans
        (by dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, breakDH]; rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).1]; rfl)
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | breakKEM =>
    have h := sim_breakKEM hr
    have ho : Step.breakKEM.ok tr0 = true := by
      dsimp only [Step.ok, Step.toInput]
      exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0).trans
        (by dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, breakKEM]; rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).1]; rfl)
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | invertDH _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_invertDH hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩
  | invertKEM _ =>
    have ho := hok (by simp [Step.cls])
    have h := sim_invertKEM hr ho
    exact ⟨h.1, h.2.1, by rw [h.2.2.1, ho], h.2.2.2⟩

/-- All steps in `ss` are shiftable and every non-invisible step succeeds along `tr0`. -/
@[expose] def StepsShiftOk : List Step → ExecTrace → Prop
  | [], _ => True
  | s :: ss, tr0 =>
    IsShiftableStep s ∧ (s.cls ≠ .invisible → s.ok tr0 = true) ∧
      StepsShiftOk ss (s.next tr0)

theorem stepsShiftOk_append {ss₁ ss₂ : List Step} {tr0 : ExecTrace} :
    StepsShiftOk (ss₁ ++ ss₂) tr0 ↔
      StepsShiftOk ss₁ tr0 ∧ StepsShiftOk ss₂ (runSteps ss₁ tr0) := by
  induction ss₁ generalizing tr0 with
  | nil => simp [StepsShiftOk, runSteps]
  | cons s ss ih =>
    simp only [List.cons_append, StepsShiftOk, runSteps, ih, and_assoc]

/-- Lockstep multi-step simulation: preserves `StepsWF` and `ShiftTraceRel` across `runSteps`. -/
theorem sim_steps {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace},
      ShiftTraceRel L₀ Δ tr0 trN →
      StepsWF ss tr0 →
      StepsShiftOk ss tr0 →
      StepsWF (ss.map (shiftStep L₀ Δ)) trN ∧
      ShiftTraceRel L₀ Δ (runSteps ss tr0) (runSteps (ss.map (shiftStep L₀ Δ)) trN)
  | [], _, _, hr, _, _ => ⟨trivial, hr⟩
  | s :: ss, tr0, trN, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩ => by
    have ⟨hpreN, hlocN, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    have ⟨hwfN, hfin⟩ := sim_steps ss hr' hwf hrest
    exact ⟨⟨hpreN, hlocN, hwfN⟩, hfin⟩

/-- Per-index `ok` preservation along a shifted run. -/
theorem sim_steps_ok_at {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace} (i : Nat) (s : Step),
      ShiftTraceRel L₀ Δ tr0 trN →
      StepsWF ss tr0 →
      StepsShiftOk ss tr0 →
      ss[i]? = some s →
      (shiftStep L₀ Δ s).ok (runSteps ((ss.take i).map (shiftStep L₀ Δ)) trN) =
        s.ok (runSteps (ss.take i) tr0)
  | [], _, _, _, _, _, _, _, h => by simp at h
  | s₀ :: ss, tr0, trN, 0, s, hr, ⟨hpre, hloc, _⟩, ⟨hsh, hok, _⟩, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp only [List.take_zero, List.map_nil, runSteps]
    exact (sim_step hr hsh hpre hloc hok).2.2.1
  | s₀ :: ss, tr0, trN, i + 1, s, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have ⟨_, _, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    simp only [List.take_succ_cons, List.map_cons, runSteps]
    exact sim_steps_ok_at ss i s hr' hwf hrest hget

theorem stepsStateFaithfulN_of_shift {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hwf : StepsWF ss (setupTrace r0)) (hsh : StepsShiftOk ss (setupTrace r0))
    (hsf : StepsStateFaithful r0 ss) :
    StepsStateFaithfulN ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) := by
  let L₀ := baseLen r0.withOpk
  let Δ := extraDelta r0.withOpk
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  intro i j siN sjN p kN b hij hsiN hsjN hload1 hokN hload2
  rw [List.getElem?_map] at hsiN hsjN
  obtain ⟨si, hsi, rfl⟩ := Option.map_eq_some_iff.mp hsiN
  obtain ⟨sj, hsj, rfl⟩ := Option.map_eq_some_iff.mp hsjN
  rw [shiftStep_stateLoad?] at hload1 hload2
  obtain ⟨⟨p1, k1, b1⟩, hl1, heq1⟩ := Option.map_eq_some_iff.mp hload1
  obtain ⟨⟨p2, k2, b2⟩, hl2, heq2⟩ := Option.map_eq_some_iff.mp hload2
  simp only [Prod.mk.injEq] at heq1 heq2
  rcases heq1 with ⟨hp1, hk1, hb1⟩
  rcases heq2 with ⟨hp2, hk2, hb2⟩
  subst hp1; subst hp2; subst hb1; subst hb2
  have hk_same : k2 = k1 := shiftIdx_inj (hk2.trans hk1.symm)
  subst hk_same
  have hok0 : si.ok (runTrace r0 (ss.take i)) = true := by
    have htake : (ss.map (shiftStep L₀ Δ)).take i = (ss.take i).map (shiftStep L₀ Δ) := List.map_take.symm
    unfold runTraceN at hokN; rw [htake] at hokN
    have heq := sim_steps_ok_at ss i si hsetup hwf hsh hsi
    unfold runTrace; rw [← heq]; exact hokN
  exact hsf i j si sj _ _ _ hij hsi hsj hl1 hok0 hl2

/-- Lifts legacy `ModelRunWF r0 ss` to `ModelRunWFN ks (ss.map (shiftStep L₀ Δ))`! -/
theorem modelRunWFN_of_shift {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hKwf : KeygenSetupWF ks)
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hrun : ModelRunWF r0 ss) (hsh : StepsShiftOk ss (setupTrace r0)) :
    ModelRunWFN ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) := by
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  exact ⟨Symbolic.Proofs.Keygen.MultiKeySetup.setupRandomsN_length ks hKwf,
    Symbolic.Proofs.Keygen.MultiKeySetup.setupTraceN_reachable ks hKwf,
    (sim_steps ss hsetup hrun.2.2.1 hsh).1,
    stepsStateFaithfulN_of_shift hA hB hNe hnA hnB hrun.2.2.1 hsh hrun.2.2.2⟩

/-- `publishedSpqrKey?` commutes with `shiftStep L₀ Δ`. -/
theorem publishedSpqrKey?_shiftStep {L₀ Δ : Nat} {tr0 trN : ExecTrace} {s : Step}
    (hr : ShiftTraceRel L₀ Δ tr0 trN)
    (hr' : ShiftTraceRel L₀ Δ (s.next tr0) ((shiftStep L₀ Δ s).next trN)) :
    (shiftStep L₀ Δ s).publishedSpqrKey? trN = (s.publishedSpqrKey? tr0).map (shiftTerm L₀ Δ) := by
  cases s with
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    dsimp only [Step.publishedSpqrKey?, shiftStep, encryptAbortAfterSpqrIdx, encryptOwnSpqrKeyIdx]
    have hab : shiftIdx L₀ Δ (tr0.length + 3) = trN.length + 3 := by
      rw [shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    have hown : shiftIdx L₀ Δ (tr0.length + 2) = trN.length + 2 := by
      rw [shiftIdx_of_ge (by have := hr.len0_ge; omega), hr.lenN_eq]; omega
    by_cases h : pqIdx = tr0.length + 3
    · subst h; rw [hab]; simp
    · have hne : shiftIdx L₀ Δ pqIdx ≠ trN.length + 3 := fun he => h (shiftIdx_inj (he.trans hab.symm))
      simp only [h, hne, ↓reduceIte]
      rw [← hown]; exact hr'.net_eq (tr0.length + 2)
  | _ => rfl

/-- `honestKeysOfKg` commutes with `shiftStep L₀ Δ`. -/
theorem honestKeysOfKg_shiftStep {L₀ Δ : Nat} :
    ∀ (ss : List Step) {tr0 trN : ExecTrace},
      ShiftTraceRel L₀ Δ tr0 trN →
      StepsWF ss tr0 →
      StepsShiftOk ss tr0 →
      honestKeysOfKg trN (ss.map (shiftStep L₀ Δ)) =
        (honestKeysOf tr0 ss).map (shiftTerm L₀ Δ)
  | [], _, _, _, _, _ => rfl
  | s :: ss, tr0, trN, hr, ⟨hpre, hloc, hwf⟩, ⟨hsh, hok, hrest⟩ => by
    have ⟨_, _, _, hr'⟩ := sim_step hr hsh hpre hloc hok
    simp only [List.map_cons, honestKeysOfKg, honestKeysOf, List.map_append]
    rw [publishedSpqrKey?_shiftStep hr hr', honestKeysOfKg_shiftStep ss hr' hwf hrest]
    cases s.publishedSpqrKey? tr0 <;> rfl

/-- `honestSaltsOfKeygen` equals `(honestSaltsOf r0 ss).map (shiftTerm L₀ Δ)`. -/
theorem honestSaltsOfKeygen_shiftStep {ks : KeygenSetup} {r0 : ProtocolSetup} {ss : List Step}
    (hA : ks.alice = r0.alice) (hB : ks.bob = r0.bob) (hNe : r0.alice ≠ r0.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r0.withOpk then 1 else 0)
    (hwf : StepsWF ss (setupTrace r0)) (hsh : StepsShiftOk ss (setupTrace r0)) :
    honestSaltsOfKeygen ks (ss.map (shiftStep (baseLen r0.withOpk) (extraDelta r0.withOpk))) =
      (honestSaltsOf r0 ss).map (shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk)) := by
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  unfold honestSaltsOfKeygen honestSaltsOf
  simp only [List.map_cons]
  have hzero : shiftTerm (baseLen r0.withOpk) (extraDelta r0.withOpk) DY.Spqr.zeroKey = DY.Spqr.zeroKey := by
    unfold shiftTerm DY.Spqr.zeroKey DY.Literal.literalToBytes
    exact ShiftLiftCore.mapRandIdx_lit _ _
  rw [hzero, honestKeysOfKg_shiftStep ss hsetup hwf hsh]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
