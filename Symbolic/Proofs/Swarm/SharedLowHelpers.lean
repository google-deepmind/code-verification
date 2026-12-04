/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import DY.ALaCarte.Basic
public import DY.Trace.Basic
public import DY.Trace.Monad
public import DY.Trace.Manipulation
public import DY.Actions.Network
public import DY.Actions.PersistentLocalState
public import DY.Actions.PersistentGlobalState
public import DY.Actions.ProtocolEvent
public import DY.Actions.Random
public import Symbolic.Specifications.Model.Instance
public import Symbolic.Specifications.Refinement.WireFormat
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Low-Level Shared Swarm Proof Helpers

Hoists frequently duplicated low-level lemmas across `Symbolic/Proofs/Swarm/` (`DY.ALaCarte`
container/partial-function helpers, `DY.Traceful`/trace entry and `TRState` snapshot helpers,
protobuf `pbFields_inj`, and symbolic-byte/list/BitVec utilities) without pulling in `CREF.*`,
`CliSetup`, `SessionRecord`, `TraceExplanation`, `LibsignalSessionApi`, or `RetiredStatement`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.SharedLowHelpers

open scoped _root_.DY.Libsignal.Composed
open _root_.DY (Participant ExecTrace Trace Traceful ExecTraceTypes TraceEntryHas)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.Refinement (PbValue encodeField readVarint paddedVarint readVarint_paddedVarint)
open _root_.DY.Libsignal.TripleRatchet (TRState TRSignalMsg RecvChain
  isCurrentSnapshot parseTrSignalMsg messageVersion receiveSignalMsg verifyMacAndDecrypt
  computeMac trMsgKeys ensureReceiverChain dhRatchetStep recvChainFor findRecvChain setRecvChain
  logMessageKeyAndStore)

/-! ## `DY.ALaCarte` Container and `PartialFunDep` Helpers -/

theorem container_pack_inj_sub
    (f g : Type → Type)
    [DY.ALaCarte.FunctorSizeOf f] [DY.ALaCarte.FunctorSizeOf g]
    [DY.ALaCarte.SubFunctorTC f g] [DY.ALaCarte.Representable g]
    (x : f (DY.ALaCarte.ContainerFor g)) :
    DY.ALaCarte.Container.pack g (DY.ALaCarte.SubFunctorTC.inj (g := g) x) =
      DY.ALaCarte.Container.pack f x := by
  have hv := DY.ALaCarte.Container.pack_view g (DY.ALaCarte.Container.pack f x)
  rw [DY.ALaCarte.Container.view_pack_cross f g x] at hv
  exact hv

theorem lift_partialFunDep
    {f g : Type → Type} [DY.ALaCarte.FunctorSizeOf f] [DY.ALaCarte.FunctorSizeOf g]
    [DY.ALaCarte.SubFunctorTC f g] [DY.ALaCarte.Representable g]
    {motive : DY.ALaCarte.ContainerFor g → Prop}
    (h : DY.ALaCarte.Container.PartialFunDep f (g := g) motive)
    (x : f (DY.ALaCarte.ContainerFor g))
    (rec : ∀ y : DY.ALaCarte.ContainerFor g,
      sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf (DY.ALaCarte.SubFunctorTC.inj (g := g) x) → motive y) :
    motive (DY.ALaCarte.Container.pack g (DY.ALaCarte.SubFunctorTC.inj (g := g) x)) := by
  rw [container_pack_inj_sub f g x]
  exact h x fun y hy => rec y (DY.ALaCarte.SubFunctorTC.sizeOf_inj (g := g) x ▸ hy)

/-! ## `DY.Traceful`, Trace Entry, and `TRState` Snapshot Helpers -/

abbrev TRStEntry :=
  _root_.DY.PersistentGlobalState.State.ExecEntryT (_root_.DY.PersistentLocalState.LocalState TRState)

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | none => none
      | some a => ((f a).run (x.run tr).2.val).1 := by
  rw [_root_.DY.Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, _⟩ <;> rfl

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | none => (x.run tr).2.val
      | some a => ((f a).run (x.run tr).2.val).2.val := by
  rw [_root_.DY.Traceful.run_bind]
  rcases x.run tr with ⟨_ | a, _⟩ <;> rfl

theorem run_bind_some_decomp {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace)
    (hok : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧ ((f a).run (x.run tr).2.val).1.isSome = true ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [run_bind_fst] at hok
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at hok; cases hok
  · rw [hx] at hok
    exact ⟨a, rfl, hok, by rw [run_bind_snd, hx]⟩

theorem at?_le_some {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} (hle : t ≤ T)
    {j : Nat} {e : E} (h : (t.at? j : Option E) = some e) :
    (T.at? j : Option E) = some e := by
  have hat := Trace.at?_le (EntryT := E) t T j hle
  rw [h] at hat
  exact hat

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  have hi' : i < (tr.append e).length := by
    simp only [_root_.DY.Trace.append_eq_1, _root_.DY.Trace.length_eq_2]; omega
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le tr (tr.append e) i hi (Trace.append_le tr e)]

theorem at?_append_non_entry {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none)
    (i : Nat) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  by_cases hi : i < tr.length
  · exact at?_append_of_lt tr e hi
  · by_cases heq : i = tr.length
    · subst heq
      have hlt : tr.length < (tr.append e).length := by
        simp only [_root_.DY.Trace.append_eq_1, _root_.DY.Trace.length_eq_2]; omega
      have h1 : ((tr.append e).at? tr.length : Option E2) =
          (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) := by
        simp only [Trace.at?, hlt, ↓reduceDIte]
        simp only [_root_.DY.Trace.append_eq_1, _root_.DY.Trace.at_eq_2, ↓reduceDIte]
      have h2 : (tr.at? tr.length : Option E2) = none := by
        simp only [Trace.at?, Nat.lt_irrefl, ↓reduceDIte]
      rw [h1, hnone, h2]
    · have hgt : ¬ i < (tr.append e).length := by
        simp only [_root_.DY.Trace.append_eq_1, _root_.DY.Trace.length_eq_2]; omega
      simp only [Trace.at?, hi, hgt, ↓reduceDIte]

theorem getGlobalState_some_at? {k : Nat}
    {ls : _root_.DY.PersistentLocalState.LocalState TRState} {tr : ExecTrace}
    (h : ((_root_.DY.PersistentGlobalState.getGlobalState k :
      Traceful (_root_.DY.PersistentLocalState.LocalState TRState)).run tr).1 = some ls) :
    (tr.at? k : Option TRStEntry) = some ⟨ls⟩ ∧
    ((_root_.DY.PersistentGlobalState.getGlobalState k :
      Traceful (_root_.DY.PersistentLocalState.LocalState TRState)).run tr).2.val = tr := by
  simp only [_root_.DY.PersistentGlobalState.getGlobalState_eq_1] at h ⊢
  rw [run_bind_fst] at h
  rw [run_bind_snd]
  have hge1 : ((_root_.DY.getEntry k : Traceful TRStEntry).run tr).1 = tr.at? k := by
    rw [_root_.DY.getEntry_eq_1, _root_.DY.Traceful.run_mk]
  have hge2 : ((_root_.DY.getEntry k : Traceful TRStEntry).run tr).2.val = tr := by
    rw [_root_.DY.getEntry_eq_1, _root_.DY.Traceful.run_mk]
  rw [hge1] at h ⊢
  rcases hat : (tr.at? k : Option TRStEntry) with _ | ⟨⟨ls'⟩⟩
  · rw [hat] at h; cases h
  · rw [hat] at h
    dsimp only at h ⊢
    rw [_root_.DY.Traceful.run_pure] at h ⊢
    injection h with hls
    subst hls
    exact ⟨rfl, hge2⟩

theorem getLocalState_some_at? {p : Participant} {k : Nat} {st : TRState} {tr : ExecTrace}
    (h : ((_root_.DY.PersistentLocalState.getLocalState p k : Traceful TRState).run tr).1 = some st) :
    (tr.at? k : Option TRStEntry) = some ⟨⟨p, st⟩⟩ ∧
    ((_root_.DY.PersistentLocalState.getLocalState p k : Traceful TRState).run tr).2.val = tr := by
  simp only [_root_.DY.PersistentLocalState.getLocalState_eq_1] at h ⊢
  rw [run_bind_fst] at h
  rw [run_bind_snd]
  rcases hgs : ((_root_.DY.PersistentGlobalState.getGlobalState k :
      Traceful (_root_.DY.PersistentLocalState.LocalState TRState)).run tr).1 with _ | ⟨p', st'⟩
  · rw [hgs] at h; cases h
  · obtain ⟨hat, hval⟩ := getGlobalState_some_at? hgs
    rw [hgs] at h
    dsimp only at h ⊢
    rw [hval, run_bind_fst] at h
    rw [hval, run_bind_snd]
    by_cases hp : p' = p
    · subst hp
      have hg1 : ((_root_.guard (p' = p') : Traceful Unit).run tr).1 = some () := by
        simp [_root_.guard, _root_.DY.Traceful.run_pure]
      have hg2 : ((_root_.guard (p' = p') : Traceful Unit).run tr).2.val = tr := by
        simp [_root_.guard, _root_.DY.Traceful.run_pure]
      rw [hg1] at h ⊢
      dsimp only at h ⊢
      rw [_root_.DY.Traceful.run_pure] at h ⊢
      injection h with hst
      subst hst
      exact ⟨hat, hg2⟩
    · have hg1 : ((_root_.guard (p' = p) : Traceful Unit).run tr).1 = none := by
        simp [_root_.guard, hp, _root_.DY.Traceful.run_failure]
      rw [hg1] at h
      cases h

theorem getLocalState_tr_snd (p : Participant) (k : Nat) (tr : ExecTrace) :
    ((_root_.DY.PersistentLocalState.getLocalState (StateT := TRState) p k).run tr).2.val = tr := by
  have hgs : ∀ (j : Nat), ((_root_.DY.PersistentGlobalState.getGlobalState j :
      Traceful (_root_.DY.PersistentLocalState.LocalState TRState)).run tr).2.val = tr := by
    intro j
    simp only [_root_.DY.PersistentGlobalState.getGlobalState_eq_1, _root_.DY.getEntry_eq_1,
      run_bind_snd, _root_.DY.Traceful.run_mk]
    cases (tr.at? j : Option TRStEntry) <;> simp [_root_.DY.Traceful.run_pure, _root_.DY.Traceful.run_mk]
  simp only [_root_.DY.PersistentLocalState.getLocalState_eq_1, run_bind_snd]
  rcases ((_root_.DY.PersistentGlobalState.getGlobalState k :
      Traceful (_root_.DY.PersistentLocalState.LocalState TRState)).run tr).1 with _ | ⟨p', st'⟩
  · exact hgs k
  · dsimp only
    rw [hgs k]
    by_cases hp : p' = p <;>
      simp [_root_.guard, hp, _root_.DY.Traceful.run_pure, _root_.DY.Traceful.run_failure]

theorem receiveMessage_fst (msgIdx : Nat) (tr : ExecTrace) :
    ((_root_.DY.Network.receiveMessage msgIdx).run tr).1 = tr.getMessageSentAt msgIdx := by
  simp only [_root_.DY.Network.receiveMessage_eq_1, _root_.DY.getEntry_eq_1,
    _root_.DY.Trace.getMessageSentAt_eq_1, run_bind_fst, _root_.DY.Traceful.run_mk]
  cases (tr.at? msgIdx : Option _root_.DY.Network.ExecEntryT) with
  | none => rfl
  | some e => simp [_root_.DY.Traceful.run_pure]

theorem receiveMessage_snd (msgIdx : Nat) (tr : ExecTrace) :
    ((_root_.DY.Network.receiveMessage msgIdx).run tr).2.val = tr := by
  simp only [_root_.DY.Network.receiveMessage_eq_1, _root_.DY.getEntry_eq_1,
    run_bind_snd, _root_.DY.Traceful.run_mk]
  cases (tr.at? msgIdx : Option _root_.DY.Network.ExecEntryT) <;>
    simp [_root_.DY.Traceful.run_pure, _root_.DY.Traceful.run_mk]

theorem receiveSignalMsg_snd (msgIdx : Nat) (tr : ExecTrace) :
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg
  rw [run_bind_snd, receiveMessage_fst, receiveMessage_snd]
  rcases tr.getMessageSentAt msgIdx with _ | t
  · rfl
  · dsimp only
    rcases parseTrSignalMsg t with _ | m
    · simp [_root_.DY.Traceful.run_failure]
    · dsimp only
      by_cases hv : m.version = messageVersion <;>
        simp [_root_.guard, hv, run_bind_snd, _root_.DY.Traceful.run_pure, _root_.DY.Traceful.run_failure]

theorem receiveSignalMsg_some_iff {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg} :
    ((receiveSignalMsg msgIdx).run tr).1 = some msg ↔
      ∃ t, tr.getMessageSentAt msgIdx = some t ∧
        parseTrSignalMsg t = some msg ∧ msg.version = messageVersion := by
  unfold receiveSignalMsg
  rw [run_bind_fst, receiveMessage_fst, receiveMessage_snd]
  constructor
  · intro h
    rcases hmsg : tr.getMessageSentAt msgIdx with _ | t
    · rw [hmsg] at h; cases h
    · rw [hmsg] at h; dsimp only at h
      rcases hp : parseTrSignalMsg t with _ | m
      · rw [hp] at h; dsimp only at h; rw [_root_.DY.Traceful.run_failure] at h; cases h
      · rw [hp] at h; dsimp only at h
        by_cases hv : m.version = messageVersion
        · simp only [_root_.guard, hv, ↓reduceIte, run_bind_fst, _root_.DY.Traceful.run_pure] at h
          injection h with h
          subst h
          exact ⟨t, rfl, hp, hv⟩
        · simp only [_root_.guard, hv, ↓reduceIte, run_bind_fst, _root_.DY.Traceful.run_failure] at h
          cases h
  · rintro ⟨t, hmsg, hp, hv⟩
    rw [hmsg]; dsimp only
    rw [hp]; dsimp only
    simp only [_root_.guard, hv, ↓reduceIte, run_bind_fst, _root_.DY.Traceful.run_pure]

theorem verifyMacAndDecrypt_snd (st : TRState) (msg : TRSignalMsg)
    (pqSalt seed : _root_.DY.Bytes) (tr : ExecTrace) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr := by
  unfold verifyMacAndDecrypt
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_snd, _root_.DY.Traceful.run_pure]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rcases DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext <;>
      simp only [_root_.DY.Traceful.run_mk, _root_.DY.Traceful.run_pure]
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_snd, _root_.DY.Traceful.run_failure]

theorem verifyMacAndDecrypt_some_iff {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed ptTerm : _root_.DY.Bytes} {tr : ExecTrace} :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some ptTerm ↔
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
        DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
          msg.ciphertext = some ptTerm := by
  unfold verifyMacAndDecrypt
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, _root_.DY.Traceful.run_pure, true_and]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rcases DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext with _ | pt <;>
      simp only [_root_.DY.Traceful.run_mk]
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, _root_.DY.Traceful.run_failure, false_and]
    constructor
    · intro h; cases h
    · intro h; exact False.elim h

theorem spqrRecv_snd_eq {st msg : _root_.DY.Bytes} {idx : UInt32}
    {r : _root_.DY.Bytes × _root_.DY.Bytes} (hrecv : _root_.DY.Spqr.spqrRecv st msg idx = some r) :
    r.2 = _root_.DY.Spqr.zeroKey ∨
      (∃ k p i, r.2 = _root_.DY.Spqr.spqrChainKey k p i) ∨
      (∃ x : _root_.DY.Spqr.RecvKey.SubF _root_.DY.Bytes, r.2 = x.pack) := by
  unfold _root_.DY.Spqr.spqrRecv at hrecv
  split at hrecv
  · cases hrecv
  · split at hrecv
    · split at hrecv
      · injection hrecv with hr; rw [← hr]; dsimp only
        split
        · exact .inl rfl
        · exact .inr (.inl ⟨_, _, _, rfl⟩)
      · cases hrecv
    · injection hrecv with hr; rw [← hr]; exact .inr (.inr ⟨_, rfl⟩)

@[expose] def StoresChildOf (p : Participant) (init : Bool) {α : Type} (x : Traceful α) : Prop :=
  ∀ tr, (x.run tr).1.isSome = true →
    ∃ j, tr.length ≤ j ∧ j < (x.run tr).2.val.length ∧
      ∃ st' : TRState, st'.initiator = init ∧
        ((x.run tr).2.val.at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩

theorem storesChildOf_bind_right {α β : Type} {p : Participant} {init : Bool}
    (x : Traceful α) {f : α → Traceful β}
    (hf : ∀ a, StoresChildOf p init (f a)) :
    StoresChildOf p init (x >>= f) := by
  intro tr hok
  obtain ⟨a, _, hfok, hval⟩ := run_bind_some_decomp x f tr hok
  obtain ⟨j, hj1, hj2, st', hinit, hat⟩ := hf a (x.run tr).2.val hfok
  have hlen : tr.length ≤ (x.run tr).2.val.length := Trace.length_le _ _ (x.run tr).2.property
  rw [← hval] at hj2 hat
  exact ⟨j, Nat.le_trans hlen hj1, hj2, st', hinit, hat⟩

theorem storesChildOf_bind_left {α β : Type} {p : Participant} {init : Bool}
    {x : Traceful α} (f : α → Traceful β)
    (hx : StoresChildOf p init x) :
    StoresChildOf p init (x >>= f) := by
  intro tr hok
  obtain ⟨a, hxa, _, hval⟩ := run_bind_some_decomp x f tr hok
  have hxok : (x.run tr).1.isSome = true := by rw [hxa]; rfl
  obtain ⟨j, hj1, hj2, st', hinit, hat⟩ := hx tr hxok
  have hle₂ : (x.run tr).2.val ≤ ((x >>= f).run tr).2.val := by
    rw [hval]; exact ((f a).run (x.run tr).2.val).2.property
  exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 (Trace.length_le _ _ hle₂),
    st', hinit, at?_le_some hle₂ hat⟩

theorem storesChildOf_storeLocalState (p : Participant) {init : Bool} {st' : TRState}
    (hinit : st'.initiator = init) :
    StoresChildOf p init (_root_.DY.PersistentLocalState.storeLocalState p st') := by
  intro tr _
  rw [_root_.DY.PersistentLocalState.storeLocalState_eq_1,
    _root_.DY.PersistentGlobalState.storeGlobalState_eq_1,
    _root_.DY.appendEntry_eq_1, _root_.DY.Traceful.run_mk]
  refine ⟨tr.length, Nat.le_refl _, ?_, st', hinit, ?_⟩
  · simp only [_root_.DY.Trace.append_eq_1, _root_.DY.Trace.length_eq_2]
    exact Nat.lt_succ_self tr.length
  · exact Trace.at?_append tr (⟨⟨p, st'⟩⟩ : TRStEntry)

theorem storesChildOf_logMessageKeyAndStore (p : Participant)
    (s : _root_.DY.Libsignal.TripleRatchet.SessionInfo)
    (dir : _root_.DY.Libsignal.TripleRatchet.KeyDir) (seed pqSalt : _root_.DY.Bytes) (n : UInt32)
    (rIdx parIdx : Nat) {init : Bool} {st' : TRState} (hinit : st'.initiator = init) :
    StoresChildOf p init (logMessageKeyAndStore p s dir seed pqSalt n rIdx parIdx st') := by
  unfold logMessageKeyAndStore
  exact storesChildOf_bind_right _ fun _ => storesChildOf_storeLocalState p hinit

theorem dhRatchetStep_initiator_eq {st₀ st₁ : TRState} {pk : _root_.DY.Bytes}
    {c₁ : RecvChain} {tr : ExecTrace}
    (h : ((dhRatchetStep st₀ pk).run tr).1 = some (st₁, c₁)) :
    st₁.initiator = st₀.initiator := by
  sym_zeta_simp [_root_.DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard] at h
  rw [run_bind_fst] at h
  rcases hg : ((_root_.guard (!_root_.DY.X25519.x25519LowOrder pk) : Traceful Unit).run tr).1 with _ | u
  · rw [hg] at h; cases h
  · rw [hg, run_bind_fst] at h
    let tr₁ := ((_root_.guard (!_root_.DY.X25519.x25519LowOrder pk) : Traceful Unit).run tr).2.val
    rcases hr : ((_root_.DY.Random.genRand 32).run tr₁).1 with _ | dhs
    · rw [hr] at h; cases h
    · rw [hr] at h
      dsimp only at h
      rw [_root_.DY.Traceful.run_pure] at h
      injection h with hp
      injection hp with hst _
      rw [← hst]

theorem ensureReceiverChain_initiator_eq {st₀ st : TRState} {pk : _root_.DY.Bytes}
    {c : RecvChain} {b : Bool} {tr : ExecTrace}
    (h : ((ensureReceiverChain st₀ pk).run tr).1 = some (st, c, b)) :
    st.initiator = st₀.initiator := by
  sym_zeta_simp [_root_.DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at h
  rcases hrc : recvChainFor st₀.toDRState pk with _ | ⟨c₀, false | true⟩
  · rw [hrc, _root_.DY.Traceful.run_failure] at h; cases h
  · rw [hrc, _root_.DY.Traceful.run_pure] at h
    injection h with hp
    injection hp with hst _
    exact congrArg (fun s : TRState => s.initiator) hst.symm
  · rw [hrc, run_bind_fst] at h
    rcases hdh : ((dhRatchetStep st₀ pk).run tr).1 with _ | ⟨st₁, c₁⟩
    · rw [hdh] at h; cases h
    · rw [hdh] at h
      dsimp only at h
      rw [_root_.DY.Traceful.run_pure] at h
      injection h with hp
      injection hp with hst _
      rw [← hst]
      exact dhRatchetStep_initiator_eq hdh

theorem not_lt_of_current {tr : ExecTrace} {p : Participant} {a b : Nat} {sa sb : TRState}
    (ha : (tr.at? a : Option TRStEntry) = some ⟨⟨p, sa⟩⟩)
    (hb : (tr.at? b : Option TRStEntry) = some ⟨⟨p, sb⟩⟩)
    (hca : isCurrentSnapshot tr a = true) (hinit : sa.initiator = sb.initiator) : ¬ a < b := by
  intro hlt
  have hblt : b < tr.length := by
    by_contra hge
    have hnone : (tr.at? b : Option TRStEntry) = none := by simp only [Trace.at?, hge, ↓reduceDIte]
    rw [hnone] at hb; cases hb
  sym_zeta_simp [_root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hca
  rw [ha] at hca
  have hmem : b ∈ List.range' (a + 1) (tr.length - (a + 1)) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hall := List.all_eq_true.mp hca b hmem
  rw [hb] at hall
  simp [hinit] at hall

theorem findRecvChain_setRecvChain_isSome (recv : List RecvChain) (c : RecvChain)
    (pk : _root_.DY.Bytes) :
    (findRecvChain (setRecvChain recv c) pk).isSome = (findRecvChain recv pk).isSome := by
  unfold findRecvChain setRecvChain
  induction recv with
  | nil => rfl
  | cons d tl ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    have hrk : (if (d.ratchetKey == c.ratchetKey) = true then c else d).ratchetKey = d.ratchetKey := by
      cases h : d.ratchetKey == c.ratchetKey
      · rfl
      · exact (beq_iff_eq.mp h).symm
    rw [hrk]
    cases d.ratchetKey == pk
    · exact ih
    · rfl

/-! ## Protobuf `pbFields` Injectivity -/

@[expose] def pbFields (l : List (Nat × PbValue)) : HwBytes :=
  l.flatMap (fun p => encodeField p.1 0 0 p.2)

@[expose] def PbOk (p : Nat × PbValue) : Prop :=
  match p.2 with
  | .varint _ | .bytes _ => True
  | .unknown _ _ => False

theorem readVarint_encodeField_varint (tag : Nat) (n : Nat) (rest : HwBytes) :
    readVarint (encodeField tag 0 0 (.varint n) ++ rest) =
      some (tag * 8, paddedVarint n 0 ++ rest) := by
  rw [encodeField, List.append_assoc, readVarint_paddedVarint]

theorem readVarint_encodeField_bytes (tag : Nat) (b : HwBytes) (rest : HwBytes) :
    readVarint (encodeField tag 0 0 (.bytes b) ++ rest) =
      some (tag * 8 + 2, paddedVarint b.length 0 ++ (b ++ rest)) := by
  rw [encodeField, List.append_assoc, List.append_assoc, readVarint_paddedVarint]

theorem encodeField_append_ne_nil {t : Nat} {v : PbValue} (rest : HwBytes)
    (hok : PbOk (t, v)) : encodeField t 0 0 v ++ rest ≠ [] := by
  intro h
  cases v with
  | varint n => have hr := readVarint_encodeField_varint t n rest; rw [h] at hr; nomatch hr
  | bytes b => have hr := readVarint_encodeField_bytes t b rest; rw [h] at hr; nomatch hr
  | unknown _ _ => exact hok

theorem pbFields_inj {l₁ l₂ : List (Nat × PbValue)}
    (h₁ : ∀ x ∈ l₁, PbOk x) (h₂ : ∀ x ∈ l₂, PbOk x) (h : pbFields l₁ = pbFields l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons p₂ rest₂ =>
      exact absurd h.symm (encodeField_append_ne_nil (pbFields rest₂) (h₂ p₂ (by simp)))
  | cons p₁ rest₁ ih =>
    cases l₂ with
    | nil =>
      exact absurd h (encodeField_append_ne_nil (pbFields rest₁) (h₁ p₁ (by simp)))
    | cons p₂ rest₂ =>
      obtain ⟨t₁, v₁⟩ := p₁; obtain ⟨t₂, v₂⟩ := p₂
      have hok₁ := h₁ (t₁, v₁) (by simp); have hok₂ := h₂ (t₂, v₂) (by simp)
      change encodeField t₁ 0 0 v₁ ++ pbFields rest₁ =
        encodeField t₂ 0 0 v₂ ++ pbFields rest₂ at h
      cases v₁ with
      | unknown _ _ => contradiction
      | varint n₁ =>
        have hr₁ := readVarint_encodeField_varint t₁ n₁ (pbFields rest₁)
        cases v₂ with
        | unknown _ _ => contradiction
        | bytes b₂ =>
          have hr₂ := readVarint_encodeField_bytes t₂ b₂ (pbFields rest₂)
          rw [h] at hr₁; rw [hr₁] at hr₂; injection hr₂ with hp; injection hp with hk; omega
        | varint n₂ =>
          have hr₂ := readVarint_encodeField_varint t₂ n₂ (pbFields rest₂)
          rw [h] at hr₁; rw [hr₁] at hr₂; injection hr₂ with hp; injection hp with hk hrest'
          have ht : t₁ = t₂ := by omega
          have hrp₁ := readVarint_paddedVarint n₁ (pbFields rest₁)
          have hrp₂ := readVarint_paddedVarint n₂ (pbFields rest₂)
          rw [hrest'] at hrp₁; rw [hrp₁] at hrp₂; injection hrp₂ with hp'; injection hp' with hn hr
          have hrest_eq := ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
                              (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hr
          subst t₁; subst n₁; subst rest₁; rfl
      | bytes b₁ =>
        have hr₁ := readVarint_encodeField_bytes t₁ b₁ (pbFields rest₁)
        cases v₂ with
        | unknown _ _ => contradiction
        | varint n₂ =>
          have hr₂ := readVarint_encodeField_varint t₂ n₂ (pbFields rest₂)
          rw [h] at hr₁; rw [hr₁] at hr₂; injection hr₂ with hp; injection hp with hk; omega
        | bytes b₂ =>
          have hr₂ := readVarint_encodeField_bytes t₂ b₂ (pbFields rest₂)
          rw [h] at hr₁; rw [hr₁] at hr₂; injection hr₂ with hp; injection hp with hk hrest'
          have ht : t₁ = t₂ := by omega
          have hrp₁ := readVarint_paddedVarint b₁.length (b₁ ++ pbFields rest₁)
          have hrp₂ := readVarint_paddedVarint b₂.length (b₂ ++ pbFields rest₂)
          rw [hrest'] at hrp₁; rw [hrp₁] at hrp₂; injection hrp₂ with hp'; injection hp' with hlen happ
          obtain ⟨hb, hr⟩ := List.append_inj happ hlen
          have hrest_eq := ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
                              (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hr
          subst t₁; subst b₁; subst rest₁; rfl

theorem pbFields_append (l₁ l₂ : List (Nat × PbValue)) :
    pbFields (l₁ ++ l₂) = pbFields l₁ ++ pbFields l₂ := by
  simp [pbFields, List.flatMap_append]

/-! ## General List, BitVec, and Symbolic-Bytes Helpers -/

theorem find?_eq_some_of_mem_nodup {α β : Type} (f : α → β) {l : List α}
    (hnd : (l.map f).Nodup) {x : α} (hx : x ∈ l) (p : α → Bool)
    (hpx : p x = true) (hpf : ∀ y, p y = true → f y = f x) :
    l.find? p = some x := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [List.find?, hpx]
    · have hpa : p a = false := by
        cases hp : p a
        · rfl
        · exact False.elim (hnd.1 ⟨x, hx', (hpf a hp).symm⟩)
      simp [List.find?, hpa, ih hnd.2 hx']

theorem extractLsb'_succ_bytesToKey32_cons (b : BitVec 8) (acc : BitVec 256) (j : Nat)
    (hj : j + 1 < 32) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 256 := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false := by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (by omega)))
  simp [h1, h2, h3, hb]

theorem concat_inj {l₁ r₁ l₂ r₂ : _root_.DY.Bytes}
    (h : DY.Concat.concat l₁ r₁ = DY.Concat.concat l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have h1 := _root_.DY.BytesView.view_pack (SubF := _root_.DY.Concat.Concat.SubF) { lhs := l₁, rhs := r₁ }
  have h2 := _root_.DY.BytesView.view_pack (SubF := _root_.DY.Concat.Concat.SubF) { lhs := l₂, rhs := r₂ }
  change _root_.DY.Bytes.view? (DY.Concat.concat l₁ r₁) _ = _ at h1
  change _root_.DY.Bytes.view? (DY.Concat.concat l₂ r₂) _ = _ at h2
  rw [h, h2] at h1; injection h1 with h1; cases h1; exact ⟨rfl, rfl⟩

theorem kdfExtract_inj {s₁ i₁ s₂ i₂ : _root_.DY.Bytes}
    (h : DY.KdfExtract.kdfExtract s₁ i₁ = DY.KdfExtract.kdfExtract s₂ i₂) :
    s₁ = s₂ ∧ i₁ = i₂ := by
  have h1 := _root_.DY.BytesView.view_pack (SubF := _root_.DY.KdfExtract.KdfExtract.SubF) { salt := s₁, ikm := i₁ }
  have h2 := _root_.DY.BytesView.view_pack (SubF := _root_.DY.KdfExtract.KdfExtract.SubF) { salt := s₂, ikm := i₂ }
  change _root_.DY.Bytes.view? (DY.KdfExtract.kdfExtract s₁ i₁) _ = _ at h1
  change _root_.DY.Bytes.view? (DY.KdfExtract.kdfExtract s₂ i₂) _ = _ at h2
  rw [h, h2] at h1; injection h1 with h1; cases h1; exact ⟨rfl, rfl⟩

theorem trWireMsg_pack_inj {w₁ w₂ : _root_.DY.TrWire.TrWireMsg.SubF _root_.DY.Bytes}
    (h : w₁.pack = w₂.pack) : w₁ = w₂ := by
  have h1 : _root_.DY.Bytes.view? w₁.pack _root_.DY.TrWire.TrWireMsg.SubF = some w₁ :=
    _root_.DY.BytesView.view_pack w₁
  have h2 : _root_.DY.Bytes.view? w₂.pack _root_.DY.TrWire.TrWireMsg.SubF = some w₂ :=
    _root_.DY.BytesView.view_pack w₂
  rw [h, h2] at h1; injection h1 with h1; exact h1.symm

end Symbolic.Proofs.Swarm.SharedLowHelpers
