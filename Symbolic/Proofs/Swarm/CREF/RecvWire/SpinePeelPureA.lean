/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkKDefs
public import Symbolic.Proofs.Swarm.CREF.Xpl.Faithful -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# `SpineRkK`, `IkmHolesK`, and `DoneOpkEkAk` Trace Combinators

Defines `DoneOpkEkAk` and `NoDoneEv`, and proves `spineRkK_and_ikmHolesK` along with `NoDoneEv`
preservation across `Traceful` ratchet and handshake subprograms.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse DY.Literal DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo kdfCk computeMac)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

theorem rcv_resid_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) := by
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have h := hB.run
  rw [← List.append_assoc] at h
  exact modelRun_prefix_of_reachable h hreach

theorem memo_mem_of_computeMac_seed (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (salt seed peerIk myIk wire : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g seed).memo) :
    e ∈ (gamma' i S g (DY.Libsignal.TripleRatchet.computeMac (trMsgKeys salt seed).macKey peerIk myIk wire)).memo :=
  TR.RecvDecStepTiePure.a2b_memo_mem_computeMac_seed i S g salt seed peerIk myIk wire he

theorem pqxdhIkm_tail_eq {a₁ b₁ e₁ a₂ b₂ e₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    {ss₁ ss₂ : DY.Bytes} (h : DY.Libsignal.PQXDH.pqxdhIkm a₁ b₁ e₁ d₁ ss₁ =
      DY.Libsignal.PQXDH.pqxdhIkm a₂ b₂ e₂ d₂ ss₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ := by
  unfold DY.Libsignal.PQXDH.pqxdhIkm at h
  have h1 := (TR.G1.concat_injective h).2
  obtain ⟨ha, h2⟩ := TR.G1.concat_injective h1
  obtain ⟨hb, h3⟩ := TR.G1.concat_injective h2
  obtain ⟨he, _⟩ := TR.G1.concat_injective h3
  exact ⟨ha, hb, he⟩

theorem spineRkK_and_ikmHolesK {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {b : Bool} {v : DY.Bytes} (hv : TR.G1.Spine.SpineRkK K B b v) :
    TR.G1.Spine.SpineRkK K (fun c ikm => B c ikm ∧ TR.G1.Spine.IkmHolesK K ikm) b v := by
  induction hv with
  | hsRk hB hI => exact .hsRk ⟨hB, hI⟩ hI
  | hsCk hB hI => exact .hsCk ⟨hB, hI⟩ hI
  | rkStep1 _ hRk hD ih => exact .rkStep1 ih hRk hD
  | rkStep2 _ hRk hD ih => exact .rkStep2 ih hRk hD
  | ckStep1 _ ih => exact .ckStep1 ih
  | ckStep2 _ ih => exact .ckStep2 ih

section DoneOpkEkAkProof

open DY.Libsignal.PQXDH (PQXDHEvent pqxdhIkm registerIdentity registerCorruptIdentity
  genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK
  compromiseOPK breakDH breakKEM invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TREvent KeyComponent KeyDir dhRatchetStep ensureReceiverChain
  logMessageKeyAndStore logSkippedKeys verifyMacAndDecrypt messageEncrypt messageEncryptAbort
  messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped guardTrace)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Proofs.DyWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

@[expose] def DoneOpkEkAk (tr : ExecTrace) : Prop :=
  (∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ o, opk = some o → o.AttackerKnows tr) ∧
  (∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ek.AttackerKnows tr)

@[expose] def isDoneEv : PQXDHEvent → Bool
  | .AliceDone .. => true
  | .BobDone .. => true
  | _ => false

@[expose] def NoDoneEv {α : Type} (f : Traceful α) : Prop :=
  ∀ tr ev idx, isDoneEv ev = true → ((f.run tr).2.val).EventLoggedAt ev idx → tr.EventLoggedAt ev idx

private abbrev NoNewDone (tr₀ tr : ExecTrace) : Prop :=
  ∀ ev idx, isDoneEv ev = true → tr.EventLoggedAt ev idx → tr₀.EventLoggedAt ev idx

private theorem NoDoneEv.of_preserves {α : Type} {f : Traceful α}
    (h : ∀ tr₀, CompTrace.Preserves (NoNewDone tr₀) f) : NoDoneEv f :=
  fun tr ev idx hd hev => h tr tr (fun _ _ _ h' => h') ev idx hd hev

private theorem noNewDone_other {tr₀ tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] (e : E)
    (hne : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl)
    (h : NoNewDone tr₀ tr) : NoNewDone tr₀ (tr.append e) :=
  fun ev idx hd hev => h ev idx hd (eventLoggedAt_append_other hev hne)

private theorem noNewDone_pqEv {tr₀ tr : ExecTrace} {e : PQXDHEvent} (he : isDoneEv e = false)
    (h : NoNewDone tr₀ tr) : NoNewDone tr₀ (tr.append (PQEvE e)) := by
  intro ev idx hd hev
  rcases eventLoggedAt_append_ev_iff.mp hev with ⟨_, h'⟩ | ⟨_, rfl⟩
  · exact h ev idx hd h'
  · rw [he] at hd; cases hd

theorem NoDoneEv.pure {α : Type} (x : α) : NoDoneEv (Pure.pure x) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.pure x

theorem NoDoneEv.failure {α : Type} : NoDoneEv (Alternative.failure : Traceful α) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.failure

theorem run_bind_snd_nde {α β : Type} (f : Traceful α) (g : α → Traceful β) (tr : ExecTrace) :
    ((f >>= g).run tr).2.val =
      match (f.run tr).1 with
      | none => (f.run tr).2.val
      | some a => ((g a).run (f.run tr).2.val).2.val := by
  rw [CompTrace.run_bind_snd]; cases (f.run tr).1 <;> rfl

theorem NoDoneEv.bind {α β : Type} {f : Traceful α} {g : α → Traceful β}
    (hf : NoDoneEv f) (hg : ∀ x, NoDoneEv (g x)) : NoDoneEv (f >>= g) := by
  intro tr ev idx hd h
  rw [run_bind_snd_nde] at h
  rcases hrun : (f.run tr).1 with _ | x <;> rw [hrun] at h
  · exact hf tr ev idx hd h
  · exact hf tr ev idx hd (hg x _ ev idx hd h)

theorem NoDoneEv.guardP (p : Prop) [Decidable p] : NoDoneEv (_root_.guard p) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.guardP p
theorem noDoneEv_guardTrace (p : ExecTrace → Bool) : NoDoneEv (guardTrace p) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.guardTrace p
theorem noDoneEv_guardOnTrace (p : ExecTrace → Bool) : NoDoneEv (DY.Libsignal.PQXDH.guardTrace p) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.requireTracePredicate p
theorem noDoneEv_traceLength : NoDoneEv DY.Libsignal.TripleRatchet.traceLength :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.traceLength
theorem noDoneEv_getEntry (E : Type) [ExecTraceTypes.Has E] (j : Nat) : NoDoneEv (DY.getEntry j : Traceful E) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.getEntry j
theorem noDoneEv_receiveMessage (j : Nat) : NoDoneEv (DY.Network.receiveMessage j) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.receiveMessage j
theorem noDoneEv_receiveSignalMsg (j : Nat) : NoDoneEv (DY.Libsignal.TripleRatchet.receiveSignalMsg j) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.receiveSignalMsg j
theorem noDoneEv_getLocalStateTR (p : Participant) (j : Nat) : NoDoneEv (DY.PersistentLocalState.getLocalState p j : Traceful TRState) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.getLocalState_tr p j
theorem noDoneEv_getLocalStatePQ (p : Participant) (j : Nat) : NoDoneEv (DY.PersistentLocalState.getLocalState p j : Traceful DY.Libsignal.PQXDH.PQXDHState) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.getLocalState_pq p j
theorem noDoneEv_getKey (p : Participant) (j : Nat) (k : DY.Libsignal.PQXDH.KeyKind) : NoDoneEv (DY.Libsignal.PQXDH.getKey p j k) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_getKey p j k
theorem noDoneEv_genRand (n : Nat) : NoDoneEv (DY.Random.genRand n) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_genRand (fun _ _ h => noNewDone_other _ rfl h) n
theorem noDoneEv_sendMessage (m : DY.Bytes) : NoDoneEv (DY.Network.sendMessage m) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_sendMessage (fun _ _ h => noNewDone_other _ rfl h) m
theorem noDoneEv_logEventTR (e : TREvent) : NoDoneEv (DY.ProtocolEvent.logEvent e) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_logEvent_tr (fun _ h => noNewDone_other _ rfl h)
theorem noDoneEv_logEventC (e : DY.Libsignal.Composed.ComposedEvent) : NoDoneEv (DY.ProtocolEvent.logEvent e) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_logEvent_c (fun _ h => noNewDone_other _ rfl h)
theorem noDoneEv_storeTR (p : Participant) (st : TRState) : NoDoneEv (DY.PersistentLocalState.storeLocalState p st) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_storeLocalState_tr (fun _ h => noNewDone_other _ rfl h)
theorem noDoneEv_storePQ (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) : NoDoneEv (DY.PersistentLocalState.storeLocalState p st) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_storeLocalState_pq (fun _ h => noNewDone_other _ rfl h)
theorem noDoneEv_logEventPQ {e : PQXDHEvent} (he : isDoneEv e = false) : NoDoneEv (DY.ProtocolEvent.logEvent e) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_logEvent_pq (fun _ h => noNewDone_pqEv he h)
theorem noDoneEv_dhRatchetStep (st : TRState) (pk : DY.Bytes) : NoDoneEv (dhRatchetStep st pk) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_dhRatchetStep (fun _ _ h => noNewDone_other _ rfl h) st pk
theorem noDoneEv_ensureReceiverChain (st : TRState) (pk : DY.Bytes) : NoDoneEv (ensureReceiverChain st pk) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_ensureReceiverChain (fun _ _ h => noNewDone_other _ rfl h) st pk
theorem noDoneEv_logMessageKeyAndStore (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState) :
    NoDoneEv (logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_logMessageKeyAndStore
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) me s dir seed pqSalt n rIdx par st
theorem noDoneEv_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) : NoDoneEv (logSkippedKeys s pk rIdx src ck n k) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_logSkippedKeys
    (fun _ _ h => noNewDone_other _ rfl h) s pk rIdx src k ck n
theorem noDoneEv_verifyMacAndDecrypt (st : TRState) (msg : TRSignalMsg)
    (pqSalt seed : DY.Bytes) : NoDoneEv (verifyMacAndDecrypt st msg pqSalt seed) :=
  NoDoneEv.of_preserves fun _ => CompTrace.Preserves.verifyMacAndDecrypt st msg pqSalt seed
theorem noDoneEv_messageEncrypt (me : Participant) (stateIdx coinsLen pqIdx : Nat) :
    NoDoneEv (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_messageEncrypt
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) me stateIdx coinsLen pqIdx
theorem noDoneEv_messageEncryptAbort (me : Participant) (stateIdx : Nat) :
    NoDoneEv (DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_messageEncryptAbort
    (fun _ _ h => noNewDone_other _ rfl h) me stateIdx
theorem noDoneEv_messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    NoDoneEv (DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_messageDecrypt
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) me stateIdx msgIdx pqIdx spqrMsgIdx
theorem noDoneEv_messageDecryptSkipped (me : Participant)
    (stateIdx msgIdx skippedKeyEventIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    NoDoneEv (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_messageDecryptSkipped
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ _ h => noNewDone_other _ rfl h) me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx
theorem noDoneEv_exposeKey (me : Participant) (stateIdx : Nat) (k : KeyComponent) :
    NoDoneEv (DY.Libsignal.TripleRatchet.exposeKey me stateIdx k) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_exposeKey
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h) me stateIdx k
theorem noDoneEv_exposeSpqr (me : Participant) (stateIdx : Nat) :
    NoDoneEv (DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_exposeSpqr
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h) me stateIdx
theorem noDoneEv_exposeSkipped (skippedKeyEventIdx : Nat) :
    NoDoneEv (DY.Libsignal.TripleRatchet.exposeSkipped skippedKeyEventIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_exposeSkipped
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h) skippedKeyEventIdx
theorem noDoneEv_registerIdentity (p : Participant) : NoDoneEv (DY.Libsignal.PQXDH.registerIdentity p) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_registerIdentity
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ _ _ h => noNewDone_pqEv rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) p
theorem noDoneEv_genSignedPrekey (b : Participant) (j : Nat) : NoDoneEv (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_genSignedPrekey
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ _ h => noNewDone_pqEv rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) b j
theorem noDoneEv_genPQPrekey (b : Participant) (j : Nat) : NoDoneEv (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_genPQPrekey
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ _ h => noNewDone_pqEv rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) b j
theorem noDoneEv_genOneTimePrekey (b : Participant) : NoDoneEv (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_genOneTimePrekey
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ h => noNewDone_other _ rfl h)
    (fun _ _ _ h => noNewDone_pqEv rfl h) (fun _ _ _ h => noNewDone_other _ rfl h) b
theorem noDoneEv_compromiseIK (b : Participant) (j : Nat) : NoDoneEv (compromiseIK b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_compromiseIK
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_pqEv rfl h) b j
theorem noDoneEv_compromiseSPK (b : Participant) (j : Nat) : NoDoneEv (compromiseSPK b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_compromiseSPK
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_pqEv rfl h) b j
theorem noDoneEv_compromisePQSPK (b : Participant) (j : Nat) : NoDoneEv (compromisePQSPK b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_compromisePQSPK
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_pqEv rfl h) b j
theorem noDoneEv_compromiseOPK (b : Participant) (j : Nat) : NoDoneEv (compromiseOPK b j) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_compromiseOPK
    (fun _ _ h => noNewDone_other _ rfl h) (fun _ _ _ h => noNewDone_pqEv rfl h) b j
theorem noDoneEv_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    NoDoneEv (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_registerCorruptIdentity
    (fun _ _ _ _ h => noNewDone_pqEv rfl h) (fun _ _ _ h => noNewDone_pqEv rfl h) p skIdx
theorem noDoneEv_breakDH : NoDoneEv DY.Libsignal.PQXDH.breakDH := noDoneEv_logEventPQ rfl
theorem noDoneEv_breakKEM : NoDoneEv DY.Libsignal.PQXDH.breakKEM := noDoneEv_logEventPQ rfl
theorem noDoneEv_invertDH (inp : Nat) : NoDoneEv (DY.Libsignal.PQXDH.invertDH inp) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_invertDH (fun _ _ h => noNewDone_other _ rfl h) inp
theorem noDoneEv_invertKEM (inp : Nat) : NoDoneEv (DY.Libsignal.PQXDH.invertKEM inp) :=
  NoDoneEv.of_preserves fun _ => CompStepWP.preserves_invertKEM (fun _ _ h => noNewDone_other _ rfl h) inp

theorem doneOpkEkAk_nil : DoneOpkEkAk Trace.nil :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1, DY.Trace.length_eq_2] at h,
   fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1, DY.Trace.length_eq_2] at h⟩

end DoneOpkEkAkProof
end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
