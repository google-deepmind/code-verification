/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.CompStepWP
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
public import Mathlib.Tactic.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Public Network Availability of Stored One-Time Prekeys

Defines the trace invariant `OpkNetOK`, stating that every stored one-time prekey secret key has
its Diffie-Hellman public key on the network. Proves that `OpkNetOK` holds on the empty trace and
is preserved by every `Move.act`, so any one-time prekey public key read by `bobOpkPk` is
attacker-known (`bobOpkPk_known`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace

/-! ## `OpkNetOK` invariant and single-step lemmas -/

/-- Every stored one-time prekey record has its public key on the network. -/
@[expose] def OpkNetOK (tr : ExecTrace) : Prop :=
  ∀ p sk i, PQXDHStoredAt tr p { kind := .oneTimePrekey, sk } i → ∃ j, NetMsgAt (DiffieHellman.dhPk sk) j tr

theorem opkNetOK_nil : OpkNetOK (Trace.nil : ExecTrace) := by
  intro _ _ _ h
  simp only [PQXDHStoredAt, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h

theorem opkNetOK_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (hok : OpkNetOK tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none) :
    OpkNetOK (tr.append e) := by
  intro p sk i h
  obtain ⟨j, hj⟩ := hok p sk i (pqxdhStoredAt_append_other hnone h)
  exact ⟨j, hj.mono (Trace.append_le tr e)⟩

theorem opkNetOK_append_pqSt {tr : ExecTrace} (hok : OpkNetOK tr) (me : Participant)
    (st₀ : PQXDHState) (hk : st₀.kind ≠ .oneTimePrekey) :
    OpkNetOK (tr.append (PQStE me st₀)) := by
  intro p sk i h
  rcases pqxdhStoredAt_append_same h with ⟨_, h0⟩ | ⟨_, _, hst⟩
  · obtain ⟨j, hj⟩ := hok p sk i h0
    exact ⟨j, hj.mono (Trace.append_le tr _)⟩
  · exact absurd (hst ▸ rfl) hk

theorem opkNetOK_append_opk_net {tr : ExecTrace} (hok : OpkNetOK tr) (me : Participant) (sk₀ : Bytes) :
    OpkNetOK ((tr.append (PQStE me { kind := .oneTimePrekey, sk := sk₀ })).append
      (NetE (DiffieHellman.dhPk sk₀))) := by
  let tr1 := tr.append (PQStE me { kind := .oneTimePrekey, sk := sk₀ })
  have hle1 : tr ≤ tr1 := Trace.append_le tr _
  have hle2 : tr1 ≤ tr1.append (NetE (DiffieHellman.dhPk sk₀)) := Trace.append_le tr1 _
  have hnet : NetMsgAt (DiffieHellman.dhPk sk₀) tr1.length (tr1.append (NetE (DiffieHellman.dhPk sk₀))) :=
    Trace.at?_append tr1 (NetE (DiffieHellman.dhPk sk₀))
  intro p sk i h
  have h1 : PQXDHStoredAt tr1 p { kind := .oneTimePrekey, sk } i :=
    pqxdhStoredAt_append_other (e := NetE (DiffieHellman.dhPk sk₀)) rfl h
  rcases pqxdhStoredAt_append_same h1 with ⟨_, h0⟩ | ⟨_, _, hst⟩
  · obtain ⟨j, hj⟩ := hok p sk i h0
    exact ⟨j, (hj.mono hle1).mono hle2⟩
  · cases hst
    exact ⟨tr1.length, hnet⟩

theorem OpkNetOK.preserves_storeLocalState_pq (me : Participant) (st : PQXDHState) (hk : st.kind ≠ .oneTimePrekey) :
    CompTrace.Preserves OpkNetOK (PersistentLocalState.storeLocalState me st) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_storeLocalState_pq fun _ h => opkNetOK_append_pqSt h me st hk

theorem OpkNetOK.preserves_logEvent_pq (ev : PQXDHEvent) : CompTrace.Preserves OpkNetOK (ProtocolEvent.logEvent ev) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_pq fun _ h => opkNetOK_append_other h (PQEvE ev) rfl

/-! ## Preservation across protocol actions -/

theorem OpkNetOK.preserves_sendMessage (msg : Bytes) : CompTrace.Preserves OpkNetOK (Network.sendMessage msg) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_sendMessage (fun _ m h => opkNetOK_append_other h (NetE m) rfl) msg

theorem OpkNetOK.preserves_genRand (n : Nat) : CompTrace.Preserves OpkNetOK (Random.genRand n) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_genRand (fun _ k h => opkNetOK_append_other h (RndE k) rfl) n

theorem OpkNetOK.preserves_storeLocalState_tr (me : Participant) (st : TRState) :
    CompTrace.Preserves OpkNetOK (PersistentLocalState.storeLocalState me st) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_storeLocalState_tr fun _ h => opkNetOK_append_other h (TRStE me st) rfl

theorem OpkNetOK.preserves_logEvent_tr (ev : TREvent) : CompTrace.Preserves OpkNetOK (ProtocolEvent.logEvent ev) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_tr fun _ h => opkNetOK_append_other h (TREvE ev) rfl

theorem OpkNetOK.preserves_logEvent_c (ev : ComposedEvent) :
    CompTrace.Preserves OpkNetOK (ProtocolEvent.logEvent ev) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_c fun _ h => opkNetOK_append_other h (CEvE ev) rfl

theorem OpkNetOK.preserves_getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_getKey p stateIdx kind

theorem OpkNetOK.preserves_logMessageKeyAndStore (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (seed pqSalt : Bytes) (counter : UInt32) (rIdx childStateIdx : Nat) (st : TRState) :
    CompTrace.Preserves OpkNetOK
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt counter rIdx childStateIdx st) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logMessageKeyAndStore (fun _ e h => opkNetOK_append_other h (TREvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl)
    me s dir seed pqSalt counter rIdx childStateIdx st

theorem OpkNetOK.preserves_logSkippedKeys (s : SessionInfo) (ratchetKey : Bytes)
    (rIdx sourceStateIdx : Nat) (count : Nat) (ck : Bytes) (idx : UInt32) :
    CompTrace.Preserves OpkNetOK
      (DY.Libsignal.TripleRatchet.logSkippedKeys s ratchetKey rIdx sourceStateIdx ck idx count) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logSkippedKeys
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) s ratchetKey rIdx sourceStateIdx count ck idx

theorem OpkNetOK.preserves_dhRatchetStep (st : TRState) (peerRatchetKey : Bytes) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.dhRatchetStep st peerRatchetKey) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_dhRatchetStep
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) st peerRatchetKey

theorem OpkNetOK.preserves_ensureReceiverChain (st : TRState) (peerRatchetKey : Bytes) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.ensureReceiverChain st peerRatchetKey) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_ensureReceiverChain
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) st peerRatchetKey

theorem OpkNetOK.preserves_registerIdentity (p : Participant) : CompTrace.Preserves OpkNetOK (registerIdentity p) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_registerIdentity (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ p _ h => opkNetOK_append_pqSt h p _ (by intro h'; cases h')) p

theorem OpkNetOK.preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (genSignedPrekey b idStateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_genSignedPrekey (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ p _ h => opkNetOK_append_pqSt h p _ (by intro h'; cases h')) b idStateIdx

theorem OpkNetOK.preserves_genPQPrekey (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (genPQPrekey b idStateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_genPQPrekey (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ p _ h => opkNetOK_append_pqSt h p _ (by intro h'; cases h')) b idStateIdx

theorem OpkNetOK.preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    CompTrace.Preserves OpkNetOK (aliceStart a b idStateIdx regIdxB bh) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_aliceStart (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) (fun _ e h => opkNetOK_append_other h (CEvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl) a b idStateIdx regIdxB bh

theorem OpkNetOK.preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_bobStart (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) (fun _ e h => opkNetOK_append_other h (CEvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl) b a kh regIdxA mh pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncrypt (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ e h => opkNetOK_append_other h (TREvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl) me stH coinsLen pqIdx

theorem OpkNetOK.preserves_messageEncryptAbort (me : Participant) (stH : Nat) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.messageEncryptAbort me stH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncryptAbort
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) me stH

theorem OpkNetOK.preserves_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecrypt (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ k h => opkNetOK_append_other h (RndE k) rfl) (fun _ e h => opkNetOK_append_other h (TREvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl) me stH msgH pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_messageDecryptSkipped (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK
      (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecryptSkipped (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl)
    (fun _ p s h => opkNetOK_append_other h (TRStE p s) rfl) me stH msgH evH pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_exposeKey (me : Participant) (stH : Nat) (k : KeyComponent) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.exposeKey me stH k) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeKey (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) me stH k

theorem OpkNetOK.preserves_exposeSpqr (me : Participant) (stH : Nat) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.exposeSpqr me stH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSpqr (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) me stH

theorem OpkNetOK.preserves_exposeSkipped (evH : Nat) :
    CompTrace.Preserves OpkNetOK (DY.Libsignal.TripleRatchet.exposeSkipped evH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSkipped (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ e h => opkNetOK_append_other h (TREvE e) rfl) evH

theorem OpkNetOK.preserves_compromiseSPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseSPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseSPK (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl) b stateIdx

theorem OpkNetOK.preserves_compromisePQSPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromisePQSPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromisePQSPK (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl) b stateIdx

theorem OpkNetOK.preserves_compromiseOPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseOPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseOPK (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl) b stateIdx

theorem OpkNetOK.preserves_genOneTimePrekey (b : Participant) :
    CompTrace.Preserves OpkNetOK (genOneTimePrekey b) := by
  intro tr hok
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  simp only [DY.Random.genRand_eq_1, DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact opkNetOK_append_opk_net (opkNetOK_append_other (opkNetOK_append_other hok (RndE 32) rfl) (PQEvE _) rfl) b _

theorem OpkNetOK.preserves_compromiseIK (p : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseIK p stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseIK (fun _ m h => opkNetOK_append_other h (NetE m) rfl)
    (fun _ _ _ h => opkNetOK_append_other h (PQEvE _) rfl) p stateIdx

/-! ## Model moves preserve `OpkNetOK` -/

theorem OpkNetOK.preserves_setupAct (a b : Participant) (withOpk : Bool) :
    CompTrace.Preserves OpkNetOK (setupAct a b withOpk) := by
  unfold setupAct
  refine CompTrace.Preserves.bind (OpkNetOK.preserves_registerIdentity a) fun _ => ?_
  refine CompTrace.Preserves.bind (OpkNetOK.preserves_registerIdentity b) fun hB => ?_
  refine CompTrace.Preserves.bind (OpkNetOK.preserves_genSignedPrekey b hB) fun _ => ?_
  refine CompTrace.Preserves.bind (OpkNetOK.preserves_genPQPrekey b hB) fun _ => ?_
  cases withOpk
  · exact CompTrace.Preserves.pure _
  · exact CompTrace.Preserves.bind (OpkNetOK.preserves_genOneTimePrekey b) fun _ =>
      CompTrace.Preserves.pure _

theorem Move.preserves_opkNetOK (m : Move) : CompTrace.Preserves OpkNetOK m.act := by
  cases m with
  | setup a b withOpk => exact OpkNetOK.preserves_setupAct a b withOpk
  | aliceStart a b idStateIdx regIdxB h _ =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_aliceStart a b idStateIdx regIdxB h)
      fun _ => CompTrace.Preserves.pure _
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx _ =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)
      fun _ => CompTrace.Preserves.pure _
  | encrypt me stateIdx coinsLen pqIdx _ =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_messageEncrypt me stateIdx coinsLen pqIdx)
      fun _ => CompTrace.Preserves.pure _
  | encryptAbort me stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_messageEncryptAbort me stateIdx)
      fun _ => CompTrace.Preserves.pure _
  | encryptFail me stateIdx coinsLen =>
    exact CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun n =>
      CompTrace.Preserves.bind (OpkNetOK.preserves_messageEncrypt me stateIdx coinsLen (n + 3))
        fun _ => CompTrace.Preserves.pure _
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx _ =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)
      fun _ => CompTrace.Preserves.pure _
  | decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx _ =>
    exact CompTrace.Preserves.bind
      (OpkNetOK.preserves_messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx)
      fun _ => CompTrace.Preserves.pure _
  | reject _ => exact CompTrace.Preserves.pure _
  | compromiseIK p stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_compromiseIK p stateIdx) fun _ => CompTrace.Preserves.pure _
  | compromiseSPK b stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_compromiseSPK b stateIdx) fun _ => CompTrace.Preserves.pure _
  | compromisePQSPK b stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_compromisePQSPK b stateIdx) fun _ => CompTrace.Preserves.pure _
  | compromiseOPK b stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_compromiseOPK b stateIdx) fun _ => CompTrace.Preserves.pure _
  | exposeKey me stateIdx k =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_exposeKey me stateIdx k) fun _ => CompTrace.Preserves.pure _
  | exposeSpqr me stateIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_exposeSpqr me stateIdx) fun _ => CompTrace.Preserves.pure _
  | exposeSkipped evIdx =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_exposeSkipped evIdx) fun _ => CompTrace.Preserves.pure _
  | attackerSend msg =>
    exact CompTrace.Preserves.bind (OpkNetOK.preserves_sendMessage msg) fun _ => CompTrace.Preserves.pure _
  | brkDH =>
    exact OpkNetOK.preserves_logEvent_pq .BrokenDH
  | brkKEM =>
    exact OpkNetOK.preserves_logEvent_pq .BrokenKEM

theorem OpkNetOK.next {tr : ExecTrace} (m : Move) (h : OpkNetOK tr) : OpkNetOK (m.next tr) :=
  Move.preserves_opkNetOK m tr h

/-! ## `bobOpkPk` is attacker-known -/

theorem pqxdhStoredAt_of_getKey {me : Participant} {i : Nat} {kind : KeyKind} {tr : ExecTrace}
    {sk : Bytes} (h : ((getKey me i kind).run tr).1 = some sk) :
    PQXDHStoredAt tr me { kind, sk } i := by
  unfold DY.Libsignal.PQXDH.getKey at h
  rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd] at h
  unfold PQXDHStoredAt
  rcases he : (tr.at? i : Option PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
  · rw [he] at h; cases h
  · rw [he] at h
    dsimp only at h
    by_cases hp : p = me
    · subst hp
      simp only [↓reduceIte, _root_.guard, run_bind_fst] at h
      by_cases hk : st.kind = kind
      · rcases st with ⟨k, s⟩
        simp only at hk
        subst hk
        simp only [↓reduceIte, DY.Traceful.run_pure, Option.some.injEq] at h
        subst h
        rfl
      · simp only [hk, ↓reduceIte, DY.Traceful.run_failure, reduceCtorEq] at h
    · simp only [hp, ↓reduceIte] at h
      cases h

/-- Under `OpkNetOK tr`, the one-time prekey public key returned by `bobOpkPk` is attacker-known. -/
theorem bobOpkPk_known {b : Participant} {h : BobKeyHandles} {tr : ExecTrace} {t : Bytes}
    (hs : OpkNetOK tr) (ht : t ∈ (bobOpkPk b h tr).toList) : t.AttackerKnows tr := by
  unfold bobOpkPk at ht
  rcases hopk : h.opk with _ | i
  · rw [hopk] at ht; cases ht
  · rw [hopk] at ht
    rcases hk : ((getKey b i .oneTimePrekey).run tr).1 with _ | sk
    · simp only [Option.bind_some, hk, Option.map_none] at ht; cases ht
    · simp only [Option.bind_some, hk, Option.map_some, Option.mem_toList, Option.some.injEq] at ht
      subst ht
      obtain ⟨j, hj⟩ := hs b sk i (pqxdhStoredAt_of_getKey hk)
      exact hj.attackerKnows

end DY.Libsignal.Composed.Refinement
