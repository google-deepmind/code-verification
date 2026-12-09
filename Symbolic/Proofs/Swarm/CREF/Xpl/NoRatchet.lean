/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Mathlib.Data.List.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Non-Ratcheting Decrypt Inversion

Proves `noRatchet_of_rngFree` and `noRatchet_of_matched`: an accepting `Move.decrypt` step with no
`.rng` entry reuses an existing receiving chain
(`recvChainFor st.toDRState msg.ratchetKey = some (c, false)`) without running `dhRatchetStep`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open DY
open DY.Libsignal
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain recvChainFor findRecvChain setRecvChain
  consumeMessageKey kdfCk computeMac messageVersion x25519LowOrder createChain maxReceiverChains)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvDec (run_bind_fst run_bind_snd run_bind_pure_val getLocalState_snd
  at?_append_of_lt at?_append_non_entry at?_eq_none_of_le ensureReceiverChain_run_noRatchet
  ensureReceiverChain_run_ratchet decrypt_next_noRatchet_eq decrypt_next_ratchet_eq
  newRandoms_decRatchet receivedPlaintext_decTailTr trDhRatchetState)

/-! ## Shared decrypt-inversion trace helpers -/

namespace XplDecAux

theorem length_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem mem_newIndices {tr0 tr : ExecTrace} {i : Nat} : i ∈ newIndices tr0 tr ↔ tr0.length ≤ i ∧ i < tr.length := by
  simp only [newIndices, List.mem_range'_1]; omega

theorem newIndices_append {E : Type} [ExecTraceTypes.Has E]
    {tr0 tr : ExecTrace} (h : tr0.length ≤ tr.length) (e : E) :
    newIndices tr0 (tr.append e) = newIndices tr0 tr ++ [tr.length] := by
  simp only [newIndices, length_append]
  rw [show tr.length + 1 - tr0.length = (tr.length - tr0.length) + 1 by omega, List.range'_concat]
  congr 2; omega

theorem receivedPlaintext_self (tr : ExecTrace) : receivedPlaintext tr tr = none := by
  simp [receivedPlaintext, newIndices]

theorem receivedPlaintext_append_of_proj {E : Type} [ExecTraceTypes.Has E]
    {tr0 tr : ExecTrace} (h : tr0.length ≤ tr.length) (e : E)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT TREvent)) = none) :
    receivedPlaintext tr0 (tr.append e) = receivedPlaintext tr0 tr := by
  let recAt (t : ExecTrace) (i : Nat) : Option DY.Bytes :=
    match t.getEventAt TREvent i with | some (.Received _ _ _ _ m) => some m | _ => none
  have hcongr : ∀ {l : List Nat} {f g : Nat → Option DY.Bytes},
      (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g := by
    intro l f g hfg; induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.findSome?_cons, hfg a (by simp), ih fun x hx => hfg x (by simp [hx])]
  change (newIndices tr0 (tr.append e)).findSome? (recAt (tr.append e)) = (newIndices tr0 tr).findSome? (recAt tr)
  rw [newIndices_append h, List.findSome?_append, List.findSome?_singleton]
  have h1 : (newIndices tr0 tr).findSome? (recAt (tr.append e)) = (newIndices tr0 tr).findSome? (recAt tr) :=
    hcongr fun i hi => by
      simp only [recAt, DY.Trace.getEventAt_eq_1, at?_append_of_lt tr e (mem_newIndices.mp hi).2]
  have h2 : recAt (tr.append e) tr.length = none := by
    simp only [recAt, DY.Trace.getEventAt_eq_1, at?_append_non_entry _ _ hproj, at?_eq_none_of_le tr (Nat.le_refl _)]
  rw [h1, h2, Option.or_none]

theorem sendMessage_run (key : DY.Bytes) (tr : ExecTrace) : ((DY.Network.sendMessage key).run tr).1 = some tr.length ∧
      ((DY.Network.sendMessage key).run tr).2.val = tr.append (⟨key⟩ : Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk, and_self]

theorem receiveMessage_fst (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 = tr.getMessageSentAt idx := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, DY.Trace.getMessageSentAt_eq_1]
  rw [run_bind_fst, Traceful.run_mk]
  rcases (tr.at? idx : Option Network.ExecEntryT) with _ | ⟨t⟩ <;>
    (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

theorem receiveMessage_snd (idx : Nat) (tr : ExecTrace) : ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
  rw [run_bind_snd, Traceful.run_mk]
  rcases (tr.at? idx : Option Network.ExecEntryT) with _ | ⟨t⟩ <;>
    (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

theorem at?_of_receiveMessage_eq_some {idx : Nat} {tr : ExecTrace} {t : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some t) :
    (tr.at? idx : Option Network.ExecEntryT) = some ⟨t⟩ := by
  rw [receiveMessage_fst] at h
  simpa only [DY.Trace.MessageSentAt_eq_1] using (Trace.MessageSentAt_eq_getMessageSentAt t idx tr).mpr h

theorem verifyMacAndDecrypt_snd (st : TRState) (msg : TRSignalMsg) (pqSalt seed : DY.Bytes) (tr : ExecTrace) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr := by
  unfold verifyMacAndDecrypt
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_snd, Traceful.run_pure]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rcases DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext <;>
      simp only [Traceful.run_mk, Traceful.run_pure]
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_snd, Traceful.run_failure]

theorem verifyMacAndDecrypt_some_iff {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed ptTerm : DY.Bytes} {tr : ExecTrace} :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some ptTerm ↔
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
        DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
          msg.ciphertext = some ptTerm := by
  unfold verifyMacAndDecrypt
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, Traceful.run_pure, true_and]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rcases DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext <;>
      simp only [Traceful.run_mk, reduceCtorEq]
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, Traceful.run_failure, false_and, reduceCtorEq]

end XplDecAux

private theorem b4_newRandoms_append {E : Type} [ExecTraceTypes.Has E]
    {tr0 tr : ExecTrace} (h : tr0.length ≤ tr.length) (e : E) :
    newRandoms tr0 (tr.append e) = newRandoms tr0 tr ++
      (((tr.append e).at? tr.length : Option DY.Random.ExecEntryT).map
        fun r => (randTerm tr.length r.length, r.length)).toList := by
  unfold newRandoms
  rw [XplDecAux.newIndices_append h, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  congr 1
  exact List.filterMap_congr fun i hi => by
    rw [at?_append_of_lt tr e (XplDecAux.mem_newIndices.mp hi).2]

/-! ## Visible-entry kind characterizations -/

/-- Every entry in `exposures tr tr'` has kind `.leak`. -/
theorem exposures_kind_eq_leak {tr tr' : ExecTrace} {v : VisEntry} (hv : v ∈ exposures tr tr') : v.kind = .leak :=
  xpl_exposures_kind hv

/-- `decVis` has no `.rng` entry iff `newRandoms tr tr' = []`. -/
theorem newRandoms_eq_nil_iff_no_rng_decVis (tr tr' : ExecTrace) (stateIdx msgIdx : Nat) (wrapped : Bool) :
    (∀ v ∈ decVis tr tr' stateIdx msgIdx wrapped, v.kind ≠ .rng) ↔ newRandoms tr tr' = [] := by
  constructor
  · intro h
    cases hnr : newRandoms tr tr' with
    | nil => rfl
    | cons r rs =>
      exact absurd rfl (h (rngEntry r.1) (by unfold decVis; rw [hnr]; simp [List.mem_append]))
  · intro hnr v hv
    unfold decVis at hv; rw [hnr] at hv
    simp only [List.map_nil, List.append_nil, List.mem_append] at hv
    rcases hv with hv | hv
    · cases hmsg : tr.getMessageSentAt msgIdx <;> simp [hmsg] at hv; subst hv; rintro ⟨⟩
    · cases hpt : receivedPlaintext tr tr' <;> simp [hpt] at hv; subst hv; rintro ⟨⟩

/-- `(Move.decrypt ...).vis tr` has no `.rng` entry iff `newRandoms tr (m.next tr) = []`. -/
theorem newRandoms_eq_nil_iff_no_rng_vis_decrypt
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (tr : ExecTrace) :
    (∀ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind ≠ .rng) ↔
      newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = [] := by
  change (∀ v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _, v.kind ≠ .rng) ↔ _
  rw [← newRandoms_eq_nil_iff_no_rng_decVis tr _ stateIdx msgIdx wrapped]
  exact ⟨fun h v hv => h v (List.mem_append_left _ hv), fun h v hv =>
    (List.mem_append.mp hv).elim (h v) fun he => by rw [exposures_kind_eq_leak he]; rintro ⟨⟩⟩

/-- `decVis` has an `.accept` entry iff `(receivedPlaintext tr tr').isSome`. -/
theorem accept_in_decVis_iff_receivedPlaintext_isSome (tr tr' : ExecTrace) (stateIdx msgIdx : Nat) (wrapped : Bool) :
    (∃ v ∈ decVis tr tr' stateIdx msgIdx wrapped, v.kind = .accept) ↔
      ∃ ptTerm, receivedPlaintext tr tr' = some ptTerm := by
  constructor
  · rintro ⟨v, hv, hkind⟩
    unfold decVis at hv; simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · cases hmsg : tr.getMessageSentAt msgIdx <;> simp [hmsg] at hv; subst hv; cases hkind
    · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; cases hkind
    · cases hpt : receivedPlaintext tr tr' with
      | none => simp [hpt] at hv
      | some ptTerm => exact ⟨ptTerm, rfl⟩
  · rintro ⟨ptTerm, hpt⟩
    exact ⟨⟨.accept, [ptTerm], .single, none⟩, by unfold decVis; rw [hpt]; simp [List.mem_append], rfl⟩

/-- `(Move.decrypt ...).vis tr` has an `.accept` entry iff `receivedPlaintext` is `some`. -/
theorem accept_in_vis_decrypt_iff_receivedPlaintext_isSome
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (tr : ExecTrace) :
    (∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) ↔
      ∃ ptTerm, receivedPlaintext tr
        ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  change (∃ v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _, v.kind = .accept) ↔ _
  rw [← accept_in_decVis_iff_receivedPlaintext_isSome _ _ stateIdx msgIdx wrapped]
  constructor
  · rintro ⟨v, hv, hk⟩
    rcases List.mem_append.mp hv with hv | he
    · exact ⟨v, hv, hk⟩
    · rw [exposures_kind_eq_leak he] at hk; cases hk
  · rintro ⟨v, hv, hk⟩; exact ⟨v, List.mem_append_left _ hv, hk⟩

/-! ## Step behavior of `ensureReceiverChain` and `messageDecrypt` -/

/-- When `recvChainFor st.toDRState msg.ratchetKey = some (c, true)`, `Move.decrypt` always draws
`(randTerm tr.length 32, 32)` as its sole `newRandoms` entry (whether later steps succeed or fail). -/
theorem newRandoms_decrypt_of_recvChainFor_true
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg} {c : RecvChain}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : ((receiveSignalMsg msgIdx).run tr).1 = some msg)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, true)) :
    newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) =
      [(randTerm tr.length 32, 32)] := by
  have hrc' := hrc; unfold recvChainFor TRState.toDRState at hrc'
  rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0
  · rw [hfind] at hrc'
    rcases hlow : x25519LowOrder msg.ratchetKey with _ | _
    · obtain ⟨t, ht_sent, hparse, hver⟩ :=
        _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_some_iff.mp hmsg
      obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
      let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
      let c1 := (trDhRatchetState st msg.ratchetKey tr.length).2
      let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      have hnr_r : newRandoms tr tr_r = [(randTerm tr.length 32, 32)] := by
        dsimp only [tr_r]
        rw [b4_newRandoms_append (Nat.le_refl _), Trace.at?_append]; simp [newRandoms, newIndices]
      rcases hcons : consumeMessageKey c1 msg.counter with _ | ⟨seed, c'⟩
      · unfold Move.next Move.act; rw [run_bind_pure_val]
        sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
        rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
        rw [run_bind_snd, hmsg, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd]; dsimp only
        rw [run_bind_snd, hens1, hens2]; dsimp only; rw [hcons]; dsimp only
        rw [Traceful.run_failure]; exact hnr_r
      · rcases hspqr : Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · unfold Move.next Move.act; rw [run_bind_pure_val]
          sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
          rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
          rw [run_bind_snd, hmsg, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd]; dsimp only
          rw [run_bind_snd, hens1, hens2]; dsimp only; rw [hcons]; dsimp only; rw [hspqr]; dsimp only
          rw [Traceful.run_failure]; exact hnr_r
        · let tr_k := tr_r.append (⟨key⟩ : Network.ExecEntryT)
          obtain ⟨hsm1, hsm2⟩ := XplDecAux.sendMessage_run key tr_r
          have hnr_k : newRandoms tr tr_k = [(randTerm tr.length 32, 32)] := by
            dsimp only [tr_k]
            rw [b4_newRandoms_append (by simp only [tr_r, XplDecAux.length_append]; omega),
                at?_append_non_entry _ _ rfl,
                at?_eq_none_of_le tr_r (Nat.le_refl _)]
            simpa using hnr_r
          rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt
          · unfold Move.next Move.act; rw [run_bind_pure_val]
            sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
            rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
            rw [run_bind_snd, hmsg, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd]; dsimp only
            rw [run_bind_snd, hens1, hens2]; dsimp only; rw [hcons]; dsimp only; rw [hspqr]; dsimp only
            rw [run_bind_snd, hsm1, hsm2]; dsimp only
            rw [run_bind_snd, hpq, XplDecAux.receiveMessage_snd]; exact hnr_k
          · rcases hv : ((verifyMacAndDecrypt st1 msg pqSalt seed).run tr_k).1 with _ | ptTerm
            · unfold Move.next Move.act; rw [run_bind_pure_val]
              sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
              rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
              rw [run_bind_snd, hmsg, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd]; dsimp only
              rw [run_bind_snd, hens1, hens2]; dsimp only; rw [hcons]; dsimp only; rw [hspqr]; dsimp only
              rw [run_bind_snd, hsm1, hsm2]; dsimp only
              rw [run_bind_snd, hpq, XplDecAux.receiveMessage_snd]; dsimp only
              rw [run_bind_snd, hv, XplDecAux.verifyMacAndDecrypt_snd]; exact hnr_k
            · obtain ⟨hmac_eq, hdec⟩ := XplDecAux.verifyMacAndDecrypt_some_iff.mp hv
              rw [decrypt_next_ratchet_eq (wrapped := wrapped) hst ht_sent hparse hver hfind hlow
                hcons hspqr (XplDecAux.at?_of_receiveMessage_eq_some hpq) hmac_eq hdec]
              exact newRandoms_decRatchet ..
    · simp [hlow] at hrc'
  · rw [hfind] at hrc'; simp at hrc'

/-- If `Move.decrypt` has no `.rng` entry in `m.vis tr`, any `recvChainFor` hit has `b = false` and
`findRecvChain st.recv msg.ratchetKey = some c`. -/
theorem noRatchet_of_rngFree_recvChainFor
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg} {c : RecvChain} {b : Bool}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : ((receiveSignalMsg msgIdx).run tr).1 = some msg)
    (hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, b))
    (hno_rng : ∀ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind ≠ .rng) :
    b = false ∧ recvChainFor st.toDRState msg.ratchetKey = some (c, false) ∧
      findRecvChain st.recv msg.ratchetKey = some c := by
  have hnr : newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = [] :=
    (newRandoms_eq_nil_iff_no_rng_vis_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped tr).mp hno_rng
  cases b with
  | false =>
    refine ⟨rfl, hrc, ?_⟩
    rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0
    · rcases hlow : x25519LowOrder msg.ratchetKey with _ | _ <;> simp [recvChainFor, hfind, hlow] at hrc
    · simp only [recvChainFor, hfind, Option.some.injEq, Prod.mk.injEq, and_true] at hrc
      subst hrc; rfl
  | true =>
    have h1 := newRandoms_decrypt_of_recvChainFor_true (wrapped := wrapped)
      (pqIdx := pqIdx) (spqrMsgIdx := spqrMsgIdx) hst hmsg hrc
    rw [hnr] at h1; cases h1

theorem index_le_of_consumeMessageKey_some {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c counter = some (seed, c')) :
    c.index ≤ counter := by
  unfold consumeMessageKey at hcons
  by_cases hlt : counter < c.index
  · simp [hlt] at hcons
  · exact UInt32.not_lt.mp hlt

/-- An accepting `Move.decrypt` with no `.rng` entry in `m.vis tr` reuses an existing receiving
chain (`recvChainFor st.toDRState msg.ratchetKey = some (c, false)`) and succeeds through
`consumeMessageKey`, `spqrRecv`, and `verifyMacAndDecrypt`. -/
theorem noRatchet_of_rngFree
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} (hno_rng : ∀ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind ≠ .rng)
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      recvChainFor st.toDRState msg.ratchetKey = some (c, false) ∧
      findRecvChain st.recv msg.ratchetKey = some c ∧
      c.index ≤ msg.counter ∧
      consumeMessageKey c msg.counter = some (seed, c') ∧
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  obtain ⟨ptTerm0, hpt0⟩ :=
    (accept_in_vis_decrypt_iff_receivedPlaintext_isSome me stateIdx msgIdx pqIdx spqrMsgIdx wrapped tr).mp hacc
  unfold Move.next Move.act at hpt0; rw [run_bind_pure_val] at hpt0
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hpt0
  rw [run_bind_snd, getLocalState_snd] at hpt0
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
  · rw [hst] at hpt0; dsimp only at hpt0
    rw [run_bind_snd, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd] at hpt0
    rcases hmsg : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · rw [hmsg, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
    · rw [hmsg] at hpt0; dsimp only at hpt0
      obtain ⟨t, ht_sent, hparse, hver⟩ :=
        _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_some_iff.mp hmsg
      rcases hrc : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, b⟩
      · have hens_none : ((ensureReceiverChain st msg.ratchetKey).run tr).1 = none ∧
            ((ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr := by
          sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
          rw [hrc]; dsimp only; simp [Traceful.run_failure]
        rw [run_bind_snd, hens_none.1, hens_none.2, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
      · obtain ⟨rfl, hrc_false, hfind⟩ := noRatchet_of_rngFree_recvChainFor hst hmsg hrc hno_rng
        obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_noRatchet tr hfind
        rw [run_bind_snd, hens1, hens2] at hpt0; dsimp only at hpt0
        rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
        · rw [hcons] at hpt0; dsimp only at hpt0
          rw [Traceful.run_failure, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
        · rw [hcons] at hpt0; dsimp only at hpt0
          rcases hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
          · rw [hspqr] at hpt0; dsimp only at hpt0
            rw [Traceful.run_failure, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
          · rw [hspqr] at hpt0; dsimp only at hpt0
            let tr_k := tr.append (⟨key⟩ : Network.ExecEntryT)
            obtain ⟨hsm1, hsm2⟩ := XplDecAux.sendMessage_run key tr
            have hpt_k : receivedPlaintext tr tr_k = none := by
              rw [XplDecAux.receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, XplDecAux.receivedPlaintext_self]
            rw [run_bind_snd, hsm1, hsm2] at hpt0; dsimp only at hpt0
            rw [run_bind_snd, XplDecAux.receiveMessage_snd] at hpt0
            rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt
            · rw [hpq, hpt_k] at hpt0; cases hpt0
            · rw [hpq] at hpt0; dsimp only at hpt0
              have hpq_at := XplDecAux.at?_of_receiveMessage_eq_some hpq
              rw [run_bind_snd, XplDecAux.verifyMacAndDecrypt_snd] at hpt0
              rcases hv : ((verifyMacAndDecrypt st msg pqSalt seed).run tr_k).1 with _ | ptTerm
              · rw [hv, hpt_k] at hpt0; cases hpt0
              · obtain ⟨hmac_eq, hdec⟩ := XplDecAux.verifyMacAndDecrypt_some_iff.mp hv
                refine ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm,
                  rfl, ht_sent, hparse, hver, hrc_false, hfind,
                  index_le_of_consumeMessageKey_some hcons, hcons, hspqr, hpq_at, hmac_eq, hdec, ?_⟩
                rw [decrypt_next_noRatchet_eq (wrapped := wrapped) hst ht_sent hparse hver hfind
                  hcons hspqr hpq_at hmac_eq hdec]
                exact receivedPlaintext_decTailTr (by rw [XplDecAux.length_append]; omega) hpt_k ..

/-- Corollary of `noRatchet_of_rngFree` for a hardware event block `blk` matched by
`List.Forall₂ (EventMatchesEntry interpretation r S g) blk (m.vis tr)`. -/
theorem noRatchet_of_matched
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} {blk : List HwEvents.MachineEvent}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr))
    (hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng) (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      recvChainFor st.toDRState msg.ratchetKey = some (c, false) ∧
      findRecvChain st.recv msg.ratchetKey = some c ∧
      c.index ≤ msg.counter ∧
      consumeMessageKey c msg.counter = some (seed, c') ∧
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  refine noRatchet_of_rngFree (fun v hv => ?_) ?_
  · obtain ⟨e, he, hev⟩ := xpl_forall₂_mem_right hmatch v hv
    rw [← hev.1]; exact hno_rng e he
  · obtain ⟨e, he, hk⟩ := hacc
    obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hmatch e he
    exact ⟨v, hv, hev.1.symm.trans hk⟩

end Symbolic.Swarm.CREF
