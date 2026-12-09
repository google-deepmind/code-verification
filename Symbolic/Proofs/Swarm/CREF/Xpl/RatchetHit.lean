/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.Actions.Network
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.NoRatchet
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# DH-Ratcheting Decrypt Inversion

Proves `ratchet_of_rng` and `ratchet_of_matched`: an accepting `Move.decrypt` step whose matched
hardware block contains `.rng rngBytes` misses `findRecvChain`, passes `x25519LowOrder`, runs
`dhRatchetStep` with `g.σ tr.length 32 = rngBytes`, and decrypts on `trDhRatchetState`.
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
open DY.Libsignal.TripleRatchet (RecvChain recvChainFor findRecvChain consumeMessageKey computeMac
  messageVersion x25519LowOrder)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState run_bind_snd run_bind_pure_val
  getLocalState_snd ensureReceiverChain_run_noRatchet ensureReceiverChain_run_ratchet
  decrypt_next_noRatchet_eq decrypt_next_ratchet_eq newRandoms_decNoRatchet newRandoms_decRatchet
  receivedPlaintext_decTailTr receivedPlaintext_decRatchetPreTr)

private theorem rh_vis_rng_eq_of_newRandoms_singleton
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} {rTerm : DY.Bytes} {n : Nat}
    (hnr : newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = [(rTerm, n)])
    {v : VisEntry} (hv : v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr)
    (hkind : v.kind = .rng) :
    v = rngEntry rTerm := by
  change v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _ at hv
  rcases List.mem_append.mp hv with hv | hv
  · unfold decVis at hv; rw [hnr] at hv
    simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hv
    rcases hv with (hv | hv) | hv
    · cases hmsg : tr.getMessageSentAt msgIdx <;> simp [hmsg] at hv; subst hv; cases hkind
    · exact hv
    · cases hpt : receivedPlaintext tr
        ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) <;> simp [hpt] at hv
      subst hv; cases hkind
  · rw [exposures_kind_eq_leak hv] at hkind; cases hkind

/-- An accepting `Move.decrypt` with a `.rng` entry in `m.vis tr` runs `dhRatchetStep`
(`findRecvChain st.recv msg.ratchetKey = none`, `x25519LowOrder msg.ratchetKey = false`) and
succeeds through `consumeMessageKey`, `spqrRecv`, and `verifyMacAndDecrypt`. -/
theorem ratchet_of_rng
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} (hrng : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .rng)
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      findRecvChain st.recv msg.ratchetKey = none ∧
      x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter = some (seed, c') ∧
      Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
        msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
        Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
        (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm ∧
      newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) =
        [(randTerm tr.length 32, 32)] := by
  have hnr_ne : newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) ≠ [] := by
    intro hnil; obtain ⟨v, hv, hvk⟩ := hrng
    exact (newRandoms_eq_nil_iff_no_rng_vis_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped tr).mpr hnil v hv hvk
  obtain ⟨_, hpt0⟩ := (accept_in_vis_decrypt_iff_receivedPlaintext_isSome ..).mp hacc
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
      rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0
      · rcases hlow : x25519LowOrder msg.ratchetKey with _ | _
        · obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
          rw [run_bind_snd, hens1, hens2] at hpt0; dsimp only at hpt0
          let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
          let c1 := (trDhRatchetState st msg.ratchetKey tr.length).2
          let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
          have hpt_r : receivedPlaintext tr tr_r = none := by
            rw [XplDecAux.receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, XplDecAux.receivedPlaintext_self]
          rcases hcons : consumeMessageKey c1 msg.counter with _ | ⟨seed, c'⟩
          · rw [hcons] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, hpt_r] at hpt0; cases hpt0
          · rw [hcons] at hpt0; dsimp only at hpt0
            rcases hspqr : Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
            · rw [hspqr] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, hpt_r] at hpt0; cases hpt0
            · rw [hspqr] at hpt0; dsimp only at hpt0
              let tr_k := tr_r.append (⟨key⟩ : Network.ExecEntryT)
              obtain ⟨hsm1, hsm2⟩ := XplDecAux.sendMessage_run key tr_r
              have hpt_k : receivedPlaintext tr tr_k = none := by
                rw [XplDecAux.receivedPlaintext_append_of_proj
                  (by simp only [tr_r, XplDecAux.length_append]; omega) _ rfl, hpt_r]
              rw [run_bind_snd, hsm1, hsm2] at hpt0; dsimp only at hpt0
              rw [run_bind_snd, XplDecAux.receiveMessage_snd] at hpt0
              rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt
              · rw [hpq, hpt_k] at hpt0; cases hpt0
              · rw [hpq] at hpt0; dsimp only at hpt0
                have hpq_at := XplDecAux.at?_of_receiveMessage_eq_some hpq
                rw [run_bind_snd, XplDecAux.verifyMacAndDecrypt_snd] at hpt0
                rcases hv : ((verifyMacAndDecrypt st1 msg pqSalt seed).run tr_k).1 with _ | ptTerm
                · rw [hv, hpt_k] at hpt0; cases hpt0
                · obtain ⟨hmac_eq, hdec⟩ := XplDecAux.verifyMacAndDecrypt_some_iff.mp hv
                  have hnext := decrypt_next_ratchet_eq (wrapped := wrapped)
                    hst ht_sent hparse hver hfind hlow hcons hspqr hpq_at hmac_eq hdec
                  dsimp only at hnext
                  exact ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
                    rfl, ht_sent, hparse, hver, hfind, hlow, hcons, hspqr, hpq_at, hmac_eq, hdec,
                    by rw [hnext]; exact receivedPlaintext_decTailTr
                         (by rw [RecvDec.decRatchetPreTr_length]; omega)
                         (receivedPlaintext_decRatchetPreTr tr me st1 msg.ratchetKey key) ..,
                    by rw [hnext]; exact newRandoms_decRatchet ..⟩
        · have hens_none : ((ensureReceiverChain st msg.ratchetKey).run tr).1 = none ∧
              ((ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr := by
            sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
            unfold recvChainFor TRState.toDRState; dsimp only; rw [hfind]; simp [hlow, Traceful.run_failure]
          rw [run_bind_snd, hens_none.1, hens_none.2, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
      · exfalso
        obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_noRatchet tr hfind
        rw [run_bind_snd, hens1, hens2] at hpt0; dsimp only at hpt0
        rcases hcons : consumeMessageKey c0 msg.counter with _ | ⟨seed, c'⟩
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
                apply hnr_ne
                rw [decrypt_next_noRatchet_eq (wrapped := wrapped)
                  hst ht_sent hparse hver hfind hcons hspqr hpq_at hmac_eq hdec]
                exact newRandoms_decNoRatchet ..

/-- Hardware-block corollary of `ratchet_of_rng`: if `.rng rngBytes ∈ blk` and `blk` contains an
`.accept` event, then `g.σ tr.length 32 = rngBytes` and `Move.decrypt` takes the DH-ratchet path. -/
theorem ratchet_of_matched
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace} {blk : List HwEvents.MachineEvent} {rngBytes : HwBytes}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr))
    (hrng : .rng rngBytes ∈ blk) (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    g.σ tr.length 32 = rngBytes ∧
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain) (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧
      parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      findRecvChain st.recv msg.ratchetKey = none ∧
      x25519LowOrder msg.ratchetKey = false ∧
      consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter = some (seed, c') ∧
      Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
        msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
        Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
        (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  obtain ⟨v_rng, hv_rng, hev_rng⟩ := xpl_forall₂_mem_left hmatch _ hrng
  have hv_rng_kind : v_rng.kind = .rng := hev_rng.1.symm
  obtain ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, hpt, hnr⟩ :=
    ratchet_of_rng ⟨v_rng, hv_rng, hv_rng_kind⟩ (by
      obtain ⟨e, he, hk⟩ := hacc; obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hmatch e he
      exact ⟨v, hv, hev.1.symm.trans hk⟩)
  have hv_eq := rh_vis_rng_eq_of_newRandoms_singleton hnr hv_rng hv_rng_kind; subst hv_eq
  have hgam_rng : gamma interpretation S g (randTerm tr.length 32) = rngBytes := by
    have h2 := hev_rng.2; dsimp only [rngEntry, eventBytes] at h2
    simp only [List.map_cons, List.map_nil] at h2; exact (List.cons.inj h2).1
  have hσ : g.σ tr.length 32 = rngBytes := by
    have hrand : gamma interpretation S g (randTerm tr.length 32) = g.σ tr.length 32 := by
      unfold gamma gamma' randTerm
      rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interpretation S g)]; rfl
    exact hrand.symm.trans hgam_rng
  exact ⟨hσ, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
    hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, hpt⟩

end Symbolic.Swarm.CREF
