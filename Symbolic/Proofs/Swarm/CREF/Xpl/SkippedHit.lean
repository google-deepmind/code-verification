/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.NoRatchet
import Symbolic.Proofs.Swarm.SharedLowHelpers
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Skipped-Key Decrypt Unpacking

Proves `skippedHit_of_decryptSkipped`: an accepting `Move.decryptSkipped` step hits an unused
`TREvent.SkippedKeyStored` entry matching `(st.sessionInfo me, msg.ratchetKey, msg.counter)` and
decrypts under the stored seed.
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
open DY.Libsignal.TripleRatchet (computeMac messageVersion)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.CREF.TR.RecvDec (run_bind_snd run_bind_pure_val getLocalState_snd
  decryptSkipped_next_eq receivedPlaintext_decSkippedTr)

/-- If `(Move.decryptSkipped ...).vis tr` has an `.accept` entry, the skipped-key lookup at `skIdx`
hits an unused `TREvent.SkippedKeyStored` matching `(st.sessionInfo me, msg.ratchetKey, msg.counter)`
and decryption succeeds. -/
theorem skippedHit_of_decryptSkipped
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace}
    (hacc : ∃ v ∈ (Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (seed : DY.Bytes)
      (rIdx srcIdx : Nat) (spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩ ∧
      skippedKeyUsedB tr skIdx = false ∧
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr) =
        some ptTerm ∧
      (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true := by
  have hacc_dec : ∃ v ∈ decVis tr ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr)
      stateIdx msgIdx wrapped, v.kind = .accept := by
    rcases hacc with ⟨v, hv, hk⟩
    change v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _ at hv
    exact (List.mem_append.mp hv).elim (fun h => ⟨v, h, hk⟩)
      fun he => by rw [exposures_kind_eq_leak he] at hk; cases hk
  obtain ⟨_, hpt0⟩ := (accept_in_decVis_iff_receivedPlaintext_isSome ..).mp hacc_dec
  unfold Move.next Move.act at hpt0; rw [run_bind_pure_val] at hpt0
  unfold messageDecryptSkipped at hpt0; rw [run_bind_snd, getLocalState_snd] at hpt0
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
  · rw [hst] at hpt0; dsimp only at hpt0
    rw [run_bind_snd, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd] at hpt0
    rcases hmsg : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
    · rw [hmsg, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
    · rw [hmsg] at hpt0; dsimp only at hpt0
      obtain ⟨t, ht_sent, hparse, hver⟩ :=
        _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_some_iff.mp hmsg
      have hge1 : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).1 =
          (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) := by
        simp only [DY.getEntry_eq_1, Traceful.run_mk]
      have hge2 : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).2.val = tr := by
        simp only [DY.getEntry_eq_1, Traceful.run_mk]
      rw [run_bind_snd, hge1, hge2] at hpt0
      rcases hsk : (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with _ | ⟨⟨ev⟩⟩
      · rw [hsk, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
      · rw [hsk] at hpt0; dsimp only at hpt0
        cases ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          by_cases hguard : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
              (findRecvChain st.toDRState.recv pk).isSome
          · rcases hguard with ⟨rfl, rfl, rfl, hfind⟩
            simp only [_root_.guard, hfind, true_and, ↓reduceIte, CompTrace.run_pure_bind_snd] at hpt0
            rcases hused : skippedKeyUsedB tr skIdx with _ | _
            · have hgt : ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).1 = some () ∧
                  ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).2.val = tr := by
                unfold guardTrace; simp [Traceful.run_mk, hused]
              rw [run_bind_snd, hgt.1, hgt.2] at hpt0; dsimp only at hpt0
              rcases hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
              · rw [hspqr] at hpt0; dsimp only at hpt0
                rw [Traceful.run_failure, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
              · rw [hspqr] at hpt0; dsimp only at hpt0
                let tr_k := tr.append (⟨key⟩ : Network.ExecEntryT)
                obtain ⟨hsm1, hsm2⟩ := XplDecAux.sendMessage_run key tr
                have hpt_k : receivedPlaintext tr tr_k = none := by
                  rw [XplDecAux.receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl,
                      XplDecAux.receivedPlaintext_self]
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
                    refine ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm,
                      rfl, ht_sent, hparse, hver, rfl, rfl,
                      hspqr, hpq_at, hmac_eq, hdec, ?_, hfind⟩
                    rw [decryptSkipped_next_eq (wrapped := wrapped) hst ht_sent hparse hver hsk hused
                      hspqr hpq_at hmac_eq hdec hfind]
                    exact receivedPlaintext_decSkippedTr ..
            · have hgt_none : ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).1 = none ∧
                  ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).2.val = tr := by
                unfold guardTrace; simp [Traceful.run_mk, hused]
              rw [run_bind_snd, hgt_none.1, hgt_none.2, XplDecAux.receivedPlaintext_self] at hpt0
              cases hpt0
          · simp only [_root_.guard, hguard, ↓reduceIte, run_bind_snd, Traceful.run_failure,
              XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0
        | _ =>
          dsimp only at hpt0; rw [Traceful.run_failure, XplDecAux.receivedPlaintext_self] at hpt0; cases hpt0

end Symbolic.Swarm.CREF
