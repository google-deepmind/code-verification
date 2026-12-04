/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeRealRand
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeStepInv
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Polymorphic Prefix Invariants and Call 23 Fresh-`dhs` Extraction

Lifts the `EvictedChainSkippedKeyCli` prefix propagation (`Calls 0..23`) from `evictedI0` to an
arbitrary `interp : ExternInterpretation`. At Call 23 (Bob's fifth Whisper DH-ratchet receive),
records both Bob's fresh `dhs = randTerm L 32` (`L = T.length` for the pre-Call-23 trace `T`) and
`NetRandAt interp S g T` on the resulting post-Call-23 trace.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealStep

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant Traceful ExecTrace ExecTraceTypes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg TREvent RecvChain isCurrentSnapshot findRecvChain setRecvChain
   maxReceiverChains receiveSignalMsg messageEncrypt messageDecrypt messageDecryptSkipped
   logMessageKeyAndStore u32Max)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move
   gamma ecKey randTerm bobDoneBaseKeys received receivedPlaintext
   bobOpkPk bobVis decVis exposures stepView
   setupTrace runSteps StepsWF RunRejected RunMatches OutputsMatch ReadsFaithfully
   PreKeyRecvMatches PreKeyRecvOpkMatches nextBundleIds MatchesEventsAt runWrapped)
open Symbolic.Swarm.COMPOSED.CompTrace
  (TRStEntry RndE NetE TREvE TRStE at?_le_some run_bind_fst run_bind_snd receiveMessage_snd)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState isCurrentSnapshot_false_of_later
   rpkT_bobStart_inv rpkT_bobDoneBaseKeys_bobStartTr
   rpkR_finalSt rpkR_bobStartTr_last rpkBH_trStateStoredAt_bobStartTr
   rpkT_receiveMessage_fst rpkT_getMessageSentAt_of_at? rpkT_receiveSignalMsg_some
   bobRatchetedSt bobRatchetedChain at?_append_length)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Swarm.CREF.TR.RecvDec
  (getLocalState_snd at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
   at?_stEntry_logSkippedKeysTr trDhRatchetState decRatchetPreTr
   logSkippedKeysTr logSkippedKeysTr_length decRatchetPreTr_length
   decTailTr decrypt_next_ratchet_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (storeLocalState_tr_snd_eq logEvent_snd_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev evictedPubOfIdx_inj ev_not_rejected ev_alice ev_bob_send ev_bob_recv
   ev3_preKey_fields WhisperInputSpec
   ev7_whisper ev11_whisper ev15_whisper ev19_whisper ev23_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (NoBobState noBobState_setupTrace NoNewBobState noNewBobState_trans
   noNewBobState_runSteps_network noNewBobState_step_alice noBobState_of_noNew
   bobDoneBaseKeys_mono setRecvChain_map_ratchetKey
   step_le_next runSteps_append stepsWF_append_right step_invisible_eq_network
   preCond_messageEncrypt preCond_messageDecrypt preCond_messageDecryptSkipped
   step_next_bobStart step_ok_encrypt step_next_encrypt step_ok_encryptAbort_false
   step_ok_decrypt step_next_decrypt step_ok_decryptSkipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv
  (not_decryptSkipped_of_find_none decrypt_ratchet_inv exposures_kind_leak)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealRand
  (NetRandAt netRandAt_decTailTr_ratchet)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

/-- Polymorphic active Bob session invariant on `tr`: every stored Bob `TRState` has
`initiator = false`, the unique latest Bob snapshot maps `recv` ratchet keys to `recvIdxs` and
satisfies optional `dhs = d` (`dhsOpt`), and `bobDoneBaseKeys tr` contains base key `3`. -/
@[expose] def BobActiveReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (recvIdxs : List (Fin 16)) (dhsOpt : Option DY.Bytes)
    (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st.initiator = false) ∧
  (∃ idxB stB,
    (tr.at? idxB : Option TRStEntry) = some ⟨⟨"bob", stB⟩⟩ ∧
    (∀ j st, idxB < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"bob", st⟩⟩) ∧
    stB.recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    (∀ d, dhsOpt = some d → stB.dhs = d)) ∧
  (∃ ek ∈ bobDoneBaseKeys tr,
    ecKey (gamma interp S g ek) = ecKey (evictedPubOfIdx ⟨3, by decide⟩))

private theorem bobActiveReal_forget_dhs {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes} {tr : ExecTrace}
    (h : BobActiveReal interp S g recvIdxs dhsOpt tr) :
    BobActiveReal interp S g recvIdxs none tr := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, _⟩, hdone⟩ := h
  exact ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, fun _ hd => nomatch hd⟩, hdone⟩

private theorem at?_of_le_lt_local {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr tr' hle)
  unfold DY.Trace.at?
  simp only [hi, hi', ↓reduceDIte, DY.Trace.at_le tr tr' i hi hle]

theorem noNewBobState_preserves_active_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes} {tr tr' : ExecTrace}
    (hnew : NoNewBobState tr tr')
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr) :
    BobActiveReal interp S g recvIdxs dhsOpt tr' := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨?_, ⟨idxB, stB, at?_le_some hnew.1 hatB, ?_, hrecv, hdhs⟩,
    ⟨ek, bobDoneBaseKeys_mono hnew.1 hek, hek_eq⟩⟩
  · intro i st hat
    by_cases hlt : i < tr.length
    · rw [at?_of_le_lt_local hnew.1 hlt] at hat
      exact hrole i st hat
    · exact False.elim (hnew.2 i st (Nat.le_of_not_lt hlt) hat)
  · intro j st hj hat
    by_cases hlt : j < tr.length
    · rw [at?_of_le_lt_local hnew.1 hlt] at hat
      exact hmaxB j st hj hat
    · exact hnew.2 j st (Nat.le_of_not_lt hlt) hat

theorem bobActiveReal_pin_state {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes} {tr : ExecTrace} {stateIdx : Nat} {st : TRState}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st.initiator = false ∧
    st.recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    (∀ d, dhsOpt = some d → st.dhs = d) := by
  have hat := bks_stored_of_getLocalState hst
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, _⟩ := hinv
  have hle : stateIdx ≤ idxB := by
    by_contra hgt
    exact hmaxB stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxB
  · exfalso
    have hfalse := isCurrentSnapshot_false_of_later hat hatB hlt
      (by rw [hrole _ _ hatB, hrole _ _ hat])
    rw [hfalse] at hcur
    cases hcur
  · have hidx : stateIdx = idxB := by omega
    subst hidx
    rw [hatB] at hat
    cases hat
    exact ⟨hrole _ _ hatB, hrecv, hdhs⟩

private theorem bobActiveReal_of_unique_new {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs recvIdxs' : List (Fin 16)} {dhsOpt dhsOpt' : Option DY.Bytes}
    {tr tr' : ExecTrace}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hle : tr ≤ tr')
    {idxB' : Nat} {stB' : TRState}
    (hge : tr.length ≤ idxB')
    (hat' : (tr'.at? idxB' : Option TRStEntry) = some ⟨⟨"bob", stB'⟩⟩)
    (huniq : ∀ j st, tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → j = idxB' ∧ st = stB')
    (hinit' : stB'.initiator = false)
    (hrecv' : stB'.recv.map (fun c => gamma interp S g c.ratchetKey) =
      recvIdxs'.map evictedPubOfIdx)
    (hdhs' : ∀ d, dhsOpt' = some d → stB'.dhs = d) :
    BobActiveReal interp S g recvIdxs' dhsOpt' tr' := by
  obtain ⟨hrole, _, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨?_, ⟨idxB', stB', hat', ?_, hrecv', hdhs'⟩,
    ⟨ek, bobDoneBaseKeys_mono hle hek, hek_eq⟩⟩
  · intro i st hat
    by_cases hlt : i < tr.length
    · rw [at?_of_le_lt_local hle hlt] at hat
      exact hrole i st hat
    · obtain ⟨_, rfl⟩ := huniq i st (Nat.le_of_not_lt hlt) hat
      exact hinit'
  · intro j st hj hat
    obtain ⟨hj_eq, _⟩ := huniq j st (by omega) hat
    omega

theorem findRecvChain_none_of_not_mem_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recv : List RecvChain} {recvIdxs : List (Fin 16)} {pk : DY.Bytes} {pkIdx : Fin 16}
    (hrecv : recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx)
    (hpk : gamma interp S g pk = evictedPubOfIdx pkIdx)
    (hnotMem : pkIdx ∉ recvIdxs) :
    findRecvChain recv pk = none := by
  unfold findRecvChain
  cases hf : recv.find? (fun x => x.ratchetKey == pk) with
  | none => rfl
  | some c =>
    exfalso
    have hmem : c ∈ recv := List.mem_of_find?_eq_some hf
    have hp := List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hf
    have heq : c.ratchetKey = pk := beq_iff_eq.mp hp
    have hmem_map : gamma interp S g c.ratchetKey ∈
        recv.map (fun x => gamma interp S g x.ratchetKey) :=
      List.mem_map_of_mem hmem
    rw [heq, hpk, hrecv, List.mem_map] at hmem_map
    obtain ⟨idx, hidx_mem, hidx_eq⟩ := hmem_map
    exact hnotMem (evictedPubOfIdx_inj hidx_eq ▸ hidx_mem)

private theorem recv_outputs_accept_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out))
    (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch interp r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept := by
  obtain ⟨out, he⟩ := hexit
  obtain ⟨peer, hc⟩ := hcmd
  unfold OutputsMatch at hout
  rw [he, hc] at hout
  obtain ⟨w_out, rfl, hbm⟩ := hout
  exact ⟨w_out, rfl, hbm.1.symm⟩

private theorem stepsWF_append_left :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF pre tr
  | [], _, _, _ => trivial
  | _ :: xs, _, _, ⟨hpre, hlok, hwf⟩ => ⟨hpre, hlok, stepsWF_append_left xs hwf⟩

private theorem runSteps_reachable_local :
    ∀ (ss : List Step) {tr : ExecTrace},
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, _, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable_local ss (DY.Trace.Reachable.Step s.toInput hpre h) hwf

theorem matchesEventsAt_run_peel_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      StepsWF pre tr ∧
      (runSteps pre tr).Reachable reachability ∧
      s.PreCond (runSteps pre tr) ∧
      (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      runSteps ss tr = runSteps ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | @run1 _ _ pre s ss' _ _ v vs hinv hrm hrest =>
    have hwf_pre := stepsWF_append_left pre hwf
    have hreach_pre := runSteps_reachable_local pre hreach hwf_pre
    obtain ⟨hpre, _, hwf_tail⟩ := stepsWF_append_right pre hwf
    have hreach_next := DY.Trace.Reachable.Step s.toInput hpre hreach_pre
    refine ⟨pre, s, ss', v, vs,
      fun x hx => step_invisible_eq_network (hinv x hx),
      hwf_pre, hreach_pre, hpre, hreach_next, hwf_tail,
      runSteps_append pre (s :: ss') tr, hrm, hrest⟩

private theorem alice_step_noBobState_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (h0 : NoBobState tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (halice : e.party = "alice")
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    NoBobState (s.next (runSteps pre tr)) := by
  have hp : s.party? = some "alice" := hrm.2.1.trans (congrArg some halice)
  exact noBobState_of_noNew
    (noNewBobState_trans (noNewBobState_runSteps_network pre tr hnet)
      (noNewBobState_step_alice (runSteps pre tr) hrm.1 hp))
    h0

private theorem alice_step_active_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (halice : e.party = "alice")
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g recvIdxs dhsOpt (s.next (runSteps pre tr)) := by
  have hp : s.party? = some "alice" := hrm.2.1.trans (congrArg some halice)
  exact noNewBobState_preserves_active_real
    (noNewBobState_trans (noNewBobState_runSteps_network pre tr hnet)
      (noNewBobState_step_alice (runSteps pre tr) hrm.1 hp))
    hinv

private theorem bob_call3_step_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {v : List VisEntry}
    (halice_r : r.alice = "alice")
    (hnoBob : NoBobState tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps pre tr) s (ev 3) v initIds) :
    BobActiveReal interp S g [⟨4, by decide⟩] none (s.next (runSteps pre tr)) := by
  set tr₃ := runSteps pre tr
  have hnoBob₃ : NoBobState tr₃ :=
    noBobState_of_noNew (noNewBobState_runSteps_network pre tr hnet) hnoBob
  obtain ⟨_hcls, hparty, hfits, hpeer, hok, hexit, hvis_eq,
    inp, drs, outs, hv_split, _hbm_in, _hdr, hout, hrf, _hpf⟩ := hrm
  obtain ⟨hbob, peer₃, hcmd₃⟩ := ev_bob_recv 3 (by decide)
  rw [hbob] at hparty
  rw [hcmd₃] at hfits
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_accept_real hexit ⟨peer₃, hcmd₃⟩ hout
  cases s with
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    exfalso
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    rw [step_ok_decrypt] at hok
    unfold messageDecrypt at hok
    rw [run_bind_fst] at hok
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₃).1 with _ | st
    · rw [hst] at hok; cases hok
    · exact hnoBob₃ stateIdx st (bks_stored_of_getLocalState hst)
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    exfalso
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    rw [step_ok_decryptSkipped] at hok
    unfold messageDecryptSkipped at hok
    rw [run_bind_fst] at hok
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₃).1 with _ | st
    · rw [hst] at hok; cases hok
    · exact hnoBob₃ stateIdx st (bks_stored_of_getLocalState hst)
  | bobStart b a kh regA mh pqIdx spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have ha : a = "alice" := by
      simpa [Step.MatchesSetupPeer, halice_r] using hpeer
    subst ha
    have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr₃
    have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr₃
        (runWrapped (ev 3)) =
        bobVis tr₃ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₃)
          mh (bobOpkPk "bob" kh tr₃) ++
        exposures tr₃ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₃) := by
      unfold stepView
      simp only [hok, ↓reduceIte]
      rw [hnext_mv]
    have hpt_some : ∃ pt,
        receivedPlaintext tr₃
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₃) = some pt := by
      rcases hpt : receivedPlaintext tr₃
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₃) with _ | pt
      · exfalso
        have hw_mem : w_out ∈ v := by rw [hv_split]; simp
        rw [hvis_eq, hview, List.mem_append] at hw_mem
        rcases hw_mem with hw_bob | hw_exp
        · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
            List.mem_cons, List.mem_map] at hw_bob
          rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;>
            simp [DY.Libsignal.Composed.Refinement.rngEntry] at hw_accept
        · have := exposures_kind_leak hw_exp
          rw [hw_accept] at this; cases this
      · exact ⟨pt, rfl⟩
    obtain ⟨pt, hpt⟩ := hpt_some
    obtain ⟨w⟩ := rpkT_bobStart_inv hpt
    have htr' : (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr₃ =
        Symbolic.Swarm.CREF.bobStartTr tr₃ "bob" "alice" w.out w.msg w.c'
          w.spqr' w.key w.seed w.pqSalt w.m :=
      hnext_mv.trans (w.next_eq 0)
    have hrec_terms : received tr₃ [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
        rpkT_getMessageSentAt_of_at? w.hmsg]
    have hinp_eq : inp =
        ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr₃).toList, .preKeyRecv, none⟩ := by
      have hv0 := hv_split.symm.trans hvis_eq
      rw [hview, w.next_eq 0] at hv0
      unfold bobVis at hv0
      rw [hrec_terms] at hv0
      dsimp only [List.cons_append] at hv0
      injection hv0
    obtain ⟨_, p₃, hp₃, hp₃_bk, hp₃_rk, _⟩ := ev3_preKey_fields
    rw [hinp_eq] at hrf
    dsimp only [ReadsFaithfully, List.cons_append] at hrf
    obtain ⟨_, _, _, hpk_matches, p₃', hp₃', msg', hparse', _, _, _, _, hrk_eq, _⟩ := hrf
    obtain ⟨p₃'', hp₃'', hbk_eq, _⟩ := hpk_matches
    rw [hp₃] at hp₃' hp₃''
    cases hp₃'; cases hp₃''
    rw [w.hparse] at hparse'
    cases hparse'
    have hek_eq : ecKey (gamma interp S g w.ek) = ecKey (evictedPubOfIdx ⟨3, by decide⟩) :=
      hbk_eq.symm.trans hp₃_bk
    have hrk4 : gamma interp S g w.msg.ratchetKey = evictedPubOfIdx ⟨4, by decide⟩ :=
      hrk_eq.trans hp₃_rk
    rw [htr']
    obtain ⟨tr₀, hlast⟩ := rpkR_bobStartTr_last w
    have hat_final : ((Symbolic.Swarm.CREF.bobStartTr tr₃ "bob" "alice"
        w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m).at? tr₀.length :
        Option TRStEntry) = some ⟨⟨"bob", rpkR_finalSt w⟩⟩ := by
      rw [hlast, at?_append_length]; rfl
    have hchild_eq : tr₀.length =
        (Symbolic.Swarm.CREF.bobStartPreSkipTr tr₃ "bob" "alice" w.out w.msg w.key).length +
          (w.msg.counter.toNat -
            (bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk).index.toNat) + 2 := by
      rcases rpkBH_trStateStoredAt_bobStartTr w hat_final with ⟨_, h0⟩ | ⟨heq, _, _⟩
      · exact False.elim (hnoBob₃ _ _ h0)
      · exact heq
    have huniq_all : ∀ i st,
        ((Symbolic.Swarm.CREF.bobStartTr tr₃ "bob" "alice"
          w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m).at? i :
          Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ →
        i = tr₀.length ∧ st = rpkR_finalSt w := by
      intro i st hat
      rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨hi, _, hst_eq⟩
      · exact False.elim (hnoBob₃ _ _ h0)
      · exact ⟨hi.trans hchild_eq.symm, hst_eq⟩
    refine ⟨?_, ⟨tr₀.length, rpkR_finalSt w, hat_final, ?_, ?_, fun _ hd => nomatch hd⟩, ?_⟩
    · intro i st hat
      obtain ⟨_, rfl⟩ := huniq_all i st hat
      rfl
    · intro j st hj hat
      obtain ⟨hj_eq, _⟩ := huniq_all j st hat
      omega
    · unfold rpkR_finalSt
      dsimp only
      have hmap0 := congrArg (List.map (gamma interp S g))
        (setRecvChain_map_ratchetKey
          (bobRatchetedSt "alice" w.out.ikB w.out.ikA w.out.keys w.out.spkSk
            w.msg.ratchetKey (randTerm tr₃.length 32)).recv w.c')
      rw [List.map_map, List.map_map] at hmap0
      refine hmap0.trans ?_
      unfold bobRatchetedSt bobRatchetedChain
      dsimp only [List.map]
      exact congrArg (· :: []) hrk4
    · refine ⟨w.ek, ?_, hek_eq⟩
      rw [rpkT_bobDoneBaseKeys_bobStartTr]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  | _ => cases hfits

private theorem bob_send_step_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs : List (Fin 16)} {dhsOpt : Option DY.Bytes}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hpre : s.PreCond (runSteps pre tr))
    (hbob : e.party = "bob" ∧ ∃ peer, e.cmd = .send peer)
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g recvIdxs dhsOpt (s.next (runSteps pre tr)) := by
  set tr₁ := runSteps pre tr
  have hinv₁ : BobActiveReal interp S g recvIdxs dhsOpt tr₁ :=
    noNewBobState_preserves_active_real (noNewBobState_runSteps_network pre tr hnet) hinv
  obtain ⟨_, hparty, hfits, _, hok, _⟩ := hrm
  obtain ⟨hparty_bob, peer, hcmd⟩ := hbob
  rw [hparty_bob] at hparty
  rw [hcmd] at hfits
  cases s with
  | messageEncryptAbort me stateIdx =>
    exfalso
    rw [step_ok_encryptAbort_false] at hok
    cases hok
  | messageEncrypt me stateIdx cl pq =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have hcur := preCond_messageEncrypt hpre
    have hle_next := step_le_next (.messageEncrypt "bob" stateIdx cl pq) tr₁
    rw [step_ok_encrypt] at hok
    rw [step_next_encrypt] at hle_next ⊢
    unfold messageEncrypt at hok hle_next ⊢
    rw [run_bind_fst] at hok
    rw [run_bind_snd] at hle_next ⊢
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₁).1 with _ | st
    · try rw [hst] at hok
      cases hok
    · obtain ⟨hinit, hrecv, hdhs⟩ := bobActiveReal_pin_state hinv₁ hst hcur
      try rw [hst] at hok
      try rw [hst] at hle_next
      rw [getLocalState_snd] at hok hle_next ⊢; dsimp only at hok hle_next ⊢
      have hguard : (_root_.guard (st.ns ≠ u32Max) : Traceful Unit) = pure () := by
        unfold _root_.guard
        split
        · rfl
        · next hneg =>
          exfalso
          unfold _root_.guard at hok
          split at hok
          · next hpos => exact hneg hpos
          · rw [run_bind_fst, DY.Traceful.run_failure] at hok; cases hok
      rw [hguard] at hok hle_next ⊢
      rw [run_bind_fst, DY.Traceful.run_pure] at hok; dsimp only at hok
      rw [run_bind_snd, DY.Traceful.run_pure] at hle_next ⊢; dsimp only at hle_next ⊢
      rw [run_bind_fst] at hok; rw [run_bind_snd] at hle_next ⊢
      rw [(Runs.genRand tr₁ 32).1, (Runs.genRand tr₁ 32).2] at hok hle_next ⊢
      dsimp only at hok hle_next ⊢
      let tr_r1 := tr₁.append (RndE 32)
      rw [run_bind_fst] at hok; rw [run_bind_snd] at hle_next ⊢
      rw [(Runs.genRand tr_r1 cl).1, (Runs.genRand tr_r1 cl).2] at hok hle_next ⊢
      dsimp only at hok hle_next ⊢
      let tr_r2 := tr_r1.append (RndE cl)
      let spqrOut := DY.Spqr.spqrSend st.spqr (randTerm tr_r1.length cl)
      have hsm1 : ((DY.Network.sendMessage spqrOut.2.1).run tr_r2).1 = some tr_r2.length :=
        (Runs.sendMessage tr_r2 spqrOut.2.1).1
      have hsm2 : ((DY.Network.sendMessage spqrOut.2.1).run tr_r2).2.val =
          tr_r2.append (NetE spqrOut.2.1) :=
        (Runs.sendMessage tr_r2 spqrOut.2.1).2
      rw [run_bind_fst, hsm1, hsm2] at hok
      rw [run_bind_snd, hsm1, hsm2] at hle_next ⊢
      dsimp only at hok hle_next ⊢
      let tr_k := tr_r2.append (NetE spqrOut.2.1)
      rw [run_bind_fst, rpkT_receiveMessage_fst, receiveMessage_snd] at hok
      rw [run_bind_snd, rpkT_receiveMessage_fst, receiveMessage_snd] at hle_next ⊢
      rcases hpq : tr_k.getMessageSentAt pq with _ | pqSalt
      · try rw [hpq] at hok
        cases hok
      · try rw [hpq] at hle_next
        dsimp only at hle_next ⊢
        let m := randTerm tr₁.length 32
        let ck' := (DY.Libsignal.TripleRatchet.kdfCk st.cks).1
        let seed := (DY.Libsignal.TripleRatchet.kdfCk st.cks).2
        let evSent := TREvent.Sent "bob" st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m
        have hl1 : ((DY.ProtocolEvent.logEvent evSent).run tr_k).1 = some () := by
          simp only [DY.ProtocolEvent.logEvent_eq_1,
            DY.appendEntry_eq_1, DY.Traceful.run_bind,
            DY.Traceful.run_mk, DY.Traceful.run_pure]
        have hl2 := logEvent_snd_eq evSent tr_k
        rw [run_bind_snd, hl1, hl2] at hle_next ⊢; dsimp only at hle_next ⊢
        let tr_s := tr_k.append (TREvE evSent)
        let st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
        rw [run_bind_snd] at hle_next ⊢
        unfold logMessageKeyAndStore at hle_next ⊢
        let evMk := TREvent.MessageKey (st.sessionInfo "bob") .sender
          seed pqSalt st.ns st.rIdx stateIdx
        have hmk1 : ((DY.ProtocolEvent.logEvent evMk).run tr_s).1 = some () := by
          simp only [DY.ProtocolEvent.logEvent_eq_1,
            DY.appendEntry_eq_1, DY.Traceful.run_bind,
            DY.Traceful.run_mk, DY.Traceful.run_pure]
        have hmk2 := logEvent_snd_eq evMk tr_s
        rw [run_bind_snd, run_bind_fst, hmk1, hmk2] at hle_next ⊢; dsimp only at hle_next ⊢
        let tr_mk := tr_s.append (TREvE evMk)
        have hst1 : ((DY.PersistentLocalState.storeLocalState "bob" st').run tr_mk).1 =
            some tr_mk.length := by
          simp only [DY.PersistentLocalState.storeLocalState_eq_1,
            DY.PersistentGlobalState.storeGlobalState_eq_1,
            DY.appendEntry_eq_1, DY.Traceful.run_mk]
        have hst2 := storeLocalState_tr_snd_eq "bob" st' tr_mk
        rw [hst1, hst2] at hle_next ⊢; dsimp only at hle_next ⊢
        rw [(Runs.sendMessage (tr_mk.append (TRStE "bob" st')) _).2] at hle_next ⊢
        have hge : tr₁.length ≤ tr_mk.length := by
          simp only [tr_mk, tr_s, tr_k, tr_r2, tr_r1,
            DY.Trace.append_eq_1, DY.Trace.length_eq_2]
          omega
        have hat_new (w : DY.Bytes) :
            (((tr_mk.append (TRStE "bob" st')).append (NetE w)).at? tr_mk.length :
            Option TRStEntry) = some ⟨⟨"bob", st'⟩⟩ := by
          rw [at?_append_non_entry _ _ rfl, at?_append_length]; rfl
        have hmk_none : ∀ j, tr₁.length ≤ j → (tr_mk.at? j : Option TRStEntry) = none := by
          intro j hj
          dsimp only [tr_mk, tr_s, tr_k, tr_r2, tr_r1]
          rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_append_non_entry _ _ rfl, at?_eq_none_of_le tr₁ hj]
        refine bobActiveReal_of_unique_new hinv₁ hle_next hge (hat_new _) ?_ hinit hrecv hdhs
        intro j s0 hj hat
        rw [at?_append_non_entry _ _ rfl] at hat
        by_cases hlt : j < tr_mk.length
        · rw [at?_append_of_lt _ _ hlt, hmk_none j hj] at hat; cases hat
        · by_cases heq : j = tr_mk.length
          · subst heq
            rw [at?_append_length] at hat
            injection hat with h1; injection h1 with h2; injection h2 with _ hs0
            exact ⟨rfl, hs0.symm⟩
          · rw [at?_eq_none_of_le (tr_mk.append (TRStE "bob" st'))
                (by simp only [DY.Trace.append_eq_1,
                      DY.Trace.length_eq_2]; omega)] at hat
            cases hat
  | _ => cases hfits

private theorem bob_whisper_recv_step_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs : List (Fin 16)} {dhsOpt : Option DY.Bytes} {pkIdx : Fin 16}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hreach_pre : (runSteps pre tr).Reachable reachability)
    (hpre : s.PreCond (runSteps pre tr))
    (hbob : e.party = "bob" ∧ ∃ peer, e.cmd = .recv peer)
    (hwh : WhisperInputSpec e pkIdx)
    (hnotMem : pkIdx ∉ recvIdxs)
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5))
      (some (randTerm (runSteps pre tr).length 32)) (s.next (runSteps pre tr)) ∧
    NetRandAt interp S g (runSteps pre tr) (s.next (runSteps pre tr)) := by
  set tr₁ := runSteps pre tr
  have hinv₁ : BobActiveReal interp S g recvIdxs dhsOpt tr₁ :=
    noNewBobState_preserves_active_real (noNewBobState_runSteps_network pre tr hnet) hinv
  obtain ⟨_, hparty, hfits, _, hok, _hexit, hvis_eq,
    inp, _drs, _outs, hv_split, hbm_in, _hdr, _hout, hrf, _⟩ := hrm
  obtain ⟨hparty_bob, _peer, hcmd⟩ := hbob
  obtain ⟨hwrap, hnpk, body, m_wire, hin_eq, htry, hm_rk, _⟩ := hwh
  rw [hparty_bob] at hparty
  rw [hcmd] at hfits
  cases s with
  | bobStart b a kh regA mh pqIdx spqr =>
    exfalso
    have hinp : inp = ⟨.recv, received tr₁ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₁).toList,
        .preKeyRecv, none⟩ := by
      have hv0 := hv_split.symm.trans hvis_eq
      unfold stepView bobVis at hv0
      simp only [hok, ↓reduceIte, List.cons_append] at hv0
      injection hv0
    rw [hinp] at hbm_in
    have hpk_opk : PreKeyRecvOpkMatches interp r S g e.input
        (received tr₁ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₁).toList) := hbm_in.2
    have hpk_rec : ∃ x y z, PreKeyRecvMatches interp r S g e.input [x, y, z] := by
      unfold PreKeyRecvOpkMatches at hpk_opk
      rcases hts : received tr₁ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₁).toList with
        _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [hts] at hpk_opk
      · exact False.elim hpk_opk
      · exact False.elim hpk_opk
      · exact False.elim hpk_opk
      · exact ⟨x, y, z, hpk_opk.1⟩
      · exact ⟨x, y, z, hpk_opk.1⟩
      · exact False.elim hpk_opk
    obtain ⟨_, _, _, p, hp, _⟩ := hpk_rec
    rw [hnpk] at hp; cases hp
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    exfalso
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have hcur := preCond_messageDecryptSkipped hpre
    have hok_copy := hok
    rw [step_ok_decryptSkipped] at hok_copy
    unfold messageDecryptSkipped at hok_copy
    rw [run_bind_fst] at hok_copy
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₁).1 with _ | st
    · try rw [hst] at hok_copy
      cases hok_copy
    · try rw [hst] at hok_copy
      rw [getLocalState_snd] at hok_copy; dsimp only at hok_copy
      rw [run_bind_fst] at hok_copy
      rcases hmsg_run : ((receiveSignalMsg msgIdx).run tr₁).1 with _ | msg
      · try rw [hmsg_run] at hok_copy
        cases hok_copy
      · obtain ⟨_, hrecv_map, _⟩ := bobActiveReal_pin_state hinv₁ hst hcur
        obtain ⟨t, hat, hparse, _⟩ := rpkT_receiveSignalMsg_some hmsg_run
        have hinp : inp = ⟨.recv, [t], .whisper, none⟩ := by
          have hv0 := hv_split.symm.trans hvis_eq
          unfold stepView decVis at hv0
          simp only [hok, ↓reduceIte, hwrap, Bool.false_eq_true,
            rpkT_getMessageSentAt_of_at? hat, Option.map_some, Option.toList_some,
            List.cons_append] at hv0
          injection hv0
        rw [hinp, hin_eq] at hrf
        dsimp only [ReadsFaithfully] at hrf
        have hrk_eq := ((hrf.2.2.2 msg hparse).2.2.2 m_wire htry).2.1.trans hm_rk
        have hfind := findRecvChain_none_of_not_mem_real hrecv_map hrk_eq hnotMem
        rw [not_decryptSkipped_of_find_none hst hmsg_run hfind] at hok
        cases hok
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have hcur := preCond_messageDecrypt hpre
    have hle_next := step_le_next (.messageDecrypt "bob" stateIdx msgIdx pq spqr) tr₁
    have hok_copy := hok
    rw [step_ok_decrypt] at hok_copy
    unfold messageDecrypt at hok_copy
    rw [run_bind_fst] at hok_copy
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₁).1 with _ | st
    · try rw [hst] at hok_copy
      cases hok_copy
    · try rw [hst] at hok_copy
      rw [getLocalState_snd] at hok_copy; dsimp only at hok_copy
      rw [run_bind_fst] at hok_copy
      rcases hmsg_run : ((receiveSignalMsg msgIdx).run tr₁).1 with _ | msg
      · try rw [hmsg_run] at hok_copy
        cases hok_copy
      · obtain ⟨hinit, hrecv_map, _⟩ := bobActiveReal_pin_state hinv₁ hst hcur
        obtain ⟨t₀, hat₀, hparse₀, _⟩ := rpkT_receiveSignalMsg_some hmsg_run
        have hinp : inp = ⟨.recv, [t₀], .whisper, none⟩ := by
          have hv0 := hv_split.symm.trans hvis_eq
          unfold stepView decVis at hv0
          simp only [hok, ↓reduceIte, hwrap, Bool.false_eq_true,
            rpkT_getMessageSentAt_of_at? hat₀, Option.map_some, Option.toList_some,
            List.cons_append] at hv0
          injection hv0
        rw [hinp, hin_eq] at hrf
        dsimp only [ReadsFaithfully] at hrf
        have hrk_eq : gamma interp S g msg.ratchetKey = evictedPubOfIdx pkIdx :=
          ((hrf.2.2.2 msg hparse₀).2.2.2 m_wire htry).2.1.trans hm_rk
        have hfind := findRecvChain_none_of_not_mem_real hrecv_map hrk_eq hnotMem
        obtain ⟨w, hw_msg⟩ := decrypt_ratchet_inv hok hst hmsg_run hfind
        have hrk_w : gamma interp S g w.msg.ratchetKey = evictedPubOfIdx pkIdx := by
          rw [hw_msg]; exact hrk_eq
        have hfind_w : findRecvChain st.recv w.msg.ratchetKey = none := by
          rw [hw_msg]; exact hfind
        let st1 := (trDhRatchetState st w.msg.ratchetKey tr₁.length).1
        let c := (trDhRatchetState st w.msg.ratchetKey tr₁.length).2
        let tr_pre := decRatchetPreTr tr₁ "bob" st1 w.msg.ratchetKey w.key
        have htr' : (Step.messageDecrypt "bob" stateIdx msgIdx pq spqr).next tr₁ =
            decTailTr tr_pre "bob" stateIdx st1 c w.c' w.msg.ratchetKey w.seed
              w.pqSalt w.ptTerm w.spqr' w.msg.counter :=
          (step_next_decrypt "bob" stateIdx msgIdx pq spqr tr₁).trans
            (decrypt_next_ratchet_eq hst w.hmsg w.hparse w.hver hfind_w w.hlow
              w.hcons w.hspqr w.hpqSalt w.hmac_eq w.hdec)
        have hnet_out : NetRandAt interp S g tr₁
            ((Step.messageDecrypt "bob" stateIdx msgIdx pq spqr).next tr₁) := by
          rw [htr']
          exact netRandAt_decTailTr_ratchet hreach_pre hst w
        refine ⟨?_, hnet_out⟩
        rw [htr'] at hle_next ⊢
        unfold decTailTr at hle_next ⊢
        dsimp only at hle_next ⊢
        let tr_sk := logSkippedKeysTr
          (st1.sessionInfo "bob") w.msg.ratchetKey c.rIdx stateIdx c.chainKey c.index
          (w.msg.counter.toNat - c.index.toNat) tr_pre
        let tr_rec := tr_sk.append
          (TREvE (TREvent.Received "bob" st1.peer w.msg.ratchetKey w.msg.counter w.ptTerm))
        let tr_mk := tr_rec.append
          (TREvE (TREvent.MessageKey (st1.sessionInfo "bob") .receiver
            w.seed w.pqSalt w.msg.counter c.rIdx stateIdx))
        let stB' : TRState := { st1 with recv := setRecvChain st1.recv w.c', spqr := w.spqr' }
        have hge : tr₁.length ≤ tr_mk.length := by
          dsimp only [tr_mk, tr_rec, tr_sk]
          rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2,
              DY.Trace.append_eq_1, DY.Trace.length_eq_2,
              logSkippedKeysTr_length, decRatchetPreTr_length]
          omega
        have hat_new : ((tr_mk.append (⟨⟨"bob", stB'⟩⟩ : TRStEntry)).at? tr_mk.length :
            Option TRStEntry) = some ⟨⟨"bob", stB'⟩⟩ := by
          rw [at?_append_length]; rfl
        have hmk_none : ∀ j, tr₁.length ≤ j → (tr_mk.at? j : Option TRStEntry) = none := by
          intro j hj
          dsimp only [tr_mk, tr_rec, tr_sk, tr_pre]
          rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_stEntry_logSkippedKeysTr]
          unfold decRatchetPreTr
          rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
              at?_eq_none_of_le tr₁ hj]
        have hrecv_new : stB'.recv.map (fun x => gamma interp S g x.ratchetKey) =
            ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5)).map evictedPubOfIdx := by
          have hmap0 := congrArg (List.map (gamma interp S g))
            (setRecvChain_map_ratchetKey st1.recv w.c')
          rw [List.map_map, List.map_map] at hmap0
          refine hmap0.trans ?_
          have hlen : st.recv.length = recvIdxs.length := by
            have := congrArg List.length hrecv_map
            simpa only [List.length_map] using this
          dsimp only [st1, trDhRatchetState, maxReceiverChains]
          simp only [Function.comp_def]
          rw [List.map_drop, List.map_append, hrecv_map, hlen]
          dsimp only [List.map]
          rw [hrk_w]
          symm
          rw [List.map_drop, List.map_append]
          rfl
        have hdhs_new : ∀ d, some (randTerm tr₁.length 32) = some d → stB'.dhs = d := by
          intro _ hd; cases hd; rfl
        refine bobActiveReal_of_unique_new hinv₁ hle_next hge hat_new ?_ hinit hrecv_new hdhs_new
        intro j s0 hj hat
        by_cases hlt : j < tr_mk.length
        · rw [at?_append_of_lt _ _ hlt, hmk_none j hj] at hat; cases hat
        · by_cases heq : j = tr_mk.length
          · subst heq
            rw [at?_append_length] at hat
            injection hat with h1; injection h1 with h2; injection h2 with _ hs0
            exact ⟨rfl, hs0.symm⟩
          · rw [at?_eq_none_of_le (tr_mk.append (⟨⟨"bob", stB'⟩⟩ : TRStEntry))
                (by simp only [DY.Trace.append_eq_1,
                      DY.Trace.length_eq_2]; omega)] at hat
            cases hat
  | _ => cases hfits

private theorem pingPong_round_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs : List (Fin 16)} {dhsOpt : Option DY.Bytes} {pkIdx : Fin 16}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {e1 e2 e3 e4 : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss
      (.run e1 :: .run e2 :: .run e3 :: .run e4 :: evs) vis)
    (hnr1 : ¬ RunRejected e1) (hb1 : e1.party = "bob" ∧ ∃ peer, e1.cmd = .send peer)
    (hnr2 : ¬ RunRejected e2) (ha2 : e2.party = "alice")
    (hnr3 : ¬ RunRejected e3) (ha3 : e3.party = "alice")
    (hnr4 : ¬ RunRejected e4) (hb4 : e4.party = "bob" ∧ ∃ peer, e4.cmd = .recv peer)
    (hwh : WhisperInputSpec e4 pkIdx)
    (hnotMem : pkIdx ∉ recvIdxs) :
    ∃ (T : ExecTrace) (initIds' : Option BundlePreKeyIds) (tr' : ExecTrace)
      (ss' : List Step) (vs : List VisEntry),
      BobActiveReal interp S g ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5))
        (some (randTerm T.length 32)) tr' ∧
      NetRandAt interp S g T tr' ∧
      tr'.Reachable reachability ∧
      StepsWF ss' tr' ∧
      runSteps ss tr = runSteps ss' tr' ∧
      MatchesEventsAt interp r S g initIds' tr' ss' evs vs := by
  obtain ⟨pre1, s1, ss1, v1, vs1, hnet1, _, _, hpre1, hreach1, hwf1, hrun1, hrm1, hm1⟩ :=
    matchesEventsAt_run_peel_real hnr1 hreach hwf hm
  have hinv1 := bob_send_step_real hinv hnet1 hpre1 hb1 hrm1
  obtain ⟨pre2, s2, ss2, v2, vs2, hnet2, _, _, _, hreach2, hwf2, hrun2, hrm2, hm2⟩ :=
    matchesEventsAt_run_peel_real hnr2 hreach1 hwf1 hm1
  have hinv2 := alice_step_active_real hinv1 hnet2 ha2 hrm2
  obtain ⟨pre3, s3, ss3, v3, vs3, hnet3, _, _, _, hreach3, hwf3, hrun3, hrm3, hm3⟩ :=
    matchesEventsAt_run_peel_real hnr3 hreach2 hwf2 hm2
  have hinv3 := alice_step_active_real hinv2 hnet3 ha3 hrm3
  obtain ⟨pre4, s4, ss4, v4, vs4, hnet4, _, hreach_pre4, hpre4, hreach4, hwf4, hrun4, hrm4, hm4⟩ :=
    matchesEventsAt_run_peel_real hnr4 hreach3 hwf3 hm3
  obtain ⟨hinv4, hnet_rand4⟩ :=
    bob_whisper_recv_step_real hinv3 hnet4 hreach_pre4 hpre4 hb4 hwh hnotMem hrm4
  exact ⟨runSteps pre4 (s3.next (runSteps pre3 _)), _, _, ss4, vs4,
    hinv4, hnet_rand4, hreach4, hwf4,
    hrun1.trans (hrun2.trans (hrun3.trans hrun4)), hm4⟩

/-- Peels the 24-call prefix `ev 0 .. ev 23` before any suffix `evs_rest`, yielding Bob's post-Call-23
active state (`recv` keys `[6, 8, 10, 12, 14]`, `dhs = randTerm T.length 32`), `NetRandAt` relative to
the pre-Call-23 trace `T`, and preserved `runSteps` / `StepsWF` / `MatchesEventsAt` on `evs_rest`. -/
theorem prefix_24_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs_rest : List CliEvent}
    (halice_r : r.alice = "alice")
    (hreach0 : (setupTrace r).Reachable reachability)
    (hwf0 : StepsWF ss (setupTrace r))
    (hm0 : MatchesEventsAt interp r S g none (setupTrace r) ss
      ([ .run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4),
         .run (ev 5), .run (ev 6), .run (ev 7), .run (ev 8), .run (ev 9),
         .run (ev 10), .run (ev 11), .run (ev 12), .run (ev 13), .run (ev 14),
         .run (ev 15), .run (ev 16), .run (ev 17), .run (ev 18), .run (ev 19),
         .run (ev 20), .run (ev 21), .run (ev 22), .run (ev 23) ] ++ evs_rest) vis) :
    ∃ (T : ExecTrace) (initIds₂₄ : Option BundlePreKeyIds) (tr₂₃_post : ExecTrace)
      (ss₂₄ : List Step) (vs₂₄ : List VisEntry),
      BobActiveReal interp S g
        [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
        (some (randTerm T.length 32)) tr₂₃_post ∧
      NetRandAt interp S g T tr₂₃_post ∧
      tr₂₃_post.Reachable reachability ∧
      StepsWF ss₂₄ tr₂₃_post ∧
      runSteps ss (setupTrace r) = runSteps ss₂₄ tr₂₃_post ∧
      MatchesEventsAt interp r S g initIds₂₄ tr₂₃_post ss₂₄ evs_rest vs₂₄ := by
  dsimp only [List.cons_append, List.nil_append] at hm0
  have hnoBob0 := noBobState_setupTrace r
  obtain ⟨pre0, s0, ss0, _, vs0, hnet0, _, _, _, hreach1, hwf1, hrun0, hrm0, hm1⟩ :=
    matchesEventsAt_run_peel_real (ev_not_rejected 0 (by decide)) hreach0 hwf0 hm0
  have hnoBob1 := alice_step_noBobState_real hnoBob0 hnet0 (ev_alice 0 (by decide)) hrm0
  obtain ⟨pre1, s1, ss1, _, vs1, hnet1, _, _, _, hreach2, hwf2, hrun1, hrm1, hm2⟩ :=
    matchesEventsAt_run_peel_real (ev_not_rejected 1 (by decide)) hreach1 hwf1 hm1
  have hnoBob2 := alice_step_noBobState_real hnoBob1 hnet1 (ev_alice 1 (by decide)) hrm1
  obtain ⟨pre2, s2, ss2, _, vs2, hnet2, _, _, _, hreach3, hwf3, hrun2, hrm2, hm3⟩ :=
    matchesEventsAt_run_peel_real (ev_not_rejected 2 (by decide)) hreach2 hwf2 hm2
  have hnoBob3 := alice_step_noBobState_real hnoBob2 hnet2 (ev_alice 2 (by decide)) hrm2
  obtain ⟨pre3, s3, ss3, v3, vs3, hnet3, _, _, _, hreach4, hwf4, hrun3, hrm3, hm4⟩ :=
    matchesEventsAt_run_peel_real (ev_not_rejected 3 (by decide)) hreach3 hwf3 hm3
  have hinv3 := bob_call3_step_real halice_r hnoBob3 hnet3 hrm3
  obtain ⟨_, _, tr7, ss7, vs7, hinv7', _, hreach7, hwf7, hrun7, hm7⟩ :=
    pingPong_round_real hinv3 hreach4 hwf4 hm4
      (ev_not_rejected 4 (by decide)) (ev_bob_send 4 (by decide))
      (ev_not_rejected 5 (by decide)) (ev_alice 5 (by decide))
      (ev_not_rejected 6 (by decide)) (ev_alice 6 (by decide))
      (ev_not_rejected 7 (by decide)) (ev_bob_recv 7 (by decide))
      ev7_whisper (by decide)
  have hinv7 : BobActiveReal interp S g [⟨4, by decide⟩, ⟨6, by decide⟩] none tr7 :=
    bobActiveReal_forget_dhs hinv7'
  obtain ⟨_, _, tr11, ss11, vs11, hinv11', _, hreach11, hwf11, hrun11, hm11⟩ :=
    pingPong_round_real hinv7 hreach7 hwf7 hm7
      (ev_not_rejected 8 (by decide)) (ev_bob_send 8 (by decide))
      (ev_not_rejected 9 (by decide)) (ev_alice 9 (by decide))
      (ev_not_rejected 10 (by decide)) (ev_alice 10 (by decide))
      (ev_not_rejected 11 (by decide)) (ev_bob_recv 11 (by decide))
      ev11_whisper (by decide)
  have hinv11 : BobActiveReal interp S g
      [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩] none tr11 :=
    bobActiveReal_forget_dhs hinv11'
  obtain ⟨_, _, tr15, ss15, vs15, hinv15', _, hreach15, hwf15, hrun15, hm15⟩ :=
    pingPong_round_real hinv11 hreach11 hwf11 hm11
      (ev_not_rejected 12 (by decide)) (ev_bob_send 12 (by decide))
      (ev_not_rejected 13 (by decide)) (ev_alice 13 (by decide))
      (ev_not_rejected 14 (by decide)) (ev_alice 14 (by decide))
      (ev_not_rejected 15 (by decide)) (ev_bob_recv 15 (by decide))
      ev15_whisper (by decide)
  have hinv15 : BobActiveReal interp S g
      [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩] none tr15 :=
    bobActiveReal_forget_dhs hinv15'
  obtain ⟨_, _, tr19, ss19, vs19, hinv19', _, hreach19, hwf19, hrun19, hm19⟩ :=
    pingPong_round_real hinv15 hreach15 hwf15 hm15
      (ev_not_rejected 16 (by decide)) (ev_bob_send 16 (by decide))
      (ev_not_rejected 17 (by decide)) (ev_alice 17 (by decide))
      (ev_not_rejected 18 (by decide)) (ev_alice 18 (by decide))
      (ev_not_rejected 19 (by decide)) (ev_bob_recv 19 (by decide))
      ev19_whisper (by decide)
  have hinv19 : BobActiveReal interp S g
      [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩]
      none tr19 :=
    bobActiveReal_forget_dhs hinv19'
  obtain ⟨T23, initIds24, tr23, ss24, vs24, hinv23, hnet23, hreach23, hwf23, hrun23, hm23⟩ :=
    pingPong_round_real hinv19 hreach19 hwf19 hm19
      (ev_not_rejected 20 (by decide)) (ev_bob_send 20 (by decide))
      (ev_not_rejected 21 (by decide)) (ev_alice 21 (by decide))
      (ev_not_rejected 22 (by decide)) (ev_alice 22 (by decide))
      (ev_not_rejected 23 (by decide)) (ev_bob_recv 23 (by decide))
      ev23_whisper (by decide)
  change BobActiveReal interp S g
    [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
    (some (randTerm T23.length 32)) tr23 at hinv23
  exact ⟨T23, initIds24, tr23, ss24, vs24, hinv23, hnet23, hreach23, hwf23,
    hrun0.trans (hrun1.trans (hrun2.trans (hrun3.trans
      (hrun7.trans (hrun11.trans (hrun15.trans (hrun19.trans hrun23))))))),
    hm23⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealStep
