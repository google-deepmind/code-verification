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
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepStart -- proof-setup: allow-public-import
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
public import Symbolic.Proofs.Swarm.CREF.RecvWire.FreshStepInit -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonPath
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStampInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBob
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps
import VCVio.EvalDist.ProbabilityNotation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Receiver-Chain Ratchet-Key `Nodup` and `TRRecvFreshAll` on `MatchedPrefix` Runs

Proves `nodup_ratchetKey_of_runTrace_getLocalState` across all stored `TRState` snapshots and
derives `TR.TRRecvFreshAll` on `ModelRun` and `MatchedPrefix` executions.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY.Libsignal.PQXDH (BobHandshakeOut BobKeyHandles PreKeyMsgHandles bobHandshake)

cref_open

open DY DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg receiveSignalMsg ensureReceiverChain
  verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore messageDecrypt messageDecryptSkipped
  messageEncrypt exposeKey exposeSpqr exposeSkipped guardTrace)
open DY.Libsignal.TripleRatchet (SessionInfo KeyComponent RecvChain findRecvChain setRecvChain
  createChain x25519LowOrder)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvHistStep2

variable (interpretation : ExternInterpretation)

/-! ## `Nodup` of `st.recv.map RecvChain.ratchetKey` on `runTraceMoves r₀ ms` -/

private abbrev PRk (st : TRState) : Prop := (st.recv.map RecvChain.ratchetKey).Nodup

private theorem map_ratchetKey_setRecvChain_bsa (chains : List RecvChain) (c' : RecvChain) :
    (setRecvChain chains c').map RecvChain.ratchetKey = chains.map RecvChain.ratchetKey := by
  unfold setRecvChain
  rw [List.map_map]
  apply List.map_congr_left
  intro d _
  dsimp only [Function.comp_def]
  split
  · next hEq => exact (beq_iff_eq.mp hEq).symm
  · rfl

private theorem pRk_setRecvChain {st : TRState} (hst : PRk st) (c' : RecvChain) (spqr' : DY.Bytes) :
    PRk { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  unfold PRk at hst ⊢; dsimp only; rw [map_ratchetKey_setRecvChain_bsa]; exact hst

private theorem pRk_pushRecvChain {st : TRState} {pk rk1 : DY.Bytes} {c : RecvChain}
    (hst : PRk st) (hfind : findRecvChain st.recv pk = none)
    (hhalf : TripleRatchet.recvHalfStep st.toDRState pk = some (rk1, c)) :
    (TripleRatchet.pushRecvChain st.recv c |>.map RecvChain.ratchetKey).Nodup := by
  have hc_pk : c.ratchetKey = pk := by
    unfold TripleRatchet.recvHalfStep at hhalf
    split at hhalf <;> cases hhalf; rfl
  have hnot : pk ∉ st.recv.map RecvChain.ratchetKey := by
    intro hmem
    obtain ⟨d, hd, hdk⟩ := List.mem_map.mp hmem
    have hneq := List.find?_eq_none.mp hfind d hd
    exact hneq (beq_iff_eq.mpr hdk)
  unfold TripleRatchet.pushRecvChain
  rw [List.map_drop, List.map_append, List.map_singleton, hc_pk]
  exact (List.nodup_append.mpr ⟨hst, List.nodup_singleton pk,
    fun x hx y hy => by simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hnot (heq ▸ hx)⟩).drop

theorem traceStatesP_rk_move_next (m : Move) (tr : ExecTrace)
    (htr : TraceStatesP (fun st => (st.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup) tr) :
    TraceStatesP (fun st => (st.recv.map DY.Libsignal.TripleRatchet.RecvChain.ratchetKey).Nodup) (m.next tr) :=
  traceStatesP_move_next (P := PRk) (fun _ _ _ _ _ _ _ _ _ => List.nodup_singleton _)
    (fun _ _ _ _ _ _ _ _ _ _ c c' _ _ spqr' _ _ _ =>
      pRk_setRecvChain (by simp [PRk, TripleRatchet.pushRecvChain, TripleRatchet.maxReceiverChains]) c' spqr')
    (fun _ _ h => h) (fun st pk rk1 _ c hst hfind hhalf => pRk_pushRecvChain hst hfind hhalf)
    (fun _ c' _ _ spqr' _ hst _ => pRk_setRecvChain hst c' spqr') (fun _ _ _ _ _ hst _ => hst)
    m tr htr

/-- Every `st` retrieved via `getLocalState p stateIdx` on `runTraceMoves r₀ ms` has
pairwise distinct receiver-chain ratchet keys (`(st.recv.map RecvChain.ratchetKey).Nodup`). -/
theorem nodup_ratchetKey_of_runTrace_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    (st.recv.map RecvChain.ratchetKey).Nodup :=
  traceStatesP_of_getLocalState (traceStatesP_runTraceMoves traceStatesP_rk_move_next r₀ ms) hst

theorem trRecvFreshAll_snoc_aliceStart_of_reachable {r₀ : ProtocolSetup} {ms : List Move}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (h : TR.TRRecvFreshAll r₀ ms) :
    TR.TRRecvFreshAll r₀ (ms ++ [Move.aliceStart a b idStateIdx regIdxB bh shown]) :=
  TR.trRecvFreshAll_snoc_aliceStart r₀ ms a b idStateIdx regIdxB bh shown h
    (fun L hL rk s hs => TR.trRecvSid_fresh_alice r₀ ms hreach L hL rk s hs)

theorem trRecvFreshAll_snoc_move {r₀ : ProtocolSetup} {ms : List Move} (m : Move) (hsetup : m.isSetup = false)
    (hreach_pre : (runTraceMoves r₀ ms).Reachable reachability)
    (hreach_post : (runTraceMoves r₀ (ms ++ [m])).Reachable reachability)
    (hbob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx shown, m = Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown →
      TR.TRRecvFreshAll r₀ (ms ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown]))
    (h : TR.TRRecvFreshAll r₀ ms) :
    TR.TRRecvFreshAll r₀ (ms ++ [m]) := by
  cases m with
  | setup _ _ _ => cases hsetup
  | aliceStart a b idStateIdx regIdxB bh shown =>
    exact trRecvFreshAll_snoc_aliceStart_of_reachable a b idStateIdx regIdxB bh shown hreach_pre h
  | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
    exact hbob b a kh regIdxA mh pqIdx spqrMsgIdx shown rfl
  | encrypt me stateIdx coinsLen pqIdx wrap =>
    exact TR.trRecvFreshAll_snoc_encrypt_reach me stateIdx coinsLen pqIdx wrap hreach_post h
  | encryptAbort me stateIdx =>
    exact TR.trRecvFreshAll_snoc_encryptAbort me stateIdx h
  | encryptFail me stateIdx coinsLen =>
    exact TR.trRecvFreshAll_snoc_encryptFail me stateIdx coinsLen h
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    exact TR.trRecvFreshAll_snoc_decrypt (fun _ hst => nodup_ratchetKey_of_runTrace_getLocalState hst) hreach_post h
  | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    exact TR.trRecvFreshAll_snoc_decryptSkipped hreach_post h
  | reject draws =>
    exact TR.trRecvFreshAll_snoc_reject r₀ ms draws h
  | compromiseIK p stateIdx =>
    exact TR.trRecvFreshAll_snoc_compromiseIK r₀ ms p stateIdx h
  | compromiseSPK p stateIdx =>
    exact TR.trRecvFreshAll_snoc_compromiseSPK r₀ ms p stateIdx h
  | compromisePQSPK p stateIdx =>
    exact TR.trRecvFreshAll_snoc_compromisePQSPK r₀ ms p stateIdx h
  | compromiseOPK p stateIdx =>
    exact TR.trRecvFreshAll_snoc_compromiseOPK r₀ ms p stateIdx h
  | exposeKey me stateIdx k =>
    exact TR.trRecvFreshAll_snoc_exposeKey me stateIdx k h
  | exposeSpqr me stateIdx =>
    exact TR.trRecvFreshAll_snoc_exposeSpqr me stateIdx h
  | exposeSkipped skIdx =>
    exact TR.trRecvFreshAll_snoc_exposeSkipped skIdx h
  | attackerSend msg =>
    exact TR.trRecvFreshAll_snoc_attackerSend r₀ ms msg h
  | brkDH =>
    exact TR.rfs_snoc_of_pres (TR.rfs_pres_logPQ .BrokenDH) h
  | brkKEM =>
    exact TR.rfs_snoc_of_pres (TR.rfs_pres_logPQ .BrokenKEM) h

theorem trRecvFreshAll_take_of_modelRun {r₀ : ProtocolSetup} {ms₀ : List Move} (hrun : ModelRun r₀ ms₀)
    (hbob : ∀ (i : Nat) b a kh regIdxA mh pqIdx spqrMsgIdx shown,
      ms₀[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown) →
      TR.TRRecvFreshAll r₀ (ms₀.take i) →
      TR.TRRecvFreshAll r₀ (ms₀.take i ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown])) :
    ∀ k ≤ ms₀.length, TR.TRRecvFreshAll r₀ (ms₀.take k)
  | 0, _ => TR.trRecvFreshAll_nil r₀
  | k + 1, hk => by
    have hk_lt : k < ms₀.length := hk
    have htake_succ : ms₀.take (k + 1) = ms₀.take k ++ [ms₀[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
    rw [htake_succ]
    have hm_mem : ms₀[k] ∈ ms₀ := List.getElem_mem hk_lt
    have hsetup : ms₀[k].isSetup = false := hrun.2.1 ms₀[k] hm_mem
    have hreach_pre : (runTraceMoves r₀ (ms₀.take k)).Reachable reachability := hrun.2.2.1.2.2 k
    have hreach_post : (runTraceMoves r₀ (ms₀.take k ++ [ms₀[k]])).Reachable reachability := by
      rw [← htake_succ]
      exact hrun.2.2.1.2.2 (k + 1)
    exact trRecvFreshAll_snoc_move ms₀[k] hsetup hreach_pre hreach_post
      (fun b a kh regIdxA mh pqIdx spqrMsgIdx shown hm_eq =>
        hbob k b a kh regIdxA mh pqIdx spqrMsgIdx shown ((List.getElem?_eq_getElem hk_lt).trans (congrArg some hm_eq))
          (trRecvFreshAll_take_of_modelRun hrun hbob k (Nat.le_of_lt hk_lt)))
      (trRecvFreshAll_take_of_modelRun hrun hbob k (Nat.le_of_lt hk_lt))

/-- Full-run `TR.TRRecvFreshAll r₀ ms₀` from `ModelRun r₀ ms₀` and the `bobStart` step. -/
theorem trRecvFreshAll_of_modelRun {r₀ : ProtocolSetup} {ms₀ : List Move} (hrun : ModelRun r₀ ms₀)
    (hbob : ∀ (i : Nat) b a kh regIdxA mh pqIdx spqrMsgIdx shown,
      ms₀[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown) →
      TR.TRRecvFreshAll r₀ (ms₀.take i) →
      TR.TRRecvFreshAll r₀ (ms₀.take i ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown])) :
    TR.TRRecvFreshAll r₀ ms₀ := by
  simpa [List.take_length] using trRecvFreshAll_take_of_modelRun hrun hbob ms₀.length (Nat.le_refl _)

/-! ## `bobStart` Base-Key Freshness under `MatchedPrefix` and `PathFaithful` -/

private theorem bobHandshake_run_ek_sent_bsa {T : ExecTrace} {b a : Participant}
    {kh : BobKeyHandles} {regIdxA ekIdx ctIdx : Nat}
    {o : BobHandshakeOut} (ho : ((bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o) :
    T.getMessageSentAt ekIdx = some o.ek := by
  classical
  let Goal : Prop := T.getMessageSentAt ekIdx = some o.ek
  let Inv (t : ExecTrace) : Prop := t = T ∨ Goal
  let f (o' : BobHandshakeOut) : Traceful Unit :=
    if o' = o then Random.genRand 32 >>= fun _ => pure () else pure ()
  have hstep : Inv (((bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run T).2.val) := by
    refine Symbolic.Swarm.COMPOSED.CompTrace.bind_bobHandshake_at b a kh regIdxA ekIdx ctIdx T
      (Or.inl rfl) (fun _ _ _ _ _ _ ek _ _ _ _ _ _ _ _ hek _ _ _ => ?_)
    dsimp only [f]; split
    · next heq =>
      refine Or.inr ?_
      subst heq
      show T.getMessageSentAt ekIdx = some ek
      simp only [DY.Trace.getMessageSentAt_eq_1]
      unfold Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt at hek
      rw [hek]
    · refine Or.inl ?_
      rw [DY.Traceful.run_pure]
  have htr_eq : (((Random.genRand 32 >>= fun _ => pure () : Traceful Unit).run T).2.val) =
      T.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32) := by
    simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
      DY.Traceful.run_pure]
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, ho] at hstep
  dsimp only at hstep
  rw [TR.bobHandshake_run_snd] at hstep
  dsimp only [f] at hstep
  rw [ite_eq_left_iff.mpr fun h => absurd rfl h, htr_eq] at hstep
  rcases hstep with heq | hgoal
  · have hlen := congrArg Trace.length heq
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen
  · exact hgoal

private theorem preKeyRecvOpkMatches_baseKey_bsa {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {wire : HwBytes} {ek : DY.Bytes} {rest : List DY.Bytes}
    (h : PreKeyRecvOpkMatches interpretation r S g wire (ek :: rest)) :
    ∃ p, parsePreKeyWire wire = some p ∧ p.baseKey.take 33 = ecKey (gamma interpretation S g ek) := by
  match rest, h with
  | [_, _], ⟨⟨p, hp, hb, _⟩, _⟩ => exact ⟨p, hp, hb⟩
  | [_, _, _], ⟨⟨p, hp, hb, _⟩, _⟩ => exact ⟨p, hp, hb⟩

private theorem vis_bobStart_cons_of_pos_bsa {b a : Participant}
    {kh : BobKeyHandles} {regIdxA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {shown : Nat} {tr : ExecTrace} (hsh : 1 ≤ shown) :
    ∃ tail, (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis tr =
        ⟨.recv, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList, .preKeyRecv, none⟩ :: tail := by
  obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩
  exact ⟨_, by rw [xpl_vis_eq, xpl_ownVis, bobVis, List.cons_append, List.take_succ_cons, List.cons_append]⟩

private theorem callStarts_length_of_forall₂_bsa {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {τ : List MachineEvent} {vs : List VisEntry}, List.Forall₂ (EventMatchesEntry interpretation r S g) τ vs →
      (callStarts τ).length = callCount vs
  | [], [], .nil => rfl
  | e :: τ, v :: vs, .cons h head_tl => by
    have ih := callStarts_length_of_forall₂_bsa head_tl
    have hkind : eventKind e = v.kind := h.1
    dsimp only [callStarts, callCount] at ih ⊢
    rw [List.filter_cons, List.filter_cons, hkind]
    cases (v.kind == VisEventKind.recv || v.kind == VisEventKind.pt) <;> simp [ih]

theorem bobStart_ek_not_mem_bobDoneBaseKeys_of_matchedPrefix_pathFaithful
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} {i : Nat}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {shown : Nat}
    {o : BobHandshakeOut} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hpath : PathFaithful interpretation r S g ms τ)
    (hmi : ms[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown))
    (ho : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run (runTraceMoves r (ms.take i))).1 = some o) :
    o.ek ∉ bobDoneBaseKeys (runTraceMoves r (ms.take i)) := by
  intro hmem
  have hlt : i < ms.length := (List.getElem?_eq_some_iff.mp hmi).1
  set m := Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown with hm_def
  have hdrop : ms.drop i = m :: ms.drop (i + 1) := by
    rw [← List.cons_getElem_drop_succ (h := hlt)]
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hmi
    rw [hmi]
  have hms : ms = ms.take i ++ (m :: ms.drop (i + 1)) := by
    rw [← hdrop, List.take_append_drop]
  have hvis_split : runVis r ms = runVis r (ms.take i) ++ (m.vis (runTraceMoves r (ms.take i)) ++
        (runMoves (ms.drop (i + 1)) (m.next (runTraceMoves r (ms.take i)))).2) := by
    conv_lhs => rw [hms]
    rw [runVis_append, runMoves_cons_snd]
  have hanc := hmp.2.1.2.2.1.2.1
  rw [hms, b5_movesAnchored_append] at hanc
  have hsh : 1 ≤ shown := hanc.2.1.1
  obtain ⟨tail, hcons⟩ := vis_bobStart_cons_of_pos_bsa
    (b := b) (a := a) (kh := kh) (regIdxA := regIdxA) (mh := mh) (pqIdx := pqIdx)
    (spqrMsgIdx := spqrMsgIdx) (tr := runTraceMoves r (ms.take i)) hsh
  have hfull := hmp.2.2.2.2.2
  rw [hvis_split, hcons, List.cons_append] at hfull
  have hlen_full := hfull.length_eq
  have hle_vis : (runVis r (ms.take i)).length ≤ τ.length := by
    rw [hlen_full, List.length_append]
    omega
  have hτ_split : τ = τ.take (runVis r (ms.take i)).length ++ τ.drop (runVis r (ms.take i)).length :=
    (List.take_append_drop _ τ).symm
  rw [hτ_split] at hfull
  have hlen_take : (τ.take (runVis r (ms.take i)).length).length = (runVis r (ms.take i)).length :=
    List.length_take_of_le hle_vis
  obtain ⟨hF₁, hF₂⟩ := xpl_forall₂_append_split hlen_take hfull
  rcases hdrop_τ : τ.drop (runVis r (ms.take i)).length with _ | ⟨e, τ₂⟩
  · rw [hdrop_τ] at hF₂; cases hF₂
  · rw [hdrop_τ] at hF₂
    cases hF₂ with
    | cons hEME _ =>
      have hkind : eventKind e = .recv := hEME.1
      cases e <;> try cases hkind
      rename_i wire
      have hek_sent := bobHandshake_run_ek_sent_bsa ho
      have hrec_cons : received (runTraceMoves r (ms.take i)) [mh.ek, mh.ct, mh.msg] ++
          (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList =
          o.ek :: (received (runTraceMoves r (ms.take i)) [mh.ct, mh.msg] ++
            (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList) := by
        simp [received, hek_sent]
      have hmatch : PreKeyRecvOpkMatches interpretation r S g wire
          (received (runTraceMoves r (ms.take i)) [mh.ek, mh.ct, mh.msg] ++
            (bobOpkPk b kh (runTraceMoves r (ms.take i))).toList) := hEME.2
      rw [hrec_cons] at hmatch
      obtain ⟨p, hp, hbk⟩ := preKeyRecvOpkMatches_baseKey_bsa interpretation hmatch
      have hcs_split : callStarts τ =
          callStarts (τ.take (runVis r (ms.take i)).length) ++ (.recv wire :: callStarts τ₂) := by
        conv_lhs => rw [hτ_split, hdrop_τ]
        unfold callStarts
        rw [List.filter_append]
        rfl
      have hcc_eq : (callStarts (τ.take (runVis r (ms.take i)).length)).length = callCount (runVis r (ms.take i)) :=
        callStarts_length_of_forall₂_bsa interpretation hF₁
      have hcall : (callStarts τ)[callCount (runVis r (ms.take i))]? = some (.recv wire) := by
        rw [hcs_split, ← hcc_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      exact TR.G1.Spine.not_bobStart_of_bobDone hpath hmi hcall hp ⟨o.ek, hmem, hbk.symm⟩ rfl

theorem bobStart_sid_fresh_of_matchedPrefix_pathFaithful
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} {i : Nat}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {shown : Nat} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hpath : PathFaithful interpretation r S g ms τ)
    (hmi : ms[i]? = some (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown)) :
    ∀ o, ((bobHandshake b a kh regIdxA mh.ek mh.ct).run (runTraceMoves r (ms.take i))).1 = some o →
      ∀ (rkey : DY.Bytes),
        let s : SessionInfo := ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
        TR.rfs_NoRecvEv (runTraceMoves r (ms.take i)) s ∧ TR.rfs_NoStored (runTraceMoves r (ms.take i)) s := by
  intro o ho rkey
  have hreach : (runTraceMoves r (ms.take i)).Reachable reachability := hmp.2.1.2.2.1.2.2 i
  have hek := bobStart_ek_not_mem_bobDoneBaseKeys_of_matchedPrefix_pathFaithful interpretation hmp hpath hmi ho
  exact TR.bobStart_sid_fresh hreach ho hek rkey

theorem trRecvFreshAll_of_matchedPrefix_pathFaithful
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hpath : PathFaithful interpretation r S g ms τ) :
    TR.TRRecvFreshAll r ms :=
  trRecvFreshAll_of_modelRun hmp.2.1 (fun i b a kh regIdxA mh pqIdx spqrMsgIdx shown hmi hpre =>
      TR.trRecvFreshAll_snoc_bobStart r (ms.take i) b a kh regIdxA mh pqIdx spqrMsgIdx shown hpre
        (bobStart_sid_fresh_of_matchedPrefix_pathFaithful interpretation hmp hpath hmi))

/-- Full-run `TR.TRRecvFreshAll r ms` from `MatchedPrefix`. -/
theorem trRecvFreshAll_of_matchedPrefix
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ) :
    TR.TRRecvFreshAll r ms :=
  trRecvFreshAll_of_matchedPrefix_pathFaithful interpretation hmp hmp.2.2.2.1

end Symbolic.Swarm.CREF
