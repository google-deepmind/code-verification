/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealPtDead

/-!
# `{interp}`-Polymorphic CLI Bridge Cuts & Full-Trace Refutation for `Cheval26WeakStateIdx1`

Proves `no_coinSplit_matchedPrefix_real`, `not_knownBaseKey_cli_8_real`,
`not_knownBaseKey_cli_16_real`, `explainsCli_take8_cut_real`, and `explainsCli_take16_cut_real`
without pinning `interp` to `compI0`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBridgeCuts

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (coinSplit_nonRng_cons coinSplit_rng_cons)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead (rpk_blk_cut_eq_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge
  (acceptAt cliCoins0 cliCoins0_length cliCoins2 cliCoins2_eq_fast cliCoins4 cliCoins4_length
   cliTrace coinSplit_callStarts_eq init_blk_cut_eq init_draws_cliCoins0_eq init_draws_cliCoins4_eq
   map_rng_kind_local map_rng_snoc_send_kind_local rngAt)
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem coinSplit_no_leak_local {σ τ : List MachineEvent}
    (hcs : CoinSplit σ τ) (hσ : ∀ e ∈ σ, eventKind e ≠ .leak) :
    ∀ e ∈ τ, eventKind e ≠ .leak := by
  induction hcs with
  | nil => intro _ h; nomatch h
  | keep _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hσ _ (List.mem_cons_self ..)
    · exact ih (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) e he'
  | split _ _ _ ih =>
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · rw [map_rng_kind_local e h1]; decide
    · exact ih (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) e h2

private theorem cliTrace_no_leak_local : ∀ e ∈ cliTrace, eventKind e ≠ .leak := by
  decide

private theorem rs_eq_singleton_rng_of_rpk_real {i : ExternInterpretation}
    (r : Records) (S : Sem) (g : Ghost) (τ₀ : List MachineEvent)
    (b_wire b_pt : HwBytes) (rs : List MachineEvent) (ms : List Move) (p : PreKeyFields)
    (hrs : ∀ e ∈ rs, eventKind e = .rng)
    (hw : b_wire.head? = some 3#8) (hp : parsePreKeyWire b_wire = some p)
    (hnk : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₀ τ₀ →
      ¬ DY.Libsignal.Composed.Refinement.KnownBaseKey i r S g ms₀ p)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      (τ₀ ++ (.recv b_wire :: rs ++ [.accept b_pt]))) :
    ∃ b_rng : HwBytes, rs = [.rng b_rng] := by
  have hhead : ∀ e ∈ ((.recv b_wire :: (rs ++ [.accept b_pt])) : List MachineEvent).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp at he; subst he; exact Or.inl rfl
  have htail : ∀ e ∈ ((.recv b_wire :: (rs ++ [.accept b_pt])) : List MachineEvent).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [List.tail_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · rw [hrs e he]; exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by nofun, by nofun, by nofun⟩
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      (τ₀ ++ (.recv b_wire :: (rs ++ [.accept b_pt]))) := by simpa using hmp
  obtain ⟨ms₀, δ, hms, hmp₀, hfor⟩ :=
    matchedPrefix6_split hmp' hhead (matchedPrefix6_prefix_reachable hmp')
  have hB : XplBlock6 i r S g ms₀ δ _ (.recv b_wire :: (rs ++ [.accept b_pt])) :=
    ⟨hmp₀, hms ▸ hmp'.2.1, hfor⟩
  obtain ⟨pre₁, m, post₁, rfl, hpre, ⟨_, _, hm⟩, _⟩ := xpl6_oneMove hB hhead (by simp) htail
  obtain ⟨tr_pre, htr_pre⟩ : ∃ tr_pre, (runMoves pre₁ (runTraceMoves r ms₀)).1 = tr_pre := ⟨_, rfl⟩
  rw [htr_pre] at hm
  have hbob_eq := htr_pre ▸ bobDoneBaseKeys_runMoves_of_movesFrom (runTraceMoves r ms₀) pre₁ hpre
  have hact : ActorIn ((moveActor m).getD r.bob) m := by
    unfold ActorIn; rcases moveActor m with _ | _ <;> simp
  obtain ⟨v_acc, hv_acc, hev_acc⟩ :=
    xpl_forall₂_mem_left hm (.accept b_pt) (by simp)
  have hk_acc : v_acc.kind = .accept := by rw [xpl_kind_of_matches hev_acc]; rfl
  rcases xpl_accept_by m tr_pre hv_acc hk_acc hact with hbob | hdec
  · unfold BobStartBy at hbob
    cases m with
    | bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown =>
      obtain ⟨w_ok⟩ := CompSetupSecrecy.bobStart_accept_ok hv_acc hk_acc
      have hm_next : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr_pre =
          PtPrefixInv78a.bobStartTr tr_pre b a w_ok :=
        PtPrefixInv78a.bobStart_next_eq w_ok
      have hnr : newRandoms tr_pre
          ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr_pre) =
          [(randTerm tr_pre.length 32, 32)] := by
        rw [hm_next]
        have hlt : tr_pre.length < (PtPrefixInv78a.bobStartTr tr_pre b a w_ok).length :=
          PtPrefixInv78a.length_lt_bobStartTr w_ok
        obtain ⟨k, hk⟩ :
            ∃ k, (PtPrefixInv78a.bobStartTr tr_pre b a w_ok).length - tr_pre.length = k + 1 :=
          ⟨(PtPrefixInv78a.bobStartTr tr_pre b a w_ok).length - tr_pre.length - 1, by omega⟩
        unfold newRandoms newIndices
        rw [hk, List.range'_succ, List.filterMap_cons,
          PtPrefixInv78a.at?_rnd_bobStartTr w_ok tr_pre.length]
        simp only [↓reduceIte, Option.map_some, List.cons.injEq, true_and]
        rw [List.filterMap_eq_nil_iff]; intro j hj; rw [List.mem_range'_1] at hj
        have hj_ne : j ≠ tr_pre.length := by omega
        rw [PtPrefixInv78a.at?_rnd_bobStartTr w_ok j]
        simp only [hj_ne, ↓reduceIte, Option.map_eq_none_iff]
        exact Symbolic.Swarm.CREF.at?_ge_length tr_pre (by omega)
      have hexp : exposures tr_pre
          ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr_pre) = [] :=
        exposures_nil_of_not_leakKind rfl (fun h => nomatch h)
      rcases hpt : receivedPlaintext tr_pre
          ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr_pre) with _ | pt_m
      · exfalso
        have hvis0 : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis tr_pre =
            ([⟨.recv, received tr_pre [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr_pre).toList,
                .preKeyRecv, none⟩,
              rngEntry (randTerm tr_pre.length 32)] : List VisEntry).take shown := by
          rw [xpl_vis_eq, hexp, List.append_nil]; dsimp only [xpl_ownVis, bobVis]; rw [hnr, hpt]; rfl
        rw [hvis0] at hv_acc
        rcases List.mem_cons.mp (List.mem_of_mem_take hv_acc) with rfl | h1
        · cases hk_acc
        · rw [List.mem_singleton] at h1; subst h1; cases hk_acc
      · have hvis : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis tr_pre =
            ([⟨.recv, received tr_pre [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr_pre).toList,
                .preKeyRecv, none⟩,
              rngEntry (randTerm tr_pre.length 32),
              ⟨.accept, [pt_m], .single,
                eventIdx isBobDone tr_pre
                  ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).next tr_pre)⟩] :
                List VisEntry).take shown := by
          rw [xpl_vis_eq, hexp, List.append_nil]; dsimp only [xpl_ownVis, bobVis]; rw [hnr, hpt]; rfl
        rw [hvis] at hm
        rcases rs with _ | ⟨e₁, _ | ⟨e₂, _⟩⟩
        · rcases shown with _ | _ | _
          · cases hm
          · cases hm with | cons _ hm₁ => cases hm₁
          · cases hm with | cons _ hm₁ => cases hm₁ with | cons hm_rng _ =>
              have hk := hm_rng.1; simp [eventKind, rngEntry] at hk
        · have hk1 := hrs e₁ (List.mem_cons_self ..)
          cases e₁ <;> try cases hk1
          exact ⟨_, rfl⟩
        · have hlen := hm.length_eq
          simp only [List.cons_append, List.length_cons, List.length_append,
            List.length_take, List.length_nil] at hlen
          omega
    | _ => exact False.elim hbob
  · exfalso
    obtain ⟨v, _, hv, _, hvu⟩ := xpl_forall₂_cons_left hm
    have hv_mem : v ∈ m.vis tr_pre := by rw [hvu]; exact List.mem_cons_self ..
    have hvk : v.kind = .recv := hv.1.symm
    rw [xpl_vis_eq] at hv_mem
    rcases List.mem_append.1 hv_mem with hown | hexp
    · unfold DecryptBy at hdec
      cases m with
      | decrypt _ _ _ _ _ wrapped | decryptSkipped _ _ _ _ _ _ wrapped =>
        dsimp only [xpl_ownVis, decVis] at hown
        rcases List.mem_append.1 hown with h12 | h3
        · rcases List.mem_append.1 h12 with h1 | h2
          · obtain ⟨b_msg, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h1)
            cases wrapped
            · exact not_eventMatchesEntry_whisper_of_head i r S g b_wire [b_msg] none hw hv
            · refine preKeyInner_rejected_of_foreign i r S g b_wire p
                (sessionBaseKeys tr_pre _) [b_msg] none hp ?_ hv
              exact fun ek hek hbk =>
                hnk ms₀ hmp₀ ⟨ek, hbob_eq ▸ mem_bobDoneBaseKeys_of_mem_sessionBaseKeys hek, hbk⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h2; cases hvk
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h3); cases hvk
      | _ => exact False.elim hdec
    · have hk := xpl_exposures_kind hexp; rw [hvk] at hk; cases hk

private theorem allSentNet_xplBlock_send_rs_local
    {n₀ : Nat} {P : DY.Bytes → Prop} {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms₀ δ : List Move} {acc : List MachineEvent} {pt0 w : HwBytes} {rs : List MachineEvent}
    {q₀ : PreKeyFields}
    (hB : XplBlock6 i r S g ms₀ δ acc (.pt pt0 :: (rs ++ [.send w])))
    (hrs : ∀ e ∈ rs, eventKind e = .rng)
    (hw : w.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hlen : w.length < 2 ^ 63)
    (hq₀ : parsePreKeyWire w = some q₀)
    (htr : AllSentNet n₀ P (runTraceMoves r ms₀))
    (hpw : ∀ raw, gamma i S g raw = q₀.message → P raw) :
    AllSentNet n₀ P (runTraceMoves r (ms₀ ++ δ)) := by
  have hhead : ∀ e ∈ ((.pt pt0 :: (rs ++ [.send w])) : List MachineEvent).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp at he; subst he; exact Or.inr rfl
  have htail : ∀ e ∈ ((.pt pt0 :: (rs ++ [.send w])) : List MachineEvent).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [List.tail_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · rw [hrs e he]; exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by nofun, by nofun, by nofun⟩
  obtain ⟨pre, m, post, rfl, hpre_inv, ⟨_, _, hm⟩, hpost_inv⟩ := xpl6_oneMove hB hhead (by simp) htail
  let tr_pre := (runMoves pre (runTraceMoves r ms₀)).1
  have htr_pre : AllSentNet n₀ P tr_pre := allSentNet_runMoves_of_movesFrom hpre_inv htr
  obtain ⟨me, sIdx, cl, pq, wrap, rfl, _, hwrap_none, hm_vis⟩ :=
    PtPrefixInv38.invert_send_rs_move_opt hm
  rcases wrap with _ | ⟨e, c'⟩
  · exact False.elim (hw (hwrap_none rfl))
  · have htr_m : AllSentNet n₀ P ((Move.encrypt me sIdx cl pq (some (e, c'))).next tr_pre) :=
      allSentNet_encrypt me sIdx cl pq (some (e, c')) tr_pre htr_pre (fun raw hls => by
        obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hm_vis (.send w) (by simp)
        have hvk : v.kind = .send := xpl_kind_of_matches hev
        unfold encVis at hv; simp only [↓reduceIte, List.mem_append] at hv
        rcases hv with hd | hsnd
        · rcases encDraws_kind _ hd with hk | hk <;> (rw [hvk] at hk; cases hk)
        · unfold encSend at hsnd; rw [hls, List.mem_singleton] at hsnd; subst hsnd
          obtain ⟨_, hsm⟩ : CompRPreKeyWire.SendMatchesMoves i r S g w (received tr_pre [e, c'] ++ [raw]) := hev.2
          have hgamma : gamma i S g raw = q₀.message := by
            match received tr_pre [e, c'], hsm with
            | [_, _], ⟨_, _, _, _, hw'⟩ =>
              exact (CompRPreKeyWire.parsePreKeyWire_preKeyWire_inv hw' hlen hq₀).2.2.2.symm
            | [], hsm => exact (hsm : False).elim
            | [_], hsm => exact (hsm : False).elim
            | _ :: _ :: _ :: t, hsm => cases t <;> exact (hsm : False).elim
          exact hpw raw hgamma)
    rw [Symbolic.Swarm.CREF.runTrace_append, runMoves_append_fst, runMoves_cons_fst]
    exact allSentNet_runMoves_of_movesFrom hpost_inv htr_m

theorem no_coinSplit_matchedPrefix_real {interp : ExternInterpretation}
    {r : Records} {S : Sem} {who : List Participant} {g : Ghost} {ms : List Move}
    {τhw : List MachineEvent}
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hcs : CoinSplit cliTrace τhw)
    (hmp : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S who g ms τhw) : False := by
  have hno_leak : ∀ e ∈ τhw, eventKind e ≠ .leak :=
    coinSplit_no_leak_local hcs cliTrace_no_leak_local
  have htr_eq : cliTrace =
      [.recv (wireAt 0), .rng cliCoins0,
       .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40),
       .recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42),
       .recv (wireAt 43), .rng cliCoins4,
       .pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80),
       .recv (wireAt 81), .rng (rngAt 82), .accept (acceptAt 83)] := rfl
  rw [htr_eq] at hcs
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs
  obtain ⟨p0, τ2, _, _, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  obtain ⟨p1, τ4, _, _, rfl, hcs4⟩ := coinSplit_rng_cons hcs3
  obtain ⟨τ5, rfl, hcs5⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs4
  obtain ⟨τ6, rfl, hcs6⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs5
  obtain ⟨p2, τ7, _, _, rfl, hcs7⟩ := coinSplit_rng_cons hcs6
  obtain ⟨τ8, rfl, hcs8⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs7
  obtain ⟨τ9, rfl, hcs9⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs8
  obtain ⟨p3, τ10, _, _, rfl, hcs10⟩ := coinSplit_rng_cons hcs9
  obtain ⟨τ11, rfl, hcs11⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs10
  obtain ⟨τ12, rfl, hcs12⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs11
  obtain ⟨p4, τ13, _, _, rfl, hcs13⟩ := coinSplit_rng_cons hcs12
  obtain ⟨τ14, rfl, hcs14⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs13
  obtain ⟨p5, τ15, _, _, rfl, hcs15⟩ := coinSplit_rng_cons hcs14
  obtain ⟨τ16, rfl, hcs16⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs15
  obtain ⟨τ17, rfl, hcs17⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs16
  obtain ⟨p6, τ18, _, _, rfl, hcs18⟩ := coinSplit_rng_cons hcs17
  obtain ⟨τ19, rfl, hcs19⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs18
  cases hcs19
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  let b3 : List MachineEvent := .recv (wireAt 40) :: p3.map .rng ++ [.accept (acceptAt 42)]
  let b4 : List MachineEvent := .recv (wireAt 43) :: p4.map .rng
  let b5 : List MachineEvent := .pt (ptAt 78) :: (p5.map .rng ++ [.send (sendAt 80)])
  let b6 : List MachineEvent := .recv (wireAt 81) :: p6.map .rng ++ [.accept (acceptAt 83)]
  have hmp_cref : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) ++ b6) := by
    have h0 := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
    simpa [b0, b1, b2, b3, b4, b5, b6, List.append_assoc] using h0
  have hno_leak' : ∀ e ∈ ((((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) ++ b6), eventKind e ≠ .leak := by
    intro e he; apply hno_leak e; simpa [b0, b1, b2, b3, b4, b5, b6, List.append_assoc] using he
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  obtain ⟨p80, hp80⟩ := sendAt80_parses
  obtain ⟨p81, hp81⟩ := wireAt81_parses
  have hp40_bk : p40.baseKey.take 33 = ecKey ek1PubKey := baseKey_of_map wireAt40_baseKey hp40
  have hp81_bk : p81.baseKey.take 33 = ecKey ek2PubKey := baseKey_of_map wireAt81_baseKey hp81
  have hb0 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ b0 →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h; have h' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ([] ++ b0) := h
    obtain ⟨ms_nil, δ₀, rfl, hmp_nil, hfor₀⟩ :=
      matchedPrefix6_split h' (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl)
        (matchedPrefix6_prefix_reachable h')
    exact allBobDone_xplBlock_ini ⟨hmp_nil, h.2.1, hfor₀⟩ map_rng_kind_local
      (allBobDone_matchedPrefix_nil hmp_nil)
  have hb1 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ (b0 ++ b1) →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h
    obtain ⟨ms_0, δ₁, rfl, hmp_0, hfor₁⟩ :=
      matchedPrefix6_split h (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl)
        (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_send ⟨hmp_0, h.2.1, hfor₁⟩ map_rng_snoc_send_kind_local (hb0 ms_0 hmp_0)
  have hb2 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ((b0 ++ b1) ++ b2) →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h
    obtain ⟨ms_1, δ₂, rfl, hmp_1, hfor₂⟩ :=
      matchedPrefix6_split h (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl)
        (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_send ⟨hmp_1, h.2.1, hfor₂⟩ map_rng_snoc_send_kind_local (hb1 ms_1 hmp_1)
  have hnk40 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ((b0 ++ b1) ++ b2) →
      ¬ KnownBaseKey interp r S g ms₀ p40 := fun ms₀ h => not_knownBaseKey_of_allBobDone_false (hb2 ms₀ h)
  have hb3 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ (((b0 ++ b1) ++ b2) ++ b3) →
      AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey) (runTraceMoves r ms₀) := by
    intro ms₀ h
    obtain ⟨c3, hc3⟩ := rs_eq_singleton_rng_of_rpk_real r S g ((b0 ++ b1) ++ b2)
      (wireAt 40) (acceptAt 42) (p3.map .rng) ms₀ p40 map_rng_kind_local wireAt40_head? hp40 hnk40 h
    have hb3_eq : b3 = [.recv (wireAt 40), .rng c3, .accept (acceptAt 42)] := by dsimp [b3]; rw [hc3]; rfl
    rw [hb3_eq] at h
    exact allBobDone_matchedPrefix_rpk wireAt40_head? hp40 hnk40
      (fun m₀ hm₀ => allBobDone_of_bobDoneBaseKeys
        fun ek hek => False.elim (bobDoneBaseKeys_of_allBobDone (hb2 m₀ hm₀) ek hek))
      (fun ek hek => by rw [hek, hp40_bk]) h
  have hb4 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ((((b0 ++ b1) ++ b2) ++ b3) ++ b4) →
      AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey) (runTraceMoves r ms₀) := by
    intro ms₀ h
    obtain ⟨ms_3, δ_4, rfl, hmp_3, hfor_4⟩ :=
      matchedPrefix6_split h (by intro e he; simp [b4] at he; subst he; exact Or.inl rfl)
        (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_ini ⟨hmp_3, h.2.1, hfor_4⟩ map_rng_kind_local (hb3 ms_3 hmp_3)
  have hb5 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) →
      AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey) (runTraceMoves r ms₀) := by
    intro ms₀ h
    obtain ⟨ms_4, δ_5, rfl, hmp_4, hfor_5⟩ :=
      matchedPrefix6_split h (by intro e he; simp [b5] at he; subst he; exact Or.inr rfl)
        (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_send ⟨hmp_4, h.2.1, hfor_5⟩ map_rng_snoc_send_kind_local (hb4 ms_4 hmp_4)
  have hnk81 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) →
      ¬ KnownBaseKey interp r S g ms₀ p81 :=
    fun ms₀ h => wireAt81_not_knownBaseKey_of_allBobDone_ek1 hp81 (hb5 ms₀ h)
  obtain ⟨c6, hc6⟩ := rs_eq_singleton_rng_of_rpk_real r S g (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5)
    (wireAt 81) (acceptAt 83) (p6.map .rng) ms p81 map_rng_kind_local wireAt81_head? hp81 hnk81 hmp_cref
  have hb6_eq : b6 = [.recv (wireAt 81), .rng c6, .accept (acceptAt 83)] := by dsimp [b6]; rw [hc6]; rfl
  have hmp_rpk6 : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) ++ [.recv (wireAt 81), .rng c6, .accept (acceptAt 83)]) := by
    rwa [← hb6_eq]
  obtain ⟨ms₈₁, pre6, post6, b_6, a_6, kh_6, regIdxA_6, mh_6, pqIdx_6, spqrMsgIdx_6, shown_6,
      hms_eq, hmp₈₁, _, hpre6_inv, _, _, hm6⟩ :=
    BobDone.matchedPrefix_rpk_bobStart_only interp r S g (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5)
      (wireAt 81) c6 (acceptAt 83) ms p81 wireAt81_head? hp81 hnk81 hmp_rpk6
  obtain ⟨ms₇₈, δ₅, rfl, hmp₇₈, hfor₅⟩ :=
    matchedPrefix6_split hmp₈₁ (by intro e he; simp [b5] at he; subst he; exact Or.inr rfl)
      (matchedPrefix6_prefix_reachable hmp₈₁)
  obtain ⟨ms₄₃, δ₄, rfl, hmp₄₃, hfor₄⟩ :=
    matchedPrefix6_split hmp₇₈ (by intro e he; simp [b4] at he; subst he; exact Or.inl rfl)
      (matchedPrefix6_prefix_reachable hmp₇₈)
  obtain ⟨c3, hc3⟩ := rs_eq_singleton_rng_of_rpk_real r S g ((b0 ++ b1) ++ b2)
    (wireAt 40) (acceptAt 42) (p3.map .rng) ms₄₃ p40 map_rng_kind_local wireAt40_head? hp40 hnk40 hmp₄₃
  have hb3_eq : b3 = [.recv (wireAt 40), .rng c3, .accept (acceptAt 42)] := by dsimp [b3]; rw [hc3]; rfl
  have hmp₄₃_rpk : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₄₃
      (((b0 ++ b1) ++ b2) ++ [.recv (wireAt 40), .rng c3, .accept (acceptAt 42)]) := by rwa [← hb3_eq]
  obtain ⟨ms₄₀, pre3, post3, b_3, a_3, kh_3, regA_3, mh_3, pqIdx_3, spqrMsgIdx_3, shown_3,
      hms₄₃_eq, hmp₄₀, _, hpre3_inv, hpost3_inv, _, hm3⟩ :=
    BobDone.matchedPrefix_rpk_bobStart_only interp r S g ((b0 ++ b1) ++ b2)
      (wireAt 40) c3 (acceptAt 42) ms₄₃ p40 wireAt40_head? hp40 hnk40 hmp₄₃_rpk
  have h40_ad : ∃ ek₀, AllAliceDone (· = ek₀) (runTraceMoves r ms₄₀) := by
    obtain ⟨ms₃₈, δ₂, rfl, hmp₃₈, hfor₂⟩ :=
      matchedPrefix6_split hmp₄₀ (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl)
        (matchedPrefix6_prefix_reachable hmp₄₀)
    obtain ⟨ms₃₅, δ₁, rfl, hmp₃₅, hfor₁⟩ :=
      matchedPrefix6_split hmp₃₈ (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl)
        (matchedPrefix6_prefix_reachable hmp₃₈)
    have hNe := CompSetupSecrecy.alice_ne_bob_of_modelRun hmp₃₅.2.1
    have hmp₃₅' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₃₅ ([] ++ b0) := hmp₃₅
    obtain ⟨ms₀, δ₀, rfl, hmp₀, hfor₀⟩ :=
      matchedPrefix6_split hmp₃₅' (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl)
        (matchedPrefix6_prefix_reachable hmp₃₅')
    have hnil : AllAliceDone (fun _ => False) (runTraceMoves r ms₀) := by
      rw [xpl_runTrace_eq]
      exact allAliceDone_of_movesFrom_invisible
        (BobDone.movesFrom_invisibleNoEffect_of_matchedPrefix_nil hmp₀) (allAliceDone_setupTrace hNe _)
    obtain ⟨ek₀, h₃₅⟩ := allAliceDone_xplBlock_ini ⟨hmp₀, hmp₃₅.2.1, hfor₀⟩ map_rng_kind_local hnil
    exact ⟨ek₀, allAliceDone_xplBlock_send ⟨hmp₃₈, hmp₄₀.2.1, hfor₂⟩ map_rng_snoc_send_kind_local
      (allAliceDone_xplBlock_send ⟨hmp₃₅, hmp₃₈.2.1, hfor₁⟩ map_rng_snoc_send_kind_local h₃₅)⟩
  obtain ⟨ek₀, h40_ad⟩ := h40_ad
  have htr3_eq : (runMoves pre3 (runTraceMoves r ms₄₀)).1 = runTraceMoves r (ms₄₀ ++ pre3) :=
    (Symbolic.Swarm.CREF.runTrace_append r ms₄₀ pre3).symm
  have htr3_pre : AllAliceDone (· = ek₀) (runTraceMoves r (ms₄₀ ++ pre3)) :=
    htr3_eq ▸ allAliceDone_of_movesFrom_invisible hpre3_inv h40_ad
  have hno_leak43 : ∀ e ∈ (((b0 ++ b1) ++ b2) ++ b3), eventKind e ≠ .leak := by
    intro e he
    exact hno_leak' e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hnb43 : CompSetupSecrecy.NoBrk r ms₄₃ := by
    refine CompSetupSecrecy.noBrk_of_le ?_ hnb
    rw [hms_eq, List.append_assoc, List.append_assoc, Symbolic.Swarm.CREF.runTrace_append r ms₄₃]
    exact Symbolic.Swarm.CREF.runMoves_le _ _
  have ⟨hNe3, hns3, hreach3, hnb3, hnoleak3⟩ :=
    prefix_clean_hyps_of_matchedPrefix
      (ms₁ := ms₄₀ ++ pre3)
      (ms₂ := Move.bobStart b_3 a_3 kh_3 regA_3 mh_3 pqIdx_3 spqrMsgIdx_3 shown_3 :: post3)
      hmp₄₃ hnb43 hno_leak43 (by simp [hms₄₃_eq, List.append_assoc])
  rw [htr3_eq] at hm3
  obtain ⟨w3, hbk3, _⟩ := bobStartOk_of_rpk_forall2 hp40 hm3
  obtain ⟨_, _, _, _, _, _, _, _, _, hAlice3, _⟩ :=
    w3.aliceMatch_and_ek_dhPk_of_no_leak hNe3 hns3 hreach3 hnoleak3 hnb3
  have hek₀ : w3.ek = ek₀ := htr3_pre _ _ _ _ _ _ _ _ _ _ _ hAlice3
  have htr3_ek1 : AllAliceDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey)
      (runMoves pre3 (runTraceMoves r ms₄₀)).1 :=
    fun a1 b1 ikA1 ikB1 spk1 pqpk1 opk1 e1 ct1 keys1 j1 hev1 => by
      dsimp only
      rw [allAliceDone_of_movesFrom_invisible hpre3_inv h40_ad a1 b1 ikA1 ikB1 spk1 pqpk1 opk1 e1 ct1 keys1 j1 hev1,
        ← hek₀, hbk3, hp40_bk]
  have had43 : AllAliceDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey)
      (runTraceMoves r ms₄₃) := by
    rw [hms₄₃_eq, Symbolic.Swarm.CREF.runTrace_append, Symbolic.Swarm.CREF.b5_runMoves_append_fst,
      runMoves_cons_fst]
    exact allAliceDone_of_movesFrom_invisible hpost3_inv
      (allAliceDone_bobStart b_3 a_3 kh_3 regA_3 mh_3 pqIdx_3 spqrMsgIdx_3 shown_3 htr3_ek1)
  have hSent₈₁ : AllSentNet (runTraceMoves r ms₄₃).length
      (fun raw => gamma interp S g raw = p80.message)
      (runTraceMoves r ((ms₄₃ ++ δ₄) ++ δ₅)) :=
    allSentNet_xplBlock_send_rs_local ⟨hmp₇₈, hmp₈₁.2.1, hfor₅⟩ map_rng_kind_local
      sendAt80_head_ne_whisper sendAt80_length_lt hp80
      (allSentNet_xplBlock_ini ⟨hmp₄₃, hmp₇₈.2.1, hfor₄⟩ map_rng_kind_local
        (allSentNet_self _ (runTraceMoves r ms₄₃)))
      (fun _ h => h)
  have hSent_pre6 := allSentNet_runMoves_of_movesFrom hpre6_inv hSent₈₁
  have htr6_eq : (runMoves pre6 (runTraceMoves r ((ms₄₃ ++ δ₄) ++ δ₅))).1 =
      runTraceMoves r (((ms₄₃ ++ δ₄) ++ δ₅) ++ pre6) :=
    (Symbolic.Swarm.CREF.runTrace_append r ((ms₄₃ ++ δ₄) ++ δ₅) pre6).symm
  rw [htr6_eq] at hm6 hSent_pre6
  obtain ⟨w6, hbk81, hraw81⟩ := bobStartOk_of_rpk_forall2 hp81 hm6
  have ⟨hNe6, hns6, hreach6, hnb6, hnoleak6⟩ :=
    prefix_clean_hyps_of_matchedPrefix
      (ms₁ := ((ms₄₃ ++ δ₄) ++ δ₅) ++ pre6)
      (ms₂ := Move.bobStart b_6 a_6 kh_6 regIdxA_6 mh_6 pqIdx_6 spqrMsgIdx_6 shown_6 :: post6)
      hmp_cref hnb hno_leak' (by simp [hms_eq, List.append_assoc])
  obtain ⟨t, me, peer, dhs, ns, m_pt, _, hsent_ev, hnet_raw, hAlice⟩ :=
    MacGuardGen.BobStartOk.sentMac_of_no_leak hNe6 hns6 hreach6 hnb6 hnoleak6 w6
  by_cases hk : (runTraceMoves r ms₄₃).length ≤ t + 3
  · have hget_sent : (runTraceMoves r (((ms₄₃ ++ δ₄) ++ δ₅) ++ pre6)).getEventAt
        DY.Libsignal.TripleRatchet.TREvent (t + 3) =
        some (DY.Libsignal.TripleRatchet.TREvent.Sent me peer dhs ns m_pt) := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?,
        (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at? _ _ _ _).mp hsent_ev]
    obtain ⟨raw', _, hnet_raw', hp80_raw'⟩ := hSent_pre6 (t + 3) _ hk hget_sent rfl
    have hraw_eq : w6.raw = raw' := by
      unfold Symbolic.Swarm.COMPOSED.CompInv.NetAt at hnet_raw hnet_raw'
      rw [show t + 3 + 3 = t + 6 by omega, hnet_raw] at hnet_raw'
      cases hnet_raw'; rfl
    have hmsg_eq : p81.message = p80.message := by rw [← hraw81, hraw_eq, hp80_raw']
    exact wireAt81_inner_ne_sendAt80_inner hp81 hp80
      (congrArg (fun x => x.take (x.length - 8)) hmsg_eq)
  · obtain ⟨j, a'', b'', spk'', opk'', _, hAlice_ev⟩ := hAlice
    have hj₄₃ : j < (runTraceMoves r ms₄₃).length := by omega
    have hle₄₃ : runTraceMoves r ms₄₃ ≤ runTraceMoves r (((ms₄₃ ++ δ₄) ++ δ₅) ++ pre6) := by
      rw [List.append_assoc, List.append_assoc, Symbolic.Swarm.CREF.runTrace_append]
      exact Symbolic.Swarm.CREF.runMoves_le _ _
    have hAlice₄₃_ev : (runTraceMoves r ms₄₃).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a'' b'' w6.ikAPk
          (DY.DiffieHellman.dhPk w6.ikB) spk'' (DY.PQKem.kemPk w6.pqsk) opk'' w6.ek w6.ct w6.keys) j := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at?] at hAlice_ev ⊢
      rwa [← CompSetupSecrecy.at?_eq_of_le_of_lt hle₄₃ hj₄₃]
    have hek1 := had43 a'' b'' _ _ spk'' _ opk'' w6.ek w6.ct w6.keys j hAlice₄₃_ev
    exact ek1_ne_ek2 (hek1.symm.trans (hbk81.trans hp81_bk))

theorem not_knownBaseKey_cli_8_real {interp : ExternInterpretation}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move} {p : PreKeyFields}
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 8) τ₁ g ms) :
    ¬ KnownBaseKey interp r S g ms p := by
  have ⟨hcs, hmp, _, _⟩ := hex
  have htr_eq : cliTrace.take 8 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40)] := rfl
  rw [htr_eq] at hcs
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs
  obtain ⟨p0, τ2, _, _, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  obtain ⟨p1, τ4, _, _, rfl, hcs4⟩ := coinSplit_rng_cons hcs3
  obtain ⟨τ5, rfl, hcs5⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs4
  obtain ⟨τ6, rfl, hcs6⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs5
  obtain ⟨p2, τ7, _, _, rfl, hcs7⟩ := coinSplit_rng_cons hcs6
  obtain ⟨τ8, rfl, hcs8⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs7
  cases hcs8
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  have hmp_cref : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms ((b0 ++ b1) ++ b2) := by
    have h0 := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
    simpa [b0, b1, b2, List.append_assoc] using h0
  obtain ⟨ms₂, δ₂, rfl, hmp₂, hfor₂⟩ := matchedPrefix6_split hmp_cref
    (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable hmp_cref)
  obtain ⟨ms₁, δ₁, rfl, hmp₁, hfor₁⟩ := matchedPrefix6_split hmp₂
    (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable hmp₂)
  have hmp₁' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₁ ([] ++ b0) := hmp₁
  obtain ⟨ms₀, δ₀, rfl, hmp₀, hfor₀⟩ := matchedPrefix6_split hmp₁'
    (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl) (matchedPrefix6_prefix_reachable hmp₁')
  have hb0 : AllBobDone (fun _ => False) (runTraceMoves r (ms₀ ++ δ₀)) :=
    allBobDone_xplBlock_ini ⟨hmp₀, hmp₁.2.1, hfor₀⟩ map_rng_kind_local (allBobDone_matchedPrefix_nil hmp₀)
  have hb1 : AllBobDone (fun _ => False) (runTraceMoves r ((ms₀ ++ δ₀) ++ δ₁)) :=
    allBobDone_xplBlock_send ⟨hmp₁, hmp₂.2.1, hfor₁⟩ map_rng_snoc_send_kind_local hb0
  have hb2 : AllBobDone (fun _ => False) (runTraceMoves r (((ms₀ ++ δ₀) ++ δ₁) ++ δ₂)) :=
    allBobDone_xplBlock_send ⟨hmp₂, hmp_cref.2.1, hfor₂⟩ map_rng_snoc_send_kind_local hb1
  exact not_knownBaseKey_of_allBobDone_false hb2

theorem not_knownBaseKey_cli_16_real {interp : ExternInterpretation}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move} {p : PreKeyFields}
    (hp : parsePreKeyWire (wireAt 81) = some p)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 16) τ₁ g ms) :
    ¬ KnownBaseKey interp r S g ms p := by
  have ⟨hcs, hmp, _, hrng⟩ := hex
  have htr_eq : cliTrace.take 16 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40), .recv (wireAt 40), .rng (rngAt 41),
       .accept (acceptAt 42), .recv (wireAt 43), .rng cliCoins4, .pt (ptAt 78), .rng (rngAt 79),
       .send (sendAt 80)] := rfl
  rw [htr_eq] at hcs
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs
  obtain ⟨p0, τ2, _, _, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  obtain ⟨p1, τ4, _, _, rfl, hcs4⟩ := coinSplit_rng_cons hcs3
  obtain ⟨τ5, rfl, hcs5⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs4
  obtain ⟨τ6, rfl, hcs6⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs5
  obtain ⟨p2, τ7, _, _, rfl, hcs7⟩ := coinSplit_rng_cons hcs6
  obtain ⟨τ8, rfl, hcs8⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs7
  obtain ⟨τ9, rfl, hcs9⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs8
  obtain ⟨p3, τ10, hp3_ne, hp3_pref, rfl, hcs10⟩ := coinSplit_rng_cons hcs9
  obtain ⟨τ11, rfl, hcs11⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs10
  obtain ⟨τ12, rfl, hcs12⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs11
  obtain ⟨p4, τ13, _, _, rfl, hcs13⟩ := coinSplit_rng_cons hcs12
  obtain ⟨τ14, rfl, hcs14⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs13
  obtain ⟨p5, τ15, _, _, rfl, hcs15⟩ := coinSplit_rng_cons hcs14
  obtain ⟨τ16, rfl, hcs16⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs15
  cases hcs16
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  let b3 : List MachineEvent := .recv (wireAt 40) :: p3.map .rng ++ [.accept (acceptAt 42)]
  let b4 : List MachineEvent := .recv (wireAt 43) :: p4.map .rng
  let b5 : List MachineEvent := .pt (ptAt 78) :: (p5.map .rng ++ [.send (sendAt 80)])
  have hmp_cref : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) := by
    have h0 := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
    simpa [b0, b1, b2, b3, b4, b5, List.append_assoc] using h0
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  have hp40_bk : p40.baseKey.take 33 = ecKey ek1PubKey := baseKey_of_map wireAt40_baseKey hp40
  have hb0 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ b0 →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h; have h' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ([] ++ b0) := h
    obtain ⟨ms_nil, δ₀, rfl, hmp_nil, hfor₀⟩ := matchedPrefix6_split h'
      (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl) (matchedPrefix6_prefix_reachable h')
    exact allBobDone_xplBlock_ini ⟨hmp_nil, h.2.1, hfor₀⟩ map_rng_kind_local (allBobDone_matchedPrefix_nil hmp_nil)
  have hb1 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ (b0 ++ b1) →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h; obtain ⟨ms_0, δ₁, rfl, hmp_0, hfor₁⟩ := matchedPrefix6_split h
      (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_send ⟨hmp_0, h.2.1, hfor₁⟩ map_rng_snoc_send_kind_local (hb0 ms_0 hmp_0)
  have hb2 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ((b0 ++ b1) ++ b2) →
      AllBobDone (fun _ => False) (runTraceMoves r ms₀) := by
    intro ms₀ h; obtain ⟨ms_1, δ₂, rfl, hmp_1, hfor₂⟩ := matchedPrefix6_split h
      (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable h)
    exact allBobDone_xplBlock_send ⟨hmp_1, h.2.1, hfor₂⟩ map_rng_snoc_send_kind_local (hb1 ms_1 hmp_1)
  have hnk40 : ∀ ms₀, Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms₀ ((b0 ++ b1) ++ b2) →
      ¬ KnownBaseKey interp r S g ms₀ p40 := fun ms₀ h => not_knownBaseKey_of_allBobDone_false (hb2 ms₀ h)
  obtain ⟨ms_4, δ_5, rfl, hmp_4, hfor_5⟩ := matchedPrefix6_split hmp_cref
    (by intro e he; simp [b5] at he; subst he; exact Or.inr rfl) (matchedPrefix6_prefix_reachable hmp_cref)
  obtain ⟨ms_3, δ_4, rfl, hmp_3, hfor_4⟩ := matchedPrefix6_split hmp_4
    (by intro e he; simp [b4] at he; subst he; exact Or.inl rfl) (matchedPrefix6_prefix_reachable hmp_4)
  obtain ⟨ms_2, δ_3, hms_3_eq, hmp_2, hfor_3⟩ := matchedPrefix6_split hmp_3
    (by intro e he; simp [b3] at he; subst he; exact Or.inl rfl) (matchedPrefix6_prefix_reachable hmp_3)
  have hcs_b3 : CoinSplit [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)] b3 :=
    .keep (fun _ h => by cases h) (.split hp3_ne hp3_pref (.keep (fun _ h => by cases h) .nil))
  have hms_from_3 : (ms_3 ++ δ_4) ++ δ_5 = (ms_2 ++ δ_3) ++ (δ_4 ++ δ_5) := by
    simp [hms_3_eq, List.append_assoc]
  have hb3_eq : b3 = [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)] :=
    rpk_blk_cut_eq_real PtPrefixInv78b.rngAt41_length hcs_b3 wireAt40_head? hp40 (hnk40 ms_2 hmp_2)
      ⟨hmp_2, hms_3_eq ▸ hmp_3.2.1, hfor_3⟩ (hms_from_3 ▸ hrng)
  have hmp_3' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms_3
      (((b0 ++ b1) ++ b2) ++ [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]) := by rwa [← hb3_eq]
  have hb3 : AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey) (runTraceMoves r ms_3) :=
    allBobDone_matchedPrefix_rpk wireAt40_head? hp40 hnk40
      (fun m₀ hm₀ => allBobDone_of_bobDoneBaseKeys
        fun ek hek => False.elim (bobDoneBaseKeys_of_allBobDone (hb2 m₀ hm₀) ek hek))
      (fun ek hek => by rw [hek, hp40_bk]) hmp_3'
  have hb4 : AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey)
      (runTraceMoves r (ms_3 ++ δ_4)) :=
    allBobDone_xplBlock_ini ⟨hmp_3, hmp_4.2.1, hfor_4⟩ map_rng_kind_local hb3
  have hb5 : AllBobDone (fun ek => ecKey (gamma interp S g ek) = ecKey ek1PubKey)
      (runTraceMoves r ((ms_3 ++ δ_4) ++ δ_5)) :=
    allBobDone_xplBlock_send ⟨hmp_4, hmp_cref.2.1, hfor_5⟩ map_rng_snoc_send_kind_local hb4
  exact wireAt81_not_knownBaseKey_of_allBobDone_ek1 hp hb5

theorem explainsCli_take8_cut_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 8) τ₁ g ms) :
    ∃ b1 b2 : List MachineEvent,
      CoinSplit (seg 35 3) b1 ∧ CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 ∧
      τ₁ = (seg 0 35 ++ b1) ++ b2 := by
  have halice : r.alice = "alice" := hfit.2.2.1
  have ⟨hcs, hmp, hof, hrng⟩ := hex
  have htr8 : cliTrace.take 8 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40)] := rfl
  rw [htr8] at hcs
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs
  obtain ⟨p0, τ2, hp0_ne, hp0_pref, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  obtain ⟨p1, τ4, hp1_ne, hp1_pref, rfl, hcs4⟩ := coinSplit_rng_cons hcs3
  obtain ⟨τ5, rfl, hcs5⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs4
  obtain ⟨τ6, rfl, hcs6⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs5
  obtain ⟨p2, τ7, hp2_ne, hp2_pref, rfl, hcs7⟩ := coinSplit_rng_cons hcs6
  obtain ⟨τ8, rfl, hcs8⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs7; cases hcs8
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  have hcs_b0 : CoinSplit [.recv (wireAt 0), .rng cliCoins0] b0 := by
    simpa [b0] using CoinSplit.keep (fun _ h => by cases h) (.split hp0_ne hp0_pref .nil)
  have hcs_b1 : CoinSplit (seg 35 3) b1 :=
    .keep (fun _ h => by cases h) (.split hp1_ne hp1_pref (.keep (fun _ h => by cases h) .nil))
  have hcs_b2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 := by
    have hp2_pref' : p2.flatten <+: WsIdx1CensusDefs.cliCoins2Fast :=
      Eq.mp (by rw [cliCoins2_eq_fast]; rfl) hp2_pref
    exact .keep (fun _ h => by cases h) (.split hp2_ne hp2_pref' (.keep (fun _ h => by cases h) .nil))
  have hmp_assoc : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms ((b0 ++ b1) ++ b2) := by
    simpa [b0, b1, b2, List.append_assoc] using hmp
  obtain ⟨ms₂, δ₂, hms₂_eq, hmp₂_comp, _⟩ :=
    matchedPrefix_split hmp_assoc (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl)
  obtain ⟨ms₁, δ₁, hms₁_eq, hmp₁_comp, _⟩ :=
    matchedPrefix_split hmp₂_comp (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl)
  have hmp₁_nil : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms₁ ([] ++ b0) := hmp₁_comp
  obtain ⟨ms₀, δ₀, hms₀_eq, hmp₀_comp, hfor₀⟩ :=
    matchedPrefix_split hmp₁_nil (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl)
  have hms_from_0 : ms = (ms₀ ++ δ₀) ++ (δ₁ ++ δ₂) := by
    simp [hms₂_eq, hms₁_eq, hms₀_eq, List.append_assoc]
  have hb0_eq : b0 = seg 0 35 := by
    have h := init_blk_cut_eq cliCoins0_length hcs_b0 ⟨hmp₀_comp, hms₀_eq ▸ hmp₁_comp.2.1, hfor₀⟩
      (hms₀_eq ▸ hmp₁_nil) (hms_from_0 ▸ hof) (hms_from_0 ▸ hrng) (by rw [halice]; rfl) rfl
    rw [init_draws_cliCoins0_eq] at h; exact h
  refine ⟨b1, b2, hcs_b1, hcs_b2, ?_⟩
  simp [b0, b1, b2, List.append_assoc] at hb0_eq ⊢; rw [← hb0_eq]; rfl

theorem explainsCli_take16_cut_real {interp : ExternInterpretation} {W : CliHooks}
    {r : Records} {S : Sem} {τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (interp, W) r)
    (hex : ExplainsCli interp r S Witnesses.Cheval26WeakStateIdx1.who
      Witnesses.Cheval26WeakStateIdx1.ok (cliTrace.take 16) τ₁ g ms) :
    ∃ b1 b2 b5 : List MachineEvent,
      CoinSplit (seg 35 3) b1 ∧ CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 ∧
      CoinSplit (seg 78 3) b5 ∧
      τ₁ = ((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5 := by
  have halice : r.alice = "alice" := hfit.2.2.1
  have ⟨hcs, hmp, hof, hrng⟩ := hex
  have htr16 : cliTrace.take 16 =
      [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37),
       .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40), .recv (wireAt 40), .rng (rngAt 41),
       .accept (acceptAt 42), .recv (wireAt 43), .rng cliCoins4, .pt (ptAt 78), .rng (rngAt 79),
       .send (sendAt 80)] := rfl
  rw [htr16] at hcs
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs
  obtain ⟨p0, τ2, hp0_ne, hp0_pref, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  obtain ⟨τ3, rfl, hcs3⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs2
  obtain ⟨p1, τ4, hp1_ne, hp1_pref, rfl, hcs4⟩ := coinSplit_rng_cons hcs3
  obtain ⟨τ5, rfl, hcs5⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs4
  obtain ⟨τ6, rfl, hcs6⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs5
  obtain ⟨p2, τ7, hp2_ne, hp2_pref, rfl, hcs7⟩ := coinSplit_rng_cons hcs6
  obtain ⟨τ8, rfl, hcs8⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs7
  obtain ⟨τ9, rfl, hcs9⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs8
  obtain ⟨p3, τ10, hp3_ne, hp3_pref, rfl, hcs10⟩ := coinSplit_rng_cons hcs9
  obtain ⟨τ11, rfl, hcs11⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs10
  obtain ⟨τ12, rfl, hcs12⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs11
  obtain ⟨p4, τ13, hp4_ne, hp4_pref, rfl, hcs13⟩ := coinSplit_rng_cons hcs12
  obtain ⟨τ14, rfl, hcs14⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs13
  obtain ⟨p5, τ15, hp5_ne, hp5_pref, rfl, hcs15⟩ := coinSplit_rng_cons hcs14
  obtain ⟨τ16, rfl, hcs16⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs15; cases hcs16
  let b0 : List MachineEvent := .recv (wireAt 0) :: p0.map .rng
  let b1 : List MachineEvent := .pt (ptAt 35) :: (p1.map .rng ++ [.send (sendAt 37)])
  let b2 : List MachineEvent := .pt (ptAt 38) :: (p2.map .rng ++ [.send (wireAt 40)])
  let b3 : List MachineEvent := .recv (wireAt 40) :: p3.map .rng ++ [.accept (acceptAt 42)]
  let b4 : List MachineEvent := .recv (wireAt 43) :: p4.map .rng
  let b5 : List MachineEvent := .pt (ptAt 78) :: (p5.map .rng ++ [.send (sendAt 80)])
  have hmp_assoc : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms (((((b0 ++ b1) ++ b2) ++ b3) ++ b4) ++ b5) := by
    simpa [b0, b1, b2, b3, b4, b5, List.append_assoc] using hmp
  obtain ⟨ms₅, δ₅, hms₅_eq, hmp₅_comp, _⟩ :=
    matchedPrefix_split hmp_assoc (by intro e he; simp [b5] at he; subst he; exact Or.inr rfl)
  obtain ⟨ms₄, δ₄, hms₄_eq, hmp₄_comp, hfor₄⟩ :=
    matchedPrefix_split hmp₅_comp (by intro e he; simp [b4] at he; subst he; exact Or.inl rfl)
  obtain ⟨ms₃, δ₃, hms₃_eq, hmp₃_comp, hfor₃⟩ :=
    matchedPrefix_split hmp₄_comp (by intro e he; simp [b3] at he; subst he; exact Or.inl rfl)
  obtain ⟨ms₂, δ₂, hms₂_eq, hmp₂_comp, hfor₂⟩ :=
    matchedPrefix_split hmp₃_comp (by intro e he; simp [b2] at he; subst he; exact Or.inr rfl)
  obtain ⟨ms₁, δ₁, hms₁_eq, hmp₁_comp, hfor₁⟩ :=
    matchedPrefix_split hmp₂_comp (by intro e he; simp [b1] at he; subst he; exact Or.inr rfl)
  have hmp₁_nil : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S
      Witnesses.Cheval26WeakStateIdx1.who g ms₁ ([] ++ b0) := hmp₁_comp
  obtain ⟨ms₀, δ₀, hms₀_eq, hmp₀_comp, hfor₀⟩ :=
    matchedPrefix_split hmp₁_nil (by intro e he; simp [b0] at he; subst he; exact Or.inl rfl)
  have hcs_b0 : CoinSplit [.recv (wireAt 0), .rng cliCoins0] b0 := by
    simpa [b0] using CoinSplit.keep (fun _ h => by cases h) (.split hp0_ne hp0_pref .nil)
  have hcs_b1 : CoinSplit (seg 35 3) b1 :=
    .keep (fun _ h => by cases h) (.split hp1_ne hp1_pref (.keep (fun _ h => by cases h) .nil))
  have hcs_b2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2 := by
    have hp2_pref' : p2.flatten <+: WsIdx1CensusDefs.cliCoins2Fast :=
      Eq.mp (by rw [cliCoins2_eq_fast]; rfl) hp2_pref
    exact .keep (fun _ h => by cases h) (.split hp2_ne hp2_pref' (.keep (fun _ h => by cases h) .nil))
  have hcs_b3 : CoinSplit [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)] b3 :=
    .keep (fun _ h => by cases h) (.split hp3_ne hp3_pref (.keep (fun _ h => by cases h) .nil))
  have hcs_b4 : CoinSplit [.recv (wireAt 43), .rng cliCoins4] b4 := by
    simpa [b4] using CoinSplit.keep (fun _ h => by cases h) (.split hp4_ne hp4_pref .nil)
  have hcs_b5 : CoinSplit (seg 78 3) b5 :=
    .keep (fun _ h => by cases h) (.split hp5_ne hp5_pref (.keep (fun _ h => by cases h) .nil))
  have hcs_pre4 : CoinSplit (cliTrace.take 11) (((b0 ++ b1) ++ b2) ++ b3) := by
    have htake11 : cliTrace.take 11 =
        [.recv (wireAt 0), .rng cliCoins0, .pt (ptAt 35), .rng (rngAt 36),
         .send (sendAt 37), .pt (ptAt 38), .rng cliCoins2, .send (wireAt 40),
         .recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)] := rfl
    rw [htake11]; simpa [b0, b1, b2, b3, List.append_assoc] using
      CoinSplit.keep (fun _ h => by cases h) (.split hp0_ne hp0_pref
        (.keep (fun _ h => by cases h) (.split hp1_ne hp1_pref
          (.keep (fun _ h => by cases h) (.keep (fun _ h => by cases h)
            (.split hp2_ne hp2_pref (.keep (fun _ h => by cases h) (.keep (fun _ h => by cases h)
              (.split hp3_ne hp3_pref (.keep (fun _ h => by cases h) .nil))))))))))
  have hms_from_0 : ms = (ms₀ ++ δ₀) ++ (δ₁ ++ δ₂ ++ δ₃ ++ δ₄ ++ δ₅) := by
    simp [hms₅_eq, hms₄_eq, hms₃_eq, hms₂_eq, hms₁_eq, hms₀_eq, List.append_assoc]
  have hb0_eq : b0 = seg 0 35 := by
    have h := init_blk_cut_eq cliCoins0_length hcs_b0 ⟨hmp₀_comp, hms₀_eq ▸ hmp₁_comp.2.1, hfor₀⟩
      (hms₀_eq ▸ hmp₁_nil) (hms_from_0 ▸ hof) (hms_from_0 ▸ hrng) (by rw [halice]; rfl) rfl
    rw [init_draws_cliCoins0_eq] at h; exact h
  have hcc_pre4 : (callStarts (((b0 ++ b1) ++ b2) ++ b3)).length = 4 := by
    rw [coinSplit_callStarts_eq hcs_pre4]; rfl
  have hms_from_4 : ms = (ms₄ ++ δ₄) ++ δ₅ := by simp [hms₅_eq, hms₄_eq]
  have hb4_eq : b4 = seg 43 35 := by
    have h := init_blk_cut_eq cliCoins4_length hcs_b4 ⟨hmp₄_comp, hms₄_eq ▸ hmp₅_comp.2.1, hfor₄⟩
      (hms₄_eq ▸ hmp₅_comp) (hms_from_4 ▸ hof) (hms_from_4 ▸ hrng)
      (by rw [hcc_pre4, halice]; rfl) (by rw [hcc_pre4]; rfl)
    rw [init_draws_cliCoins4_eq] at h; exact h
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  have hb0_bd : AllBobDone (fun _ => False) (runTraceMoves r ms₁) := by
    rw [hms₀_eq]; exact allBobDone_xplBlock_ini
      ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₀_comp,
       hms₀_eq ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₁_comp).2.1, hfor₀⟩
      map_rng_kind_local
      (allBobDone_matchedPrefix_nil (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₀_comp))
  have hb1_bd : AllBobDone (fun _ => False) (runTraceMoves r ms₂) := by
    rw [hms₁_eq]; exact allBobDone_xplBlock_send
      ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₁_comp,
       hms₁_eq ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₂_comp).2.1, hfor₁⟩
      map_rng_snoc_send_kind_local hb0_bd
  have hb2_bd : AllBobDone (fun _ => False) (runTraceMoves r ms₃) := by
    rw [hms₂_eq]; exact allBobDone_xplBlock_send
      ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₂_comp,
       hms₂_eq ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₃_comp).2.1, hfor₂⟩
      map_rng_snoc_send_kind_local hb1_bd
  have hnk40 : ¬ KnownBaseKey interp r S g ms₃ p40 := not_knownBaseKey_of_allBobDone_false hb2_bd
  have hms_from_3 : ms = (ms₃ ++ δ₃) ++ (δ₄ ++ δ₅) := by
    simp [hms₅_eq, hms₄_eq, hms₃_eq, List.append_assoc]
  have hb3_eq : b3 = seg 40 3 :=
    rpk_blk_cut_eq_real PtPrefixInv78b.rngAt41_length hcs_b3 wireAt40_head? hp40 hnk40
      ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₃_comp,
       hms₃_eq ▸ (Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp₄_comp).2.1, hfor₃⟩
      (hms_from_3 ▸ hrng)
  refine ⟨b1, b2, b5, hcs_b1, hcs_b2, hcs_b5, ?_⟩
  rw [← hb0_eq, ← hb3_eq, ← hb4_eq]; simp [b0, b1, b2, b3, b4, b5, List.append_assoc]

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBridgeCuts
