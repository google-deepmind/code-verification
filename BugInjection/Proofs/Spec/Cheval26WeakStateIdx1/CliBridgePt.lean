/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridgeBase
public import BugInjection.Proofs.Spec.Common443.CliCoinSplit

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (coinSplit_nonRng_cons coinSplit_rng_cons)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull

local elab "chars_of_hex_cli" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_cli" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def cliCoins2Chars : List Char := chars_of_hex_cli cliCoins2
private theorem cliCoins2_eq_hex : cliCoins2 = hexBytes (str_of_hex_cli cliCoins2) := rfl
private theorem cliCoins2Str_eq : (str_of_hex_cli cliCoins2) = String.ofList cliCoins2Chars := rfl
theorem cliCoins2_eq_fast : cliCoins2 = PtPrefixInv78b.cliCoins2Fast := by
  change cliCoins2 = hexBytes.go SpecTop.hexDigit cliCoins2Chars
  rw [cliCoins2_eq_hex, cliCoins2Str_eq, SpecTop.hexBytes_ofList]
theorem cliCoins2_inits_sub : ∀ c ∈ cliCoins2.inits, c ∈ PtPrefixInv78b.cliCoins2Fast.inits := by
  rw [cliCoins2_eq_fast]; exact fun _ h => h
private def cliCoins0Chars : List Char := chars_of_hex_cli cliCoins0
private def cliCoins4Chars : List Char := chars_of_hex_cli cliCoins4
private theorem cliCoins0_eq_hex : cliCoins0 = hexBytes (str_of_hex_cli cliCoins0) := rfl
private theorem cliCoins4_eq_hex : cliCoins4 = hexBytes (str_of_hex_cli cliCoins4) := rfl
private theorem cliCoins0Str_eq : (str_of_hex_cli cliCoins0) = String.ofList cliCoins0Chars := rfl
private theorem cliCoins4Str_eq : (str_of_hex_cli cliCoins4) = String.ofList cliCoins4Chars := rfl
private def cliCoins0Fast : HwBytes := hexBytes.go SpecTop.hexDigit cliCoins0Chars
private def cliCoins4Fast : HwBytes := hexBytes.go SpecTop.hexDigit cliCoins4Chars
private theorem cliCoins0_eq_fast : cliCoins0 = cliCoins0Fast := by
  change cliCoins0 = hexBytes.go SpecTop.hexDigit cliCoins0Chars
  rw [cliCoins0_eq_hex, cliCoins0Str_eq, SpecTop.hexBytes_ofList]
private theorem cliCoins4_eq_fast : cliCoins4 = cliCoins4Fast := by
  change cliCoins4 = hexBytes.go SpecTop.hexDigit cliCoins4Chars
  rw [cliCoins4_eq_hex, cliCoins4Str_eq, SpecTop.hexBytes_ofList]
theorem cliCoins0_length : cliCoins0.length = 192 := by rw [cliCoins0_eq_fast]; rfl
theorem cliCoins4_length : cliCoins4.length = 192 := by rw [cliCoins4_eq_fast]; rfl
private def initiateCharChunks (cs : List Char) : List (List Char) :=
  [cs.take 64] ++ (List.range 32).map (fun j => (cs.drop (64 + 8 * j)).take 8) ++ [(cs.drop 320).take 64]
private theorem map_rng_hexBytes_ofList (css : List (List Char)) :
    css.map (fun cs => MachineEvent.rng (hexBytes (String.ofList cs))) =
    css.map (fun cs => MachineEvent.rng (hexBytes.go SpecTop.hexDigit cs)) := by
  induction css with
  | nil => rfl
  | cons cs css _ => simp only [List.map_cons, SpecTop.hexBytes_ofList]
private theorem call0Rng_eq_ofList :
    PtDead35.call0Rng = (initiateCharChunks cliCoins0Chars).map (fun cs => MachineEvent.rng (hexBytes (String.ofList cs))) := rfl
private theorem call4Rng_eq_ofList :
    PtDead78.call4Rng = (initiateCharChunks cliCoins4Chars).map (fun cs => MachineEvent.rng (hexBytes (String.ofList cs))) := rfl
theorem initiateDrawsOfCoins_cliCoins0_eq :
    (CliCoinSplit.initiateDrawsOfCoins cliCoins0).map MachineEvent.rng = PtDead35.call0Rng := by
  rw [cliCoins0_eq_fast, call0Rng_eq_ofList, map_rng_hexBytes_ofList]; rfl
theorem initiateDrawsOfCoins_cliCoins4_eq :
    (CliCoinSplit.initiateDrawsOfCoins cliCoins4).map MachineEvent.rng = PtDead78.call4Rng := by
  rw [cliCoins4_eq_fast, call4Rng_eq_ofList, map_rng_hexBytes_ofList]; rfl
theorem init_draws_cliCoins0_eq :
    .recv (wireAt 0) :: (CliCoinSplit.initiateDrawsOfCoins cliCoins0).map MachineEvent.rng =
    Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace.take 35 := by
  rw [initiateDrawsOfCoins_cliCoins0_eq]; rfl
theorem init_draws_cliCoins4_eq :
    .recv (wireAt 43) :: (CliCoinSplit.initiateDrawsOfCoins cliCoins4).map MachineEvent.rng =
    (Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.trace.drop 43).take 35 := by
  rw [initiateDrawsOfCoins_cliCoins4_eq]; rfl
theorem cliTrace_length : cliTrace.length = 19 := rfl
theorem cliTrace_getElem?_2 : cliTrace[2]? = some (.pt (ptAt 35)) := rfl
theorem cliTrace_getElem?_5 : cliTrace[5]? = some (.pt (ptAt 38)) := rfl
theorem cliTrace_getElem?_8 : cliTrace[8]? = some (.recv (wireAt 40)) := rfl
theorem cliTrace_getElem?_13 : cliTrace[13]? = some (.pt (ptAt 78)) := rfl
theorem cliTrace_getElem?_16 : cliTrace[16]? = some (.recv (wireAt 81)) := rfl
abbrev PrefixGhostsCli := DY.Libsignal.Composed.Refinement.Cli.PrefixExplainingGhostsMoves
theorem mem_prefixGhostsCli_self {i : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool} {σ₁ τ₁ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hex : ExplainsCli i r S who ok σ₁ τ₁ g ms) : g ∈ PrefixGhostsCli i r S who g ms σ₁ :=
  ⟨rfl, τ₁, hex.1, hex.2.1⟩

theorem outcomeFaithful_prefix_of_append {r : Records} {ok : Nat → Bool}
    {ms₁ ms₂ : List Move} (h : OutcomeFaithful r ok (ms₁ ++ ms₂)) :
    OutcomeFaithful r ok ms₁ := by
  intro i m hi
  have hlt : i < ms₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
  simpa [htake] using h i m (by rwa [List.getElem?_append_left hlt])

theorem outcomeFaithfulCli_prefix_of_append {r : Records} {ok : Nat → Bool}
    {ms₁ ms₂ : List Move} (h : OutcomeFaithfulCli r ok (ms₁ ++ ms₂)) :
    OutcomeFaithfulCli r ok ms₁ := by
  refine ⟨outcomeFaithful_prefix_of_append h.1, fun i m hi => ?_⟩
  have hlt : i < ms₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
  simpa [htake] using h.2 i m (by rwa [List.getElem?_append_left hlt])

theorem rngLengthsFaithfulCli_prefix_of_append {interp : ExternInterpretation}
    {r : Records} {S : Sem} {g : Ghost}
    {ms₁ ms₂ : List Move} (h : RngLengthsFaithfulCli interp r S g (ms₁ ++ ms₂)) :
    RngLengthsFaithfulCli interp r S g ms₁ := by
  intro i m hi
  have hlt : i < ms₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
  simpa [htake] using h i m (by rwa [List.getElem?_append_left hlt])

open Symbolic.Swarm.CREF Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
private theorem runVis_append_local (r : Records) (ms₁ ms₂ : List Move) :
    runVis r (ms₁ ++ ms₂) = runVis r ms₁ ++ (runMoves ms₂ (runTraceMoves r ms₁)).2 := by
  unfold runVis runTraceMoves; rw [← List.cons_append, runMoves_append_snd]

private theorem callCount_eq_callStarts_length_local {interp : ExternInterpretation} {r : Records}
    {S : Sem} {g : Ghost} {τ : List MachineEvent} {vs : List VisEntry}
    (h : List.Forall₂ (EventMatchesEntry interp r S g) τ vs) :
    callCount vs = (callStarts τ).length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ hm _ ih =>
    unfold callCount callStarts at ih ⊢
    simp only [List.filter_cons, hm.1]
    split <;> simp [ih]

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure in
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice in
theorem init_blk_cut_eq
    {interp : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool}
    {τ_pre blk : List MachineEvent} {blob coins : HwBytes}
    {g : Ghost} {ms_pre δ ms_post : List Move}
    (hcoins : coins.length = 192)
    (hcs_blk : CoinSplit [.recv blob, .rng coins] blk)
    (hB_blk : XplBlock interp r S who g ms_pre δ τ_pre blk)
    (_hmp_0 : DY.Libsignal.Composed.Refinement.MatchedPrefix interp r S who g (ms_pre ++ δ) (τ_pre ++ blk))
    (hof : OutcomeFaithfulCli r ok ((ms_pre ++ δ) ++ ms_post))
    (hrng : RngLengthsFaithfulCli interp r S g ((ms_pre ++ δ) ++ ms_post))
    (_hwho_pre : who[(callStarts τ_pre).length]? = some r.alice)
    (hok_pre : ok (callStarts τ_pre).length = true) :
    blk = .recv blob :: (CliCoinSplit.initiateDrawsOfCoins coins).map MachineEvent.rng := by
  obtain ⟨τ1, rfl, hcs1⟩ := coinSplit_nonRng_cons (fun _ h => by cases h) hcs_blk
  obtain ⟨pieces, τ2, _, _, rfl, hcs2⟩ := coinSplit_rng_cons hcs1
  cases hcs2
  simp only [List.append_nil] at hcs_blk hB_blk ⊢
  have hB6 : XplBlock6 interp r S g ms_pre δ τ_pre (.recv blob :: pieces.map MachineEvent.rng) :=
    ⟨Symbolic.Swarm.CREF.MatchedPrefix.of_composed hB_blk.pre, hB_blk.run, hB_blk.matched⟩
  have hhead : ∀ e ∈ (MachineEvent.recv blob :: pieces.map MachineEvent.rng).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he; exact Or.inl rfl
  have hne : (MachineEvent.recv blob :: pieces.map MachineEvent.rng) ≠ [] := List.cons_ne_nil _ _
  have htail : ∀ e ∈ (MachineEvent.recv blob :: pieces.map MachineEvent.rng).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he
    simp only [List.tail_cons, List.mem_map] at he
    obtain ⟨d, _, rfl⟩ := he; dsimp [eventKind]; decide
  obtain ⟨pre, m₀, post, rfl, hpre, ⟨hs₀, ha₀, hm₀⟩, _⟩ := xpl6_oneMove hB6 hhead hne htail
  let tr_m := runTraceMoves r (ms_pre ++ pre)
  have htr_eq : (runMoves pre (runTraceMoves r ms_pre)).1 = tr_m :=
    (CompPrefixInvStruct.runTrace_append r ms_pre pre).symm
  rw [htr_eq] at ha₀ hm₀
  have hms_full : (ms_pre ++ (pre ++ m₀ :: post)) ++ ms_post =
      (ms_pre ++ pre) ++ (m₀ :: (post ++ ms_post)) := by
    simp [List.append_assoc]
  let idx := (ms_pre ++ pre).length
  have hidx : ((ms_pre ++ (pre ++ m₀ :: post)) ++ ms_post)[idx]? = some m₀ := by
    rw [hms_full, List.getElem?_append_right (Nat.le_refl idx), Nat.sub_self]; rfl
  have htake : ((ms_pre ++ (pre ++ m₀ :: post)) ++ ms_post).take idx = ms_pre ++ pre := by
    rw [hms_full, List.take_append_of_le_length (Nat.le_refl idx), List.take_length]
  have hvis_pre : runVis r (ms_pre ++ pre) = runVis r ms_pre := by
    rw [runVis_append_local, PtPrefixInv38.runMoves_snd_of_movesFrom_invisibleNoEffect hpre,
      List.append_nil]
  have hcc : callCount (runVis r (((ms_pre ++ (pre ++ m₀ :: post)) ++ ms_post).take idx)) =
      (callStarts τ_pre).length := by
    rw [htake, hvis_pre]; exact callCount_eq_callStarts_length_local hB_blk.pre.2.2.2.2.2
  obtain ⟨v₀, hv₀, hvk₀, _⟩ := xpl_head_entry hm₀ (e := .recv blob) rfl
  have hrk : RecvHeadKind m₀ := xpl_recvHeadKind m₀ tr_m hv₀ hvk₀
  have hm₀_all_kinds : ∀ w ∈ m₀.vis tr_m, w.kind = .recv ∨ w.kind = .rng := by
    intro w hw
    obtain ⟨e, he, hew⟩ := xpl_forall₂_mem_right hm₀ w hw
    have hek := xpl_kind_of_matches hew
    rcases List.mem_cons.mp he with rfl | he'
    · exact Or.inl hek
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he'
      exact Or.inr hek
  have hany_out : (m₀.vis tr_m).any (fun v => v.kind == .send || v.kind == .accept) = false := by
    apply List.any_eq_false.mpr
    intro v hv
    rcases hm₀_all_kinds v hv with h | h <;> simp [h]
  have hany_in : (m₀.vis tr_m).any (fun v => v.kind == .recv || v.kind == .pt) = true := by
    apply List.any_eq_true.mpr
    exact ⟨v₀, hv₀, by simp [hvk₀, eventKind]⟩
  have hout_step := hof.2 idx m₀ hidx
  rw [hcc, htake] at hout_step
  have hor := hout_step hany_in hok_pre
  have hdone : (eventIdx isAliceDone tr_m (m₀.next tr_m)).isSome = true := by
    rcases hor with hout_true | hdone
    · rw [hany_out] at hout_true; cases hout_true
    · exact hdone
  have hneff : ¬ NoSessionEffect tr_m m₀ := by
    intro heff
    have hnone : eventIdx isAliceDone tr_m (m₀.next tr_m) = none :=
      Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.eventIdx_eq_none_of_nonSessionPQExt
        (m₀.le_next tr_m)
        (fun j hge hlt => (heff j (List.mem_range'.mpr ⟨j - tr_m.length, by omega, by omega⟩)).2.1)
    rw [hnone] at hdone; cases hdone
  have hnoacc : ∀ w ∈ m₀.vis tr_m, w.kind ≠ .accept := by
    intro w hw hwk
    rcases hm₀_all_kinds w hw with h | h <;> rw [h] at hwk <;> cases hwk
  have hm₀_aliceStart :
      ∃ a b idS regB hb shown, m₀ = .aliceStart a b idS regB hb shown := by
    cases m₀ with
    | aliceStart a b idS regB hb shown => exact ⟨a, b, idS, regB, hb, shown, rfl⟩
    | bobStart b a kh rIdx mh pq sp shown =>
      exact absurd (noSessionEffect_of_no_accept (m := .bobStart b a kh rIdx mh pq sp shown)
        trivial ha₀ hnoacc) hneff
    | decrypt me si mi pq sp w =>
      exact absurd (noSessionEffect_of_no_accept (m := .decrypt me si mi pq sp w)
        trivial ha₀ hnoacc) hneff
    | decryptSkipped me si mi k pq sp w =>
      exact absurd (noSessionEffect_of_no_accept (m := .decryptSkipped me si mi k pq sp w)
        trivial ha₀ hnoacc) hneff
    | reject draws =>
      exact absurd (noSessionEffect_of_no_accept (m := .reject draws)
        trivial ha₀ hnoacc) hneff
    | setup => cases hs₀
    | encrypt | encryptAbort | encryptFail | compromiseIK | compromiseSPK | compromisePQSPK
    | compromiseOPK | exposeKey | exposeSpqr | exposeSkipped | attackerSend | brkDH | brkKEM =>
      exact False.elim hrk
  obtain ⟨a', b', idIdx, regIdx, bh, shown, rfl⟩ := hm₀_aliceStart
  have hany_recv : ((Move.aliceStart a' b' idIdx regIdx bh shown).vis tr_m).any
      (fun v => v.kind == .recv) = true := by
    apply List.any_eq_true.mpr
    exact ⟨v₀, hv₀, by simp [hvk₀, eventKind]⟩
  have hrng_step := hrng idx _ hidx
  rw [htake] at hrng_step
  have hrng' := hrng_step hany_recv
  exact CliCoinSplit.init_cut_eq_of_aliceDone
    hcoins hrng' ha₀ hdone hcs_blk hm₀

open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc in
theorem send_blk_inits_of_xplBlock6
    {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms₀ δ : List Move} {τ_pre blk : List MachineEvent} {pt coins w : HwBytes}
    (hcs : CoinSplit [.pt pt, .rng coins, .send w] blk)
    (hB : XplBlock6 i r S g ms₀ δ τ_pre blk) :
    ∃ rs : List MachineEvent,
      blk = .pt pt :: (rs ++ [.send w]) ∧
      (∀ e ∈ rs, eventKind e = .rng) ∧
      (∀ c, .rng c ∈ rs → c ∈ coins.inits) := by
  obtain ⟨pieces, _, hpre_p, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hcs
  have hhead : ∀ e ∈ (.pt pt :: (pieces.map MachineEvent.rng ++ [.send w])).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp at he; subst he; exact Or.inr rfl
  have hne : (.pt pt :: (pieces.map MachineEvent.rng ++ [.send w])) ≠ [] := List.cons_ne_nil _ _
  have htail : ∀ e ∈ (.pt pt :: (pieces.map MachineEvent.rng ++ [.send w])).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he
    simp only [List.tail_cons, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨p, _, rfl⟩ | rfl <;> { dsimp [eventKind]; decide }
  obtain ⟨pre, m, post, rfl, _, ⟨_, _, hm⟩, _⟩ := xpl6_oneMove hB hhead hne htail
  obtain ⟨me, sIdx, cl, pq, wrap, rfl, hls, _, hm_enc⟩ :=
    CliCoinSplit.invert_send_move_split (w := w) (by simp) hm
  obtain ⟨st, hst, hns⟩ :=
    Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encrypt_state_of_lastSent_ne_none hls
  have hown : ownSaltsFrom (setupTrace r) (ms₀ ++ (pre ++ Move.encrypt me sIdx cl pq wrap :: post)) = true :=
    hB.run.2.2.2.2.1
  have hms_eq : ms₀ ++ (pre ++ Move.encrypt me sIdx cl pq wrap :: post) =
      (ms₀ ++ pre) ++ Move.encrypt me sIdx cl pq wrap :: post := by simp [List.append_assoc]
  have hpq' := pq_eq_of_ownSaltsFrom_split hown hms_eq
  rw [runMoves_append_fst, ← xpl_runTrace_eq] at hpq'
  rw [encrypt_next_eq_encNextTr_of_ownSalt hst hns hpq'] at hm_enc
  refine ⟨pieces.map MachineEvent.rng, rfl, CliCoinSplitClose.map_rng_kind, ?_⟩
  rcases (PtPrefixInv38.encVis_rs_cases CliCoinSplitClose.map_rng_kind hm_enc).2 with
    ⟨_, hrs_nil⟩ | ⟨_, c, hrs_eq, _⟩
  · intro c hc; rw [hrs_nil] at hc; cases hc
  · intro c' hc'
    rw [hrs_eq, List.mem_singleton, MachineEvent.rng.injEq] at hc'
    subst c'
    rcases pieces with _ | ⟨p0, _ | ⟨p1, _⟩⟩ <;> simp at hrs_eq
    obtain ⟨rest, hcoins_eq⟩ := hpre_p
    simp only [hrs_eq, List.flatten_cons, List.flatten_nil, List.append_nil] at hcoins_eq
    have hc_le : c.length ≤ coins.length := by rw [← hcoins_eq, List.length_append]; omega
    have hc_take : coins.take c.length = c := by rw [← hcoins_eq, List.take_left]
    rw [← hc_take]
    exact CliCoinSplit.mem_inits_of_take coins hc_le

open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct in
theorem callStarts_map_rng_append (pieces : List HwBytes) (τ : List MachineEvent) :
    callStarts (pieces.map MachineEvent.rng ++ τ) = callStarts τ := by
  unfold callStarts
  induction pieces with
  | nil => rfl
  | cons p ps ih => exact ih

theorem coinSplit_callStarts_eq {σ τ : List MachineEvent} (h : CoinSplit σ τ) :
    callStarts τ = callStarts σ := by
  induction h with
  | nil => rfl
  | keep _ _ ih =>
    unfold callStarts at ih ⊢
    simp only [List.filter_cons]
    split <;> simp [ih]
  | split _ _ _ ih =>
    rw [callStarts_map_rng_append]
    unfold callStarts at ih ⊢
    exact ih

theorem explains_of_explainsCli {interp : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool} {σ₁ τ₁ : List MachineEvent}
    {g : Ghost} {ms : List Move}
    (h : ExplainsCli interp r S who ok σ₁ τ₁ g ms) :
    ExplainsMoves interp r S who ok g ms τ₁ :=
  ⟨h.2.1, h.2.2.1.1⟩

theorem map_rng_kind_local {pieces : List HwBytes} :
    ∀ e ∈ pieces.map MachineEvent.rng, eventKind e = .rng := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem map_rng_snoc_send_kind_local {pieces : List HwBytes} {w : HwBytes} :
    ∀ e ∈ pieces.map MachineEvent.rng ++ [MachineEvent.send w],
      eventKind e = .rng ∨ eventKind e = .send := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · exact Or.inl (map_rng_kind_local e h1)
  · simp only [List.mem_singleton] at h2
    subst h2; exact Or.inr rfl

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge
