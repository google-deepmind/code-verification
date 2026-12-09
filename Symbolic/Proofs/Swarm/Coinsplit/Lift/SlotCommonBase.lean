/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptCollisionPickPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvWhisperCodec
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.PrefixReach
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P2CrossRunRecv
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P3SuffixExcuses
import Symbolic.Proofs.Swarm.SharedHelpers

/-!
# Shared Cut-Polymorphic CLI Slot Helpers (`SlotCommonBase`)

Factors out the `CoinSplit` algebra, `ExplainsCli` prefix splitting, `CliSlotPostCore`,
reselection/Bridge-C non-collision, and `τ₂ = mid ++ [.accept out]` cut-pinning proofs shared across
`L07SlotInitCli`, `L08SlotSendCli`, `L09SlotRecvWCli`, `L10SlotRpkNewOverCli`, and `L11SlotRpkPromCli`.
-/

public section

set_option autoImplicit false

open scoped Symbolic.Swarm.CREF
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoVerification.E2E (PEParams RecordExtras)
open CryptoVerification.SignalSession (PqParty)
open Symbolic.Swarm.CREF (AcceptCollision InvisibleNoEffect MovesFrom PureCRel XplBlock compSemOf isReadMove matchedPrefix_prefix_reachable matchedPrefix_split rcvMoveTerm xpl_accept_by xpl_exposures_kind xpl_forall₂_mem_left xpl_forall₂_mem_right xpl_head_entry xpl_kind_of_matches xpl_oneMove xpl_recvHeadKind xpl_vis_eq)
open Symbolic.Swarm.CREF.Cli (interpOfParams pqSession)
open Symbolic.Swarm.CREF.CliPure (rcvMoveTerm_of_decryptMsgIdx_some)
open Symbolic.Swarm.Coinsplit.Lift (BinarySessionDecryptOk BridgeCCaseASpec BridgeCCaseBSpec CliLiveAtCli explainsCli_toClean)

namespace Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase

cref_hide_foreign_instances
cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open Proofs.libsignal.Hooks2 (cryptoOf')
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureDrawsCoins)
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng)

/-! ## `CoinSplit`, `ExplainsCli`, and `MovesFrom` Helpers -/

theorem coinSplit_append {σ₁ σ₂ τ₁ τ₂ : List MachineEvent}
    (h₁ : CoinSplit σ₁ τ₁) (h₂ : CoinSplit σ₂ τ₂) :
    CoinSplit (σ₁ ++ σ₂) (τ₁ ++ τ₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | keep hx _ ih => exact .keep hx ih
  | split hall hpref _ ih =>
    rw [List.append_assoc]
    exact .split hall hpref ih

theorem coinSplit_append_cons_nonRng {σ₁ σ₂ τ : List MachineEvent} {e : MachineEvent}
    (hne : eventKind e ≠ .rng)
    (hcs : CoinSplit (σ₁ ++ e :: σ₂) τ) :
    ∃ τ₁ τ₂, τ = τ₁ ++ e :: τ₂ ∧ CoinSplit σ₁ τ₁ ∧ CoinSplit σ₂ τ₂ := by
  induction σ₁ generalizing τ with
  | nil =>
    obtain ⟨τ₂, rfl, hcs₂⟩ := (Symbolic.Swarm.Coinsplit.S1.coinSplit_cons_nonRng_iff hne).mp hcs
    exact ⟨[], τ₂, rfl, .nil, hcs₂⟩
  | cons x σ₁' ih =>
    cases hcs with
    | @keep _ _ τ_rest hx hrest =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨x :: τ₁, τ₂, rfl, .keep hx h₁, h₂⟩
    | @split bs pieces _ τ_rest hall hpref hrest =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨pieces.map .rng ++ τ₁, τ₂, by simp [List.append_assoc], .split hall hpref h₁, h₂⟩

theorem coinSplit_tail_of_draw (draw : Bool) {coins out : HwBytes} (hne : coins ≠ []) :
    CoinSplit [.rng coins, .accept out]
      ((if draw then [MachineEvent.rng coins] else []) ++ [.accept out]) := by
  cases draw
  · exact CoinSplit.split (pieces := []) (by simp) List.nil_prefix
      (CoinSplit.keep (fun _ h => by cases h) CoinSplit.nil)
  · exact CoinSplit.split (pieces := [coins])
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hne)
      (by simp)
      (CoinSplit.keep (fun _ h => by cases h) CoinSplit.nil)

theorem coinSplit_blk_of_draw (draw : Bool) {w coins out : HwBytes} (hne : coins ≠ []) :
    CoinSplit [.recv w, .rng coins, .accept out]
      (.recv w :: ((if draw then [MachineEvent.rng coins] else []) ++ [.accept out])) :=
  CoinSplit.keep (fun _ h => by cases h) (coinSplit_tail_of_draw draw hne)

theorem noAdjRng_accept_blk (w coins out : HwBytes) :
    NoAdjRng [.recv w, .rng coins, .accept out] :=
  ⟨Or.inl (by simp [eventKind]), Or.inr (by simp [eventKind]), trivial⟩

theorem invisible_vis_nil :
    ∀ (δ : List Move) (tr : _root_.DY.ExecTrace),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | [], _, _ => rfl
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    rw [runMoves_cons_snd, hv, invisible_vis_nil δ (m.next tr) hδ, List.nil_append]

theorem explainsCli_prefix_of_split {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {σ_pre blk_cli τ_pre blk' : List MachineEvent} {g : Ghost} {ms : List Move}
    (hcs_pre : CoinSplit σ_pre τ_pre)
    (hhead : ∀ e ∈ blk'.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hex : ExplainsCli interp r S who ok (σ_pre ++ blk_cli) (τ_pre ++ blk') g ms)
    (hnrc : ¬ ReadCollision interp r S g ms (τ_pre ++ blk')) :
    ∃ ms₀ δ,
      ms = ms₀ ++ δ ∧
      ExplainsCli interp r S who ok σ_pre τ_pre g ms₀ ∧
      Clean interp r S who ok g ms₀ τ_pre ∧
      Clean interp r S who ok g (ms₀ ++ δ) (τ_pre ++ blk') ∧
      XplBlock interp r S who g ms₀ δ τ_pre blk' := by
  have hc_ext : Clean interp r S who ok g ms (τ_pre ++ blk') := explainsCli_toClean hex hnrc
  obtain ⟨ms₀, δ, rfl, hpre, hmatch⟩ :=
    matchedPrefix_split hc_ext.matched hhead (matchedPrefix_prefix_reachable hc_ext.matched)
  have hc₀ : Clean interp r S who ok g ms₀ τ_pre :=
    clean_prefix hpre.2.2.2.2.2.length_eq hc_ext
  have hex₀ : ExplainsCli interp r S who ok σ_pre τ_pre g ms₀ :=
    ⟨hcs_pre, hpre,
      _root_.Symbolic.Proofs.Swarm.SharedHelpers.outcomeFaithfulCli_prefix hex.2.2.1 hc₀.1.2,
      _root_.Symbolic.Proofs.Swarm.SharedHelpers.rngLengthsFaithfulCli_prefix hex.2.2.2⟩
  exact ⟨ms₀, δ, rfl, hex₀, hc₀, hc_ext, ⟨hpre, hc_ext.matched.2.1, hmatch⟩⟩

theorem explainsCli_clean_split_recv {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {σ_pre σ₂ τ' : List MachineEvent} {w : HwBytes} {g' : Ghost} {ms' : List Move}
    (hex' : ExplainsCli interp r S who ok (σ_pre ++ (.recv w :: σ₂)) τ' g' ms')
    (hnrc' : ¬ ReadCollision interp r S g' ms' τ') :
    ∃ τ'_pre τ₂ ms'_pre δ,
      τ' = τ'_pre ++ (.recv w :: τ₂) ∧
      ms' = ms'_pre ++ δ ∧
      CoinSplit σ_pre τ'_pre ∧
      CoinSplit σ₂ τ₂ ∧
      ExplainsCli interp r S who ok σ_pre τ'_pre g' ms'_pre ∧
      Clean interp r S who ok g' ms'_pre τ'_pre ∧
      Clean interp r S who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv w :: τ₂)) ∧
      XplBlock interp r S who g' ms'_pre δ τ'_pre (.recv w :: τ₂) := by
  obtain ⟨τ'_pre, τ₂, rfl, hcs_pre, hcs₂⟩ :=
    coinSplit_append_cons_nonRng (by simp [eventKind]) hex'.1
  have hhead : ∀ e ∈ (MachineEvent.recv w :: τ₂).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he; exact Or.inl rfl
  obtain ⟨ms'_pre, δ, rfl, hex_pre, hc_pre, hc_ext, hB⟩ :=
    explainsCli_prefix_of_split hcs_pre hhead hex' hnrc'
  exact ⟨τ'_pre, τ₂, ms'_pre, δ, rfl, rfl, hcs_pre, hcs₂, hex_pre, hc_pre, hc_ext, hB⟩

/-! ## `CliSlotPostCore` -/

@[expose] def CliSlotPostCore (NC : List Participant → (Nat → Bool) → Prop)
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (t t_clean : CliTurn) (c : _root_.DY.Libsignal.Composed.Refinement.Cli.CliCall)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (accepted : List HwBytes) (σ_pre : List MachineEvent) : Prop :=
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let blk_cli := cliEntryEvents c ++ cliExitEvents c code out
  ∃ (t_clean' : CliTurn) (accepted' : List HwBytes),
    PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted' ∧
    ∀ (who : List Participant) (ok : Nat → Bool),
      who[(callStarts σ_pre).length]? = some c.party →
      CliLiveAtCli interp' r S who ok t_clean accepted σ_pre →
      NC who ok →
      (∃ τ_out g ms, CoinSplit (σ_pre ++ blk_cli) τ_out ∧
          MatchedPrefix interp' r S who g ms τ_out) ∧
        (ok (callStarts σ_pre).length = decide (code = 0) →
          CliLiveAtCli interp' r S who ok t_clean' accepted' (σ_pre ++ blk_cli))

theorem CliSlotPostCore.mono {NC₁ NC₂ : List Participant → (Nat → Bool) → Prop}
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {t t_clean : CliTurn} {c : CliCall} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted : List HwBytes} {σ_pre : List MachineEvent}
    (himp : ∀ who ok, NC₁ who ok → NC₂ who ok)
    (h : CliSlotPostCore NC₂ interp P r t t_clean c code out files accepted σ_pre) :
    CliSlotPostCore NC₁ interp P r t t_clean c code out files accepted σ_pre := by
  obtain ⟨tc', acc', hsim', hstep⟩ := h
  exact ⟨tc', acc', hsim', fun who ok hwho hlive hnc₁ => hstep who ok hwho hlive (himp who ok hnc₁)⟩

/-! ## Shared Reselection, Bridge-C Non-Collision, and `τ₂` Cut Pinning -/

theorem cBad_cli_reselect_full {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g₁ : Ghost} {ms₁ : List Move} {σ₁ : List MachineEvent}
    {wire msg coins pt : HwBytes} {t₁ : _root_.DY.Bytes}
    (ht₁ : t₁ ∈ recvRepresentations interp r S g₁ ms₁ msg)
    (hnot_exc : ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp r S who ok g₁ ms₁ σ₁
      (.recv wire) [.rng coins, .accept pt] msg) :
    ∃ (τ₁' : List MachineEvent) (g' : Ghost) (ms' : List Move) (t' : _root_.DY.Bytes),
      ExplainsCli interp r S who ok σ₁ τ₁' g' ms' ∧
      ¬ ReadCollision interp r S g' ms' τ₁' ∧
      t' ∈ recvRepresentations interp r S g' ms' msg ∧
      ¬ RecvCollision interp r S g' ms' t' ∧
      ¬ ReselectCollision interp r S g' ms' t' ∧
      ¬ ((∃ t ∈ recvRepresentations interp r S g' ms' msg,
            ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
              (.recv wire) [.rng coins, .accept pt] t) ∧
          ∀ t ∈ recvRepresentations interp r S g' ms' msg,
            ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
              (.recv wire) [.rng coins, .accept pt] t →
            RecvCollision interp r S g' ms' t) := by
  refine Classical.byContradiction fun hno => hnot_exc ⟨⟨t₁, ht₁⟩, fun τ₁' g' ms' hex' hnrc' => ?_⟩
  by_cases hac :
      (∃ t ∈ recvRepresentations interp r S g' ms' msg,
        ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
          (.recv wire) [.rng coins, .accept pt] t) ∧
      ∀ t ∈ recvRepresentations interp r S g' ms' msg,
        ModelAcceptsTermAfterAttackerSendsMoves interp r S who ok g' ms' τ₁'
          (.recv wire) [.rng coins, .accept pt] t →
        RecvCollision interp r S g' ms' t
  · exact Or.inr hac
  · refine Or.inl fun t' ht' => Classical.byContradiction fun hnc => ?_
    exact hno ⟨τ₁', g', ms', t', hex', hnrc', ht',
      fun hc => hnc (Or.inl hc), fun hrs => hnc (Or.inr hrs), hac⟩

theorem not_acceptCollision_of_bridgeC
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ₁' : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_sess : GhostState HwBytes}
    {wire msg pt : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {g' : Ghost} {ms' : List Move}
    (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r)
    (hCA : BridgeCCaseASpec)
    (hCB : BridgeCCaseBSpec)
    (hwho : who[(callStarts τ₁').length]? = some me)
    (hrel : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ₁')
    (hc' : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' ms' τ₁')
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_sess wire msg pt inner rc)
    (hnac_cli : ¬ ((∃ t ∈ recvRepresentations (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) g' ms' msg,
          ModelAcceptsTermAfterAttackerSendsMoves (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
            who ok g' ms' τ₁' (.recv wire)
            [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept pt] t) ∧
        ∀ t ∈ recvRepresentations (interpOfParams interp P) r
            (compSemOf (interpOfParams interp P) r) g' ms' msg,
          ModelAcceptsTermAfterAttackerSendsMoves (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
            who ok g' ms' τ₁' (.recv wire)
            [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept pt] t →
          RecvCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
            g' ms' t)) :
    ¬ AcceptCollision (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok g' ms' τ₁' (.recv wire)
        ((if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
            inner.senderRatchetKey then
          [MachineEvent.rng (CryptoGames.HMAC.keyToBytes32 rc)] else []) ++ [.accept pt]) msg := by
  let interp' := interpOfParams interp P
  let coins := CryptoGames.HMAC.keyToBytes32 rc
  have hcoins_len : coins.length = 32 := Symbolic.Swarm.CREF.Cli.Slots.keyToBytes32_length rc
  have hcoins_ne : coins ≠ [] := Symbolic.Swarm.CREF.Cli.Slots.keyToBytes32_ne_nil rc
  have hcs_drop : CoinSplit [.rng coins, .accept pt] ([] ++ [.accept pt]) :=
    coinSplit_tail_of_draw false hcoins_ne
  have hcs_full : CoinSplit [.rng coins, .accept pt] ([.rng coins] ++ [.accept pt]) :=
    coinSplit_tail_of_draw true hcoins_ne
  rintro ⟨⟨t₁, ht₁, hacc₁⟩, hall_col⟩
  have hcs_mid : CoinSplit [.rng coins, .accept pt]
      ((if pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state inner.senderRatchetKey then
        [MachineEvent.rng coins] else []) ++ [.accept pt]) :=
    coinSplit_tail_of_draw _ hcoins_ne
  apply hnac_cli
  refine ⟨⟨t₁, ht₁, _, hcs_mid, hacc₁⟩, fun t₂ ht₂ hacc_cli₂ => ?_⟩
  by_contra hncol₂
  have htwo := (Symbolic.Swarm.Coinsplit.P3.acceptsViaCli_iff_two_mids
    (σ_rest := []) hcoins_len).mp hacc_cli₂
  cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state inner.senderRatchetKey
  · dsimp only [interp'] at hdraw
    simp only [hdraw, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hall_col
    rcases htwo with h0 | h32
    · exact hncol₂ (hall_col t₂ ht₂ h0)
    · exact hncol₂ (hCA hext hagree hwf hwho hrel hc' hbin hdraw ht₂ hcs_full rfl h32)
  · dsimp only [interp'] at hdraw
    simp only [hdraw, ↓reduceIte, List.cons_append, List.nil_append] at hall_col
    rcases htwo with h0 | h32
    · exact hncol₂ (hCB hext hagree hwf hwho hrel hc' hbin hdraw ht₂ hcs_drop rfl h0)
    · exact hncol₂ (hall_col t₂ ht₂ h32)

set_option maxHeartbeats 400000 in
theorem session_cut_tau2_eq_mid
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ'_pre τ₂ : List MachineEvent} {me : Participant}
    {st st' : PqParty} {d_me : DirectorySnapshot} {x : RecordExtras} {g_sess : GhostState HwBytes}
    {wire msg out : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {g' : Ghost} {ms'_pre δ : List Move}
    (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r)
    (hCA : BridgeCCaseASpec)
    (hCB : BridgeCCaseBSpec)
    (hwho : who[(callStarts τ'_pre).length]? = some me)
    (hrel_pre : PureCRel (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok records sent accepted τ'_pre)
    (hc_ext : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv wire :: τ₂)))
    (hB_blk : XplBlock (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who g' ms'_pre δ τ'_pre (.recv wire :: τ₂))
    (hrng_cli : RngLengthsFaithfulCli (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ δ))
    (hcs₂ : CoinSplit [.rng (CryptoGames.HMAC.keyToBytes32 rc), .accept out] τ₂)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r accepted sent records me st st'
      d_me x g_sess wire msg out inner rc)
    (hNoBobStart : ∀ (pre post : List Move) (b a : Participant)
        (kh : _root_.DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
        (mh : _root_.DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
        (spqrMsgIdx : UInt32) (shown : Nat) (pieces : List HwBytes),
      δ = pre ++ Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown :: post →
      τ₂ = pieces.map .rng ++ [.accept out] →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre →
      List.Forall₂ (EventMatchesEntry (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g')
        (.recv wire :: τ₂)
        ((Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown).vis (runTraceMoves r (ms'_pre ++ pre))) →
      False)
    (hCurNoCol : ∀ (pre post : List Move) (m : Move) (mid : List MachineEvent) (t_rep : _root_.DY.Bytes),
      (mid = [] ∨ mid = [.rng (CryptoGames.HMAC.keyToBytes32 rc)]) →
      δ = pre ++ m :: post →
      τ₂ = mid ++ [.accept out] →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms'_pre) pre →
      MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms'_pre)).1) post →
      ((∃ q sIdx mIdx pqIdx spIdx w, m = .decrypt q sIdx mIdx pqIdx spIdx w) ∨
       (∃ q sIdx mIdx skIdx pqIdx spIdx w, m = .decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w)) →
      rcvMoveTerm (runTraceMoves r (ms'_pre ++ pre)) m = some t_rep →
      t_rep ∈ recvRepresentations (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ pre) msg ∧
        ¬ RecvCollision (interpOfParams interp P) r
          (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ pre) t_rep) :
    τ₂ = (if pureDrawsCoins (cryptoOf' (interpOfParams interp P)) (pqSession x g_sess).state
            inner.senderRatchetKey then
          [MachineEvent.rng (CryptoGames.HMAC.keyToBytes32 rc)] else []) ++ [.accept out] := by
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let coins := CryptoGames.HMAC.keyToBytes32 rc
  have hcoins_len : coins.length = 32 := Symbolic.Swarm.CREF.Cli.Slots.keyToBytes32_length rc
  have hcoins_ne : coins ≠ [] := Symbolic.Swarm.CREF.Cli.Slots.keyToBytes32_ne_nil rc
  have hτ₂_pieces : ∃ pieces : List HwBytes, τ₂ = pieces.map .rng ++ [.accept out] := by
    cases hcs₂ with
    | keep hne _ => exact absurd rfl (hne coins)
    | @split _ pieces _ τ_after _ _ hcs_after =>
      cases hcs_after with
      | @keep _ _ τ_nil _ hcs_nil =>
        cases hcs_nil
        exact ⟨pieces, rfl⟩
  obtain ⟨pieces, hτ₂_eq⟩ := hτ₂_pieces
  have hhead : ∀ e ∈ (MachineEvent.recv wire :: τ₂).head?,
      eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he; exact Or.inl rfl
  have hne_blk : (MachineEvent.recv wire :: τ₂) ≠ [] := by simp
  have htail : ∀ e ∈ (MachineEvent.recv wire :: τ₂).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he
    simp only [List.tail_cons, hτ₂_eq, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨bs, _, rfl⟩ | rfl <;> simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨_hs, ha0, hm0⟩, hpost⟩ :=
    xpl_oneMove hB_blk hhead hne_blk htail
  have hrun_pre : (runMoves pre (runTraceMoves r ms'_pre)).1 = runTraceMoves r (ms'_pre ++ pre) :=
    (Symbolic.Swarm.CREF.TR.runTrace_append r ms'_pre pre).symm
  have ha : m.LogsSessionCompletion (runTraceMoves r (ms'_pre ++ pre)) := hrun_pre ▸ ha0
  have hm_vis : List.Forall₂ (EventMatchesEntry interp' r S g')
      (.recv wire :: τ₂) (m.vis (runTraceMoves r (ms'_pre ++ pre))) :=
    hrun_pre ▸ hm0
  obtain ⟨v0, hv0, hv0k, _⟩ := xpl_head_entry hm_vis rfl
  have hrk := xpl_recvHeadKind m (runTraceMoves r (ms'_pre ++ pre)) hv0 hv0k
  have hacc_mem : MachineEvent.accept out ∈ (MachineEvent.recv wire :: τ₂) := by
    simp [hτ₂_eq]
  obtain ⟨v_acc, hv_acc, hev_acc⟩ := xpl_forall₂_mem_left hm_vis (.accept out) hacc_mem
  have hv_acck : v_acc.kind = .accept := by rw [xpl_kind_of_matches hev_acc]; rfl
  have hm_dec : (∃ q sIdx mIdx pqIdx spIdx w, m = .decrypt q sIdx mIdx pqIdx spIdx w) ∨
      (∃ q sIdx mIdx skIdx pqIdx spIdx w, m = .decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w) := by
    cases m with
    | aliceStart a _ _ _ _ _ =>
      rcases xpl_accept_by (p := a) _ _ hv_acc hv_acck (Or.inr rfl) with h | h <;> cases h
    | bobStart b pbk otpk pqpk msgIdx w spIdx opIdx =>
      exact (hNoBobStart pre post b pbk otpk pqpk msgIdx w spIdx opIdx pieces rfl hτ₂_eq hpre hm_vis).elim
    | decrypt q sIdx mIdx pqIdx spIdx w => exact Or.inl ⟨q, sIdx, mIdx, pqIdx, spIdx, w, rfl⟩
    | decryptSkipped q sIdx mIdx skIdx pqIdx spIdx w =>
      exact Or.inr ⟨q, sIdx, mIdx, skIdx, pqIdx, spIdx, w, rfl⟩
    | reject _ =>
      rcases xpl_accept_by (p := r.alice) _ _ hv_acc hv_acck (Or.inl rfl) with h | h <;> cases h
    | _ => exact False.elim hrk
  have hread : isReadMove m = true := by
    rcases hm_dec with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
  have hexp_nil : exposures (runTraceMoves r (ms'_pre ++ pre))
      (m.next (runTraceMoves r (ms'_pre ++ pre))) = [] := by
    cases hexp : exposures (runTraceMoves r (ms'_pre ++ pre))
        (m.next (runTraceMoves r (ms'_pre ++ pre))) with
    | nil => rfl
    | cons v_leak vtl =>
      have hv_mem_exp : v_leak ∈ exposures (runTraceMoves r (ms'_pre ++ pre))
          (m.next (runTraceMoves r (ms'_pre ++ pre))) := by simp [hexp]
      have hv_mem_vis : v_leak ∈ m.vis (runTraceMoves r (ms'_pre ++ pre)) := by
        rw [xpl_vis_eq]; exact List.mem_append_right _ hv_mem_exp
      obtain ⟨ev_l, hev_l_mem, hev_l_match⟩ := xpl_forall₂_mem_right hm_vis v_leak hv_mem_vis
      have hev_lk : eventKind ev_l = .leak := by
        rw [← xpl_kind_of_matches hev_l_match]; exact xpl_exposures_kind hv_mem_exp
      simp only [List.mem_cons] at hev_l_mem
      rcases hev_l_mem with rfl | htl_mem
      · simp [eventKind] at hev_lk
      · exact ((htail ev_l htl_mem).2.2 hev_lk).elim
  have hrng_m : ∀ (v : VisEntry) (t : _root_.DY.Bytes),
      v ∈ m.vis (runTraceMoves r (ms'_pre ++ pre)) → v.kind = .rng → v.layout = .single →
      v.terms = [t] → (gamma interp' S g' t).length = 32 := by
    have hidx : (ms'_pre ++ (pre ++ m :: post))[(ms'_pre ++ pre).length]? = some m := by
      rw [← List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
    have htake : (ms'_pre ++ (pre ++ m :: post)).take (ms'_pre ++ pre).length =
        ms'_pre ++ pre := by
      rw [← List.append_assoc, List.take_left]
    have h := hrng_cli (ms'_pre ++ pre).length m hidx
    dsimp only at h
    rw [htake] at h
    exact h (List.any_eq_true.mpr ⟨v0, hv0, by rw [hv0k]; rfl⟩)
  have hcs_blk' : CoinSplit [.recv wire, .rng coins, .accept out] (.recv wire :: τ₂) :=
    .keep (fun _ h => by cases h) hcs₂
  have hdich := (Symbolic.Swarm.Coinsplit.P2.accepted_recv_blk_dichotomy_of_rngLengths
    hcoins_len hrng_m hread ha hexp_nil hcs_blk' hm_vis).1
  have hτ₂_dich : τ₂ = [.accept out] ∨ τ₂ = [.rng coins, .accept out] := by
    rcases hdich with h2 | h3
    · exact Or.inl (List.cons.inj h2).2
    · exact Or.inr (List.cons.inj h3).2
  have hpre_vis : (runMoves pre (runTraceMoves r ms'_pre)).2 = [] :=
    invisible_vis_nil pre _ hpre
  have hpost_vis : (runMoves post (m.next (runMoves pre (runTraceMoves r ms'_pre)).1)).2 = [] :=
    invisible_vis_nil post _ hpost
  have hvis_pre2 : runVis r (ms'_pre ++ pre) = runVis r ms'_pre := by
    rw [Symbolic.Swarm.CREF.TR.runVis_append, hpre_vis, List.append_nil]
  have hlen_pre2 : τ'_pre.length = (runVis r (ms'_pre ++ pre)).length :=
    hB_blk.pre.2.2.2.2.2.length_eq.trans (congrArg List.length hvis_pre2).symm
  have hms_assoc1 : ms'_pre ++ (pre ++ m :: post) = (ms'_pre ++ pre) ++ (m :: post) :=
    (List.append_assoc ms'_pre pre (m :: post)).symm
  have hc_ext' : Clean interp' r S who ok g' ((ms'_pre ++ pre) ++ (m :: post))
      (τ'_pre ++ (.recv wire :: τ₂)) := by rwa [← hms_assoc1]
  have hc_pre2 : Clean interp' r S who ok g' (ms'_pre ++ pre) τ'_pre :=
    clean_prefix hlen_pre2 hc_ext'
  have hvis_eq : runVis r ((ms'_pre ++ pre) ++ (m :: post)) =
      runVis r ((ms'_pre ++ pre) ++ [m]) := by
    have hm_post : m :: post = [m] ++ post := rfl
    rw [hm_post, ← List.append_assoc, Symbolic.Swarm.CREF.TR.runVis_append]
    have htr_m : runTraceMoves r ((ms'_pre ++ pre) ++ [m]) =
        m.next (runMoves pre (runTraceMoves r ms'_pre)).1 := by
      rw [Symbolic.Swarm.CREF.TR.runTrace_snoc, hrun_pre]
    rw [htr_m, hpost_vis, List.append_nil]
  have hlen_m : (τ'_pre ++ (.recv wire :: τ₂)).length =
      (runVis r ((ms'_pre ++ pre) ++ [m])).length :=
    hc_ext'.1.1.2.2.2.2.2.length_eq.trans (congrArg List.length hvis_eq)
  have hc_m : Clean interp' r S who ok g' ((ms'_pre ++ pre) ++ [m])
      (τ'_pre ++ (.recv wire :: τ₂)) := by
    have hms_assoc2 : ms'_pre ++ (pre ++ m :: post) = ((ms'_pre ++ pre) ++ [m]) ++ post := by
      simp [List.append_assoc]
    have hc_ext'' : Clean interp' r S who ok g' (((ms'_pre ++ pre) ++ [m]) ++ post)
        (τ'_pre ++ (.recv wire :: τ₂)) := by rwa [← hms_assoc2]
    have hc_ext''' : Clean interp' r S who ok g' (((ms'_pre ++ pre) ++ [m]) ++ post)
        ((τ'_pre ++ (.recv wire :: τ₂)) ++ []) := by rw [List.append_nil]; exact hc_ext''
    exact clean_prefix hlen_m hc_ext'''
  have hdec_vis_none : ∀ sIdx mIdx w,
      (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt mIdx = none →
      v0 ∈ decVis (runTraceMoves r (ms'_pre ++ pre))
        (m.next (runTraceMoves r (ms'_pre ++ pre))) sIdx mIdx w → False := by
    intro sIdx mIdx w hnone hv
    cases hpt : receivedPlaintext (runTraceMoves r (ms'_pre ++ pre))
        (m.next (runTraceMoves r (ms'_pre ++ pre))) <;>
      simp [decVis, hnone, hpt, rngEntry] at hv
    · obtain ⟨_, _, _, rfl⟩ := hv; cases hv0k
    · rcases hv with ⟨_, _, _, rfl⟩ | rfl <;> cases hv0k
  obtain ⟨msgIdx, hm_idx, t_rep, hget_rep⟩ :
      ∃ msgIdx, m.decryptMsgIdx? = some msgIdx ∧
        ∃ t_rep, (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt msgIdx = some t_rep := by
    rcases hm_dec with ⟨q, sIdx, mIdx, pqIdx, spIdx, w, rfl⟩ |
        ⟨q, sIdx, mIdx, skIdx, pqIdx, spIdx, w, rfl⟩ <;>
    · cases hget : (runTraceMoves r (ms'_pre ++ pre)).getMessageSentAt mIdx with
      | some t_rep => exact ⟨mIdx, rfl, t_rep, hget⟩
      | none =>
        rw [Move.vis, hexp_nil, List.append_nil] at hv0
        exact (hdec_vis_none sIdx mIdx w hget hv0).elim
  have hrcv_term : rcvMoveTerm (runTraceMoves r (ms'_pre ++ pre)) m = some t_rep :=
    rcvMoveTerm_of_decryptMsgIdx_some hm_idx hget_rep
  have hget_ext :
      (runTraceMoves r ((ms'_pre ++ pre) ++ [].map .attackerSend)).getMessageSentAt msgIdx =
        some t_rep := by
    rw [List.map_nil, List.append_nil]; exact hget_rep
  have hcs_drop : CoinSplit [.rng coins, .accept out] ([] ++ [.accept out]) :=
    coinSplit_tail_of_draw false hcoins_ne
  have hcs_full : CoinSplit [.rng coins, .accept out] ([.rng coins] ++ [.accept out]) :=
    coinSplit_tail_of_draw true hcoins_ne
  rcases hτ₂_dich with rfl | rfl
  · obtain ⟨ht_rep, hnc_rep⟩ :=
      hCurNoCol pre post m [] t_rep (Or.inl rfl) rfl rfl hpre hpost hm_dec hrcv_term
    have hexpl_m : ExplainsMoves interp' r S who ok g'
        ((ms'_pre ++ pre) ++ [].map .attackerSend ++ [m])
        (τ'_pre ++ .recv wire :: ([MachineEvent.accept out]).take (0 + 1)) := by
      rw [List.map_nil, List.append_nil]; exact hc_m.1
    have hacc_via : ModelAcceptsTermAfterCoinSplit interp' r S who ok g' (ms'_pre ++ pre) τ'_pre
        (.recv wire) [.accept out] t_rep := by
      refine ⟨[], m, msgIdx, 0, out, g', ?_, hm_idx, rfl, fun _ _ => rfl,
        hget_ext, rfl, rfl, hexpl_m⟩
      intro _ hx; cases hx
    cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state inner.senderRatchetKey
    · rfl
    · exact absurd
        (hCB hext hagree hwf hwho hrel_pre hc_pre2 hbin hdraw ht_rep hcs_drop rfl hacc_via)
        hnc_rep
  · obtain ⟨ht_rep, hnc_rep⟩ :=
      hCurNoCol pre post m [.rng coins] t_rep (Or.inr rfl) rfl rfl hpre hpost hm_dec hrcv_term
    have hexpl_m : ExplainsMoves interp' r S who ok g'
        ((ms'_pre ++ pre) ++ [].map .attackerSend ++ [m])
        (τ'_pre ++ .recv wire :: ([MachineEvent.rng coins, MachineEvent.accept out]).take (1 + 1)) := by
      rw [List.map_nil, List.append_nil]; exact hc_m.1
    have hacc_via : ModelAcceptsTermAfterCoinSplit interp' r S who ok g' (ms'_pre ++ pre) τ'_pre
        (.recv wire) [.rng coins, .accept out] t_rep := by
      refine ⟨[], m, msgIdx, 1, out, g', ?_, hm_idx, rfl, fun _ _ => rfl,
        hget_ext, rfl, ?_, hexpl_m⟩
      · intro _ hx; cases hx
      · simp [eventKind]
    cases hdraw : pureDrawsCoins (cryptoOf' interp') (pqSession x g_sess).state inner.senderRatchetKey
    · exact absurd
        (hCA hext hagree hwf hwho hrel_pre hc_pre2 hbin hdraw ht_rep hcs_full rfl hacc_via)
        hnc_rep
    · rfl

end Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
