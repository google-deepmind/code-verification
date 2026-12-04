/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.DiffieHellman
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.UA.XlateSteps
import BugInjection.Proofs.Spec.Common443.Census443Defs
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman

/-!
# Real-Primitive Prefix Pinning, Step-1 Non-Collision, and Whole-Trace `Explains` Refutation (`RealNoExplains.lean`)

Establishes under arbitrary `interp : ExternInterpretation` (with zero `compTag4` HMAC inversion):
1. `not_nextEventCollides_ev1_m1_real`: Call 1 (`ev1_m1`, 20-byte plaintext `< 32`) cannot trigger
   `NextEventCollides` after Call 0 (`ev0`) under `ExternContractsHoldCli` and `RealPrimsMatch`.
2. `bobDone_nil_of_explains_m1_2_real`: after `[.run ev0, .run ev1_m1]`, `bobDoneBaseKeys` is `[]`.
3. `knownBaseKeyOn_of_explains_m1_3_real`: after `[.run ev0, .run ev1_m1, .run ev2_m1]`, Alice's
   pre-key `ek` is recorded in `bobDoneBaseKeys` (`KnownBaseKeyOn`).
4. `not_explains_m1_real`: no `(g, ss, vis)` explains `m1Events = [ev0, ev1_m1, ev2_m1, ev3_m1]`,
   proved purely symbolically via `PathFaithfulAt`, `NoSkippedKeys`, receiver-chain index `1 ≠ 0`,
   and timestamp-freshness (`StampsLt interp S g tr₂.length`) of Bob's `bobStart` DH ratchet key
   `randTerm tr₂.length 32`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open DY.Libsignal.PQXDH
  (PQXDHState PQXDHEvent HandshakeKeys agree bobAgreement isCanonicalKey errToOption)
open DY.Libsignal.TripleRatchet
  (TRState TREvent TRSignalMsg RecvChain parseTrSignalMsg computeMac trMsgKeys
   kdfCk createChain findRecvChain setRecvChain consumeMessageKey recvChainFor spqrB2A maxReceiverChains)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch NextEventCollides CollisionAfterExplainedPrefix
   ReadCollisionCliClassical)
open Symbolic.Swarm.CREF (b1_setupTr4)
open Symbolic.Swarm.CREF.TR (setupTrace_reachable)
open Symbolic.Swarm.CREF.TR.FreshSigma
  (StampsLt TraceEntriesLt MemoStampsLt
   stampsLt_rand_of_lt stampsLt_dhPk stampsLt_dh_pack stampsLt_dhPk_pack
   stampsLt_kdf_pack stampsLt_trunc_pack stampsLt_spqrInit stampsLt_spqrParams stampsLt_spqrRecv
   stampsLt_parseTrSignalMsg stampsLt_bobAgreement
   attackerKnows_stampsLt traceEntriesLt_of_reachable traceEntriesLt_at?_net
   baseAttackerKnows_append_network)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents flatEvent flatEntry flatExit runOk)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok runSteps_reachable invisible_eq_network network_preCond)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs rnd RndE NetE EvP EvT EvC StP StT aliceOut aliceSt aliceTr aliceTrOpt
   bobOut bobSt0 encSt ratchetState skipTr)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (iniPrefixStateSecretsInvAt_of_matchedPrefix_ini memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt (not_pt_collision_of_ne_bytes)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_collisionAfterExplainedPrefix_of_splits
   not_nextEventCollidesClassical_init not_nextEventCollidesClassical_send
   not_readCollisionCliClassical_of_no_recv
   bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv
   runMatches_filter_send_send)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
  (step_network_next runSteps_invisible_at?_trState runSteps_invisible_at?_pqxdhState
   runSteps_invisible_getEventAt_pqxdh runSteps_invisible_bobDoneBaseKeys
   runSteps_invisible_length_le)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (if_pos' if_neg' stepsWF_append matchesEventsAt_run_exit0_inv length_append_eq
   at?_append_same_eq at?_append_other_eq at?_ge_length_eq
   bind_some_inv isSome_iff_exists guard_some_inv getEntry_some_inv
   receiveMessage_some_inv getLocalState_tr_some_inv getKey_some_inv
   lookupIdentity_some_inv receiveSignalMsg_some_inv
   setupTr4_pqxdhState_eq setupTr4_pqxdhEvent_eq setupTr4_trState_none setupTr4_bobDone_nil
   getMessageSentAt_of_at?_net encTrCl messageEncrypt_pin_aux)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B
  (bobTr0 aliceTr_bobDone_eq encTrCl_bobDone_eq
   aliceTr_pqxdhState_eq encTrCl_pqxdhState_eq encTrCl_pqxdhEvent_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003
  (bobTr0_bobDone_mem NoSkippedKeys noSkippedKeys_setupTr4 noSkippedKeys_runSteps_invisible
   noSkippedKeys_aliceTr noSkippedKeys_encTrCl noSkippedKeys_bobTr0
   aliceTr_trState_eq encTrCl_trState_eq bobTr0_trState_eq aliceTr_pqxdhEvent_eq
   not_messageDecryptSkipped_of_noSkippedKeys)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Call 1 (`ev1_m1`, 20-Byte Plaintext `< 32`) Non-Collision -/

private def ev0RngEvents : List MachineEvent :=
  (CliCoinSplit.initiateDrawsOfCoins coins0Bytes).map MachineEvent.rng

private theorem coins0Bytes_length : coins0Bytes.length = 192 := by decide +kernel

private theorem ev0RngEvents_length : ev0RngEvents.length = 34 := by
  have hl := congrArg List.length (CliCoinSplit.initiateDrawsOfCoins_lengths coins0Bytes_length)
  simpa [ev0RngEvents] using hl

private theorem ev0RngEvents_kind : ∀ e ∈ ev0RngEvents, eventKind e = .rng := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem bun0Bytes_getElem4_ne_one : bun0Bytes[4]? ≠ some 1#8 := by decide +kernel

private theorem ev0RngEvents_take_1_gt {k : Nat} (hk : k < 32) :
    ∀ e ∈ ev0RngEvents.take 1, k < (Census443Defs.eventBytes e).length := by
  have htake : ev0RngEvents.take 1 = [MachineEvent.rng (coins0Bytes.take 32)] := rfl
  intro e he
  rw [htake, List.mem_singleton] at he
  subst he
  have h32 : (coins0Bytes.take 32).length = 32 := by decide +kernel
  change k < (coins0Bytes.take 32).length
  rw [h32]
  exact hk

private theorem ev0RngEvents_drop_33_gt {k : Nat} (hk : k < 32) :
    ∀ e ∈ ev0RngEvents.drop 33, k < (Census443Defs.eventBytes e).length := by
  have hdrop : ev0RngEvents.drop 33 = [MachineEvent.rng ((coins0Bytes.drop 160).take 32)] := by
    unfold ev0RngEvents CliCoinSplit.initiateDrawsOfCoins
    rw [← List.map_drop]
    have h33 : ([coins0Bytes.take 32] ++
        (List.range 32).map fun j => (coins0Bytes.drop (32 + 4 * j)).take 4).length = 33 := by
      simp
    rw [List.drop_left' h33]
    rfl
  intro e he
  rw [hdrop, List.mem_singleton] at he
  subst he
  have h32 : ((coins0Bytes.drop 160).take 32).length = 32 := by decide +kernel
  change k < ((coins0Bytes.drop 160).take 32).length
  rw [h32]
  exact hk

private theorem list_eq_two_splits {α : Type} {a b x : α} {xs ys : List α}
    (h : [a, b] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b]) ∨
    (xs = [a] ∧ x = b ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, xs⟩⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr ⟨rfl, rfl, rfl⟩
  · simp at h

private theorem schedFits_ev0 :
    SchedFits (callsOf [.run ev0]) ["alice"] (fun _ => true) := by
  have hcalls : callsOf [.run ev0] = [("alice", true)] := rfl
  rw [hcalls]
  refine ⟨by decide, fun k p b hget => ?_⟩
  rcases k with _ | k <;> simp at hget
  obtain ⟨rfl, rfl⟩ := hget
  rfl

private theorem flatEvents_ev0_eq :
    flatEvents [.run ev0] = [.recv bun0Bytes, .rng coins0Bytes] := by
  dsimp only [flatEvents, flatEvent, flatEntry, flatExit, runOk, ev0]
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq]
  rfl

theorem not_collisionAfterExplainedPrefix_ev0_ev1_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r) :
    ¬ CollisionAfterExplainedPrefix interp r S [.run ev0, .run ev1_m1] := by
  have hbf : BreakFree [.run ev0, .run ev1_m1] :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  refine not_collisionAfterExplainedPrefix_of_splits hbf ?_
  intro evs₁ ev evs₂ g ss vis hevs hex
  rcases list_eq_two_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
  · injection hev with hev'; subst hev'
    exact not_nextEventCollidesClassical_init rfl
  · injection hev with hev'; subst hev'
    have hnrc₁ : ¬ ReadCollisionCliClassical interp r S g ss [.run ev0] := by
      refine not_readCollisionCliClassical_of_no_recv ?_
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_singleton] at hev'
      injection hev' with hev''; subst hev''; cases hcmd'
    have hlen1 : ev1_m1.input.length < 32 := by
      dsimp only [ev1_m1]; rw [pt1M1Raw_eq]; decide +kernel
    refine not_nextEventCollidesClassical_send hwf schedFits_ev0 hex hnrc₁ rfl ?_
    intro τ ms hex_cli _ hnb hbme hmcol
    rw [flatEvents_ev0_eq] at hex_cli
    obtain ⟨hτ, hex_hw⟩ := CliCoinSplit.init_exit0_cut_eq rfl coins0Bytes_length hex_cli
    subst hτ
    change ExplainsMoves interp r S ["alice"] (fun _ => true) g ms (.recv bun0Bytes :: ev0RngEvents) at hex_hw
    have hem : EventMatchesEntry interp r S g (.pt ev1_m1.input) (ptEntryOfNextEncrypt r ms) :=
      ⟨rfl, by simpa [EventMatchesEntry, BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt,
        eventBytes] using hbme⟩
    have hmcol' : MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (runTraceMoves r ms) (runVis r ms)
        (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms := by
      simpa [MemoCollisionOn, ptEntryAt, ptEntryOfNextEncrypt] using hmcol
    refine (not_pt_collision_of_ne_bytes hem fun t ht x hx hinj hval_eq => ?_) hmcol'
    have hinv := iniPrefixStateSecretsInvAt_of_matchedPrefix_ini hwf hnb hex_hw.1
      ev0RngEvents_length ev0RngEvents_kind bun0Bytes_getElem4_ne_one
    have hgt : ev1_m1.input.length < x.2.2.length :=
      memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks hc.1 hReal hwf hex_hw.1 hinv hlen1
        ev0RngEvents_kind (ev0RngEvents_take_1_gt hlen1) (ev0RngEvents_drop_33_gt hlen1)
        t ht x hx hinj
    rw [hval_eq] at hgt
    exact Nat.lt_irrefl _ hgt

theorem not_nextEventCollides_ev1_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1_m1 :=
  fun hnext => not_collisionAfterExplainedPrefix_ev0_ev1_m1_real hc hReal hwf
    ⟨[.run ev0], ev1_m1, [], g, ss, vis, rfl, hex, hnext⟩

/-! ## 2. Prefix Invariants Across `[ev0, ev1_m1]` and `[ev0, ev1_m1, ev2_m1]` -/

theorem bobDone_nil_of_explains_m1_2_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hNe : r.alice ≠ r.bob)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1]) :
    bobDoneBaseKeys (runTrace r ss) = [] := by
  have hbf : BreakFree [.run ev0, .run ev1_m1] :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  have hex_cl := explainsClassical_of hex hbf
  refine bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hNe hex_cl.2.2.2 ?_
  intro ev _ hmem ⟨_, hcmd⟩ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with heq | heq <;> (injection heq with heq'; subst heq'; cases hcmd)

private theorem setupTrace_eq_setupTr4 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = b1_setupTr4 "alice" "bob" := by
  rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.setupTrace_eq_t4 ha hb hopk,
      ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps.setupTrace_false_eq,
      Symbolic.Swarm.CREF.b1_setupTrace_eq
        Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0
        (by show "alice" ≠ "bob"; decide)]
  rfl

private theorem out1M1_parse_inv_real :
    ∃ p, parsePreKeyWire out1M1Bytes = some p ∧
      p.message = msg1M1Bytes ∧
      msg1M1Bytes.take (msg1M1Bytes.length - 8) = wire1M1Bytes ∧
      msg1M1Bytes.drop (msg1M1Bytes.length - 8) = mac1M1Bytes ∧
      p.inner.counter = 0 := by
  have h := checkPreKey7003_m1
  unfold checkPreKey7003 at h
  cases hp : parsePreKeyWire out1M1Bytes <;> rw [hp] at h
  · cases h
  · next p =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, rfl, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.2, h.1.1.1.1.2⟩

private theorem msg1M1_tryFrom_cnt0_real :
    ∃ m : CryptoGames.LibsignalSession.SignalMessage,
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes = .ok m ∧
      m.counter = 0 := by
  have h : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes with
    | .ok m => decide (m.counter = 0)
    | .error _ => false) = true := by decide +kernel
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes <;> rw [htry] at h
  · cases h
  · exact ⟨_, rfl, of_decide_eq_true h⟩

private theorem step0_aliceStart_trace_eq
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre₀ : List Step} {s₀ : Step} {v₀ : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hinv₀ : ∀ x ∈ pre₀, x.cls = .invisible)
    (hrm₀ : RunMatches interp r S g (runSteps pre₀ (setupTrace r)) s₀ ev0 v₀ none) :
    let tr₀ := runSteps pre₀ (setupTrace r)
    ∃ spkPk pqPk,
      s₀.next tr₀ = aliceTr tr₀ "alice" "bob" (randTerm 0 32)
        (DY.DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk := by
  intro tr₀
  obtain ⟨hcls, hparty, hfits, hpeer, hok, _, hv_eq, inp, drs, outs, hv_split,
    hinp, _, _, _, _⟩ := hrm₀
  cases s₀ with
  | aliceStart a b idH regB bh =>
    have ha' : a = "alice" := Option.some.inj hparty
    subst ha'
    dsimp only [Step.MatchesSetupPeer] at hpeer
    rw [hb] at hpeer; subst hpeer
    have hok' : ((DY.Libsignal.Composed.aliceStart "alice" "bob" idH regB bh).run tr₀).1.isSome = true := by
      dsimp only [Step.ok, Step.toInput] at hok
      erw [stepIn_ok] at hok
      exact hok
    obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.aliceStart_eq_inline] at hrun
    obtain ⟨_, _, hhs, _, _⟩ := bind_some_inv hrun
    unfold DY.Libsignal.PQXDH.aliceHandshake at hhs
    obtain ⟨ikA, _, hik, htr_ik, hhs1, _⟩ := bind_some_inv hhs
    obtain ⟨hat_ik, htr_ik'⟩ := getKey_some_inv hik; rw [htr_ik'] at htr_ik; subst htr_ik
    obtain ⟨⟨ikBPk, vkB⟩, _, hreg, htr_reg, hhs2, _⟩ := bind_some_inv hhs1
    obtain ⟨honB, hat_reg, htr_reg'⟩ := lookupIdentity_some_inv hreg; rw [htr_reg'] at htr_reg; subst htr_reg
    obtain ⟨spkPk, _, hspk, htr_spk, hhs3, _⟩ := bind_some_inv hhs2
    obtain ⟨hat_spk, htr_spk'⟩ := receiveMessage_some_inv hspk; rw [htr_spk'] at htr_spk; subst htr_spk
    obtain ⟨spkSig, _, hss, htr_ss, hhs4, _⟩ := bind_some_inv hhs3
    obtain ⟨hat_ss, htr_ss'⟩ := receiveMessage_some_inv hss; rw [htr_ss'] at htr_ss; subst htr_ss
    obtain ⟨pqPk, _, hpq, htr_pq, hhs5, _⟩ := bind_some_inv hhs4
    obtain ⟨hat_pq, htr_pq'⟩ := receiveMessage_some_inv hpq; rw [htr_pq'] at htr_pq; subst htr_pq
    obtain ⟨pqSig, _, hps, htr_ps, hhs6, _⟩ := bind_some_inv hhs5
    obtain ⟨hat_ps, htr_ps'⟩ := receiveMessage_some_inv hps; rw [htr_ps'] at htr_ps; subst htr_ps
    obtain ⟨_, _, hgd1, htr_g1, hhs7, _⟩ := bind_some_inv hhs6
    have hv1 : DY.Signature.verify vkB (DY.Libsignal.PQXDH.encodeEC spkPk) spkSig = true :=
      guard_some_inv hgd1
    rw [_root_.guard, if_pos' hv1, Traceful.run_pure] at htr_g1; subst htr_g1
    obtain ⟨_, _, hgd2, htr_g2, hhs8, _⟩ := bind_some_inv hhs7
    have hv2 : DY.Signature.verify vkB (DY.Libsignal.PQXDH.encodeKEM pqPk) pqSig = true :=
      guard_some_inv hgd2
    rw [_root_.guard, if_pos' hv2, Traceful.run_pure] at htr_g2; subst htr_g2
    have hikA_eq : ikA = randTerm 0 32 := by
      dsimp only [tr₀] at hat_ik
      rw [runSteps_invisible_at?_pqxdhState hinv₀, setupTrace_eq_setupTr4 ha hb hopk,
          setupTr4_pqxdhState_eq] at hat_ik
      split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik)))
      all_goals simp [StP] at hat_ik
      exact hat_ik.symm
    subst hikA_eq
    have hikB_eq : ikBPk = DY.DiffieHellman.dhPk (randTerm 5 32) := by
      dsimp only [tr₀] at hat_reg
      have hat_ev : (tr₀.getEventAt PQXDHEvent regB) =
          some (.IdentityRegistered "bob" ikBPk vkB honB) := by
        rw [DY.Trace.getEventAt_eq_1, hat_reg]
      rw [runSteps_invisible_getEventAt_pqxdh hinv₀, setupTrace_eq_setupTr4 ha hb hopk,
          DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq] at hat_ev
      by_cases h18 : regB = 18 <;> simp [h18, EvP] at hat_ev
      by_cases h12 : regB = 12 <;> simp [h12, EvP] at hat_ev
      by_cases h6 : regB = 6 <;> simp [h6, EvP] at hat_ev
      · exact hat_ev.1.symm
      · by_cases h1 : regB = 1 <;> simp [h1, EvP] at hat_ev
    subst hikB_eq
    have hopk_none : bh.opk = none := by
      cases hopk_bh : bh.opk with
      | none => rfl
      | some oi =>
        rw [hopk_bh] at hhs8
        dsimp only at hhs8
        obtain ⟨opkPk, _, hopk_m, _, _, _⟩ := bind_some_inv hhs8
        obtain ⟨hat_opk, _⟩ := receiveMessage_some_inv hopk_m
        dsimp only [tr₀] at *
        dsimp only [stepView] at hv_eq
        rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
        dsimp only [aliceVis] at hv_eq
        rw [List.cons_append] at hv_eq
        have hinp_eq : inp = ⟨.recv, received (runSteps pre₀ (setupTrace r))
            ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
            .bundle, none⟩ := (List.cons.inj (hv_split.symm.trans hv_eq)).1
        rw [hinp_eq, hopk_bh] at hinp
        simp only [BytesMatchEntry, received, Option.toList, List.cons_append, List.nil_append,
          List.filterMap, tr₀] at hinp hat_spk hat_ss hat_pq hat_ps hat_opk
        rw [getMessageSentAt_of_at?_net hat_spk, getMessageSentAt_of_at?_net hat_ss,
            getMessageSentAt_of_at?_net hat_pq, getMessageSentAt_of_at?_net hat_ps,
            getMessageSentAt_of_at?_net hat_opk] at hinp
        dsimp only [PreKeyBundleLayoutMatches, ev0] at hinp
        rw [bun0Raw_eq] at hinp
        have hb4 : DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bun0Bytes = some 0#8 := by
          decide +kernel
        rw [hinp.2.2.1] at hb4
        cases hb4
    rw [hopk_none] at hhs8
    dsimp only at hhs8
    obtain ⟨_, _, _, htr_p, hhs9, _⟩ := bind_some_inv hhs8
    rw [Traceful.run_pure] at htr_p; subst htr_p
    obtain ⟨_, _, _, htr_ek, hhs10, _⟩ := bind_some_inv hhs9
    rw [(Runs.genRand tr₀ 32).2] at htr_ek; subst htr_ek
    obtain ⟨_, _, hgd_lo, _, _, _⟩ := bind_some_inv hhs10
    have hlow_b : (!DY.Libsignal.PQXDH.x25519LowOrder spkPk) = true := guard_some_inv hgd_lo
    have hlow : DY.Libsignal.PQXDH.x25519LowOrder spkPk = false := by
      cases hx : DY.Libsignal.PQXDH.x25519LowOrder spkPk <;> simp [hx] at hlow_b ⊢
    have hruns0 := Runs.aliceStart hat_ik hat_reg hat_spk hat_ss hat_pq hat_ps hv1 hv2 hopk_none hlow
    refine ⟨spkPk, pqPk, ?_⟩
    dsimp only [Step.next, Step.toInput]
    erw [stepIn_next]
    exact hruns0.2
  | _ => simp [Step.FitsCmd, ev0] at hfits

private theorem step2_bobStart_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₂ : ExecTrace} {s₂ : Step} {v₂ : List VisEntry}
    {initIds : Option BundlePreKeyIds}
    (ha : r.alice = "alice")
    (htr₂_bobDone : bobDoneBaseKeys tr₂ = [])
    (htr₂_pqState : ∀ i, (tr₂.at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i)
    (htr₂_regA : ∀ i ik vk hon,
      (tr₂.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32))
    (hrm₂ : RunMatches interp r S g tr₂ s₂ ev2_m1 v₂ initIds) :
    ∃ (p : PreKeyFields) (ek₂ ct₂ : DY.Bytes) (keys₂ : HandshakeKeys) (t₂ : DY.Bytes)
      (msg₂ : TRSignalMsg) (seed₂ pq₂ m₂ key₂ spqr'₂ : DY.Bytes) (st'₂ stB₁ : TRState)
      (c₂ c'₂ : RecvChain) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (spqrIdx : UInt32),
      parsePreKeyWire out1M1Bytes = some p ∧
      p.baseKey.take 33 = ecKey (gamma interp S g ek₂) ∧
      s₂.next tr₂ = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
      tr₂.at? mh.ek = some (NetE ek₂) ∧
      tr₂.at? mh.ct = some (NetE ct₂) ∧
      tr₂.at? mh.msg = some (NetE t₂) ∧
      parseTrSignalMsg t₂ = some msg₂ ∧
      bobAgreement (randTerm 5 32) (randTerm 10 32) (randTerm 16 64) none
        (DY.DiffieHellman.dhPk (randTerm 0 32)) ek₂ ct₂ = some keys₂ ∧
      st'₂.spqr = DY.Spqr.spqrInit keys₂.pqr spqrB2A ∧
      DY.Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet spqrIdx = some (spqr'₂, key₂) ∧
      stB₁.dhs = randTerm tr₂.length 32 ∧
      stB₁.recv = [c'₂] ∧
      c'₂.index = 1 := by
  obtain ⟨p, hp_parse, _, _, _, hp_cnt⟩ := out1M1_parse_inv_real
  obtain ⟨hcls, hparty, hfits, hpeer, hok, _, hv_eq, inp, drs, outs, hv_split,
    hinp, _, _, hrf, hpf⟩ := hrm₂
  have hev_inp : ev2_m1.input = out1M1Bytes := out1M1Raw_eq
  have hpf_p := hpf p (hev_inp ▸ hp_parse)
  rw [htr₂_bobDone] at hpf_p
  cases s₂ <;> try (simp [Step.FitsCmd, ev2_m1] at hfits)
  case messageDecrypt => simp at hpf_p
  case messageDecryptSkipped => simp at hpf_p
  case bobStart b a kh regA mh pqH spqrIdx =>
    have hb' : b = "bob" := Option.some.inj hparty
    subst hb'
    dsimp only [Step.MatchesSetupPeer] at hpeer
    rw [ha] at hpeer; subst hpeer
    have hok' : ((DY.Libsignal.Composed.bobStart "bob" "alice" kh regA mh pqH spqrIdx).run tr₂).1.isSome = true := by
      dsimp only [Step.ok, Step.toInput] at hok
      erw [stepIn_ok] at hok; exact hok
    obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.bobStart_eq_inline] at hrun
    obtain ⟨o_hs, tr_hs, hhs, htr_hs, hr1, _⟩ := bind_some_inv hrun
    have hhs_orig := hhs
    unfold DY.Libsignal.PQXDH.bobHandshake at hhs
    obtain ⟨ikB, _, hik, htr_ik, hh1, _⟩ := bind_some_inv hhs
    obtain ⟨hat_ik, htr_ik'⟩ := getKey_some_inv hik; rw [htr_ik'] at htr_ik; subst htr_ik
    obtain ⟨spkSk, _, hspk, htr_spk, hh2, _⟩ := bind_some_inv hh1
    obtain ⟨hat_spk, htr_spk'⟩ := getKey_some_inv hspk; rw [htr_spk'] at htr_spk; subst htr_spk
    obtain ⟨pqsk, _, hpqk, htr_pqk, hh3, _⟩ := bind_some_inv hh2
    obtain ⟨hat_pqk, htr_pqk'⟩ := getKey_some_inv hpqk; rw [htr_pqk'] at htr_pqk; subst htr_pqk
    have hopk_none : kh.opk = none := by
      cases hopk_kh : kh.opk with
      | none => rfl
      | some oi =>
        rw [hopk_kh] at hh3; dsimp only at hh3
        obtain ⟨_, _, hopk_g, _, _, _⟩ := bind_some_inv hh3
        obtain ⟨hat_opk, _⟩ := getKey_some_inv hopk_g
        rw [htr₂_pqState, setupTr4_pqxdhState_eq] at hat_opk
        split at hat_opk <;> try (split at hat_opk <;> try (split at hat_opk <;> try (split at hat_opk)))
        all_goals simp [StP] at hat_opk
    rw [hopk_none] at hh3; dsimp only at hh3
    obtain ⟨opkSk, tr_opk, hopk_p, htr_opk, hh4, _⟩ := bind_some_inv hh3
    rw [Traceful.run_pure] at hopk_p htr_opk; injection hopk_p with hopk_p; subst opkSk; subst tr_opk
    obtain ⟨⟨ikAPk, vkA⟩, tr_reg, hreg, htr_reg, hh5, _⟩ := bind_some_inv hh4
    obtain ⟨honA, hat_reg, htr_reg'⟩ := lookupIdentity_some_inv hreg; rw [htr_reg'] at htr_reg; subst tr_reg
    obtain ⟨ek₂, tr_ek, hek, htr_ek, hh6, _⟩ := bind_some_inv hh5
    obtain ⟨hat_ek, htr_ek'⟩ := receiveMessage_some_inv hek; rw [htr_ek'] at htr_ek; subst tr_ek
    obtain ⟨ct₂, tr_ct, hct, htr_ct, hh7, _⟩ := bind_some_inv hh6
    obtain ⟨hat_ct, htr_ct'⟩ := receiveMessage_some_inv hct; rw [htr_ct'] at htr_ct; subst tr_ct
    obtain ⟨_, tr_can, hgd_can, htr_can, hh8, _⟩ := bind_some_inv hh7
    have hcan : isCanonicalKey ek₂ = true := guard_some_inv hgd_can
    rw [_root_.guard, if_pos' hcan, Traceful.run_pure] at htr_can; subst tr_can
    dsimp only at hh8
    rcases hagree : bobAgreement ikB spkSk pqsk none ikAPk ek₂ ct₂ with _ | keys₂ <;> rw [hagree] at hh8
    · simp [Traceful.run_failure] at hh8
    · dsimp only at hh8
      have hikB_eq : ikB = randTerm 5 32 := by
        have h := hat_ik; rw [htr₂_pqState, setupTr4_pqxdhState_eq] at h
        split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
        all_goals simp [StP] at h
        exact h.symm
      subst hikB_eq
      have hspk_eq : spkSk = randTerm 10 32 := by
        have h := hat_spk; rw [htr₂_pqState, setupTr4_pqxdhState_eq] at h
        split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
        all_goals simp [StP] at h
        exact h.symm
      subst hspk_eq
      have hpqsk_eq : pqsk = randTerm 16 64 := by
        have h := hat_pqk; rw [htr₂_pqState, setupTr4_pqxdhState_eq] at h
        split at h <;> try (split at h <;> try (split at h <;> try (split at h)))
        all_goals simp [StP] at h
        exact h.symm
      subst hpqsk_eq
      have hikA_eq : ikAPk = DY.DiffieHellman.dhPk (randTerm 0 32) := htr₂_regA _ _ _ _ hat_reg
      subst hikA_eq
      have hh_runs := Runs.bobHandshake hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
      have ho_eq : o_hs = bobOut (randTerm 5 32) (randTerm 10 32) (randTerm 16 64)
          (DY.DiffieHellman.dhPk (randTerm 0 32)) ek₂ ct₂ keys₂ :=
        Option.some.inj (hhs_orig.symm.trans hh_runs.1)
      have htr_hs_eq : tr_hs = tr₂ := htr_hs.symm.trans hh_runs.2
      rw [ho_eq, htr_hs_eq] at hr1
      obtain ⟨msg₂, tr_m, hmsg_r, htr_m, hr2, _⟩ := bind_some_inv hr1
      obtain ⟨t₂, hat_msg, hparse₂, hver₂, htr_m'⟩ := receiveSignalMsg_some_inv hmsg_r
      rw [htr_m'] at htr_m; subst tr_m
      set st0 := bobSt0 "alice" (randTerm 5 32) (randTerm 10 32)
        (DY.DiffieHellman.dhPk (randTerm 0 32)) keys₂ msg₂
      obtain ⟨⟨st'₂, c₂, rat₂⟩, tr_erc, herc, htr_erc, hr3, _⟩ := bind_some_inv hr2
      have hlow₂ : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey = false := by
        cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg₂.ratchetKey
        · rfl
        · rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
          unfold recvChainFor findRecvChain at herc
          dsimp only [List.find?] at herc
          rw [hlo] at herc
          simp [Traceful.run_failure] at herc
      have herc_runs := Runs.ensureReceiverChain_ratchet (tr := tr₂) (st := st0) (pk := msg₂.ratchetKey) rfl hlow₂
      have herc_pair := Option.some.inj (herc.symm.trans herc_runs.1)
      have hrs₂ : ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32) = (st'₂, c₂) := by
        rcases hpair : ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32) with ⟨s_a, c_a⟩
        rw [hpair] at herc_pair
        injection herc_pair with h1 h2
        injection h2 with h2' _
        subst h1; subst h2'; rfl
      have htr_erc' : tr_erc = tr₂.append (RndE 32) := htr_erc.symm.trans herc_runs.2
      subst htr_erc'
      dsimp only at hr3
      rcases hcons₂ : consumeMessageKey c₂ msg₂.counter with _ | ⟨seed₂, c'₂⟩ <;> rw [hcons₂] at hr3
      · simp [Traceful.run_failure] at hr3
      · dsimp only at hr3
        rcases hrecv₂ : DY.Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet spqrIdx with _ | ⟨spqr'₂, key₂⟩ <;>
          rw [hrecv₂] at hr3
        · simp [Traceful.run_failure] at hr3
        · dsimp only at hr3
          obtain ⟨_, tr_k2, _, htr_k2, hr4, _⟩ := bind_some_inv hr3
          rw [(Runs.sendMessage _ _).2] at htr_k2; subst htr_k2
          obtain ⟨pq₂, _, hrpq₂, htr_pq2, hr5, _⟩ := bind_some_inv hr4
          obtain ⟨hat_pq₂, htr_pq2'⟩ := receiveMessage_some_inv hrpq₂
          rw [htr_pq2'] at htr_pq2; subst htr_pq2
          obtain ⟨m₂, _, hvmd, _, _, _⟩ := bind_some_inv hr5
          unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
          obtain ⟨_, _, hgd_mac, htr_mac, hdec_r, _⟩ := bind_some_inv hvmd
          have hmac₂ : msg₂.mac = computeMac (trMsgKeys pq₂ seed₂).macKey st'₂.peerIk st'₂.myIk msg₂.wire :=
            guard_some_inv hgd_mac
          rw [_root_.guard, if_pos' hmac₂, Traceful.run_pure] at htr_mac; subst htr_mac
          have hdec₂ : DY.SymEnc.symDec (trMsgKeys pq₂ seed₂).cipherKey (trMsgKeys pq₂ seed₂).iv msg₂.ciphertext =
              some m₂ := by
            rcases hd : DY.SymEnc.symDec (trMsgKeys pq₂ seed₂).cipherKey (trMsgKeys pq₂ seed₂).iv msg₂.ciphertext with _ | x <;>
              rw [hd] at hdec_r
            · simp [MonadLift.monadLift, MonadLiftT.monadLift, errToOption, Traceful.run_failure] at hdec_r
            · simp [MonadLift.monadLift, MonadLiftT.monadLift, errToOption, Traceful.run_pure] at hdec_r
              exact congrArg some hdec_r
          set stB₁ : TRState := { st'₂ with recv := setRecvChain st'₂.recv c'₂, spqr := spqr'₂ }
          have hruns₂ := Runs.bobStart hat_ik hat_spk hat_pqk hopk_none hat_reg hat_ek hat_ct hcan hagree
            hat_msg hparse₂ hver₂ hlow₂ hrs₂ hcons₂ hrecv₂ hat_pq₂ hmac₂ hdec₂ (stOut := stB₁) rfl
          have hbobOpk : bobOpkPk "bob" kh tr₂ = none := by simp [bobOpkPk, hopk_none]
          have hrec_terms : received tr₂ [mh.ek, mh.ct, mh.msg] = [ek₂, ct₂, t₂] := by
            simp only [received, List.filterMap,
              getMessageSentAt_of_at?_net hat_ek,
              getMessageSentAt_of_at?_net hat_ct,
              getMessageSentAt_of_at?_net hat_msg]
          dsimp only [stepView] at hv_eq
          rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hbobOpk] at hv_eq
          dsimp only [bobVis, Option.toList] at hv_eq
          rw [List.append_nil, hrec_terms, List.cons_append, List.cons_append] at hv_eq
          have hinp_eq : inp = ⟨.recv, [ek₂, ct₂, t₂], .preKeyRecv, none⟩ :=
            (List.cons.inj (hv_split.symm.trans hv_eq)).1
          subst hinp_eq
          rw [hev_inp] at hrf
          dsimp only [ReadsFaithfully] at hrf
          obtain ⟨_, _, _, hp_rm, p', hp'_parse, hfi⟩ := hrf
          have hp_eq : p' = p := Option.some.inj (hp'_parse.symm.trans hp_parse)
          subst p'
          dsimp only [PreKeyRecvMatches] at hp_rm
          obtain ⟨p'', hp''_parse, hp_ek', _, _, _⟩ := hp_rm
          have hp''_eq : p'' = p := Option.some.inj (hp''_parse.symm.trans hp_parse)
          subst p''
          obtain ⟨msg₂', hparse₂', _, _, _, _, _, _, hfi_cnt, _⟩ := hfi
          have hmsg₂_eq : msg₂' = msg₂ := Option.some.inj (hparse₂'.symm.trans hparse₂)
          subst msg₂'
          have hcnt₀ : msg₂.counter = 0 := by
            rw [hp_cnt] at hfi_cnt
            exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfi_cnt)
          have hst'₂_eq : st'₂ = (ratchetState st0 msg₂.ratchetKey (rnd tr₂.length 32)).1 :=
            (Prod.mk.inj hrs₂.symm).1
          have hc₂_def : c₂ =
              { ratchetKey := msg₂.ratchetKey
                chainKey := (createChain keys₂.rk msg₂.ratchetKey (randTerm 10 32)).2
                index := 0
                rIdx := 2 } := (Prod.mk.inj hrs₂.symm).2
          have hc₂_idx : c₂.index = 0 := by rw [hc₂_def]
          have hskip_eq : ∀ t s pk child, skipTr t s pk c₂ child msg₂.counter = t := by
            intro t s pk child
            unfold skipTr
            rw [hcnt₀, hc₂_idx]
            simp [DY.Libsignal.TripleRatchet.logSkippedKeys, Traceful.run_pure]
          have hnext₂ : (Step.bobStart "bob" "alice" kh regA mh pqH spqrIdx).next tr₂ =
              bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ := by
            dsimp only [Step.next, Step.toInput]
            erw [stepIn_next, hruns₂.2]
            dsimp only [bobTr0]
            rw [hskip_eq, hcnt₀, hc₂_idx]
            rfl
          have hc'₂_pair : (seed₂, c'₂) =
              ((kdfCk c₂.chainKey).2,
               { ratchetKey := c₂.ratchetKey, chainKey := (kdfCk c₂.chainKey).1,
                 index := 1, rIdx := c₂.rIdx }) := by
            unfold consumeMessageKey at hcons₂
            rw [hcnt₀, hc₂_idx] at hcons₂
            have h1 : ¬ ((0 : UInt32) < 0) := by decide
            have h2 : ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat > DY.Libsignal.TripleRatchet.maxForwardJumps) := by decide
            have h3 : ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) := by decide
            rw [if_neg' h1, if_neg' h2, if_neg' h3] at hcons₂
            exact (Option.some.inj hcons₂).symm
          have hc'₂_rk : c'₂.ratchetKey = msg₂.ratchetKey := by
            rw [(Prod.mk.inj hc'₂_pair).2, hc₂_def]
          have hc'₂_idx : c'₂.index = 1 := by
            rw [(Prod.mk.inj hc'₂_pair).2]
          have hrecv_stB₁ : stB₁.recv = [c'₂] := by
            dsimp only [stB₁]
            rw [hst'₂_eq]
            dsimp only [ratchetState, st0, bobSt0, setRecvChain, maxReceiverChains]
            simp [hc'₂_rk]
          have hdhs_stB₁ : stB₁.dhs = randTerm tr₂.length 32 := by
            dsimp only [stB₁]; rw [hst'₂_eq]; rfl
          have hspqr_st'₂ : st'₂.spqr = DY.Spqr.spqrInit keys₂.pqr spqrB2A := by
            rw [hst'₂_eq]; rfl
          exact ⟨p, ek₂, ct₂, keys₂, t₂, msg₂, seed₂, pq₂, m₂, key₂, spqr'₂, st'₂, stB₁, c₂, c'₂,
            mh, spqrIdx, hp_parse, hp_ek', hnext₂, hat_ek, hat_ct, hat_msg, hparse₂, hagree,
            hspqr_st'₂, hrecv₂, hdhs_stB₁, hrecv_stB₁, hc'₂_idx⟩

private structure ThreeStepsOutReal (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (restEvs : List CliEvent) : Prop where
  out : ∃ tr₂ trB p ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ c'₂ ss₃ vs₃ initIds₃,
    trB = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
    runTrace r ss = runSteps ss₃ trB ∧
    MatchesEventsAt interp r S g initIds₃ trB ss₃ restEvs vs₃ ∧
    StepsWF ss₃ trB ∧
    parsePreKeyWire out1M1Bytes = some p ∧
    p.baseKey.take 33 = ecKey (gamma interp S g ek₂) ∧
    NoSkippedKeys trB ∧
    ek₂ ∈ bobDoneBaseKeys trB ∧
    (∀ i st, trB.at? i = some (StT "bob" st) → i = tr₂.length + 8 ∧ st = stB₁) ∧
    stB₁.dhs = randTerm tr₂.length 32 ∧
    stB₁.recv = [c'₂] ∧
    c'₂.index = 1 ∧
    (∀ b, trB.BaseAttackerKnows b → StampsLt interp S g tr₂.length b) ∧
    (∀ j m, (trB.at? j : Option DY.Network.ExecEntryT) = some (NetE m) →
      StampsLt interp S g tr₂.length m)

private theorem runSteps_append_eq : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append_eq a b (s.next tr)

private theorem unpack_m1_3_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {restEvs : List CliEvent}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hex : Explains interp r S g ss vis (.run ev0 :: .run ev1_m1 :: .run ev2_m1 :: restEvs)) :
    ThreeStepsOutReal interp r S g ss restEvs := by
  obtain ⟨_, _, ⟨_, _, hswf, _⟩, hm⟩ := hex
  have hst_eq := setupTrace_eq_setupTr4 ha hb hopk
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hinv₀, hrm₀, hm₁⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev0.exit = some (0, out0Raw)) hm
  obtain ⟨hswf_pre₀, hswf_s₀_rest⟩ := (stepsWF_append pre₀ (s₀ :: ss₁) (setupTrace r)).mp hswf
  obtain ⟨hpre_s₀, hlok_s₀, hswf₁⟩ := hswf_s₀_rest
  obtain ⟨spkPk, pqPk, hs₀_next⟩ := step0_aliceStart_trace_eq ha hb hopk hinv₀ hrm₀
  set tr₀ := runSteps pre₀ (setupTrace r)
  set trA := aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hinv₁, hrm₁, hm₂⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev1_m1.exit = some (0, out1M1Raw)) hm₁
  rw [hs₀_next] at hswf₁ hrm₁ hm₂
  obtain ⟨hswf_pre₁, hswf_s₁_rest⟩ := (stepsWF_append pre₁ (s₁ :: ss₂) trA).mp hswf₁
  obtain ⟨hpre_s₁, hlok_s₁, hswf₂⟩ := hswf_s₁_rest
  obtain ⟨stH₁, cl₁, pqH₁, _, hs₁_eq, _, _, _⟩ := runMatches_filter_send_send rfl hrm₁
  change s₁ = .messageEncrypt "alice" stH₁ cl₁ pqH₁ at hs₁_eq
  subst hs₁_eq
  obtain ⟨st₁, _, rfl, hs₁_next, _, _, _⟩ := messageEncrypt_pin_aux hlok_s₁ hrm₁.2.2.2.2.1
  set tr₁ := runSteps pre₁ trA
  set trE := encTrCl tr₁ "alice" stH₁ st₁ cl₁
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hinv₂, hrm₂, hm₃⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev2_m1.exit = some (0, pt1M1Raw)) hm₂
  rw [hs₁_next] at hswf₂ hrm₂ hm₃
  obtain ⟨hswf_pre₂, hswf_s₂_rest⟩ := (stepsWF_append pre₂ (s₂ :: ss₃) trE).mp hswf₂
  obtain ⟨hpre_s₂, _, hswf₃⟩ := hswf_s₂_rest
  set tr₂ := runSteps pre₂ trE
  -- Reachability and length >= 22 of tr₂:
  have hreach₀ : tr₀.Reachable reachability :=
    runSteps_reachable pre₀ (setupTrace_reachable r) hswf_pre₀
  have hreachA : trA.Reachable reachability := by
    rw [← hs₀_next]; exact _root_.DY.Trace.Reachable.Step s₀.toInput hpre_s₀ hreach₀
  have hreach₁ : tr₁.Reachable reachability := runSteps_reachable pre₁ hreachA hswf_pre₁
  have hreachE : trE.Reachable reachability := by
    rw [← hs₁_next]; exact _root_.DY.Trace.Reachable.Step _ hpre_s₁ hreach₁
  have hreach₂ : tr₂.Reachable reachability := runSteps_reachable pre₂ hreachE hswf_pre₂
  have hlen₂_ge : 22 ≤ tr₂.length := by
    have hsetup_len : (setupTrace r).length = 22 := by
      rw [hst_eq]
      unfold b1_setupTr4 Symbolic.Swarm.CREF.b1_setupTr3 Symbolic.Swarm.CREF.b1_setupTr2
        Symbolic.Swarm.CREF.b1_setupTr1
      simp only [length_append_eq, DY.Trace.length_eq_1]
    have hle0 := runSteps_invisible_length_le hinv₀ (setupTrace r)
    have hleA : tr₀.length ≤ trA.length := by
      simp only [trA, aliceTr, aliceTrOpt, length_append_eq]; omega
    have hle1 := runSteps_invisible_length_le hinv₁ trA
    have hleE : tr₁.length ≤ trE.length := by
      simp only [trE, encTrCl, length_append_eq]; omega
    have hle2 := runSteps_invisible_length_le hinv₂ trE
    dsimp only [tr₂, tr₁, tr₀] at hleA hleE ⊢
    rw [hsetup_len] at hle0
    omega
  -- Trace invariants on tr₂:
  have htr₂_bobDone : bobDoneBaseKeys tr₂ = [] := by
    dsimp only [tr₂, trE, tr₁, trA, tr₀]
    rw [runSteps_invisible_bobDoneBaseKeys hinv₂, encTrCl_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₁, aliceTr_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₀, hst_eq, setupTr4_bobDone_nil]
  have htr₂_pqState : ∀ i, (tr₂.at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i := by
    intro i
    dsimp only [tr₂, trE, tr₁, trA, tr₀]
    rw [runSteps_invisible_at?_pqxdhState hinv₂, encTrCl_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₁, aliceTr_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₀, hst_eq]
  have htr₂_regA : ∀ i ik vk hon,
      (tr₂.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) →
      ik = DY.DiffieHellman.dhPk (randTerm 0 32) := by
    intro i ik vk hon hat
    have hget : tr₂.getEventAt PQXDHEvent i = some (.IdentityRegistered "alice" ik vk hon) := by
      rw [DY.Trace.getEventAt_eq_1, hat]
    dsimp only [tr₂, trE, tr₁, trA, tr₀] at hget
    rw [runSteps_invisible_getEventAt_pqxdh hinv₂, DY.Trace.getEventAt_eq_1,
        encTrCl_pqxdhEvent_eq, ← DY.Trace.getEventAt_eq_1,
        runSteps_invisible_getEventAt_pqxdh hinv₁, DY.Trace.getEventAt_eq_1,
        aliceTr_pqxdhEvent_eq] at hget
    by_cases hiA : i = (runSteps pre₀ (setupTrace r)).length + 5
    · simp [hiA, EvP] at hget
    · rw [if_neg' hiA, ← DY.Trace.getEventAt_eq_1,
          runSteps_invisible_getEventAt_pqxdh hinv₀, hst_eq,
          DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq] at hget
      by_cases h18 : i = 18 <;> simp [h18, EvP] at hget
      by_cases h12 : i = 12 <;> simp [h12, EvP] at hget
      by_cases h6 : i = 6 <;> simp [h6, EvP] at hget
      by_cases h1 : i = 1 <;> simp [h1, EvP] at hget
      exact hget.1.symm
  have hno_bob_tr₂ : ∀ i st, tr₂.at? i ≠ some (StT "bob" st) := by
    intro i st hat
    dsimp only [tr₂, trE, tr₁, trA, tr₀] at hat
    rw [runSteps_invisible_at?_trState hinv₂, encTrCl_trState_eq] at hat
    split at hat
    · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat
      split at hat
      · simp [StT] at hat
      · rw [runSteps_invisible_at?_trState hinv₀, hst_eq, setupTr4_trState_none] at hat
        cases hat
  have hnoSk₂ : NoSkippedKeys tr₂ :=
    noSkippedKeys_runSteps_invisible hinv₂
      (noSkippedKeys_encTrCl
        (noSkippedKeys_runSteps_invisible hinv₁
          (noSkippedKeys_aliceTr
            (noSkippedKeys_runSteps_invisible hinv₀ (hst_eq ▸ noSkippedKeys_setupTr4)))))
  -- Pin s₂ = bobStart:
  obtain ⟨p, ek₂, ct₂, keys₂, t₂, msg₂, seed₂, pq₂, m₂, key₂, spqr'₂, st'₂, stB₁, c₂, c'₂,
    mh, spqrIdx, hp_parse, hp_ek, hs₂_next, hat_ek, hat_ct, hat_msg, hparse₂, hagree,
    hspqr_st'₂, hrecv₂, hdhs_stB₁, hrecv_stB₁, hc'₂_idx⟩ :=
    step2_bobStart_real ha htr₂_bobDone htr₂_pqState htr₂_regA hrm₂
  rw [hs₂_next] at hswf₃ hm₃
  set trB := bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂
  have hrun_eq : runTrace r (pre₀ ++ s₀ :: (pre₁ ++ .messageEncrypt "alice" stH₁ cl₁ (tr₁.length + 2) :: (pre₂ ++ s₂ :: ss₃))) =
      runSteps ss₃ trB := by
    unfold runTrace
    simp only [runSteps_append_eq, runSteps, tr₀, hs₀_next, trA, tr₁, hs₁_next, trE, tr₂, hs₂_next, trB]
  -- StampsLt tr₂.length on key₂ and all NetE / BaseAttackerKnows of trB:
  have htr₂_lt : TraceEntriesLt interp S g tr₂.length tr₂ :=
    traceEntriesLt_of_reachable interp S g tr₂.length hreach₂ (Nat.le_refl _)
  have hkey₂_lt : StampsLt interp S g tr₂.length key₂ := by
    have hek_lt := traceEntriesLt_at?_net htr₂_lt hat_ek
    have hct_lt := traceEntriesLt_at?_net htr₂_lt hat_ct
    have ht₂_lt := traceEntriesLt_at?_net htr₂_lt hat_msg
    have hmsg₂_lt := stampsLt_parseTrSignalMsg ht₂_lt hparse₂
    have hpqr_lt := (stampsLt_bobAgreement
      (stampsLt_rand_of_lt interp S g 32 (by omega))
      (stampsLt_rand_of_lt interp S g 32 (by omega))
      (stampsLt_rand_of_lt interp S g 64 (by omega))
      (fun _ h => by cases h)
      (stampsLt_dhPk (stampsLt_rand_of_lt interp S g 32 (by omega)))
      hek_lt hct_lt hagree).2.2
    have hspqr0_lt : StampsLt interp S g tr₂.length st'₂.spqr := by
      rw [hspqr_st'₂]
      exact stampsLt_spqrInit hpqr_lt (stampsLt_spqrParams interp S g tr₂.length .b2a)
    exact (stampsLt_spqrRecv hspqr0_lt hmsg₂_lt.2.2.2.2 hrecv₂).2
  have htrB_base : ∀ b, trB.BaseAttackerKnows b → StampsLt interp S g tr₂.length b := by
    intro b hb
    dsimp only [trB, bobTr0] at hb
    rw [Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_st,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_tr,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_tr,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_cev,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_tr,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_tr,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_pqev,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_network,
        Symbolic.Swarm.CREF.TR.FreshSigma.baseAttackerKnows_append_random] at hb
    rcases hb with rfl | hb₂
    · exact hkey₂_lt
    · exact htr₂_lt.1 b hb₂
  have htrB_net : ∀ j m, (trB.at? j : Option DY.Network.ExecEntryT) = some (NetE m) →
      StampsLt interp S g tr₂.length m := by
    intro j m hat
    dsimp only [trB, bobTr0] at hat
    repeat rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl] at hat
    rw [at?_append_same_eq (fun _ => rfl)] at hat
    simp only [length_append_eq] at hat
    split at hat
    · injection hat with h1; injection h1 with hm; subst hm; exact hkey₂_lt
    · rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl] at hat
      exact traceEntriesLt_at?_net htr₂_lt hat
  have hbob_stB : ∀ i st, trB.at? i = some (StT "bob" st) → i = tr₂.length + 8 ∧ st = stB₁ := by
    intro i st hat
    dsimp only [trB] at hat
    rw [bobTr0_trState_eq] at hat
    split at hat
    · next hi =>
      injection hat with h1; injection h1 with h2; injection h2 with _ hst
      exact ⟨hi, hst.symm⟩
    · exact False.elim (hno_bob_tr₂ i st hat)
  exact ⟨tr₂, trB, p, ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, c'₂,
    ss₃, vs₃, _, rfl, hrun_eq, hm₃, hswf₃, hp_parse, hp_ek,
    noSkippedKeys_bobTr0 hnoSk₂, bobTr0_bobDone_mem .., hbob_stB,
    hdhs_stB₁, hrecv_stB₁, hc'₂_idx, htrB_base, htrB_net⟩

theorem knownBaseKeyOn_of_explains_m1_3_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1, .run ev2_m1]) :
    ∀ p, parsePreKeyWire out1M1Raw = some p → KnownBaseKeyOn interp S g (runTrace r ss) p := by
  obtain ⟨tr₂, trB, p₀, ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, c'₂,
    ss₃, vs₃, initIds₃, _, hrun_eq, hm₃, _, hp₀, hp_ek, _, hek_mem, _, _, _, _, _, _⟩ :=
    (unpack_m1_3_real ha hb hopk hex).out
  intro p hp
  cases hm₃ with
  | nil hinv₃ =>
    rw [out1M1Raw_eq] at hp
    cases hp.symm.trans hp₀
    refine ⟨ek₂, ?_, hp_ek⟩
    rw [hrun_eq, runSteps_invisible_bobDoneBaseKeys hinv₃]
    exact hek_mem

/-! ## 3. Generic `messageDecrypt` Inversion & `not_explains_m1_real` -/

private theorem messageDecrypt_inv_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {me : Participant} {stH msgH pqH : Nat} {idx : UInt32}
    {ev : RunEvent} {vis : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hrm : RunMatches interp r S g tr (Step.messageDecrypt me stH msgH pqH idx) ev vis initIds) :
    ∃ st raw msg,
      me = ev.party ∧
      tr.at? stH = some (StT me st) ∧
      tr.at? msgH = some (NetE raw) ∧
      parseTrSignalMsg raw = some msg ∧
      ReadsFaithfully interp r S g tr
        ⟨.recv, [raw], if runWrapped ev then .preKeyInner (sessionBaseKeys tr stH) else .whisper, none⟩
        ev.input ∧
      ((∃ c seed c' pq,
          findRecvChain st.recv msg.ratchetKey = some c ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire) ∨
       (∃ st' c seed c' pq,
          findRecvChain st.recv msg.ratchetKey = none ∧
          ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c) ∧
          consumeMessageKey c msg.counter = some (seed, c') ∧
          msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)) := by
  obtain ⟨_, hparty, _, _, hok, _, hv_eq, inp, drs, outs, hv_split, _, _, _, hrf, _⟩ := hrm
  have hme : me = ev.party := Option.some.inj hparty
  have hok' : ((DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqH idx).run tr).1.isSome = true := by
    dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
  obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hrun
  obtain ⟨st, tr₁, hst, htr₁, hr1, _⟩ := bind_some_inv hrun
  obtain ⟨hat_st, htr₁'⟩ := getLocalState_tr_some_inv hst; rw [htr₁'] at htr₁; subst tr₁
  obtain ⟨msg, tr₂, hmsg, htr₂, hr2, _⟩ := bind_some_inv hr1
  obtain ⟨raw, hat_msg, hparse, _, htr₂'⟩ := receiveSignalMsg_some_inv hmsg; rw [htr₂'] at htr₂; subst tr₂
  dsimp only [stepView] at hv_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
  dsimp only [decVis] at hv_eq
  rw [getMessageSentAt_of_at?_net hat_msg] at hv_eq
  dsimp only [Option.map, Option.toList] at hv_eq
  simp only [List.cons_append] at hv_eq
  have hinp_eq : inp = ⟨.recv, [raw],
      if runWrapped ev then .preKeyInner (sessionBaseKeys tr stH) else .whisper, none⟩ :=
    (List.cons.inj (hv_split.symm.trans hv_eq)).1
  subst hinp_eq
  obtain ⟨⟨st', c, ratcheted⟩, _, herc, _, hr3, _⟩ := bind_some_inv hr2
  dsimp only at hr3
  rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> rw [hcons] at hr3
  · simp [Traceful.run_failure] at hr3
  · dsimp only at hr3
    rcases hrecv : DY.Spqr.spqrRecv st'.spqr msg.pqRatchet idx with _ | ⟨spqr', key⟩ <;> rw [hrecv] at hr3
    · simp [Traceful.run_failure] at hr3
    · dsimp only at hr3
      obtain ⟨_, _, _, _, hr4, _⟩ := bind_some_inv hr3
      obtain ⟨pq, _, _, _, hr5, _⟩ := bind_some_inv hr4
      obtain ⟨_, _, hvmd, _, _, _⟩ := bind_some_inv hr5
      unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at hvmd
      obtain ⟨_, _, hgd_mac, _, _, _⟩ := bind_some_inv hvmd
      have hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire :=
        guard_some_inv hgd_mac
      refine ⟨st, raw, msg, hme, hat_st, hat_msg, hparse, hrf, ?_⟩
      rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc
      unfold recvChainFor at herc
      rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c0 <;> rw [hfind] at herc
      · dsimp only at herc
        by_cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey
        · rw [if_pos' hlo] at herc; simp [Traceful.run_failure] at herc
        · have hlo_f : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false := by
            cases hx : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> simp [hx] at hlo ⊢
          have herc_rat := (Runs.ensureReceiverChain_ratchet (tr := tr) hfind hlo_f).1
          rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor] at herc_rat
          unfold recvChainFor at herc_rat
          rw [hfind] at herc_rat; dsimp only at herc_rat
          have hpair := Option.some.inj (herc.symm.trans herc_rat)
          have hrs_eq : ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c) := by
            injection hpair with hst' hp2
            injection hp2 with hc _
            exact Prod.ext hst'.symm hc.symm
          exact Or.inr ⟨st', c, seed, c', pq, rfl, hrs_eq, hcons, hmac⟩
      · dsimp only at herc
        rw [Traceful.run_pure] at herc
        injection herc with hpair
        injection hpair with hst' hp2
        injection hp2 with hc _
        subst hst'; subst hc
        exact Or.inl ⟨c0, seed, c', pq, rfl, hcons, hmac⟩

private theorem runSteps_invisible_net_stampsLt
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} :
    ∀ {pre : List Step} {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      StepsWF pre tr →
      (∀ b, tr.BaseAttackerKnows b → StampsLt interp S g ts b) →
      (∀ j m, (tr.at? j : Option DY.Network.ExecEntryT) = some (NetE m) →
        StampsLt interp S g ts m) →
      ∀ j m, ((runSteps pre tr).at? j : Option DY.Network.ExecEntryT) = some (NetE m) →
        StampsLt interp S g ts m
  | [], _, _, _, _, hnet, j, m, hat => hnet j m hat
  | s :: pre, tr, hinv, ⟨hpre, _, hswf⟩, hbase, hnet, j, m, hat => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s List.mem_cons_self)
    have hkn : msg.AttackerKnows tr := by rwa [network_preCond] at hpre
    have hmsg_lt : StampsLt interp S g ts msg := attackerKnows_stampsLt hbase hkn
    dsimp only [runSteps] at hat
    rw [step_network_next] at hat hswf
    refine runSteps_invisible_net_stampsLt
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hswf
      (fun b hb => ?_) (fun k w hk => ?_) j m hat
    · rcases (baseAttackerKnows_append_network tr msg b).mp hb with rfl | hb'
      · exact hmsg_lt
      · exact hbase b hb'
    · rw [at?_append_same_eq (fun _ => rfl)] at hk
      split at hk
      · injection hk with h1; injection h1 with hw; subst hw; exact hmsg_lt
      · exact hnet k w hk

section UnsealedStampsContradiction
unseal DY.Bytes

private theorem stampsLt_agree_right {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pk sk : DY.Bytes}
    (h : StampsLt interp S g ts (agree pk sk)) :
    StampsLt interp S g ts sk := by
  dsimp only [agree, DY.X25519.agree] at h
  dsimp [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh] at h
  split at h
  · next sk2 _ =>
    split at h
    · exact ((stampsLt_dh_pack interp S g ts
        ⟨({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack, sk⟩).mp h).2
    · exact (stampsLt_dhPk_pack interp S g ts ⟨sk⟩).mp
        ((stampsLt_dh_pack interp S g ts
          ⟨({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack, sk2⟩).mp h).1
  · exact ((stampsLt_dh_pack interp S g ts ⟨_, sk⟩).mp h).2

private theorem not_stampsLt_randTerm_32_self (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) :
    ¬ StampsLt interp S g ts (randTerm ts 32) := by
  unfold StampsLt gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  dsimp only [concretizeRandom, node, MemoStampsLt]
  intro h
  have hlt := h (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack)
    (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack) (g.σ ts 32)
    ⟨ts, 32⟩ (by simp)
    (DY.BytesView.view_pack ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes))
  exact Nat.lt_irrefl ts hlt

private theorem stampsLt_dhs_of_ratchet_mac {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {pq rk pk dhs peerIk myIk wire : DY.Bytes}
    (h : StampsLt interp S g ts
      (computeMac
        (trMsgKeys pq (kdfCk (createChain rk pk dhs).2).2).macKey
        peerIk myIk wire)) :
    StampsLt interp S g ts dhs := by
  have h1 : StampsLt interp S g ts
      (trMsgKeys pq (kdfCk (createChain rk pk dhs).2).2).macKey := by
    unfold computeMac DY.Libsignal.TripleRatchet.hmac at h
    have ht := (stampsLt_trunc_pack interp S g ts ⟨_⟩).mp h
    exact ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp ht).1
  have h2 : StampsLt interp S g ts (kdfCk (createChain rk pk dhs).2).2 := by
    dsimp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock2,
      DY.Libsignal.TripleRatchet.hmac] at h1
    have hp := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h1).1
    exact ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp hp).2
  have h3 : StampsLt interp S g ts (createChain rk pk dhs).2 := by
    dsimp only [kdfCk, DY.Libsignal.TripleRatchet.hmac] at h2
    exact ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h2).1
  have h4 : StampsLt interp S g ts (agree pk dhs) := by
    dsimp only [createChain, DY.Libsignal.TripleRatchet.kdfRk,
      DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.hmac] at h3
    have hp := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h3).1
    exact ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp hp).2
  exact stampsLt_agree_right h4

end UnsealedStampsContradiction

theorem not_explains_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ¬ Explains interp r S g ss vis m1Events := by
  intro hex
  obtain ⟨tr₂, trB, p, ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, c'₂,
    ss₃, vs₃, initIds₃, _, _, hm₃, hswf₃, hp_parse, hp_ek, hnoSkB, hek_mem, hbob_stB,
    hdhs_stB₁, hrecv_stB₁, hc'₂_idx, htrB_base, htrB_net⟩ :=
    (unpack_m1_3_real ha hb hopk hex).out
  obtain ⟨pre₃, s₃, ss₄, v₃, vs₄, rfl, rfl, hinv₃, hrm₃, _⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev3_m1.exit = some (0, pt1M1Raw)) hm₃
  obtain ⟨hswf_pre₃, _⟩ := (stepsWF_append pre₃ (s₃ :: ss₄) trB).mp hswf₃
  set tr₃ := runSteps pre₃ trB
  have hp_raw : parsePreKeyWire ev3_m1.input = some p := by
    dsimp only [ev3_m1]; rw [out1M1Raw_eq]; exact hp_parse
  have hek_mem₃ : ek₂ ∈ bobDoneBaseKeys tr₃ := by
    rw [runSteps_invisible_bobDoneBaseKeys hinv₃]; exact hek_mem
  have hknown : ∃ ek ∈ bobDoneBaseKeys tr₃, ecKey (gamma interp S g ek) = p.baseKey.take 33 :=
    ⟨ek₂, hek_mem₃, hp_ek.symm⟩
  have hno₃ : NoSkippedKeys tr₃ := noSkippedKeys_runSteps_invisible hinv₃ hnoSkB
  cases s₃ with
  | bobStart _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf₃_all⟩ := hrm₃
    exact hpf₃_all p hp_raw hknown
  | messageDecryptSkipped _ _ _ _ _ _ =>
    exact not_messageDecryptSkipped_of_noSkippedKeys hno₃ hrm₃.2.2.2.2.1
  | messageDecrypt me stH msgH pqH idx =>
    obtain ⟨st, raw, msg, hme, hat_st, hat_msg, hparse, hrf, hcases⟩ := messageDecrypt_inv_real hrm₃
    subst me
    rw [runSteps_invisible_at?_trState hinv₃] at hat_st
    obtain ⟨_, hst_eq⟩ := hbob_stB stH st hat_st
    subst st
    have hwrap₃ : runWrapped ev3_m1 = true := by
      dsimp only [runWrapped, ev3_m1]; rw [out1M1Raw_eq]; decide +kernel
    rw [hwrap₃] at hrf
    dsimp only [ReadsFaithfully] at hrf
    obtain ⟨_, _, _, hmsg_f⟩ := hrf p hp_raw
    obtain ⟨_, _, _, hm_inner⟩ := hmsg_f msg hparse
    obtain ⟨m_in, hm_try, hm_cnt⟩ := msg1M1_tryFrom_cnt0_real
    -- Note: p from out1M1_parse_inv_real is unique so p.message = msg1M1Bytes:
    have hp_msg' : p.message = msg1M1Bytes := by
      obtain ⟨p', hp', hpm', _, _, _⟩ := out1M1_parse_inv_real
      cases hp_parse.symm.trans hp'
      exact hpm'
    obtain ⟨_, _, _, hcnt_eq, _⟩ := hm_inner m_in (hp_msg' ▸ hm_try)
    have hcnt₀ : msg.counter = 0 := by
      rw [hm_cnt] at hcnt_eq
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt_eq)
    rcases hcases with ⟨c, seed, c', pq, hfind, hcons, _⟩ | ⟨st', c, seed, c', pq, _, hrs, hcons, hmac⟩
    · rw [hrecv_stB₁] at hfind
      dsimp only [findRecvChain, List.find?] at hfind
      split at hfind <;> cases hfind
      unfold consumeMessageKey at hcons
      rw [hcnt₀, hc'₂_idx] at hcons
      simp [show (0 : UInt32) < 1 by decide] at hcons
    · have hc_eq : c = (ratchetState stB₁ msg.ratchetKey (rnd tr₃.length 32)).2 :=
        (Prod.mk.inj hrs.symm).2
      have hc_idx : c.index = 0 := by rw [hc_eq]; rfl
      have hc_ck : c.chainKey = (createChain stB₁.rk msg.ratchetKey stB₁.dhs).2 := by
        rw [hc_eq]; rfl
      have hseed_eq : seed = (kdfCk c.chainKey).2 := by
        unfold consumeMessageKey at hcons
        rw [hcnt₀, hc_idx] at hcons
        have h1 : ¬ ((0 : UInt32) < 0) := by decide
        have h2 : ¬ ((0 : UInt32).toNat - (0 : UInt32).toNat > DY.Libsignal.TripleRatchet.maxForwardJumps) := by decide
        have h3 : ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) := by decide
        rw [if_neg' h1, if_neg' h2, if_neg' h3] at hcons
        injection hcons with hp_s
        exact (Prod.mk.inj hp_s).1.symm
      have hraw_lt : StampsLt interp S g tr₂.length raw :=
        runSteps_invisible_net_stampsLt hinv₃ hswf_pre₃ htrB_base htrB_net msgH raw hat_msg
      have hmac_lt : StampsLt interp S g tr₂.length msg.mac :=
        (stampsLt_parseTrSignalMsg hraw_lt hparse).2.1
      rw [hmac, hseed_eq, hc_ck, hdhs_stB₁] at hmac_lt
      exact not_stampsLt_randTerm_32_self interp S g tr₂.length
        (stampsLt_dhs_of_ratchet_mac hmac_lt)
  | _ => exact absurd hrm₃.2.2.1 (by simp [Step.FitsCmd, ev3_m1])

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
