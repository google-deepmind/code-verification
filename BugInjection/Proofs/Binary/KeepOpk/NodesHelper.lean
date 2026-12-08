/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.KeepOpk.NodesDag
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.PtSymKem
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Clean-Prefix Send & PreKey-Start Non-Collision Helpers for `KeepOpkCli` (`NodesHelper.lean`)

Provides the `SignalSessionSecure` non-collision helpers consumed by `KeepOpk/Nodes.lean`:
1. `not_memoCollisionOn_send_real`: single-ghost `.send` non-collision matching
   `ShiftLift.noCollisionFromKg_send_of_legacy` for `ev 1` and `ev 4`.
2. `stepsNetSafe_ssClean`, `ssClean_clean_bool`, `trClean2_mhOpk_at`, and
   `strictShiftSafe_and_macLenOk_cleanPreKeyRep_{2,5}`.
3. `not_bobStartCollidesKeygen_2` and `not_bobStartCollidesKeygen_5`: full M1/M2/M3
   `BobSessionStartCollidesOrImplicitRejectsOnKeygen` refutations using `KeepOpk.NodesDag`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace Trace ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey spqrChainKey encodeSpqrIndexTerm)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol sha256CompressFunction ExternCryptoLawsHold)
open DY.Libsignal.PQXDH
  (PQXDHState serializedIk agree pqxdhIkm pqxdhKdf pqxdhLabel discontinuity)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields kyberEncapsSymbol)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain lit litByte createChain kdfRk kdfCk
   trMsgKeys computeMac parseTrSignalMsg spqrA2B spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry PreKeyRep TrialCtx
   BytesMatchEntry MemoCollisionOn Explains
   gamma gamma' gDhPk gDh gKdf0 gSym0 gKemEncap gKemSS
   concretizeDhPk concretizeDh concretizeKdf concretizeSym concretizeKemEncap concretizeKemSS
   node opaqueNode assumedInjective pubBytes
   randTerm litOf runTrace setupTrace setupRandomsAt honestSaltsOf
   plaintextTerms prefixTerms principalTerms storedStates storedSecrets bobTrials trialTerms)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches KeygenSetup MacTagForgeryOrCollisionKg RealPrimsMatchKg TrialCtxKg
   bobTrialsKeygen honestSaltsOfKeygen keygenLrKyberSeed plaintextTermsKg prefixTermsKeygen
   principalTermsKeygen realOpaqueSem runTraceN storedSecretsKg storedStatesN trialTermsKg)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig encSt parse_encMsg createChain_comm NetE aliceOutOpk aliceOutOpt
   aliceTrOpk aliceTrOpt aliceSt)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB mhOpk oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk cB'Opk t4Opk t5Opk t7Opk t4Opk_length t5Opk_length t7Opk_length)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8
  (Trunc8RowOK prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.PtSymKem
  (SymKemRowOK prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 ev ev1In_eq ev4In_eq p2 p5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens append_len le_append_of_le at?_mono at?_append_at at?_append_of_lt
   at?_append_self_proj cleanCallSteps ssClean s0Clean s1Clean s2Clean s3Clean s4Clean
   pt0Clean coins0Clean key0Clean pqm0Clean stA1Clean m0Clean trClean2 key0Clean_eq
   stB1Clean trClean3 o2Clean keys2Clean dhsA2Clean stA2_0Clean trClean4
   pt1Clean coins1Clean key1Opk key1Clean pqm1Clean stA2_1Clean m1Clean trClean5 key1Clean_eq
   encTrGen encTrGen_le runTrace_ssClean_eqs honestSaltsOf_2 honestSaltsOf_5
   storedStatesClean2 storedStatesClean5 storedStates_2 storedStates_5
   storedSecretsOpk storedSecrets_2 storedSecrets_5
   cleanPreKeyRep bobCtx2 bobCtx5 bobTrials_2 bobTrials_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean sendTerms_visClean_2 sendTerms_visClean_5
   plaintextTerms_visClean_2 plaintextTerms_visClean_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit gClean
   gClean_sigma_lt26 gClean_sigma_35 gClean_sigma_61
   not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
  (SafeMemoR safeMemoR_plaintext safeMemoR_toSafeMemo2R safeMemoR_trialTerms)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen extraDelta bridgeSem patchInterpForKeygen
   cliSetupMatchesRealPinned_of_keygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 Transparent dhSkSubterms
   dhNormalized_sym noOpaqueInDh_sym noRand11_17_sym dhSkSubterms_sym
   transparent_randTerm shiftGhost shiftTerm shiftTRSignalMsg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftLocalTR shiftStep shiftVisEntry shiftTraceRel_storedStates)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep MacLenOk StepsNetSafe StrictShiftSafe
   macLenOk_computeMac shiftTerm_parseTrSignalMsg_of_macLenOk strictShiftSafe_sym)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesKg storedSecretsKg_decomp)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (shiftPreKeyRep shiftTrialCtx isCleanShiftStep_of_bool shift_context_of_explains
   bobTrialsKeygen_eq_map_shift trialTermsKg_eq_map_shift not_kyberMismatchOnKeygen_of_shift)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady shiftTermReady_mono shiftBaseOk_of_shiftMemoTermOk
   shiftTermReady_rand shiftTermReady_rand_32 shiftTermReady_lit shiftTermReady_concat
   shiftTermReady_dhPk shiftTermReady_agree_dhPk shiftTermReady_sym
   shiftTermReady_kemPk_16 shiftTermReady_kemEncap shiftTermReady_trWire
   shiftTermReady_spqrInit shiftTermReady_spqrSend shiftTermReady_spqrRecvSt
   shiftTermReady_kdfCk shiftTermReady_createChain_dhPk shiftTermReady_trMsgKeys
   shiftTermReady_computeMac shiftTermReady_pqxdhKdf shiftTermReady_serializedIk)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag
  (dhSkSubterms_storedSecretsOpk
   ko_extraLeaves_ok not_memoCollisionOnKeygen_of_safeEntryKg safeEntryKg_of_shiftTermReady
   serialize_pqxdh_extra_safeEntryKg dhPk_dag_hit
   SetupDag setupDag_of_fit Session1Dag session1Dag_of_m0
   StB1Dag stB1Dag_of_s1 Session2Dag session2Dag_of_m1
   safeMemoR_of_trialRowOk safeEntryKg_shiftLocalTR)

attribute [local irreducible] ev

/-! ## 1. Single-Ghost `.send` Non-Collision for `ShiftLift.noCollisionFromKg_send_of_legacy` -/

open BugInjection.Proofs.Binary.NodesCommon
  (hasInfix hasInfix_of_isInfix nonRandom_assumedInjective_lt8 not_memoCollisionOn_send_of_rand)

private def keepOpkSendInputsValid : Bool :=
  let tr := Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace
  tr.all fun e =>
    match e with
    | .env _ => true
    | .run ev =>
      match ev.cmd with
      | .send _ =>
        decide (0 < ev.input.length ∧ ev.input.length < 8) &&
        tr.all fun e2 =>
          match e2 with
          | .env _ => true
          | .run rEv => !(hasInfix ev.input rEv.coins)
      | _ => true

private theorem keepOpkSendInputsValid_eq_true : keepOpkSendInputsValid = true := by
  decide +kernel

private theorem keepOpk_send_input_facts
    {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent}
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace =
      evs₁ ++ .run ev :: evs₂)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    (0 < ev.input.length ∧ ev.input.length < 8) ∧
      ∀ rEv, .run rEv ∈ evs₁ → ¬ (ev.input <:+: rEv.coins) := by
  obtain ⟨peer, hcmd⟩ := hsend
  have hv := List.all_eq_true.mp keepOpkSendInputsValid_eq_true (.run ev)
    (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  dsimp only at hv; rw [hcmd] at hv; dsimp only at hv; rw [Bool.and_eq_true] at hv
  refine ⟨of_decide_eq_true hv.1, fun rEv hrEv hinf => ?_⟩
  have hc := List.all_eq_true.mp hv.2 (.run rEv) (hsplit ▸ List.mem_append_left _ hrEv)
  dsimp only at hc; rw [hasInfix_of_isInfix hinf] at hc; cases hc

/-- Single-ghost `.send` non-collision matching `ShiftLift.noCollisionFromKg_send_of_legacy`. -/
theorem not_memoCollisionOn_send_real
    {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent}
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace = evs₁ ++ .run ev :: evs₂)
    (hsend : ∃ peer, ev.cmd = .send peer)
    (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry)
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup
      (interp', realCliHooks) r0)
    (_hSpqr : RealSpqrMatch S)
    (hex : Explains interp' r0 S g0 ss0 vis0 evs₁)
    (hσ : g0.σ (runTrace r0 ss0).length 32 = ev.input) :
    ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  have hfit' : keepOpkCompFitsRealPinned (interp', realCliHooks) r0 := hfit
  obtain ⟨⟨hlen_pos, hlen_lt8⟩, hno_infix⟩ := keepOpk_send_input_facts hsplit hsend
  exact not_memoCollisionOn_send_of_rand hfit'.1.1.1 hex (by omega) hno_infix hσ
    fun _ ht₀ u sh hmemo hinj hnk hgam hss32 =>
      have hsk := hgam ▸ prefixTerms_symKemOK hfit' hsplit hex ht₀ (u, sh, ev.input) hmemo
      nonRandom_assumedInjective_lt8 hfit'.1.2.1.1 hfit'.1.2.2 S g0 (runTrace r0 ss0) u sh
        hinj hnk hss32 (hgam ▸ prefixTerms_trunc8OK hex ht₀ (u, sh, ev.input) hmemo)
        hsk.1 hsk.2.1 hsk.2.2 (hgam ▸ hlen_pos) (hgam ▸ hlen_lt8)

/-! ## 2. Clean-Schedule Properties, `mhOpk` Lookups, and Post-Setup `PQXDHState` Absence -/

theorem stepsNetSafe_ssClean (cls : Nat → Nat) (k : Nat) :
    StepsNetSafe (ssClean cls k) := by
  intro s hs msg hnet
  have hm := List.mem_of_mem_take hs
  simp only [cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> cases hnet

theorem ssClean_clean_bool (cls : Nat → Nat) (k : Nat) :
    ∀ s ∈ ssClean cls k, IsCleanShiftStep s := by
  intro s hs
  have hm := List.mem_of_mem_take hs
  simp only [cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact isCleanShiftStep_of_bool rfl

theorem trClean2_mhOpk_at (cls : Nat → Nat) :
    (trClean2 cls).getMessageSentAt mhOpk.ek = some (cleanPreKeyRep cls 2).ek ∧
    (trClean2 cls).getMessageSentAt mhOpk.ct = some (cleanPreKeyRep cls 2).ct ∧
    (trClean2 cls).getMessageSentAt mhOpk.msg = some (cleanPreKeyRep cls 2).msg := by
  have h5_2 : t5Opk ≤ trClean2 cls := encTrGen_le _ _ _ _ _ _
  have hek : (trClean2 cls).at? 29 = some (NetE oOpk.ek) := by
    refine at?_mono h5_2 ?_
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))
  have hct : (trClean2 cls).at? 30 = some (NetE oOpk.ct) := by
    refine at?_mono h5_2 ?_
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))
  have hmsg : (trClean2 cls).at? 41 = some (NetE (m0Clean cls)) := by
    dsimp only [trClean2, encTrGen, m0Clean]
    have hm : rnd t5Opk.length 32 = pt0Clean := by rw [t5Opk_length]; rfl
    have hc : rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls := by rw [t5Opk_length]; rfl
    rw [hm, hc]
    exact at?_append_at _ _ (by simp only [append_len, t5Opk_length])
  refine ⟨?_, ?_, ?_⟩
  · change (trClean2 cls).getMessageSentAt 29 = some oOpk.ek
    simp [DY.Trace.getMessageSentAt_eq_1, hek]
  · change (trClean2 cls).getMessageSentAt 30 = some oOpk.ct
    simp [DY.Trace.getMessageSentAt_eq_1, hct]
  · change (trClean2 cls).getMessageSentAt 41 = some (m0Clean cls)
    simp [DY.Trace.getMessageSentAt_eq_1, hmsg]

private theorem getLocalStateAt_pq_append_non {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) {i : Nat}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h : tr.getLocalStateAt PQXDHState i = none) :
    DY.ExecTrace.getLocalStateAt PQXDHState (tr.append e) i = none := by
  unfold DY.ExecTrace.getLocalStateAt at h ⊢
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr e hlt]; exact h
  · by_cases heq : i = tr.length
    · subst heq; rw [at?_append_self_proj, hnone]; rfl
    · have hge : ¬ (i < (tr.append e).length) := by rw [append_len]; omega
      simp only [Trace.at?, hge, ↓reduceDIte, Option.map_none]

private theorem getLocalStateAt_pq_encTrGen (tr : ExecTrace) (me : DY.Participant)
    (stH cl : Nat) (st : TRState) (pq : Bytes) {i : Nat}
    (h : tr.getLocalStateAt PQXDHState i = none) :
    (encTrGen tr me stH cl st pq).getLocalStateAt PQXDHState i = none := by
  unfold encTrGen; dsimp only
  iterate 7 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact h

private theorem getLocalStateAt_pq_aliceTrOpt (tr : ExecTrace) (a b : DY.Participant)
    (ikA' ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) {i : Nat}
    (h : tr.getLocalStateAt PQXDHState i = none) :
    (aliceTrOpt tr a b ikA' ikBPk spkPk pqPk opkPk).getLocalStateAt PQXDHState i = none := by
  unfold aliceTrOpt; dsimp only
  iterate 9 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact h

private theorem noPostPqSt_t4Opk :
    ∀ i, 26 ≤ i → t4Opk.getLocalStateAt PQXDHState i = none := by
  intro i hi
  have hge : ¬ (i < t4Opk.length) := by rw [t4Opk_length]; omega
  unfold DY.ExecTrace.getLocalStateAt
  simp only [Trace.at?, hge, ↓reduceDIte, Option.map_none]

private theorem noPostPqSt_trClean2 (cls : Nat → Nat) :
    ∀ i, 26 ≤ i → (trClean2 cls).getLocalStateAt PQXDHState i = none := fun i hi =>
  getLocalStateAt_pq_encTrGen _ _ _ _ _ _
    (getLocalStateAt_pq_aliceTrOpt _ _ _ _ _ _ _ _ (noPostPqSt_t4Opk i hi))

private theorem noPostPqSt_trClean5 (cls : Nat → Nat) :
    ∀ i, 26 ≤ i → (trClean5 cls).getLocalStateAt PQXDHState i = none := by
  intro i hi
  refine getLocalStateAt_pq_encTrGen _ _ _ _ _ _
    (getLocalStateAt_pq_aliceTrOpt _ _ _ _ _ _ _ _ ?_)
  dsimp only [trClean3]
  iterate 10 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact noPostPqSt_trClean2 cls i hi

/-! ## 3. Honest DH Secret Sets `P2` / `P5`, DAG Hits, and `ShiftTermReady` Instances -/

/-- The 6 honest X25519 private-key subterms reachable at `m = 2`. -/
private def P2 (b : Bytes) : Prop :=
  b = ikA ∨ b = ikB ∨ b = spkB ∨ b = opkB ∨ b = rnd 26 32 ∨ b = rnd 28 32

/-- The 9 honest X25519 private-key subterms reachable at `m = 5`. -/
private def P5 (b : Bytes) : Prop :=
  P2 b ∨ b = rnd 42 32 ∨ b = rnd 52 32 ∨ b = rnd 54 32

private theorem p2_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S g pts) (s1 : Session1Dag interp S g cls pts) :
    ∀ b, P2 b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes interp (gamma interp S g b) = dagBytesReal id ∧
      (dagOp id).isAI = true := by
  intro b hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dhPk_dag_hit (s := id_ikA) (id := id_ikAPk) (by decide) (by decide) rfl rfl sd.ikAPk
  · exact dhPk_dag_hit (s := id_ikB) (id := id_ikBPk) (by decide) (by decide) rfl rfl sd.ikBPk
  · exact dhPk_dag_hit (s := id_spkB) (id := id_spkBPk) (by decide) (by decide) rfl rfl sd.spkBPk
  · exact dhPk_dag_hit (s := id_opkB) (id := id_opkBPk) (by decide) (by decide) rfl rfl sd.opkBPk
  · exact dhPk_dag_hit (s := id_s1_ek) (id := id_s1_ekPk) (by decide) (by decide) rfl rfl s1.ekPk_raw
  · exact dhPk_dag_hit (s := id_s1_dhsA) (id := id_s1_dhsAPk) (by decide) (by decide) rfl rfl s1.dhsAPk

private theorem p5_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S g pts) (s1 : Session1Dag interp S g cls pts)
    (sb1 : StB1Dag interp S g cls pts) (s2 : Session2Dag interp S g cls pts) :
    ∀ b, P5 b → ∃ id < dagSize,
      dagShape dagOp dagSize id = dhPk b ∧
      pubBytes interp (gamma interp S g b) = dagBytesReal id ∧
      (dagOp id).isAI = true := by
  intro b hb
  rcases hb with h2 | rfl | rfl | rfl
  · exact p2_dag_hit sd s1 b h2
  · exact dhPk_dag_hit (s := id_dhsB1) (id := id_dhsB1Pk) (by decide) (by decide) rfl rfl sb1.dhsB1Pk
  · exact dhPk_dag_hit (s := id_s2_ek) (id := id_s2_ekPk) (by decide) (by decide) rfl rfl s2.ekPk_raw
  · exact dhPk_dag_hit (s := id_s2_dhsA) (id := id_s2_dhsAPk) (by decide) (by decide) rfl rfl s2.dhsAPk

private theorem shiftTermReady_pqxdhIkm {P : Bytes → Prop} {d1 d2 d3 d4 ss : Bytes}
    (h1 : ShiftTermReady P d1) (h2 : ShiftTermReady P d2)
    (h3 : ShiftTermReady P d3) (h4 : ShiftTermReady P d4) (hss : ShiftTermReady P ss) :
    ShiftTermReady P (pqxdhIkm d1 d2 d3 (some d4) ss) := by
  unfold pqxdhIkm discontinuity
  exact shiftTermReady_concat (shiftTermReady_lit _)
    (shiftTermReady_concat h1 (shiftTermReady_concat h2
      (shiftTermReady_concat h3 (shiftTermReady_concat h4 hss))))

private theorem shiftTermReady_encSig {P : Bytes → Prop} {st : TRState} {coins pq m : Bytes}
    (hmy : ShiftTermReady P st.myIk) (hpeer : ShiftTermReady P st.peerIk)
    (hdhs : ShiftTermReady P st.dhs) (hcks : ShiftTermReady P st.cks)
    (hspqr : ShiftTermReady P st.spqr) (hcoins : ShiftTermReady P coins)
    (hpq : ShiftTermReady P pq) (hm : ShiftTermReady P m) :
    ShiftTermReady P (encSig st coins pq m).ciphertext ∧
    ShiftTermReady P (encSig st coins pq m).wire ∧
    ShiftTermReady P (encSig st coins pq m).mac ∧
    ShiftTermReady P (encMsg st coins pq m) := by
  have hseed := (shiftTermReady_kdfCk hcks).2
  have hmk := shiftTermReady_trMsgKeys hpq hseed
  have hct := shiftTermReady_sym hmk.1 hmk.2.2 hm
  have hpqm := (shiftTermReady_spqrSend hspqr hcoins).2.2
  have hwire : ShiftTermReady P (encSig st coins pq m).wire :=
    shiftTermReady_trWire (shiftTermReady_dhPk hdhs) hct hpqm
  have hmac : ShiftTermReady P (encSig st coins pq m).mac :=
    shiftTermReady_computeMac hmk.2.1 hmy hpeer hwire
  have hwmac : ShiftTermReady P (encMsg st coins pq m) :=
    shiftTermReady_concat hwire hmac
  exact ⟨hct, hwire, hmac, hwmac⟩

private theorem shiftTermReady_symDec {P : Bytes → Prop} {k iv ct m : Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : ShiftTermReady P ct) :
    ShiftTermReady P m := by
  dsimp only [DY.SymEnc.symDec, DY.SymEnc.instCanSymEncBytes] at hdec
  split at hdec <;> try cases hdec
  next key' iv' msg hx =>
    split_ifs at hdec
    cases hdec
    have hpv := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    change ct.view? DY.SymEnc.Enc.SubF = some { key := key', iv := iv', msg := m } at hx
    rw [hx] at hpv
    rw [← hpv] at hct
    exact ⟨⟨(dhNormalized_sym.mp hct.1.1).2.2,
            (noOpaqueInDh_sym.mp hct.1.2.1).2.2,
            (strictShiftSafe_sym.mp hct.1.2.2.1).2.2,
            (noRand11_17_sym.mp hct.1.2.2.2).2.2⟩,
           fun u hu => hct.2 u (by
             change u ∈ dhSkSubterms (DY.SymEnc.symEnc key' iv' m)
             rw [dhSkSubterms_sym]
             exact List.mem_append_right _ hu)⟩

private theorem shiftTermReady_trialTerms {P : Bytes → Prop}
    {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hpeer : ShiftTermReady P ctx.peerIk) (hmy : ShiftTermReady P ctx.myIk)
    (hextra : ∀ u ∈ ctx.extra, ShiftTermReady P u)
    (hsalts : ∀ s ∈ salts, ShiftTermReady P s)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftTermReady P sd)
    (hwire : ShiftTermReady P msg.wire) (hct : ShiftTermReady P msg.ciphertext) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftTermReady P t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with hx | hs
  · exact hextra t hx
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hs; cases hs
    | some seed =>
      rw [hsd] at hs
      obtain ⟨salt, hsalt, hmem⟩ := List.mem_flatMap.mp hs
      have hmk := shiftTermReady_trMsgKeys (hsalts salt hsalt) (hseed seed hsd)
      rcases List.mem_append.mp hmem with h4 | hdec
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact shiftTermReady_computeMac hmk.2.1 hpeer hmy hwire
      · exact shiftTermReady_symDec (Option.mem_toList.mp hdec) hct

private structure RdyAliceOpk (P : Bytes → Prop)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (st0 : TRState) (coins key keyC pt : Bytes) : Prop where
  ek : ShiftTermReady P o.ek
  ct : ShiftTermReady P o.ct
  rk0 : ShiftTermReady P o.keys.rk
  ck0 : ShiftTermReady P o.keys.ck
  pqr : ShiftTermReady P o.keys.pqr
  st_rk : ShiftTermReady P st0.rk
  st_cks : ShiftTermReady P st0.cks
  st_sid : ShiftTermReady P st0.sid
  spqrA0 : ShiftTermReady P st0.spqr
  spqrA1 : ShiftTermReady P (spqrSend st0.spqr coins).1
  key : ShiftTermReady P key
  ctM : ShiftTermReady P (encSig st0 coins keyC pt).ciphertext
  wireM : ShiftTermReady P (encSig st0 coins keyC pt).wire
  msg : ShiftTermReady P (encMsg st0 coins keyC pt)

private theorem rdy_alice_opk_step {P : Bytes → Prop}
    {ekIdx eIdx dhsIdx ptIdx : Nat} {coins key keyC : Bytes}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (hP0 : P ikA) (hP5 : P ikB) (hP10 : P spkB) (hP22 : P opkB)
    (hPek : P (rnd ekIdx 32)) (hPdhs : P (rnd dhsIdx 32))
    (hc : ShiftTermReady P coins)
    (ho : o = (
      { ek := dhPk (rnd ekIdx 32)
        ct := (kemEncap (kemPk pqskB) (rnd eIdx 32)).1
        keys := pqxdhKdf (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd ekIdx 32))
          (agree (dhPk spkB) (rnd ekIdx 32)) (some (agree (dhPk opkB) (rnd ekIdx 32)))
          (kemEncap (kemPk pqskB) (rnd eIdx 32)).2)
        ikA := dhPk ikA
        ikB := dhPk ikB
        spk := dhPk spkB
        pqpk := kemPk pqskB
        opk := some (dhPk opkB) } : DY.Libsignal.PQXDH.AliceHandshakeOut))
    (hkey : keyC = key) (hkeyC : keyC = (spqrSend (spqrInit o.keys.pqr spqrA2B) coins).2.1) :
    RdyAliceOpk P o (aliceSt "bob" o (rnd dhsIdx 32)) coins key keyC (rnd ptIdx 32) := by
  set st := aliceSt "bob" o (rnd dhsIdx 32)
  subst ho
  have hikA : ShiftTermReady P ikA := shiftTermReady_rand_32 0
  have hikB : ShiftTermReady P ikB := shiftTermReady_rand_32 5
  have hspk : ShiftTermReady P spkB := shiftTermReady_rand_32 10
  have hopk : ShiftTermReady P opkB := shiftTermReady_rand_32 22
  have hek : ShiftTermReady P (rnd ekIdx 32) := shiftTermReady_rand_32 ekIdx
  have hdhsA : ShiftTermReady P (rnd dhsIdx 32) := shiftTermReady_rand_32 dhsIdx
  have ht := fun n => (transparent_randTerm n 32).mpr (by decide)
  have hkem := shiftTermReady_kemEncap (P := P) shiftTermReady_kemPk_16 (shiftTermReady_rand_32 eIdx)
  have hkeys := shiftTermReady_pqxdhKdf (shiftTermReady_pqxdhIkm
    (shiftTermReady_agree_dhPk hspk hikA (ht 10) (ht 0) hP10 hP0)
    (shiftTermReady_agree_dhPk hikB hek (ht 5) (ht ekIdx) hP5 hPek)
    (shiftTermReady_agree_dhPk hspk hek (ht 10) (ht ekIdx) hP10 hPek)
    (shiftTermReady_agree_dhPk hopk hek (ht 22) (ht ekIdx) hP22 hPek) hkem.2)
  have hcc := shiftTermReady_createChain_dhPk hkeys.1 hspk hdhsA (ht 10) (ht dhsIdx) hP10 hPdhs
  have hspqr : ShiftTermReady P (spqrInit _ spqrA2B) := shiftTermReady_spqrInit hkeys.2.2 (shiftTermReady_lit _)
  have hspqr_s := shiftTermReady_spqrSend hspqr hc
  have hkeyC_rdy : ShiftTermReady P keyC := by rw [hkeyC]; exact hspqr_s.2.1
  have henc := shiftTermReady_encSig
    (st := st)
    (shiftTermReady_serializedIk (shiftTermReady_dhPk hikA))
    (shiftTermReady_serializedIk (shiftTermReady_dhPk hikB))
    hdhsA hcc.2 hspqr hc hkeyC_rdy (shiftTermReady_rand_32 ptIdx)
  exact ⟨shiftTermReady_dhPk hek, hkem.1,
    hkeys.1, hkeys.2.1, hkeys.2.2, hcc.1, hcc.2, shiftTermReady_concat (shiftTermReady_dhPk hdhsA) hkeys.1,
    hspqr, hspqr_s.1, by rw [← hkey]; exact hkeyC_rdy, henc.1, henc.2.1, henc.2.2.2⟩

private theorem rdy_s1_bundle (cls : Nat → Nat) :
    RdyAliceOpk P2 oOpk stA0Opk (coins0Clean cls) key0Opk (key0Clean cls) pt0Clean := by
  have hc0 : ShiftTermReady P2 (coins0Clean cls) := shiftTermReady_rand (Or.inr (by omega)) (by omega)
  exact rdy_alice_opk_step (P := P2) (o := oOpk) (ekIdx := 26) (eIdx := 27) (dhsIdx := 28) (ptIdx := 35)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) hc0
    (by dsimp only [oOpk, aliceOutOpk, aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd,
          DY.Libsignal.PQXDH.aliceAgreement, Option.map]; rw [t4Opk_length]; rfl)
    (key0Clean_eq cls) rfl

private structure RdyS2 (cls : Nat → Nat) : Prop where
  b1_rk : ShiftTermReady P5 (stB1Clean cls).rk
  b1_cks : ShiftTermReady P5 (stB1Clean cls).cks
  b1_spqr : ShiftTermReady P5 (stB1Clean cls).spqr
  a2 : RdyAliceOpk P5 o2Clean stA2_0Clean (coins1Clean cls) key1Opk (key1Clean cls) pt1Clean

private theorem rdy_s2_bundle (cls : Nat → Nat) : RdyS2 cls := by
  have hP25 : ∀ b, P2 b → P5 b := fun _ h => Or.inl h
  have hs1 := rdy_s1_bundle cls
  have hrk1_eq : (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = stA0Opk.rk := by
    show (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1
    rw [createChain_comm keysOpk.rk dhsAOpk spkB]
  have hcc_b1 := shiftTermReady_createChain_dhPk (shiftTermReady_mono hP25 hs1.st_rk)
    (shiftTermReady_rand_32 28) (shiftTermReady_rand_32 42)
    ((transparent_randTerm 28 32).mpr (by decide)) ((transparent_randTerm 42 32).mpr (by decide))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (Or.inr (Or.inl rfl))
  have hb1_spqr : ShiftTermReady P5 (stB1Clean cls).spqr :=
    shiftTermReady_spqrRecvSt
      (shiftTermReady_spqrInit (shiftTermReady_mono hP25 hs1.pqr) (shiftTermReady_lit _))
      (shiftTermReady_spqrSend (shiftTermReady_mono hP25 hs1.spqrA0)
        (shiftTermReady_rand (Or.inr (by omega)) (by omega))).2.2
  have hc1 : ShiftTermReady P5 (coins1Clean cls) := shiftTermReady_rand (Or.inr (by omega)) (by omega)
  have ha2 := rdy_alice_opk_step (P := P5) (o := o2Clean) (ekIdx := 52) (eIdx := 53) (dhsIdx := 54) (ptIdx := 61)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hc1
    (by dsimp only [o2Clean, aliceOutOpk, aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd,
          DY.Libsignal.PQXDH.aliceAgreement, Option.map]; rw [t7Opk_length]; rfl)
    (key1Clean_eq cls) rfl
  exact ⟨by change ShiftTermReady P5 (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).1
            rw [hrk1_eq]; exact hcc_b1.1,
         by change ShiftTermReady P5 (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).2
            rw [hrk1_eq]; exact hcc_b1.2,
         hb1_spqr, ha2⟩

theorem strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 (cls : Nat → Nat) :
    DhNormalized (cleanPreKeyRep cls 2).ct ∧
    StrictShiftSafe (cleanPreKeyRep cls 2).ek ∧
    StrictShiftSafe (cleanPreKeyRep cls 2).ct ∧
    StrictShiftSafe (cleanPreKeyRep cls 2).msg ∧
    (∀ msg, parseTrSignalMsg (cleanPreKeyRep cls 2).msg = some msg → MacLenOk msg.mac) := by
  have hb := rdy_s1_bundle cls
  refine ⟨hb.ct.1.1, hb.ek.1.2.2.1, hb.ct.1.2.2.1, hb.msg.1.2.2.1, ?_⟩
  intro msg hmsg
  change parseTrSignalMsg (encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean) = some msg at hmsg
  rw [parse_encMsg] at hmsg; injection hmsg with h; subst h; exact macLenOk_computeMac _ _ _ _

theorem strictShiftSafe_and_macLenOk_cleanPreKeyRep_5 (cls : Nat → Nat) :
    DhNormalized (cleanPreKeyRep cls 5).ct ∧
    StrictShiftSafe (cleanPreKeyRep cls 5).ek ∧
    StrictShiftSafe (cleanPreKeyRep cls 5).ct ∧
    StrictShiftSafe (cleanPreKeyRep cls 5).msg ∧
    (∀ msg, parseTrSignalMsg (cleanPreKeyRep cls 5).msg = some msg → MacLenOk msg.mac) := by
  have hb := (rdy_s2_bundle cls).a2
  refine ⟨hb.ct.1.1, hb.ek.1.2.2.1, hb.ct.1.2.2.1, hb.msg.1.2.2.1, ?_⟩
  intro msg hmsg
  change parseTrSignalMsg (encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean) = some msg at hmsg
  rw [parse_encMsg] at hmsg; injection hmsg with h; subst h; exact macLenOk_computeMac _ _ _ _

/-! ## 4. Singleton `¬ MacTagForgeryOrCollisionKg` and Vis-Shift Helpers -/

private theorem not_macTagForgeryOrCollisionKg_singleton {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop}
    {honest : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtxKg} {ownSalt : Bytes}
    (hown : ctx.ownSalts = [ownSalt]) (hmem : ownSalt ∈ honest) :
    ¬ MacTagForgeryOrCollisionKg interp S g known honest msg [ctx] := by
  rintro (⟨c, hc, seed, _, k, hk, _, _, hneq⟩ |
          ⟨c, hc, seed, hseed, _, _, _, c₀, hc₀, seed₀, hseed₀, hne_seed, _⟩)
  · rw [List.mem_singleton] at hc; subst hc
    rw [hown, List.mem_singleton] at hk; subst hk
    exact hneq k hmem rfl
  · rw [List.mem_singleton] at hc hc₀; subst hc hc₀
    rw [hseed] at hseed₀; injection hseed₀ with h_eq; subst h_eq
    exact hne_seed rfl

private theorem plaintextTermsKg_map_shift (L₀ Δ : Nat) (vis0 : List VisEntry) :
    plaintextTermsKg (vis0.map (shiftVisEntry L₀ Δ)) =
      (plaintextTerms vis0).map (shiftTerm L₀ Δ) := by
  unfold plaintextTermsKg plaintextTerms
  rw [List.filter_map, List.flatMap_map, List.map_flatMap]
  have hfilt : List.filter ((fun v : VisEntry => v.kind == .pt) ∘ shiftVisEntry L₀ Δ) vis0 =
      vis0.filter (·.kind == .pt) := by
    apply List.filter_congr; intro v _; rfl
  rw [hfilt]
  rfl

private theorem sendTermsKg_map_shift (L₀ Δ : Nat) (vis0 : List VisEntry) :
    (((vis0.map (shiftVisEntry L₀ Δ)).filter (·.kind == .send)).flatMap (·.terms)) =
      ((vis0.filter (·.kind == .send)).flatMap (·.terms)).map (shiftTerm L₀ Δ) := by
  rw [List.filter_map, List.flatMap_map, List.map_flatMap]
  have hfilt : List.filter ((fun v : VisEntry => v.kind == .send) ∘ shiftVisEntry L₀ Δ) vis0 =
      vis0.filter (·.kind == .send) := by
    apply List.filter_congr; intro v _; rfl
  rw [hfilt]
  rfl

private theorem gClean_11_16_17 {iw : cliCompShape.Interp} {r0 : ProtocolSetup} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r0) :
    (gClean r0 cls).σ 11 64 = fillFresh 11 64 ∧
    (gClean r0 cls).σ 16 64 = fillFresh 16 64 ∧
    (gClean r0 cls).σ 17 64 = fillFresh 17 64 := by
  have hf := r_facts_of_fit hfit
  have hrandAt := setupRandomsAt_of_fit hfit
  have h11 : r0.fresh 11 64 = fillFresh 11 64 := by
    have h := hf.sec3_eq
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h
    rw [hrandAt] at h; exact h
  have h16 : r0.fresh 16 64 = fillFresh 16 64 := by
    have h := hf.sec4_eq
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h
    rw [hrandAt] at h; exact h
  have h17 : r0.fresh 17 64 = fillFresh 17 64 := by
    have h := hf.sec5_eq
    unfold DY.Libsignal.Composed.Refinement.secretBytes at h
    rw [hrandAt] at h; exact h
  exact ⟨(gClean_sigma_lt26 r0 cls (by decide)).trans h11,
         (gClean_sigma_lt26 r0 cls (by decide)).trans h16,
         (gClean_sigma_lt26 r0 cls (by decide)).trans h17⟩

/-! ## 5. Shifted PreKey-Start Non-Collision Refutations at `m = 2` and `m = 5` -/

private theorem safeEntryKg_shiftLocalTR_oneRecv
    {interp : ExternInterpretation} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {pts0 : List Bytes} {P : Bytes → Prop}
    {ls : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hc : ExternContractsHoldKeygen interp)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    (hP : ∀ b, P b → ∃ id < dagSize, dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
        (gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) S0 g0 b) =
        dagBytesReal id ∧ (dagOp id).isAI = true)
    (hp_party : ls.participant = "alice" ∨ ls.participant = "bob")
    (hp_peer : ls.state.peer = "alice" ∨ ls.state.peer = "bob")
    (hrecv_eq : ls.state.recv = [cLast]) (hrIdx : 1 ≤ cLast.rIdx)
    (hspqr : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.spqr ∧
      ShiftTermReady P ls.state.spqr)
    (hmy : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.myIk ∧
      ShiftTermReady P ls.state.myIk)
    (hpeer : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.peerIk ∧
      ShiftTermReady P ls.state.peerIk)
    (hrk : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.rk ∧
      ShiftTermReady P ls.state.rk)
    (hdhs : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.dhs ∧
      ShiftTermReady P ls.state.dhs)
    (hcks : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.cks ∧
      ShiftTermReady P ls.state.cks)
    (hsid : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 ls.state.sid ∧
      ShiftTermReady P ls.state.sid)
    (hcrk : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 cLast.ratchetKey ∧
      ShiftTermReady P cLast.ratchetKey)
    (hcck : SafeMemoR (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      dagSize dagOp dagBytesReal (bridgeSem interp keygenSetup) g0 pts0 cLast.chainKey ∧
      ShiftTermReady P cLast.chainKey)
    (hS0 : S0 = bridgeSem interp keygenSetup) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 g0)
        (DY.Comparse.serialize (shiftLocalTR 26 18 ls))).memo,
      NodesDag.SafeEntryKg
        (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z := by
  subst hS0
  refine safeEntryKg_shiftLocalTR (P := P) (cLast := cLast) hc h11 h16 h17 hP
    hp_party hp_peer hspqr ?_ ?_ (by rw [hrecv_eq]; rfl) hrIdx
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmy
    · exact hpeer
    · exact hrk
    · exact hdhs
    · exact hcks
    · exact hsid
  · intro c hc_m
    rw [hrecv_eq, List.mem_singleton] at hc_m; subst hc_m
    exact ⟨hcrk, hcck⟩

theorem not_bobStartCollidesKeygen_2 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {cls : Nat → Nat} {pKg : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup w0 kb.rawDirA kb.rawDirB)
    (hv : ValidCoinLens cls)
    (hex0 : Explains (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0)
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls)
      (ssClean cls 2)
      (visClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls 2)
      (trace0.take 2))
    (hm0 : gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls)
      (m0Clean cls) = p2.message)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : pKg.preKeyId = some 1#32)
    (hbk : pKg.baseKey.take 33 = p2.baseKey.take 33)
    (hct : pKg.kyberCiphertext = p2.kyberCiphertext)
    (hinner : pKg.inner = p2.inner) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 26 18
          (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls))
        (runTraceN keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
        ((visClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls 2).map
          (shiftVisEntry 26 18))
        (honestSaltsOfKeygen keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 2)) := by
  set interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
  let r0 := compRecordsReal interp' w0
  let S0 := bridgeSem interp keygenSetup
  let g0 := gClean r0 cls
  have hfit0 : keepOpkCompFitsRealPinned (interp', realCliHooks) r0 :=
    cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hSpqr0 : RealSpqrMatch S0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hReal0 : RealPrimsMatch interp' := hfit0.1.2.2
  have hf := r_facts_of_fit hfit0
  have hNe : r0.alice ≠ r0.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
  obtain ⟨h11, h16, h17⟩ := gClean_11_16_17 (cls := cls) hfit0
  obtain ⟨hr, _, hsalts, _, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat (ssClean_clean_bool cls 2) (stepsNetSafe_ssClean cls 2) hex0
  have htr2_eq : runTrace r0 (ssClean cls 2) = trClean2 cls :=
    (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1
  have hrdy := rdy_s1_bundle cls
  have hstr := strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 cls
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen
  rintro (hKyber | hRest)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hex0.1 hkpk hct
      hstr.1 hstr.2.2.1 (not_kyberMismatchOn_2 p2 hfit0) hKyber
  · have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 26 18
      (parse_encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean)
      (macLenOk_computeMac _ _ _ _)
    have hmsg_eq : (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 2)).msg =
        shiftTerm 26 18 (encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean) := rfl
    rw [hmsg_eq, hpN] at hRest
    dsimp only at hRest
    have hbtKg : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 2))
        (shiftTRSignalMsg 26 18 (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean)) =
        (bobTrials r0 (runTrace r0 (ssClean cls 2)) p2 (cleanPreKeyRep cls 2)
          (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean)).map (shiftTrialCtx 26 18) :=
      bobTrialsKeygen_eq_map_shift (interp' := interp') (ks := keygenSetup) (w := w0)
        hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
        hkpk (Or.inr ⟨rfl, hopk, rfl⟩) hbk hinner hstr.1
    have hbt2 := bobTrials_2 cls (runTrace r0 (ssClean cls 2))
      hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq
    have hsalts_eq : honestSaltsOfKeygen keygenSetup ((ssClean cls 2).map (shiftStep 26 18)) =
        ([zeroKey, key0Opk]).map (shiftTerm 26 18) :=
      hsalts.trans (congrArg (List.map (shiftTerm 26 18))
        (honestSaltsOf_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq))
    rcases hRest with hMemo | hMac
    · have sd := setupDag_of_fit (pts := [pt0Clean]) hfit0 hex0.1
      have s1 := session1Dag_of_m0 hReal0 hSpqr0 sd hv.1 List.mem_cons_self hm0
      have hP2 := p2_dag_hit sd s1
      have hptsN : plaintextTermsKg ((visClean r0 cls 2).map (shiftVisEntry 26 18)) =
          ([pt0Clean]).map (shiftTerm 26 18) := by
        rw [plaintextTermsKg_map_shift, plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]
      have hSafe := fun {t0 : Bytes} hsm htr =>
        safeEntryKg_of_shiftTermReady (pts0 := [pt0Clean]) (t0 := t0) hc h11 h16 h17 hP2 hsm htr
      have hikA_rdy : ShiftTermReady P2 (serializedIk (dhPk ikA)) :=
        shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0))
      have hikB_rdy : ShiftTermReady P2 (serializedIk (dhPk ikB)) :=
        shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5))
      have hspkPk_rdy : ShiftTermReady P2 (dhPk spkB) :=
        shiftTermReady_dhPk (shiftTermReady_rand_32 10)
      have hdhsA_rdy : ShiftTermReady P2 dhsAOpk := shiftTermReady_rand_32 28
      have hnck0_rdy : ShiftTermReady P2 (kdfCk stA0Opk.cks).1 :=
        (shiftTermReady_kdfCk hrdy.st_cks).1
      have hseed0_rdy : ShiftTermReady P2 (kdfCk stA0Opk.cks).2 :=
        (shiftTermReady_kdfCk hrdy.st_cks).2
      refine not_memoCollisionOnKeygen_of_safeEntryKg ko_extraLeaves_ok ?_ ?_ hMemo
      · intro t ht
        rw [hptsN]
        unfold prefixTermsKeygen principalTermsKeygen at ht
        rcases List.mem_append.mp ht with hp | hpt
        · rcases List.mem_append.mp hp with hs_st | hsec
          · rcases List.mem_append.mp hs_st with hsend | hst
            · rw [sendTermsKg_map_shift, sendTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hsend
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hsend
              rcases hsend with rfl | rfl | rfl
              · exact hSafe (safeMemoR_toSafeMemo2R s1.ekPk.2.2.2) hrdy.ek
              · exact hSafe (safeMemoR_toSafeMemo2R s1.ct.2.2.2) hrdy.ct
              · exact hSafe (safeMemoR_toSafeMemo2R s1.wmac0.2.2.2) hrdy.msg
            · have hst_eq :
                  storedStatesN keygenSetup (runTraceN keygenSetup ((ssClean cls 2).map (shiftStep 26 18))) =
                  (storedStates r0 (runTrace r0 (ssClean cls 2))).map (shiftLocalTR 26 18) :=
                shiftTraceRel_storedStates keygenSetup r0 hcompat.1 hcompat.2.1 hNe
                  hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
              rw [hst_eq, htr2_eq, storedStates_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hst
              simp only [storedStatesClean2, List.map_cons, List.map_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hst
              rcases hst with rfl | rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P2) (ls := ⟨"alice", stA0Opk⟩) hc h11 h16 h17 hP2
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide) ⟨s1.spqrA0_sm, hrdy.spqrA0⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩ ⟨s1.st_rk.2.2.2, hrdy.st_rk⟩
                  ⟨s1.dhsA.2.2.2, hdhsA_rdy⟩ ⟨s1.st_cks.2.2.2, hrdy.st_cks⟩ ⟨s1.st_sid.2.2.2, hrdy.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s1.ck0.2.2.2, hrdy.ck0⟩ rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P2) (ls := ⟨"alice", stA1Clean cls⟩) hc h11 h16 h17 hP2
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide) ⟨s1.spqrA1_sm, hrdy.spqrA1⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩ ⟨s1.st_rk.2.2.2, hrdy.st_rk⟩
                  ⟨s1.dhsA.2.2.2, hdhsA_rdy⟩ ⟨s1.nck0.2.2.2, hnck0_rdy⟩ ⟨s1.st_sid.2.2.2, hrdy.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s1.ck0.2.2.2, hrdy.ck0⟩ rfl
          · have hNoPost : ∀ i, baseLen w0.withOpk ≤ i →
                (runTrace r0 (ssClean cls 2)).getLocalStateAt PQXDHState i = none := by
              rw [htr2_eq]; exact noPostPqSt_trClean2 cls
            rcases storedSecretsKg_decomp hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1
                hcompat.2.2.2.2.2.1 hpref0 hprefN hr hNoPost hsec with
              ⟨t0, ht0_mem, rfl, hok0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk, hmem⟩
            · rw [htr2_eq, storedSecrets_2 cls] at ht0_mem
              exact hSafe (safeMemoR_toSafeMemo2R (sd.secrets_sm t0 ht0_mem))
                ⟨shiftBaseOk_of_shiftMemoTermOk hok0,
                  fun _ hb => by rw [dhSkSubterms_storedSecretsOpk t0 ht0_mem] at hb; cases hb⟩
            · exact serialize_pqxdh_extra_safeEntryKg hpart hsz hsk hmem
        · rw [hptsN] at hpt
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hpt
          subst hpt
          exact hSafe
            (safeMemoR_toSafeMemo2R
              (safeMemoR_plaintext List.mem_cons_self (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel)))
            (shiftTermReady_rand_32 35)
      · intro t ht
        rw [hptsN]
        rw [hbtKg] at ht
        have ht_full : t ∈ [shiftTerm 26 18 oOpk.ek, shiftTerm 26 18 oOpk.ct, shiftTerm 26 18 (m0Clean cls)] ++
            ([shiftTrialCtx 26 18 bobCtx2]).flatMap
              (trialTermsKg (honestSaltsOfKeygen keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
                (shiftTRSignalMsg 26 18 (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean))) := by
          rcases hbt2 with hbt | hbt <;> rw [hbt] at ht
          · simp only [List.map_nil, List.flatMap_nil, List.append_nil] at ht
            exact List.mem_append_left _ ht
          · exact ht
        simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons] at ht_full
        rcases ht_full with rfl | rfl | rfl | ht_trial
        · exact hSafe (safeMemoR_toSafeMemo2R s1.ekPk.2.2.2) hrdy.ek
        · exact hSafe (safeMemoR_toSafeMemo2R s1.ct.2.2.2) hrdy.ct
        · exact hSafe (safeMemoR_toSafeMemo2R s1.wmac0.2.2.2) hrdy.msg
        · rw [hsalts_eq, trialTermsKg_eq_map_shift 26 18
              (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl
                  · exact (shiftTermReady_lit (P := P2) _).1.1
                  · exact hrdy.key.1.1)
              (by intro sd0 hsd0; injection hsd0 with h; subst h; exact hseed0_rdy.1.1)
              hrdy.ctM.1.1] at ht_trial
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht_trial
          have hu_sm : SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 [pt0Clean] u := by
            refine safeMemoR_trialTerms ?_ s1.ct0.2.2.2 ?_ u hu
            · intro v hv
              simp only [bobCtx2, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact s1.rk0.2.2.2
              · exact s1.ck0.2.2.2
              · exact s1.pqr.2.2.2
              · exact s1.st_cks.2.2.2
              · exact s1.nck0.2.2.2
            · intro seed hseed salt hsalt
              change some (kdfCk stA0Opk.cks).2 = some seed at hseed
              injection hseed with h_eq; subst h_eq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
              rcases hsalt with rfl | rfl
              · exact safeMemoR_of_trialRowOk hReal0 sd trow2_zero_ok sd.zeroK s1.seed0 sd.ikASer sd.ikBSer s1.wire0
              · exact safeMemoR_of_trialRowOk hReal0 sd trow2_s0_ok s1.salt0_opk s1.seed0 sd.ikASer sd.ikBSer s1.wire0
          have hu_rdy : ShiftTermReady P2 u := by
            refine shiftTermReady_trialTerms hikA_rdy hikB_rdy ?_ ?_ ?_
              hrdy.wireM hrdy.ctM u hu
            · intro v hv
              simp only [bobCtx2, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact hrdy.rk0
              · exact hrdy.ck0
              · exact hrdy.pqr
              · exact hrdy.st_cks
              · exact hnck0_rdy
            · intro s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · exact shiftTermReady_lit _
              · exact hrdy.key
            · intro sd0 hsd0; injection hsd0 with h; subst h; exact hseed0_rdy
          exact hSafe (safeMemoR_toSafeMemo2R hu_sm) hu_rdy
    · rw [hbtKg, hsalts_eq] at hMac
      rcases hbt2 with hbt | hbt <;> rw [hbt] at hMac
      · rcases hMac with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
      · exact not_macTagForgeryOrCollisionKg_singleton (ownSalt := shiftTerm 26 18 key0Opk)
          rfl (by simp) hMac

theorem not_bobStartCollidesKeygen_5 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {cls : Nat → Nat} {pKg : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup w0 kb.rawDirA kb.rawDirB)
    (hv : ValidCoinLens cls)
    (hex0 : Explains (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0)
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls)
      (ssClean cls 5)
      (visClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls 5)
      (trace0.take 5))
    (hm0 : gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls)
      (m0Clean cls) = p2.message)
    (hm1 : gamma (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB))
      (bridgeSem interp keygenSetup)
      (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls)
      (m1Clean cls) = p5.message)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : pKg.preKeyId = some 1#32)
    (hbk : pKg.baseKey.take 33 = p5.baseKey.take 33)
    (hct : pKg.kyberCiphertext = p5.kyberCiphertext)
    (hinner : pKg.inner = p5.inner) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 26 18
          (gClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls))
        (runTraceN keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
        ((visClean (compRecordsReal (patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)) w0) cls 5).map
          (shiftVisEntry 26 18))
        (honestSaltsOfKeygen keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 5)) := by
  set interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
  let r0 := compRecordsReal interp' w0
  let S0 := bridgeSem interp keygenSetup
  let g0 := gClean r0 cls
  have hfit0 : keepOpkCompFitsRealPinned (interp', realCliHooks) r0 :=
    cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hSpqr0 : RealSpqrMatch S0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hReal0 : RealPrimsMatch interp' := hfit0.1.2.2
  have hf := r_facts_of_fit hfit0
  have hNe : r0.alice ≠ r0.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
  obtain ⟨h11, h16, h17⟩ := gClean_11_16_17 (cls := cls) hfit0
  obtain ⟨hr, _, hsalts, _, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat (ssClean_clean_bool cls 5) (stepsNetSafe_ssClean cls 5) hex0
  have htr5_eq : runTrace r0 (ssClean cls 5) = trClean5 cls :=
    (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2
  have hP25 : ∀ b, P2 b → P5 b := fun _ h => Or.inl h
  have hrdy1 := rdy_s1_bundle cls
  have hrdy2 := rdy_s2_bundle cls
  have hstr := strictShiftSafe_and_macLenOk_cleanPreKeyRep_5 cls
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen
  rintro (hKyber | hRest)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hex0.1 hkpk hct
      hstr.1 hstr.2.2.1 (not_kyberMismatchOn_5 p5 hfit0) hKyber
  · have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 26 18
      (parse_encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean)
      (macLenOk_computeMac _ _ _ _)
    have hmsg_eq : (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 5)).msg =
        shiftTerm 26 18 (encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean) := rfl
    rw [hmsg_eq, hpN] at hRest
    dsimp only at hRest
    have hbtKg : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 5))
        (shiftTRSignalMsg 26 18 (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean)) =
        (bobTrials r0 (runTrace r0 (ssClean cls 5)) p5 (cleanPreKeyRep cls 5)
          (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean)).map (shiftTrialCtx 26 18) :=
      bobTrialsKeygen_eq_map_shift (interp' := interp') (ks := keygenSetup) (w := w0)
        hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
        hkpk (Or.inr ⟨rfl, hopk, rfl⟩) hbk hinner hstr.1
    have hbt5 := bobTrials_5 cls (runTrace r0 (ssClean cls 5))
      hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq
    have hsalts_eq : honestSaltsOfKeygen keygenSetup ((ssClean cls 5).map (shiftStep 26 18)) =
        ([zeroKey, key0Opk, key1Opk]).map (shiftTerm 26 18) :=
      hsalts.trans (congrArg (List.map (shiftTerm 26 18))
        (honestSaltsOf_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq))
    rcases hRest with hMemo | hMac
    · have hpt0_mem : pt0Clean ∈ [pt0Clean, pt1Clean] := List.mem_cons_self
      have hpt1_mem : pt1Clean ∈ [pt0Clean, pt1Clean] := List.mem_cons_of_mem _ List.mem_cons_self
      have sd := setupDag_of_fit (pts := [pt0Clean, pt1Clean]) hfit0 hex0.1
      have s1 := session1Dag_of_m0 hReal0 hSpqr0 sd hv.1 hpt0_mem hm0
      have sb1 := stB1Dag_of_s1 hReal0 sd s1
      have s2 := session2Dag_of_m1 hReal0 hSpqr0 sd hv.2 hpt1_mem hm1
      have hP5 := p5_dag_hit sd s1 sb1 s2
      have hptsN : plaintextTermsKg ((visClean r0 cls 5).map (shiftVisEntry 26 18)) =
          ([pt0Clean, pt1Clean]).map (shiftTerm 26 18) := by
        rw [plaintextTermsKg_map_shift, plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq]
      have hSafe := fun {t0 : Bytes} hsm htr =>
        safeEntryKg_of_shiftTermReady (pts0 := [pt0Clean, pt1Clean]) (t0 := t0) hc h11 h16 h17 hP5 hsm htr
      have hikA_rdy : ShiftTermReady P5 (serializedIk (dhPk ikA)) :=
        shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0))
      have hikB_rdy : ShiftTermReady P5 (serializedIk (dhPk ikB)) :=
        shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5))
      have hspkPk_rdy : ShiftTermReady P5 (dhPk spkB) :=
        shiftTermReady_dhPk (shiftTermReady_rand_32 10)
      have hdhsA1_rdy : ShiftTermReady P5 dhsAOpk := shiftTermReady_rand_32 28
      have hdhsA1Pk_rdy : ShiftTermReady P5 (dhPk dhsAOpk) := shiftTermReady_dhPk hdhsA1_rdy
      have hdhsB1_rdy : ShiftTermReady P5 dhsB1Opk := shiftTermReady_rand_32 42
      have hdhsA2_rdy : ShiftTermReady P5 dhsA2Clean := shiftTermReady_rand_32 54
      have hnck0_rdy : ShiftTermReady P5 (kdfCk stA0Opk.cks).1 :=
        shiftTermReady_mono hP25 (shiftTermReady_kdfCk hrdy1.st_cks).1
      have hnck1_rdy : ShiftTermReady P5 (kdfCk stA2_0Clean.cks).1 :=
        (shiftTermReady_kdfCk hrdy2.a2.st_cks).1
      have hseed1_rdy : ShiftTermReady P5 (kdfCk stA2_0Clean.cks).2 :=
        (shiftTermReady_kdfCk hrdy2.a2.st_cks).2
      refine not_memoCollisionOnKeygen_of_safeEntryKg ko_extraLeaves_ok ?_ ?_ hMemo
      · intro t ht
        rw [hptsN]
        unfold prefixTermsKeygen principalTermsKeygen at ht
        rcases List.mem_append.mp ht with hp | hpt
        · rcases List.mem_append.mp hp with hs_st | hsec
          · rcases List.mem_append.mp hs_st with hsend | hst
            · rw [sendTermsKg_map_shift, sendTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hsend
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hsend
              rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hSafe (safeMemoR_toSafeMemo2R s1.ekPk.2.2.2) (shiftTermReady_mono hP25 hrdy1.ek)
              · exact hSafe (safeMemoR_toSafeMemo2R s1.ct.2.2.2) (shiftTermReady_mono hP25 hrdy1.ct)
              · exact hSafe (safeMemoR_toSafeMemo2R s1.wmac0.2.2.2) (shiftTermReady_mono hP25 hrdy1.msg)
              · exact hSafe (safeMemoR_toSafeMemo2R s2.ekPk.2.2.2) hrdy2.a2.ek
              · exact hSafe (safeMemoR_toSafeMemo2R s2.ct.2.2.2) hrdy2.a2.ct
              · exact hSafe (safeMemoR_toSafeMemo2R s2.wmac1.2.2.2) hrdy2.a2.msg
            · have hst_eq :
                  storedStatesN keygenSetup (runTraceN keygenSetup ((ssClean cls 5).map (shiftStep 26 18))) =
                  (storedStates r0 (runTrace r0 (ssClean cls 5))).map (shiftLocalTR 26 18) :=
                shiftTraceRel_storedStates keygenSetup r0 hcompat.1 hcompat.2.1 hNe
                  hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
              rw [hst_eq, htr5_eq, storedStates_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hst
              simp only [storedStatesClean5, List.map_cons, List.map_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hst
              rcases hst with rfl | rfl | rfl | rfl | rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P5) (ls := ⟨"alice", stA0Opk⟩) hc h11 h16 h17 hP5
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide)
                  ⟨s1.spqrA0_sm, shiftTermReady_mono hP25 hrdy1.spqrA0⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩
                  ⟨s1.st_rk.2.2.2, shiftTermReady_mono hP25 hrdy1.st_rk⟩ ⟨s1.dhsA.2.2.2, hdhsA1_rdy⟩
                  ⟨s1.st_cks.2.2.2, shiftTermReady_mono hP25 hrdy1.st_cks⟩
                  ⟨s1.st_sid.2.2.2, shiftTermReady_mono hP25 hrdy1.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s1.ck0.2.2.2, shiftTermReady_mono hP25 hrdy1.ck0⟩ rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P5) (ls := ⟨"alice", stA1Clean cls⟩) hc h11 h16 h17 hP5
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide)
                  ⟨s1.spqrA1_sm, shiftTermReady_mono hP25 hrdy1.spqrA1⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩
                  ⟨s1.st_rk.2.2.2, shiftTermReady_mono hP25 hrdy1.st_rk⟩ ⟨s1.dhsA.2.2.2, hdhsA1_rdy⟩
                  ⟨s1.nck0.2.2.2, hnck0_rdy⟩ ⟨s1.st_sid.2.2.2, shiftTermReady_mono hP25 hrdy1.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s1.ck0.2.2.2, shiftTermReady_mono hP25 hrdy1.ck0⟩ rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P5) (ls := ⟨"bob", stB1Clean cls⟩) hc h11 h16 h17 hP5
                  (Or.inr rfl) (Or.inl rfl) rfl (by decide) ⟨sb1.spqr_b1_sm, hrdy2.b1_spqr⟩
                  ⟨sd.ikBSer.2.2.2, hikB_rdy⟩ ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sb1.b1_rk.2.2.2, hrdy2.b1_rk⟩
                  ⟨sb1.dhsB1.2.2.2, hdhsB1_rdy⟩ ⟨sb1.b1_cks.2.2.2, hrdy2.b1_cks⟩
                  (by rw [sb1.b1_sid_eq]; exact ⟨s1.st_sid.2.2.2, shiftTermReady_mono hP25 hrdy1.st_sid⟩)
                  ⟨s1.dhsAPk.2.2.2, hdhsA1Pk_rdy⟩
                  (by rw [sb1.cB'_ck_eq]; exact ⟨s1.nck0.2.2.2, hnck0_rdy⟩) rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P5) (ls := ⟨"alice", stA2_0Clean⟩) hc h11 h16 h17 hP5
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide) ⟨s2.spqrA0_sm, hrdy2.a2.spqrA0⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩ ⟨s2.st_rk.2.2.2, hrdy2.a2.st_rk⟩
                  ⟨s2.dhsA.2.2.2, hdhsA2_rdy⟩ ⟨s2.st_cks.2.2.2, hrdy2.a2.st_cks⟩
                  ⟨s2.st_sid.2.2.2, hrdy2.a2.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s2.ck0.2.2.2, hrdy2.a2.ck0⟩ rfl
              · exact safeEntryKg_shiftLocalTR_oneRecv (P := P5) (ls := ⟨"alice", stA2_1Clean cls⟩) hc h11 h16 h17 hP5
                  (Or.inl rfl) (Or.inr rfl) rfl (by decide) ⟨s2.spqrA1_sm, hrdy2.a2.spqrA1⟩
                  ⟨sd.ikASer.2.2.2, hikA_rdy⟩ ⟨sd.ikBSer.2.2.2, hikB_rdy⟩ ⟨s2.st_rk.2.2.2, hrdy2.a2.st_rk⟩
                  ⟨s2.dhsA.2.2.2, hdhsA2_rdy⟩ ⟨s2.nck1.2.2.2, hnck1_rdy⟩
                  ⟨s2.st_sid.2.2.2, hrdy2.a2.st_sid⟩
                  ⟨sd.spkBPk.2.2.2, hspkPk_rdy⟩ ⟨s2.ck0.2.2.2, hrdy2.a2.ck0⟩ rfl
          · have hNoPost : ∀ i, baseLen w0.withOpk ≤ i →
                (runTrace r0 (ssClean cls 5)).getLocalStateAt PQXDHState i = none := by
              rw [htr5_eq]; exact noPostPqSt_trClean5 cls
            rcases storedSecretsKg_decomp hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1
                hcompat.2.2.2.2.2.1 hpref0 hprefN hr hNoPost hsec with
              ⟨t0, ht0_mem, rfl, hok0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk, hmem⟩
            · rw [htr5_eq, storedSecrets_5 cls] at ht0_mem
              exact hSafe (safeMemoR_toSafeMemo2R (sd.secrets_sm t0 ht0_mem))
                ⟨shiftBaseOk_of_shiftMemoTermOk hok0,
                  fun _ hb => by rw [dhSkSubterms_storedSecretsOpk t0 ht0_mem] at hb; cases hb⟩
            · exact serialize_pqxdh_extra_safeEntryKg hpart hsz hsk hmem
        · rw [hptsN] at hpt
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hpt
          rcases hpt with rfl | rfl
          · exact hSafe
              (safeMemoR_toSafeMemo2R
                (safeMemoR_plaintext hpt0_mem (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel)))
              (shiftTermReady_rand_32 35)
          · exact hSafe
              (safeMemoR_toSafeMemo2R
                (safeMemoR_plaintext hpt1_mem (by rw [gClean_sigma_61, ev4In_eq]; decide +kernel)))
              (shiftTermReady_rand_32 61)
      · intro t ht
        rw [hptsN]
        rw [hbtKg] at ht
        have ht_full : t ∈ [shiftTerm 26 18 o2Clean.ek, shiftTerm 26 18 o2Clean.ct, shiftTerm 26 18 (m1Clean cls)] ++
            ([shiftTrialCtx 26 18 bobCtx5]).flatMap
              (trialTermsKg (honestSaltsOfKeygen keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
                (shiftTRSignalMsg 26 18 (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean))) := by
          rcases hbt5 with hbt | hbt <;> rw [hbt] at ht
          · simp only [List.map_nil, List.flatMap_nil, List.append_nil] at ht
            exact List.mem_append_left _ ht
          · exact ht
        simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons] at ht_full
        rcases ht_full with rfl | rfl | rfl | ht_trial
        · exact hSafe (safeMemoR_toSafeMemo2R s2.ekPk.2.2.2) hrdy2.a2.ek
        · exact hSafe (safeMemoR_toSafeMemo2R s2.ct.2.2.2) hrdy2.a2.ct
        · exact hSafe (safeMemoR_toSafeMemo2R s2.wmac1.2.2.2) hrdy2.a2.msg
        · rw [hsalts_eq, trialTermsKg_eq_map_shift 26 18
              (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl | rfl
                  · exact (shiftTermReady_lit (P := P5) _).1.1
                  · exact (shiftTermReady_mono hP25 hrdy1.key).1.1
                  · exact hrdy2.a2.key.1.1)
              (by intro sd0 hsd0; injection hsd0 with h; subst h; exact hseed1_rdy.1.1)
              hrdy2.a2.ctM.1.1] at ht_trial
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht_trial
          have hu_sm : SafeMemoR interp' dagSize dagOp dagBytesReal S0 g0 [pt0Clean, pt1Clean] u := by
            refine safeMemoR_trialTerms ?_ s2.ct1.2.2.2 ?_ u hu
            · intro v hv
              simp only [bobCtx5, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact s2.rk0.2.2.2
              · exact s2.ck0.2.2.2
              · exact s2.pqr.2.2.2
              · exact s2.st_cks.2.2.2
              · exact s2.nck1.2.2.2
            · intro seed hseed salt hsalt
              change some (kdfCk stA2_0Clean.cks).2 = some seed at hseed
              injection hseed with h_eq; subst h_eq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
              rcases hsalt with rfl | rfl | rfl
              · exact safeMemoR_of_trialRowOk hReal0 sd trow5_zero_ok sd.zeroK s2.seed1 sd.ikASer sd.ikBSer s2.wire1
              · exact safeMemoR_of_trialRowOk hReal0 sd trow5_s0_ok s1.salt0_opk s2.seed1 sd.ikASer sd.ikBSer s2.wire1
              · exact safeMemoR_of_trialRowOk hReal0 sd trow5_s1_ok s2.salt1_opk s2.seed1 sd.ikASer sd.ikBSer s2.wire1
          have hu_rdy : ShiftTermReady P5 u := by
            refine shiftTermReady_trialTerms hikA_rdy hikB_rdy ?_ ?_ ?_
              hrdy2.a2.wireM hrdy2.a2.ctM u hu
            · intro v hv
              simp only [bobCtx5, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl | rfl | rfl
              · exact hrdy2.a2.rk0
              · exact hrdy2.a2.ck0
              · exact hrdy2.a2.pqr
              · exact hrdy2.a2.st_cks
              · exact hnck1_rdy
            · intro s hs
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              · exact shiftTermReady_lit _
              · exact shiftTermReady_mono hP25 hrdy1.key
              · exact hrdy2.a2.key
            · intro sd0 hsd0; injection hsd0 with h; subst h; exact hseed1_rdy
          exact hSafe (safeMemoR_toSafeMemo2R hu_sm) hu_rdy
    · rw [hbtKg, hsalts_eq] at hMac
      rcases hbt5 with hbt | hbt <;> rw [hbt] at hMac
      · rcases hMac with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
      · exact not_macTagForgeryOrCollisionKg_singleton (ownSalt := shiftTerm 26 18 key1Opk)
          rfl (by simp) hMac

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper
