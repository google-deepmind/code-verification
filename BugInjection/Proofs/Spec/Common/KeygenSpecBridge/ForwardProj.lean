/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase

/-!
# Forward Projection of `ExplainsKeygen` to Legacy `Explains` (Block 1)

Proves `explainsKeygen_to_legacy` and `not_explainsKeygen_of_legacy` (100% black-box for all 31
bugs): any directory-opaque `ExplainsKeygen` explanation `(gN, ssN, visN)` of `evsKg` projects
lockstep onto a legacy `Explains` explanation
`(projGhost cfg, padNetSteps cfg ++ ssN.map (projStep cfg), visN.map (projVisEntry cfg))`
of `evs0` under `patchInterpForKeygen`, `compRecordsReal`, and `bridgeSem` (`RealSpqrMatch`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH (BundleHandles PQXDHState PQXDHEvent encodeEC encodeKEM)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields parsePreKeyWire preKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TREvent TRSignalMsg TRState parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch EnvMatches Explains FaithfulDecodedSignalMsg
   FaithfulInner FaithfulSignalMsgFields FaithfulWireMacAnd Ghost GhostWF GhostAndSemMatchSetup
   MatchesEvents MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OpkNamed OutputsMatch
   PathFaithfulAt PreKeyBundleLayoutMatches PreKeyRecvMatches PreKeyRecvOpkMatches PreKeyRep
   ProtocolSetup ReadsFaithfully RunMatches RunRejected SendMatches Step StepsStateFaithful
   StepsWF VisByteLayout VisEntry VisEventKind aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis
   bundlePreKeyIds clamp decVis ecKey encDraws encSendEntry exposures gamma gamma' inputKind
   kyberCoinEntries kyberKey lastSent newIndices newRandoms nextBundleIds pendingPreKey
   pqExposureAt preKeyRepresentationsOn pubBytes randTerm received receivedPlaintext
   recvRepresentationsOn rngEntry runSteps runTrace runWrapped sessionBaseKeys
   sessionHandshakeEvents setupRandoms setupTrace spqrHeaded stepIn stepView trExposureAt)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot RealSpqrMatch aliceUuid bobUuid realCliHooks serializeAddresses)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen EnvMatchesKeygen
   ExplainsKeygen ExternContractsHoldKeygen FitsCmdKg GhostWFKeygen KeygenBoot KeygenPublicMatches
   KeygenSetup MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg ModelRunWFN
   OutputsMatchKeygen PathFaithfulAtKg PreKeyRecvMatchesKeygen RealPrimsMatchKg
   ReadsFaithfullyKeygen RunMatchesKeygen RunRejectedKg SendMatchesKeygen bobDoneBaseKeysKg
   bobDoneLrBaseKeysKg bobPqskTerm? bundlePreKeyIdsKg inputKindKg keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce
   keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg preKeyRepresentationsOnKeygen realKemPk
   realOpaqueSem runTraceN runWrappedKg setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_eq at?_append_of_lt)
open Symbolic.Swarm.CREF.TR (EvE NetE setupRandoms_length setupTrace_reachable)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append runSteps_le step_le_next)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen checkEnvEventClean checkEventsCompat checkEventsCompatAt
   checkRunEventCompat cliSetupMatchesRealPinned_of_keygen cmdEq_eq_true_iff
   envEventEq_eq_true_iff extractBobPub_of_partyPublicMatches kyber1024KeyPair_snd_length
   patchInterpForKeygen patchInterpForKeygen_pubBytes preKeyWireReencodeIds_sound
   realSpqrMatch_bridgeSem setupLeakForbiddenBytes setupRandomsAtN_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (concat_inj rec_eq_concretizeAll termDepth termDepth_dhPk termDepth_rand)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm projGhost projTerm projTerm_kdf projTerm_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (ProjHyps gamma_projTerm ghostAndSemMatchSetup_projGhost projGhost_addr_projTerm
   projHyps_of_compat projTerm_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (projTRSignalMsg safeTerm_verify_bob_eq_true)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (TermSafe TraceDepthLe TraceRel baseTotal maxDepthOfTrace maxDepthOfVis padNetSteps
   padNetSteps_invisible padNetSteps_stateLoad?_none projStep projStep_cls projStep_party?
   projStep_stateLoad? projVisEntry projVisLayout parseTrSignalMsg_termDepth_lt stepView_projStep
   stepsWF_padNetSteps termSafe_dhPk termSafe_mono termSafe_of_projKnowsInv
   termSafe_parseTrSignalMsg termSafe_randTerm_22 termSafe_randTerm_ge traceDepthLe_maxDepthOfTrace
   traceDepthLe_mono_M traceDepthLe_of_le traceRel_attackerKnows_fwd traceRel_bobDoneBaseKeys
   traceRel_getMessageSentAt_inv traceRel_setup visEntry_preKeyInner_depth visEntry_term_depth)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
  (messageEncryptAbort_ok_false sim_aliceStart sim_bobStart sim_exposeKey sim_exposeSkipped
   sim_exposeSpqr sim_messageDecrypt sim_messageDecryptSkipped sim_messageEncrypt sim_network)

/-! ## 1. `Traceful` Failure / No-Growth Helpers and Compromise Exclusion -/

private theorem stepIn_next_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem run_bind_some_fp {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a => rw [hx] at h; exact ⟨a, rfl, h, rfl⟩

private theorem getGlobalState_run_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT S)]
    (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentGlobalState.getGlobalState idx : Traceful S).run tr).1 =
      (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)).map (·.st) ∧
    ((DY.PersistentGlobalState.getGlobalState idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind]
  have hge : (DY.getEntry idx : Traceful (DY.PersistentGlobalState.State.ExecEntryT S)).run tr =
      ((tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge]
  cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)) with
  | none => exact ⟨rfl, rfl⟩
  | some e => simp [DY.Traceful.run_pure]

private theorem getLocalState_tr_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind]
  have hgs := getGlobalState_run_eq (DY.PersistentLocalState.LocalState S) idx tr
  cases h1 : (DY.PersistentGlobalState.getGlobalState idx :
      Traceful (DY.PersistentLocalState.LocalState S)).run tr with
  | mk o tr1 =>
    rw [h1] at hgs; dsimp only at hgs
    cases o with
    | none => exact hgs.2
    | some ls =>
      dsimp only; rw [hgs.2]
      by_cases hp : ls.participant = p <;>
        simp [hp, _root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_failure]

private theorem guardTrace_run_eq (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = (if p tr then some () else none) ∧
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [DY.Traceful.run_mk]
  by_cases hp : p tr = true <;> simp [hp]

private theorem getKey_run_cases (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind)
    (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p idx k).run tr).2.val = tr ∧
    (∀ sk, ((DY.Libsignal.PQXDH.getKey p idx k).run tr).1 = some sk →
      tr.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk := sk }⟩) := by
  unfold DY.Libsignal.PQXDH.getKey
  have hg : ((DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr).2.val = tr ∧
      ∀ st, ((DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr).1 = some st →
        tr.getLocalStateAt PQXDHState idx = some ⟨p, st⟩ := by
    refine ⟨getLocalState_tr_eq PQXDHState p idx tr, fun st hst => ?_⟩
    rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind] at hst
    have hgs := getGlobalState_run_eq (DY.PersistentLocalState.LocalState PQXDHState) idx tr
    cases h1 : (DY.PersistentGlobalState.getGlobalState idx :
        Traceful (DY.PersistentLocalState.LocalState PQXDHState)).run tr with
    | mk o tr1 =>
      rw [h1] at hgs hst; dsimp only at hgs hst
      cases o with
      | none => cases hst
      | some ls =>
        dsimp only at hst
        by_cases hp : ls.participant = p
        · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
            Option.some.injEq] at hst
          subst hst; unfold DY.ExecTrace.getLocalStateAt; rw [← hgs.1]
          cases ls; dsimp only at hp ⊢; subst hp; rfl
        · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at hst
          cases hst
  rw [DY.Traceful.run_bind]
  cases h1 : (DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr with
  | mk o tr1 =>
    rw [h1] at hg; dsimp only at hg
    cases o with
    | none => exact ⟨hg.1, fun _ h => by cases h⟩
    | some st =>
      dsimp only; rw [hg.1]
      by_cases hk : st.kind = k
      · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
          Option.some.injEq]
        refine ⟨trivial, fun sk hsk => ?_⟩
        subst hsk
        have := hg.2 st rfl
        cases st; dsimp only at hk ⊢; subst hk; exact this
      · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure]
        exact ⟨trivial, fun _ h => by cases h⟩

private theorem exposures_self (tr : ExecTrace) : exposures tr tr = [] := by
  simp [exposures, newIndices]

private theorem logEvent_sendMessage_run {E : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (ev : E) (m : DY.Bytes) (tr : ExecTrace) :
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage m).run tr).1 =
      some (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E)).length ∧
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage m).run tr).2.val =
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E)).append (NetE m) := by
  rw [DY.Traceful.run_bind]
  have h1 : ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
      ((DY.ProtocolEvent.logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E) := by
    simp [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
  cases hr : (DY.ProtocolEvent.logEvent ev).run tr with
  | mk o tr1 =>
    rw [hr] at h1; dsimp only at h1; rcases h1 with ⟨rfl, htr1⟩
    dsimp only; rw [htr1]
    simp [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, NetE]

private theorem gamma_randTerm_fp (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts n : Nat) (hn : n ≠ 0) :
    gamma interp S g (randTerm ts n) = g.σ ts n :=
  @Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_randTerm_nz interp S g ts n hn

private theorem projHyps_sigma_base (cfg : ProjCfg) (h : ProjHyps cfg) :
    cfg.gN.σ 0 32 = keygenIkSec cfg.ks.coinsA ∧
    cfg.gN.σ 5 32 = keygenIkSec cfg.ks.coinsB ∧
    cfg.gN.σ 10 32 = keygenSpkSec cfg.ks.coinsB ∧
    cfg.gN.σ 11 64 = keygenSpkNonce cfg.ks.coinsB ∧
    cfg.gN.σ 16 64 = keygenLrKyberSeed cfg.ks.coinsB ∧
    cfg.gN.σ 17 64 = keygenLrKyberNonce cfg.ks.coinsB ∧
    cfg.gN.σ cfg.baseA 32 = keygenSpkSec cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 1) 64 = keygenSpkNonce cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 6) 64 = keygenLrKyberSeed cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 7) 64 = keygenLrKyberNonce cfg.ks.coinsA ∧
    (cfg.w.withOpk = true →
      cfg.gN.σ 22 32 = keygenOpkSec cfg.ks.coinsB 0 ∧
      cfg.gN.σ 26 64 = keygenOtKyberSeed cfg.ks.coinsB 0 ∧
      cfg.gN.σ 27 64 = keygenOtKyberNonce cfg.ks.coinsB 0) := by
  have hr := setupRandomsAtN_eq cfg.ks h.hNe h.hnA h.hnB
  cases hw : cfg.w.withOpk <;> simp [hw, ProjCfg.baseA] at hr ⊢
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (23, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (28, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (29, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.hgσ (0, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (5, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (10, 32) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (11, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (16, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (17, 64) (by rw [hr]; simp)]; rfl
    · rw [h.hgσ (32, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (33, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (38, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (39, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (26, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]
    · rw [h.hgσ (27, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]

/-- Any `.exposeKey` / `.exposeSpqr` / `.exposeSkipped` step that produces a non-empty `stepView`
necessarily succeeded (`s.ok tr = true`). -/
theorem expose_ok_of_stepView_cons {s : Step} {tr : ExecTrace} {v : VisEntry}
    (hs : (∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
          (∃ idx, s = .exposeSkipped idx))
    (hvis : stepView s tr false = [v]) :
    s.ok tr = true := by
  by_contra hnok
  have hfalse : s.ok tr = false := Bool.eq_false_iff.mpr hnok
  have hnext_eq : s.next tr = tr := by
    rcases hs with ⟨me, idx, k, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨idx, rfl⟩
    · have hok' : ((DY.Libsignal.TripleRatchet.exposeKey me idx k).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr]
      dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability,
        DY.Libsignal.TripleRatchet.exposeKey] at hok' ⊢
      rw [DY.Traceful.run_bind] at hok' ⊢
      have hg : ((DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr).2.val = tr :=
        getLocalState_tr_eq TRState me idx tr
      cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr with
      | mk o tr1 =>
        rw [h1] at hg hok'; dsimp only at hg hok'
        cases o with
        | none => exact hg
        | some st =>
          dsimp only at hok' ⊢; rw [hg] at hok' ⊢
          cases k with
          | rk =>
            rw [(logEvent_sendMessage_run (TREvent.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk tr).1] at hok'
            cases hok'
          | dhs =>
            rw [(logEvent_sendMessage_run (TREvent.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs tr).1] at hok'
            cases hok'
          | cks =>
            rw [(logEvent_sendMessage_run (TREvent.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks tr).1] at hok'
            cases hok'
          | ckr pk =>
            cases hf : DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
            | none => simp [hf, DY.Traceful.run_failure]
            | some c =>
              simp only [hf] at hok'
              rw [(logEvent_sendMessage_run (TREvent.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey tr).1] at hok'
              cases hok'
    · have hok' : ((DY.Libsignal.TripleRatchet.exposeSpqr me idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr]
      dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability,
        DY.Libsignal.TripleRatchet.exposeSpqr] at hok' ⊢
      rw [DY.Traceful.run_bind] at hok' ⊢
      have hg : ((DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr).2.val = tr :=
        getLocalState_tr_eq TRState me idx tr
      cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr with
      | mk o tr1 =>
        rw [h1] at hg hok'; dsimp only at hg hok'
        cases o with
        | none => exact hg
        | some st =>
          dsimp only at hok' ⊢; rw [hg] at hok' ⊢
          rw [(logEvent_sendMessage_run (TREvent.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) st.spqr tr).1] at hok'
          cases hok'
    · have hok' : ((DY.Libsignal.TripleRatchet.exposeSkipped idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx tr]
      dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability,
        DY.Libsignal.TripleRatchet.exposeSkipped] at hok' ⊢
      rw [DY.Traceful.run_bind] at hok' ⊢
      have hg : ((DY.getEntry idx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).2.val = tr := by
        simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases h1 : (DY.getEntry idx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr with
      | mk o tr1 =>
        rw [h1] at hg hok'; dsimp only at hg hok'
        cases o with
        | none => exact hg
        | some e =>
          dsimp only at hok' ⊢; rw [hg] at hok' ⊢
          cases hev : e.ev with
          | SkippedKeyStored s pk n seed rIdx srcIdx =>
            simp only [hev] at hok' ⊢
            rw [DY.Traceful.run_bind] at hok' ⊢
            by_cases hgu : (!DY.Libsignal.TripleRatchet.receiverKeyUsedB tr s seed n rIdx) = true
            · have hgt := guardTrace_run_eq
                  (fun tr => !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr s seed n rIdx) tr
              simp only [hgu, ↓reduceIte] at hgt
              cases hgt' : (DY.Libsignal.TripleRatchet.guardTrace _).run tr with
              | mk o2 tr2 =>
                rw [hgt'] at hgt hok'; dsimp only at hgt hok'; rcases hgt with ⟨rfl, htr2⟩
                dsimp only at hok'; rw [htr2] at hok'
                rw [(logEvent_sendMessage_run (TREvent.ExposedMK s seed n rIdx) seed tr).1] at hok'
                cases hok'
            · have hgt := guardTrace_run_eq
                  (fun tr => !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr s seed n rIdx) tr
              simp only [hgu] at hgt
              cases hgt' : (DY.Libsignal.TripleRatchet.guardTrace _).run tr with
              | mk o2 tr2 =>
                rw [hgt'] at hgt; dsimp only at hgt; rcases hgt with ⟨rfl, htr2⟩; exact htr2
          | _ => simp [DY.Traceful.run_failure]
  have hemp : stepView s tr false = [] := by
    rcases hs with ⟨me, idx, k, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨idx, rfl⟩ <;>
      simp [stepView, hnext_eq]
  rw [hemp] at hvis; cases hvis

/-- Under `checkEnvEventClean ks w (.leak p k) = true`, a `.leak` event cannot be matched by any
of the four PQXDH pre-key/identity compromise steps (`compromiseIK/SPK/PQSPK/OPK`); only `TRState`
exposures (`exposeKey`, `exposeSpqr`, `exposeSkipped`) are possible. -/
theorem env_leak_is_expose {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {s : Step} {p : Participant} {k : HwBytes} {vis : List VisEntry}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hclean : checkEnvEventClean cfg.ks cfg.w (.leak p k) = true)
    (hEnv : EnvMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN s (.leak p k) vis) :
    (∃ me idx kc, s = .exposeKey me idx kc) ∨
    (∃ me idx, s = .exposeSpqr me idx) ∨
    (∃ idx, s = .exposeSkipped idx) := by
  obtain ⟨_, hleak, _, hvis, v, hv_eq, hbme⟩ := hEnv
  have hcl : k.length ≠ 3169 ∧
      ∀ b ∈ setupLeakForbiddenBytes cfg.ks cfg.w, k ≠ b ∧ k ≠ clamp b := by
    unfold checkEnvEventClean at hclean
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hclean
    exact ⟨hclean.1, fun b hb => hclean.2 b hb⟩
  have hsig := projHyps_sigma_base cfg h
  have hpq_exp_eq : ∀ (ev : PQXDHEvent) (sk : DY.Bytes) (pq : Bool),
      (pqExposureAt ((trN.append (EvE ev)).append (NetE sk)) trN.length =
        some ⟨.leak, [sk], .leakPq pq, some trN.length⟩) →
      exposures trN ((trN.append (EvE ev)).append (NetE sk)) =
        [⟨.leak, [sk], .leakPq pq, some trN.length⟩] := by
    intro ev sk pq hpq_at
    have htr1 : (trN.append (EvE ev)).length = trN.length + 1 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have htr2 : ((trN.append (EvE ev)).append (NetE sk)).length = trN.length + 2 := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    have hni : newIndices trN ((trN.append (EvE ev)).append (NetE sk)) = [trN.length, trN.length + 1] := by
      unfold newIndices; rw [htr2, Nat.add_sub_cancel_left]; rfl
    have hpq2 : pqExposureAt ((trN.append (EvE ev)).append (NetE sk)) (trN.length + 1) = none := by
      unfold pqExposureAt
      have hnone : ((trN.append (EvE ev)).append (NetE sk)).getEventAt PQXDHEvent (trN.length + 1) = none := by
        rw [DY.Trace.getEventAt_eq_1, ← htr1,
          Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj (trN.append (EvE ev)) (NetE sk) rfl none rfl]
      rw [hnone]
    have htr_ev1 : trExposureAt ((trN.append (EvE ev)).append (NetE sk)) trN.length = none := by
      unfold trExposureAt
      have hnone : ((trN.append (EvE ev)).append (NetE sk)).getEventAt TREvent trN.length = none := by
        rw [DY.Trace.getEventAt_eq_1,
          at?_append_of_lt (trN.append (EvE ev)) (NetE sk) (by rw [htr1]; omega),
          Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj trN (EvE ev) rfl none rfl]
      rw [hnone]
    have htr_ev2 : trExposureAt ((trN.append (EvE ev)).append (NetE sk)) (trN.length + 1) = none := by
      unfold trExposureAt
      have hnone : ((trN.append (EvE ev)).append (NetE sk)).getEventAt TREvent (trN.length + 1) = none := by
        rw [DY.Trace.getEventAt_eq_1, ← htr1,
          Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj (trN.append (EvE ev)) (NetE sk) rfl none rfl]
      rw [hnone]
    unfold exposures
    rw [hni]
    simp [hpq_at, hpq2, htr_ev1, htr_ev2]
  have hcomp_contradict : ∀ (ev : PQXDHEvent) (sk : DY.Bytes) (pq : Bool),
      stepView s trN false = exposures trN ((trN.append (EvE ev)).append (NetE sk)) →
      (pqExposureAt ((trN.append (EvE ev)).append (NetE sk)) trN.length =
        some ⟨.leak, [sk], .leakPq pq, some trN.length⟩) →
      (pq = false → gamma cfg.interp cfg.SN cfg.gN sk ∈ setupLeakForbiddenBytes cfg.ks cfg.w) →
      False := by
    intro ev sk pq hsv hpq_at hforb
    rw [hpq_exp_eq ev sk pq hpq_at] at hsv
    rw [hv_eq] at hvis
    have hv_eq' : v = ⟨.leak, [sk], .leakPq pq, some trN.length⟩ := by
      have := hvis.trans hsv; injection this
    subst hv_eq'
    unfold BytesMatchEntryKeygen at hbme
    cases pq with
    | true =>
      simp only [↓reduceIte] at hbme
      obtain ⟨t, _, hk_eq⟩ := hbme.2
      have hlen : k.length = 3169 := by
        rw [hk_eq, kyberKey, List.length_cons, kyber1024KeyPair_snd_length]
      exact hcl.1 hlen
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbme
      obtain ⟨t, ht, hk_eq⟩ := hbme.2
      injection ht with ht'; subst ht'
      have hfm := hcl.2 _ (hforb rfl)
      rcases hk_eq with h1 | h2
      · exact hfm.1 h1
      · exact hfm.2 h2
  have hcomp_run : ∀ {q : Participant} {idx : Nat} {kk : DY.Libsignal.PQXDH.KeyKind}
      (mkEv : DY.Bytes → PQXDHEvent),
      ((do let sk ← DY.Libsignal.PQXDH.getKey q idx kk
           DY.ProtocolEvent.logEvent (mkEv sk)
           DY.Network.sendMessage sk).run trN).2.val ≠ trN →
      ∃ sk, trN.getLocalStateAt PQXDHState idx = some ⟨q, { kind := kk, sk := sk }⟩ ∧
        ((do let sk ← DY.Libsignal.PQXDH.getKey q idx kk
             DY.ProtocolEvent.logEvent (mkEv sk)
             DY.Network.sendMessage sk).run trN).2.val =
          (trN.append (EvE (mkEv sk))).append (NetE sk) := by
    intro q idx kk mkEv hne
    have hgk := getKey_run_cases q idx kk trN
    rw [DY.Traceful.run_bind] at hne ⊢
    cases h1 : (DY.Libsignal.PQXDH.getKey q idx kk).run trN with
    | mk o tr1 =>
      rw [h1] at hgk hne; dsimp only at hgk hne; rcases hgk with ⟨htr1, hst⟩
      cases o with
      | none => exact absurd htr1 hne
      | some sk =>
        dsimp only; rw [htr1]
        exact ⟨sk, hst sk rfl, (logEvent_sendMessage_run (mkEv sk) sk trN).2⟩
  cases s with
  | exposeKey me idx kc => exact Or.inl ⟨me, idx, kc, rfl⟩
  | exposeSpqr me idx => exact Or.inr (Or.inl ⟨me, idx, rfl⟩)
  | exposeSkipped idx => exact Or.inr (Or.inr ⟨idx, rfl⟩)
  | compromiseIK q idx =>
    exfalso
    have hne : (Step.compromiseIK q idx).next trN ≠ trN := by
      intro heq; rw [hv_eq] at hvis; simp [stepView, heq] at hvis
    have hne' : ((DY.Libsignal.PQXDH.compromiseIK q idx).run trN).2.val ≠ trN := by
      unfold Step.next Step.toInput at hne
      rwa [stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (q, idx) trN] at hne
    obtain ⟨sk, hst, htr_eq⟩ := hcomp_run (fun sk => .CompromisedIK q (DY.DiffieHellman.dhPk sk)) hne'
    have hnext : (Step.compromiseIK q idx).next trN =
        (trN.append (EvE (.CompromisedIK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (q, idx) trN]
      dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, DY.Libsignal.PQXDH.compromiseIK]
      exact htr_eq
    refine hcomp_contradict (.CompromisedIK q (DY.DiffieHellman.dhPk sk)) sk false (by simp [stepView, hnext]) ?_ (fun _ => ?_)
    · unfold pqExposureAt
      have hev_at : ((trN.append (EvE (.CompromisedIK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getEventAt
          PQXDHEvent trN.length = some (.CompromisedIK q (DY.DiffieHellman.dhPk sk)) := by
        rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE sk)
            (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          at?_append_eq trN (EvE _)]
      have hnet_at : ((trN.append (EvE (.CompromisedIK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getMessageSentAt
          (trN.length + 1) = some sk := by
        have hlen1 : (trN.append (EvE (.CompromisedIK q (DY.DiffieHellman.dhPk sk)))).length = trN.length + 1 := by
          simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        rw [DY.Trace.getMessageSentAt_eq_1, ← hlen1, at?_append_eq _ (NetE sk)]
      rw [hev_at, hnet_at]; rfl
    · rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
        ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        (try cases heq)
      · rw [gamma_randTerm_fp _ _ _ 0 32 (by decide), hsig.1]
        simp [setupLeakForbiddenBytes]
      · rw [gamma_randTerm_fp _ _ _ 5 32 (by decide), hsig.2.1]
        simp [setupLeakForbiddenBytes]
  | compromiseSPK q idx =>
    exfalso
    have hne : (Step.compromiseSPK q idx).next trN ≠ trN := by
      intro heq; rw [hv_eq] at hvis; simp [stepView, heq] at hvis
    have hne' : ((DY.Libsignal.PQXDH.compromiseSPK q idx).run trN).2.val ≠ trN := by
      unfold Step.next Step.toInput at hne
      rwa [stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (q, idx) trN] at hne
    obtain ⟨sk, hst, htr_eq⟩ := hcomp_run (fun sk => .CompromisedSPK q (DY.DiffieHellman.dhPk sk)) hne'
    have hnext : (Step.compromiseSPK q idx).next trN =
        (trN.append (EvE (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (q, idx) trN]
      dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, DY.Libsignal.PQXDH.compromiseSPK]
      exact htr_eq
    refine hcomp_contradict (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)) sk false (by simp [stepView, hnext]) ?_ (fun _ => ?_)
    · unfold pqExposureAt
      have hev_at : ((trN.append (EvE (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getEventAt
          PQXDHEvent trN.length = some (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)) := by
        rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE sk)
            (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
          at?_append_eq trN (EvE _)]
      have hnet_at : ((trN.append (EvE (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getMessageSentAt
          (trN.length + 1) = some sk := by
        have hlen1 : (trN.append (EvE (.CompromisedSPK q (DY.DiffieHellman.dhPk sk)))).length = trN.length + 1 := by
          simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        rw [DY.Trace.getMessageSentAt_eq_1, ← hlen1, at?_append_eq _ (NetE sk)]
      rw [hev_at, hnet_at]; rfl
    · rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
        ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        (try cases heq)
      · rw [gamma_randTerm_fp _ _ _ 10 32 (by decide), hsig.2.2.1]
        simp [setupLeakForbiddenBytes]
      · rw [gamma_randTerm_fp _ _ _ cfg.baseA 32 (by decide), hsig.2.2.2.2.2.2.1]
        simp [setupLeakForbiddenBytes]
  | compromisePQSPK q idx =>
    exfalso
    have hne : (Step.compromisePQSPK q idx).next trN ≠ trN := by
      intro heq; rw [hv_eq] at hvis; simp [stepView, heq] at hvis
    have hne' : ((DY.Libsignal.PQXDH.compromisePQSPK q idx).run trN).2.val ≠ trN := by
      unfold Step.next Step.toInput at hne
      rwa [stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (q, idx) trN] at hne
    obtain ⟨sk, _, htr_eq⟩ := hcomp_run (fun sk => .CompromisedPQSPK q (DY.PQKem.kemPk sk)) hne'
    have hnext : (Step.compromisePQSPK q idx).next trN =
        (trN.append (EvE (.CompromisedPQSPK q (DY.PQKem.kemPk sk)))).append (NetE sk) := by
      unfold Step.next Step.toInput
      rw [stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (q, idx) trN]
      dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, DY.Libsignal.PQXDH.compromisePQSPK]
      exact htr_eq
    refine hcomp_contradict (.CompromisedPQSPK q (DY.PQKem.kemPk sk)) sk true (by simp [stepView, hnext]) ?_ (fun h => by cases h)
    unfold pqExposureAt
    have hev_at : ((trN.append (EvE (.CompromisedPQSPK q (DY.PQKem.kemPk sk)))).append (NetE sk)).getEventAt
        PQXDHEvent trN.length = some (.CompromisedPQSPK q (DY.PQKem.kemPk sk)) := by
      rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE sk)
          (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
        at?_append_eq trN (EvE _)]
    have hnet_at : ((trN.append (EvE (.CompromisedPQSPK q (DY.PQKem.kemPk sk)))).append (NetE sk)).getMessageSentAt
        (trN.length + 1) = some sk := by
      have hlen1 : (trN.append (EvE (.CompromisedPQSPK q (DY.PQKem.kemPk sk)))).length = trN.length + 1 := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [DY.Trace.getMessageSentAt_eq_1, ← hlen1, at?_append_eq _ (NetE sk)]
    rw [hev_at, hnet_at]; rfl
  | compromiseOPK q idx =>
    exfalso
    have hne : (Step.compromiseOPK q idx).next trN ≠ trN := by
      intro heq; rw [hv_eq] at hvis; simp [stepView, heq] at hvis
    have hne' : ((DY.Libsignal.PQXDH.compromiseOPK q idx).run trN).2.val ≠ trN := by
      unfold Step.next Step.toInput at hne
      rwa [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (q, idx) trN] at hne
    have hgk := getKey_run_cases q idx .oneTimePrekey trN
    unfold DY.Libsignal.PQXDH.compromiseOPK at hne'
    rw [DY.Traceful.run_bind] at hne'
    cases h1 : (DY.Libsignal.PQXDH.getKey q idx .oneTimePrekey).run trN with
    | mk o tr1 =>
      rw [h1] at hgk hne'; dsimp only at hgk hne'; rcases hgk with ⟨htr1, hst⟩
      cases o with
      | none => exact absurd htr1 hne'
      | some sk =>
        dsimp only at hne'; rw [htr1] at hne'
        rw [DY.Traceful.run_bind] at hne'
        by_cases hu : (!DY.Libsignal.PQXDH.opkUsedB trN q (DY.DiffieHellman.dhPk sk)) = true
        · have hgt := guardTrace_run_eq
              (fun tr => !DY.Libsignal.PQXDH.opkUsedB tr q (DY.DiffieHellman.dhPk sk)) trN
          simp only [hu, ↓reduceIte] at hgt
          have hnext : (Step.compromiseOPK q idx).next trN =
              (trN.append (EvE (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
            unfold Step.next Step.toInput
            rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (q, idx) trN]
            dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.Libsignal.PQXDH.compromiseOPK]
            rw [DY.Traceful.run_bind, h1]; dsimp only; rw [htr1]
            rw [DY.Traceful.run_bind]
            cases hgt' : (DY.Libsignal.TripleRatchet.guardTrace _).run trN with
            | mk o2 tr2 =>
              rw [hgt'] at hgt; dsimp only at hgt; rcases hgt with ⟨rfl, htr2⟩
              dsimp only; rw [htr2]
              exact (logEvent_sendMessage_run (PQXDHEvent.CompromisedOPK q (DY.DiffieHellman.dhPk sk)) sk trN).2
          refine hcomp_contradict (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)) sk false (by simp [stepView, hnext]) ?_ (fun _ => ?_)
          · unfold pqExposureAt
            have hev_at : ((trN.append (EvE (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getEventAt
                PQXDHEvent trN.length = some (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)) := by
              rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE sk)
                  (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]),
                at?_append_eq trN (EvE _)]
            have hnet_at : ((trN.append (EvE (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk)).getMessageSentAt
                (trN.length + 1) = some sk := by
              have hlen1 : (trN.append (EvE (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)))).length = trN.length + 1 := by
                simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
              rw [DY.Trace.getMessageSentAt_eq_1, ← hlen1, at?_append_eq _ (NetE sk)]
            rw [hev_at, hnet_at]; rfl
          · rcases hr.pqSt_trN idx _ (hst sk rfl) with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
              ⟨hw, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
              (try cases heq)
            rw [gamma_randTerm_fp _ _ _ 22 32 (by decide), (hsig.2.2.2.2.2.2.2.2.2.2 hw).1]
            simp [setupLeakForbiddenBytes, hw]
        · have hgt := guardTrace_run_eq
              (fun tr => !DY.Libsignal.PQXDH.opkUsedB tr q (DY.DiffieHellman.dhPk sk)) trN
          simp only [hu] at hgt
          cases hgt' : (DY.Libsignal.TripleRatchet.guardTrace _).run trN with
          | mk o2 tr2 =>
            rw [hgt'] at hgt hne'; dsimp only at hgt hne'; rcases hgt with ⟨rfl, htr2⟩
            exact absurd htr2 hne'
  | _ => cases hleak

/-- Under `checkRunEventCompat`, an `.aliceStart` step matching `.init` cannot consume Bob's extra
one-time Kyber signature `extraSigOtB`. -/
private theorem aliceStart_not_ot_of_compat {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {bh : BundleHandles}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN (.aliceStart a b idStateIdx regIdxB bh) evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    trN.getMessageSentAt bh.pqpkSig ≠ some ProjCfg.extraSigOtB := by
  intro hOt
  obtain ⟨_, _, hfits, hpeer, hok, _, hvis, inp, drs, outs, hv_eq, hbme, _, _, _, _⟩ := hRun
  have hb : b = cfg.ks.bob := hpeer
  cases hcmd : evKg.cmd with
  | init peer dir =>
    unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
    have hkpk_ev : DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input =
        kyberKey cfg.w.kyberPk := hcompat.2.2
    have hok' : ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run trN).1.isSome = true := by
      unfold Step.ok Step.toInput at hok
      rw [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, bh) trN] at hok
      exact hok
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
    unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake at hrun
    obtain ⟨_, hhs, _, _⟩ := run_bind_some_fp hrun
    obtain ⟨_, h1, h2, _⟩ := run_bind_some_fp hhs
    rw [(getKey_run_cases a idStateIdx .identity trN).1] at h2
    obtain ⟨⟨ikB, vkB⟩, h3, h4, _⟩ := run_bind_some_fp h2
    have hlookup : (∃ hon, trN.getEventAt PQXDHEvent regIdxB = some (.IdentityRegistered b ikB vkB hon)) ∧
        ((DY.Libsignal.PQXDH.lookupIdentity b regIdxB).run trN).2.val = trN := by
      unfold DY.Libsignal.PQXDH.lookupIdentity at h3
      rw [DY.Traceful.run_bind] at h3
      have hge : ((DY.getEntry regIdxB : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run trN).2.val = trN := by
        simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
      cases hge' : (DY.getEntry regIdxB : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run trN with
      | mk o tr1 =>
        rw [hge'] at hge h3; dsimp only at hge h3
        cases o with
        | none => cases h3
        | some e =>
          dsimp only at h3; rw [hge] at h3
          cases hev : e.ev with
          | IdentityRegistered p ik' vk' hon =>
            simp only [hev] at h3
            by_cases hp1 : p = b
            · subst hp1
              simp only [_root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
                Option.some.injEq, Prod.mk.injEq] at h3
              rcases h3 with ⟨rfl, rfl⟩
              have hat : trN.getEventAt PQXDHEvent regIdxB = some e.ev := by
                simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at hge'
                injection hge' with hge''
                rw [DY.Trace.getEventAt_eq_1, hge'']
              rw [hev] at hat
              exact ⟨⟨hon, hat⟩, by
                unfold DY.Libsignal.PQXDH.lookupIdentity
                rw [DY.Traceful.run_bind, hge']; dsimp only; rw [hge]
                rw [hev]
                simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure]⟩
            · simp only [hp1, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h3
              cases h3
          | _ => rw [hev] at h3; dsimp only at h3; simp [DY.Traceful.run_failure] at h3
    rw [hlookup.2] at h4
    have hvkB : vkB = DY.Signature.vk (randTerm 5 32) := by
      obtain ⟨hon, hreg_ev⟩ := hlookup.1
      rcases hr.idReg_eq regIdxB b ikB vkB hon hreg_ev with ⟨_, hpb, _, _, _⟩ | ⟨_, _, _, hvk, _⟩
      · exact absurd (hb.symm.trans hpb) h.hNe.symm
      · exact hvk
    have hrm_tr : ∀ j m, ((DY.Network.receiveMessage j).run trN).1 = some m →
        trN.getMessageSentAt j = some m ∧ ((DY.Network.receiveMessage j).run trN).2.val = trN := by
      intro j m hm
      rw [DY.Trace.getMessageSentAt_eq_1]
      rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind] at hm ⊢
      have hge : (DY.getEntry j : Traceful DY.Network.ExecEntryT).run trN =
          ((trN.at? j : Option DY.Network.ExecEntryT), ⟨trN, DY.Trace.le_refl trN⟩) := by
        rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
      rw [hge] at hm ⊢; dsimp only at hm ⊢
      cases hat : (trN.at? j : Option DY.Network.ExecEntryT) with
      | none => rw [hat] at hm; cases hm
      | some e =>
        rw [hat] at hm
        simp only [DY.Traceful.run_pure, Option.some.injEq] at hm; subst m
        exact ⟨rfl, by simp [DY.Traceful.run_pure]⟩
    obtain ⟨spk, h5, h6, _⟩ := run_bind_some_fp h4
    obtain ⟨hspk_net, ht5⟩ := hrm_tr bh.spk spk h5; rw [ht5] at h6
    obtain ⟨spkSig, h7, h8, _⟩ := run_bind_some_fp h6
    obtain ⟨hspkSig_net, ht7⟩ := hrm_tr bh.spkSig spkSig h7; rw [ht7] at h8
    obtain ⟨pqpk, h9, h10, _⟩ := run_bind_some_fp h8
    obtain ⟨hpqpk_net, ht9⟩ := hrm_tr bh.pqpk pqpk h9; rw [ht9] at h10
    obtain ⟨pqpkSig, h11, h12, _⟩ := run_bind_some_fp h10
    obtain ⟨hpqpkSig_net, ht11⟩ := hrm_tr bh.pqpkSig pqpkSig h11; rw [ht11] at h12
    have hsig_eq : pqpkSig = ProjCfg.extraSigOtB := Option.some.inj (hpqpkSig_net.symm.trans hOt)
    obtain ⟨_, hg1, h13, _⟩ := run_bind_some_fp h12
    have hgt1 : ((_root_.guard (DY.Signature.verify vkB (encodeEC spk) spkSig = true) : Traceful Unit).run trN).2.val = trN := by
      unfold _root_.guard at hg1 ⊢
      by_cases hp : DY.Signature.verify vkB (encodeEC spk) spkSig = true <;>
        simp [hp, DY.Traceful.run_pure, DY.Traceful.run_failure] at hg1 ⊢
    rw [hgt1] at h13
    obtain ⟨_, hg2, _, _⟩ := run_bind_some_fp h13
    have hverPq : DY.Signature.verify vkB (encodeKEM pqpk) pqpkSig = true := by
      unfold _root_.guard at hg2
      by_cases hp : DY.Signature.verify vkB (encodeKEM pqpk) pqpkSig = true
      · exact hp
      · simp [hp, DY.Traceful.run_failure] at hg2
    rw [hvkB] at hverPq
    have hs_sig := (traceRel_getMessageSentAt_inv hr hpqpkSig_net).1
    rcases safeTerm_verify_bob_eq_true cfg hs_sig hverPq with ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨hw, _, hm⟩
    · rw [hsig_eq] at h1'
      have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp
        (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h1')))
      dsimp only at hts; omega
    · rw [hsig_eq] at h2'
      have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp
        (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h2')))
      dsimp only at hts; omega
    · have hpqpk_eq : pqpk = DY.PQKem.kemPk (randTerm 26 64) := (concat_inj hm).2
      have hinp_eq : inp = ⟨.recv, received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
          .bundle, none⟩ := by
        rw [hv_eq] at hvis
        simp only [stepView, hok, ↓reduceIte, aliceVis, List.cons_append] at hvis
        injection hvis
      have hrec : received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
          [spk, spkSig, pqpk, pqpkSig] ++ (bh.opk.bind fun i => trN.getMessageSentAt i).toList := by
        unfold received
        simp only [List.filterMap_append, List.filterMap_cons, hspk_net, hspkSig_net, hpqpk_net, hpqpkSig_net]
        cases bh.opk with
        | none => rfl
        | some i =>
          cases hgi : trN.getMessageSentAt i <;> simp [hgi]
      rw [hinp_eq, hrec] at hbme
      have hkpk_gam : DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input =
          kyberKey (gamma cfg.interp cfg.SN cfg.gN pqpk) := by
        unfold BytesMatchEntryKeygen at hbme
        cases hop : (bh.opk.bind fun i => trN.getMessageSentAt i) with
        | none =>
          simp only [hop, Option.toList_none, List.append_nil,
            DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
            DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbme
          exact hbme.2.1.2.2.2.1
        | some o =>
          simp only [hop, Option.toList_some, List.cons_append, List.nil_append,
            DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
            DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbme
          exact hbme.2.1.2.2.2.1
      have hgam_ot : gamma cfg.interp cfg.SN cfg.gN pqpk = realKemPk (keygenOtKyberSeed cfg.ks.coinsB 0) := by
        rw [hpqpk_eq]
        have hkp := congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
          (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_kemPk cfg.interp cfg.SN cfg.gN (randTerm 26 64))
        change (gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk (randTerm 26 64))).bytes = _
        rw [hkp]
        dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode, ProjCfg.SN, realOpaqueSem]
        change realKemPk (gamma cfg.interp cfg.SN cfg.gN (randTerm 26 64)) = _
        rw [gamma_randTerm_fp _ _ _ 26 64 (by decide), (projHyps_sigma_base cfg h).2.2.2.2.2.2.2.2.2.2 hw |>.2.1]
      rw [hgam_ot, hkpk_ev] at hkpk_gam
      exact h.hbobPub.hotNe hw (List.cons.inj hkpk_gam).2.symm
  | _ => rw [hcmd] at hfits; cases hfits

/-- Under `checkRunEventCompat`, a `.bobStart` step matching exit-0 `.recv` always consumes Bob's
last-resort Kyber pre-key `randTerm 16 64`. -/
private theorem bobStart_lr_of_compat {cfg : ProjCfg} {trN : ExecTrace}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA pqIdx : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {spqrMsgIdx : UInt32}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (hB : cfg.ks.bob = "bob")
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    trN.getLocalStateAt PQXDHState kh.pqspk = some ⟨b, { kind := .pqPrekey, sk := randTerm 16 64 }⟩ := by
  obtain ⟨_, hpty, hfits, _, hok, ⟨out, hexit⟩, hvis, inp, drs, outs, hv_eq, hbme, _, _, _, hpf⟩ := hRun
  have hparty : b = evKg.party := Option.some.inj hpty
  cases hcmd : evKg.cmd with
  | recv peer =>
    have hinp_eq : inp = ⟨.recv, received trN [mh.ek, mh.ct, mh.msg] ++
        (bobOpkPk b kh trN).toList, .preKeyRecv, none⟩ := by
      rw [hv_eq] at hvis
      simp only [stepView, hok, ↓reduceIte, bobVis, List.cons_append] at hvis
      injection hvis
    rw [hinp_eq] at hbme
    have hp_exists : ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4 := by
      unfold BytesMatchEntryKeygen at hbme
      rcases hterms : received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList with
          _ | ⟨ek, r1⟩
      · rw [hterms] at hbme; cases hbme.2
      · rcases r1 with _ | ⟨ct, r2⟩
        · rw [hterms] at hbme; cases hbme.2
        · rcases r2 with _ | ⟨msg, r3⟩
          · rw [hterms] at hbme; cases hbme.2
          · rcases r3 with _ | ⟨opk, r4⟩
            · rw [hterms] at hbme
              obtain ⟨⟨p, hp, _, _, _, hv4, _⟩, _⟩ := hbme.2
              exact ⟨p, hp, hv4⟩
            · rcases r4 with _ | ⟨_, _⟩
              · rw [hterms] at hbme
                obtain ⟨⟨p, hp, _, _, _, hv4, _⟩, _⟩ := hbme.2
                exact ⟨p, hp, hv4⟩
              · rw [hterms] at hbme; cases hbme.2
    obtain ⟨p, hp, hv4⟩ := hp_exists
    unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
    have ⟨hpbob, hkid1⟩ : evKg.party = "bob" ∧ p.kyberPreKeyId = some 1#32 := by
      by_cases heq : evKg.input = ev0.input
      · have hp0' : parsePreKeyWire ev0.input = some p := by rwa [← heq]
        simp only [heq, ↓reduceIte, hp0', Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true,
          beq_iff_eq] at hcompat
        rcases hcompat.2.2 with (hnot0 | hnv4) | hrest
        · rw [hexit] at hnot0; exact absurd rfl hnot0
        · exact absurd hv4 hnv4
        · exact ⟨hrest.1.1.1.1.1, hrest.1.1.2⟩
      · simp only [heq, ↓reduceIte, hp] at hcompat
        cases hp0 : parsePreKeyWire ev0.input with
        | none => rw [hp0] at hcompat; cases hcompat.2.2
        | some p0 =>
          rw [hp0] at hcompat
          simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
          exact ⟨hcompat.2.2.1.1.1.1.1.1.1.1.1.1.1, hcompat.2.2.1.1.2⟩
    have hb_eq : b = cfg.ks.bob := by rw [hparty, hpbob, hB]
    have hget := (hpf p hp).2.2.1 1#32 (randTerm 16 64) hkid1 rfl
    rw [← hb_eq] at hget
    exact (getKey_run_cases b kh.pqspk .pqPrekey trN).2 (randTerm 16 64) hget
  | _ => rw [hcmd] at hfits; cases hfits

/-! ## 2. Entry, Draw, Output, Faithfulness, and Path-Faithfulness Projection -/

private theorem spqrHeaded_trunc8_kdf (a b : DY.Bytes) :
    spqrHeaded (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) = false := by
  let z : DY.Trunc.Trunc8.SubF DY.Bytes := ⟨DY.KdfExtract.kdfExtract a b⟩
  change spqrHeaded z.pack = false
  unfold spqrHeaded
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

private theorem pubBytes_ikA_eq (cfg : ProjCfg) (h : ProjHyps cfg) :
    pubBytes cfg.interp' (DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
        (compRecordsReal cfg.interp' cfg.w)) =
      pubBytes cfg.interp (keygenIkSec cfg.ks.coinsA) := by
  have hsec0 : DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
      (compRecordsReal cfg.interp' cfg.w) = cfg.w.aliceId := by
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
      DY.Libsignal.Composed.Refinement.secretBytes
    rw [Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_randomsAt]
    cases cfg.w.withOpk <;> simp [compRecordsReal, PQXDHSpqrSetup.fresh]
  rw [hsec0, h.hikA]
  exact patchInterpForKeygen_pubBytes _

private theorem preKeyRecvMatches_proj {cfg : ProjCfg} {ek ct msg : DY.Bytes}
    {evKg ev0 : RunEvent} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg)
    (hcmd : ∃ peer, evKg.cmd = .recv peer)
    (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hs_ek : SafeTerm cfg ek) (hd_ek : termDepth ek ≤ cfg.M)
    (hs_ct : SafeTerm cfg ct) (hd_ct : termDepth ct ≤ cfg.M)
    (hs_msg : SafeTerm cfg msg) (hd_msg : termDepth msg ≤ cfg.M)
    (hRec : PreKeyRecvMatchesKeygen cfg.interp cfg.ks cfg.SN cfg.gN evKg.input [ek, ct, msg]) :
    PreKeyRecvMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      ev0.input [projTerm cfg ek, projTerm cfg ct, projTerm cfg msg] := by
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  obtain ⟨out, hexit_eq⟩ := hexit
  obtain ⟨pKg, hpKg, hbk, hct, hmsg, hv4, _, _, hikA, _⟩ := hRec
  unfold checkRunEventCompat at hcompat; rw [hcmd_eq] at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
  have hgam_ek := gamma_projTerm cfg h ek hs_ek hd_ek
  have hgam_ct := gamma_projTerm cfg h ct hs_ct hd_ct
  have hgam_msg := gamma_projTerm cfg h msg hs_msg hd_msg
  have hik_eq := pubBytes_ikA_eq cfg h
  by_cases heq : evKg.input = ev0.input
  · have hp0' : parsePreKeyWire ev0.input = some pKg := by rwa [← heq]
    simp only [heq, ↓reduceIte, hp0', Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true,
      beq_iff_eq] at hcompat
    rcases hcompat.2.2 with (hnot0 | hnv4) | hrest
    · rw [hexit_eq] at hnot0; exact absurd rfl hnot0
    · exact absurd hv4 hnv4
    · refine ⟨pKg, by rwa [← heq], by rw [hgam_ek]; exact hbk, by rw [hgam_ct]; exact hct,
        by rw [hgam_msg]; exact hmsg, hv4, hrest.1.1.1.2, hrest.1.2, by rw [hik_eq]; exact hikA, ?_⟩
      rcases hrest.2 with hnone | ⟨⟨hw, _⟩, hwopk⟩
      · exact ⟨false, pKg, by rwa [← heq], hnone⟩
      · exact ⟨true, pKg, by rwa [← heq], hwopk, hw⟩
  · simp only [heq, ↓reduceIte, hpKg] at hcompat
    cases hp0 : parsePreKeyWire ev0.input with
    | none => rw [hp0] at hcompat; cases hcompat.2.2
    | some p0 =>
      rw [hp0] at hcompat
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcompat
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbk0⟩, hct0⟩, hmsg0⟩, hv0⟩, hik0⟩, _⟩, _⟩, hspk0⟩, _⟩, hkpk0⟩, hopk0⟩ := hcompat.2.2
      refine ⟨p0, hp0, by rw [← hbk0, hgam_ek]; exact hbk, by rw [← hct0, hgam_ct]; exact hct,
        by rw [← hmsg0, hgam_msg]; exact hmsg, hv0.symm.trans hv4, hspk0, hkpk0,
        by rw [← hik0, hik_eq]; exact hikA, ?_⟩
      rcases hopk0 with ⟨_, h0n⟩ | ⟨⟨hw, _⟩, h0s⟩
      · exact ⟨false, p0, hp0, h0n⟩
      · exact ⟨true, p0, hp0, h0s, hw⟩

private theorem opkNamed_proj {cfg : ProjCfg} {evKg ev0 : RunEvent}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (hcmd : ∃ peer, evKg.cmd = .recv peer)
    (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hp4 : ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4)
    {used : Bool}
    (hOpkKg : DY.Libsignal.Composed.Refinement.Keygen.OpkNamedKeygen cfg.ks evKg.input used) :
    OpkNamed (compRecordsReal cfg.interp' cfg.w) ev0.input used := by
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  obtain ⟨out, hexit_eq⟩ := hexit
  obtain ⟨pKg, hpKg, hv4⟩ := hp4
  obtain ⟨p', hp', hused⟩ := hOpkKg
  have hpeq : p' = pKg := Option.some.inj (hp'.symm.trans hpKg); subst p'
  unfold checkRunEventCompat at hcompat; rw [hcmd_eq] at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
  by_cases heq : evKg.input = ev0.input
  · have hp0' : parsePreKeyWire ev0.input = some pKg := by rwa [← heq]
    simp only [heq, ↓reduceIte, hp0', Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true,
      beq_iff_eq] at hcompat
    rcases hcompat.2.2 with (hnot0 | hnv4) | hrest
    · rw [hexit_eq] at hnot0; exact absurd rfl hnot0
    · exact absurd hv4 hnv4
    · refine ⟨pKg, by rwa [← heq], ?_⟩
      cases used with
      | false => exact hused
      | true =>
        obtain ⟨id, hid, _⟩ := hused
        rcases hrest.2 with hnone | ⟨⟨hw, _⟩, hwopk⟩
        · rw [hnone] at hid; cases hid
        · exact ⟨hwopk, hw⟩
  · simp only [heq, ↓reduceIte, hpKg] at hcompat
    cases hp0 : parsePreKeyWire ev0.input with
    | none => rw [hp0] at hcompat; cases hcompat.2.2
    | some p0 =>
      rw [hp0] at hcompat
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcompat
      have hopk0 := hcompat.2.2.2
      refine ⟨p0, hp0, ?_⟩
      cases used with
      | false =>
        rcases hopk0 with ⟨_, h0n⟩ | ⟨⟨_, h1⟩, _⟩
        · exact h0n
        · rw [hused] at h1; cases h1
      | true =>
        obtain ⟨id, hid, _⟩ := hused
        rcases hopk0 with ⟨hnone, _⟩ | ⟨⟨hw, _⟩, h0s⟩
        · rw [hnone] at hid; cases hid
        · exact ⟨h0s, hw⟩

/-- Projects `BytesMatchEntryKeygen` to legacy `BytesMatchEntry` across all non-`.leakPq` layouts. -/
private theorem bytesMatchEntry_proj {cfg : ProjCfg} {k : VisEventKind} {bKg b0 : HwBytes}
    {v : VisEntry} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg) (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hs_v : ∀ t ∈ v.terms, SafeTerm cfg t ∧ termDepth t ≤ cfg.M)
    (hlay_safe : match v.layout with
      | .single => bKg = b0
      | .whisper => bKg = b0
      | .bundle =>
        bKg.length = b0.length ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub b0
      | .preKeySend =>
        ∃ preKg spkKg kpkKg pre0 spk0 kpk0,
          idsKg = some (preKg, spkKg, kpkKg) ∧ ids0 = some (pre0, spk0, kpk0) ∧
          SetupBridge.preKeyWireReencodeIds pre0 spk0 kpk0 bKg b0 = true
      | .preKeyRecv =>
        ∃ evKg ev0 : RunEvent,
          evKg.input = bKg ∧ ev0.input = b0 ∧
          (∃ peer, evKg.cmd = .recv peer) ∧ (∃ out, evKg.exit = some (0, out)) ∧
          checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true
      | .preKeyInner eks =>
        (∀ ek ∈ eks, SafeTerm cfg ek ∧ termDepth ek ≤ cfg.M) ∧
        ∀ pKg, parsePreKeyWire bKg = some pKg →
          ∃ p0, parsePreKeyWire b0 = some p0 ∧ p0.version = pKg.version ∧
            p0.identityKey = pKg.identityKey ∧ p0.baseKey = pKg.baseKey ∧ p0.message = pKg.message
      | .fresh _ => bKg = b0
      | .kyberCoin _ => bKg = b0
      | .unconstrained => True
      | .leakPq _ => False
      | .leakRecord => bKg = b0)
    (hbme : BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      k bKg v idsKg) :
    BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      k b0 (projVisEntry cfg v) ids0 := by
  obtain ⟨hk, hbody⟩ := hbme
  refine ⟨hk, ?_⟩
  dsimp only [projVisEntry, projVisLayout]
  cases hlay : v.layout with
  | single =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe
    rw [List.map_map, ← hbody]
    apply List.map_congr_left
    intro t ht
    exact gamma_projTerm cfg h t (hs_v t ht).1 (hs_v t ht).2
  | whisper =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe
    obtain ⟨t, ht, hb⟩ := hbody
    refine ⟨projTerm cfg t, by rw [ht]; rfl, ?_⟩
    rw [gamma_projTerm cfg h t (hs_v t (by rw [ht]; simp)).1 (hs_v t (by rw [ht]; simp)).2]
    exact hb
  | bundle =>
    rw [hlay] at hbody hlay_safe
    obtain ⟨hlen, hspkP, hspkS, hkpkP, hkpkS, hhas, hopkP⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨spk, r1⟩
    · rw [hts] at hbody; cases hbody
    · rcases r1 with _ | ⟨spkSig, r2⟩
      · rw [hts] at hbody; cases hbody
      · rcases r2 with _ | ⟨pqpk, r3⟩
        · rw [hts] at hbody; cases hbody
        · rcases r3 with _ | ⟨pqpkSig, r4⟩
          · rw [hts] at hbody; cases hbody
          · rcases r4 with _ | ⟨opk, r5⟩
            · rw [hts] at hbody
              obtain ⟨⟨hbL, hbSpk, hbSig, hbKpk, hbKSig⟩, hbHas⟩ := hbody
              have hg := fun t ht => gamma_projTerm cfg h t (hs_v t (by rw [hts]; exact ht)).1
                (hs_v t (by rw [hts]; exact ht)).2
              exact ⟨⟨hlen.symm.trans hbL,
                hspkP.symm.trans (by rw [hg spk (by simp)]; exact hbSpk),
                hspkS.symm.trans (by rw [hg spkSig (by simp)]; exact hbSig),
                hkpkP.symm.trans (by rw [hg pqpk (by simp)]; exact hbKpk),
                hkpkS.symm.trans (by rw [hg pqpkSig (by simp)]; exact hbKSig)⟩,
                hhas.symm.trans hbHas⟩
            · rcases r5 with _ | ⟨_, _⟩
              · rw [hts] at hbody
                obtain ⟨⟨hbL, hbSpk, hbSig, hbKpk, hbKSig⟩, hbHas, hbOpk⟩ := hbody
                have hg := fun t ht => gamma_projTerm cfg h t (hs_v t (by rw [hts]; exact ht)).1
                  (hs_v t (by rw [hts]; exact ht)).2
                exact ⟨⟨hlen.symm.trans hbL,
                  hspkP.symm.trans (by rw [hg spk (by simp)]; exact hbSpk),
                  hspkS.symm.trans (by rw [hg spkSig (by simp)]; exact hbSig),
                  hkpkP.symm.trans (by rw [hg pqpk (by simp)]; exact hbKpk),
                  hkpkS.symm.trans (by rw [hg pqpkSig (by simp)]; exact hbKSig)⟩,
                  hhas.symm.trans hbHas,
                  hopkP.symm.trans (by rw [hg opk (by simp)]; exact hbOpk)⟩
              · rw [hts] at hbody; cases hbody
  | preKeySend =>
    rw [hlay] at hbody hlay_safe
    obtain ⟨preKg, spkKg, kpkKg, pre0, spk0, kpk0, _, hids0, hreenc⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨ek, r1⟩
    · rw [hts] at hbody; cases hbody
    · rcases r1 with _ | ⟨ct, r2⟩
      · rw [hts] at hbody; cases hbody
      · rcases r2 with _ | ⟨msg, r3⟩
        · rw [hts] at hbody; cases hbody
        · rcases r3 with _ | ⟨_, _⟩
          · rw [hts] at hbody
            obtain ⟨pre', spk', kpk', _, hbKg_eq⟩ := hbody
            have hb0_eq := preKeyWireReencodeIds_sound hbKg_eq hreenc
            have hg := fun t ht => gamma_projTerm cfg h t (hs_v t (by rw [hts]; exact ht)).1
              (hs_v t (by rw [hts]; exact ht)).2
            refine ⟨pre0, spk0, kpk0, hids0, ?_⟩
            rw [hg ek (by simp), hg ct (by simp), hg msg (by simp), pubBytes_ikA_eq cfg h]
            have hreg : (compRecordsReal cfg.interp' cfg.w).regIdA = keygenRegId cfg.ks.coinsA :=
              hregA.symm
            rw [hreg]; exact hb0_eq
          · rw [hts] at hbody; cases hbody
  | preKeyRecv =>
    rw [hlay] at hbody hlay_safe
    obtain ⟨evKg, ev0, rfl, rfl, hcmd, hexit, hcompat⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨ek, r1⟩
    · rw [hts] at hbody; cases hbody
    · rcases r1 with _ | ⟨ct, r2⟩
      · rw [hts] at hbody; cases hbody
      · rcases r2 with _ | ⟨msg, r3⟩
        · rw [hts] at hbody; cases hbody
        · rcases r3 with _ | ⟨opk, r4⟩
          · rw [hts] at hbody
            dsimp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen] at hbody
            obtain ⟨hrec, hopk⟩ := hbody
            have ⟨pKg, hpKg, _, _, _, hv4, _⟩ := hrec
            exact ⟨preKeyRecvMatches_proj h hcmd hexit hcompat
                (hs_v ek (by rw [hts]; simp)).1 (hs_v ek (by rw [hts]; simp)).2
                (hs_v ct (by rw [hts]; simp)).1 (hs_v ct (by rw [hts]; simp)).2
                (hs_v msg (by rw [hts]; simp)).1 (hs_v msg (by rw [hts]; simp)).2 hrec,
              opkNamed_proj hcmd hexit hcompat ⟨pKg, hpKg, hv4⟩ hopk⟩
          · rcases r4 with _ | ⟨_, _⟩
            · rw [hts] at hbody
              dsimp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen] at hbody
              obtain ⟨hrec, pKg, id, hpKg, hid, h1, hnB, _⟩ := hbody
              have ⟨pKg', hpKg', _, _, _, hv4, _⟩ := hrec
              exact ⟨preKeyRecvMatches_proj h hcmd hexit hcompat
                  (hs_v ek (by rw [hts]; simp)).1 (hs_v ek (by rw [hts]; simp)).2
                  (hs_v ct (by rw [hts]; simp)).1 (hs_v ct (by rw [hts]; simp)).2
                  (hs_v msg (by rw [hts]; simp)).1 (hs_v msg (by rw [hts]; simp)).2 hrec,
                opkNamed_proj hcmd hexit hcompat ⟨pKg', hpKg', hv4⟩ ⟨pKg, hpKg, id, hid, h1, hnB⟩⟩
            · rw [hts] at hbody; cases hbody
  | preKeyInner eks =>
    rw [hlay] at hbody hlay_safe
    obtain ⟨heks_safe, hp_compat⟩ := hlay_safe
    obtain ⟨t, pKg, ht, hpKg, hv4, hikA, ⟨ek, hek_mem, hbk⟩, hmsg⟩ := hbody
    obtain ⟨p0, hp0, hv0, hik0, hbk0, hmsg0⟩ := hp_compat pKg hpKg
    have hst := hs_v t (by rw [ht]; simp)
    have hsek := heks_safe ek hek_mem
    refine ⟨projTerm cfg t, p0, by rw [ht]; rfl, hp0, hv0.trans hv4, ?_, ?_, ?_⟩
    · have hik_eq : pubBytes cfg.interp'
          (DY.Libsignal.Composed.Refinement.secretBytes (compRecordsReal cfg.interp' cfg.w) 0) =
          pubBytes cfg.interp (keygenIkSec cfg.ks.coinsA) := pubBytes_ikA_eq cfg h
      rw [hik0, hik_eq]; exact hikA
    · refine ⟨projTerm cfg ek, List.mem_map.mpr ⟨ek, hek_mem, rfl⟩, ?_⟩
      rw [hbk0, gamma_projTerm cfg h ek hsek.1 hsek.2]; exact hbk
    · rw [hmsg0, gamma_projTerm cfg h t hst.1 hst.2]; exact hmsg
  | fresh n =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe; exact hbody
  | kyberCoin j =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe
    obtain ⟨hlen, t, ht, htlen, hhd⟩ := hbody
    have hst := hs_v t (by rw [ht]; simp)
    refine ⟨hlen, projTerm cfg t, by rw [ht]; rfl, ?_, ?_⟩
    · rw [gamma_projTerm cfg h t hst.1 hst.2]; exact htlen
    · rw [gamma_projTerm cfg h t hst.1 hst.2]; exact hhd
  | unconstrained => trivial
  | leakPq pq => rw [hlay] at hlay_safe; cases hlay_safe
  | leakRecord =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe
    obtain ⟨t, ht, hb⟩ := hbody
    have hst := hs_v t (by rw [ht]; simp)
    refine ⟨projTerm cfg t, by rw [ht]; rfl, ?_⟩
    rw [gamma_projTerm cfg h t hst.1 hst.2]; exact hb

/-- Projects `recvRepresentationsOnKg` to legacy `recvRepresentationsOn` given a `trunc8 (kdfExtract _ _)`
MAC witness (supplied by `sim_bobStart`, `sim_messageDecrypt`, and `sim_messageDecryptSkipped`). -/
private theorem recvRep_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} {body : HwBytes}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (ht_safe : TermSafe cfg trN tr0 t) (ht_depth : termDepth t ≤ cfg.M)
    (hp : parseTrSignalMsg t = some msg)
    (hp0 : parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg))
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b))
    (hrep : t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg
      cfg.interp cfg.SN cfg.gN trN body) :
    projTerm cfg t ∈ recvRepresentationsOn cfg.interp' cfg.S0 (projGhost cfg) tr0 body := by
  obtain ⟨hkn, hgam, _, hfaith⟩ := hrep
  have hf := hfaith msg hp
  have hsub_s := termSafe_parseTrSignalMsg cfg hp ht_safe
  have hsub_d := parseTrSignalMsg_termDepth_lt hp
  refine ⟨(traceRel_attackerKnows_fwd hr hkn).2.2.2.2,
    (gamma_projTerm cfg h t ht_safe.1 ht_depth).trans hgam,
    by rw [hp0]; rfl, ?_⟩
  intro msg0 hmsg0
  have heq : msg0 = projTRSignalMsg cfg msg := Option.some.inj (hmsg0.symm.trans hp0)
  subst heq
  obtain ⟨a, b, hmac_eq⟩ := hmac
  have hspqr : spqrHeaded (projTRSignalMsg cfg msg).mac = false := by
    dsimp only [projTRSignalMsg]
    rw [hmac_eq, projTerm_trunc, projTerm_kdf]
    exact spqrHeaded_trunc8_kdf _ _
  refine ⟨(gamma_projTerm cfg h msg.wire hsub_s.1.1 (by omega)).trans hf.1,
    (gamma_projTerm cfg h msg.mac hsub_s.2.1.1 (by omega)).trans hf.2.1,
    hspqr, fun m hm => ?_⟩
  have hdec := hf.2.2.2 m hm
  exact ⟨(gamma_projTerm cfg h msg.ciphertext hsub_s.2.2.2.1.1 (by omega)).trans hdec.1,
    (gamma_projTerm cfg h msg.ratchetKey hsub_s.2.2.1.1 (by omega)).trans hdec.2.1,
    (gamma_projTerm cfg h msg.pqRatchet hsub_s.2.2.2.2.1 (by omega)).trans hdec.2.2.1,
    hdec.2.2.2.1, hdec.2.2.2.2⟩

/-- Projects `PathFaithfulAtKg` on `trN` to legacy `PathFaithfulAt` on `tr0`. -/
private theorem pathFaithfulAt_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {evKg ev0 : RunEvent} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (hfits : FitsCmdKg s evKg.cmd)
    (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hbob_v4 : match s with
      | .bobStart .. => ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4
      | _ => True)
    (hpf : PathFaithfulAtKg cfg.interp cfg.ks cfg.SN cfg.gN trN bobBk s evKg.input) :
    PathFaithfulAt cfg.interp' cfg.S0 (projGhost cfg) tr0 (projStep cfg s) ev0.input := by
  have hlr_eq : bobDoneLrBaseKeysKg trN = bobDoneBaseKeysKg trN :=
    (traceRel_bobDoneBaseKeys hr).2
  have hek_gam : ∀ ek ∈ bobDoneBaseKeysKg trN,
      gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg ek) =
        gamma cfg.interp cfg.SN cfg.gN ek := by
    intro ek hek
    unfold bobDoneBaseKeysKg at hek
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
    cases hev : trN.getEventAt PQXDHEvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi
      cases ev with
      | BobDone b a ikB ikA spk pqpk opk ek' ct keys =>
        injection hi with heq; subst ek'
        have hi_ok : i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i := by
          by_cases hlt : i < baseLen cfg.w.withOpk
          · exact Or.inl hlt
          · by_cases hlt2 : i < baseTotal cfg.w.withOpk
            · rcases (hr.pqEv_mid i (Nat.not_lt.mp hlt) hlt2).2 _ hev with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;>
                cases hc
            · exact Or.inr (Nat.not_lt.mp hlt2)
        have hsafe := (hr.pqEv_safe i _ hev hi_ok).2.2.2.2.2.1.1
        have hdep : termDepth ek ≤ cfg.M := by
          have hd_ev := hd.2.2.2.1 i _ hev
          unfold StepSim.maxDepthPQXDHEvent at hd_ev
          have hle : termDepth ek ≤ StepSim.listMax ([termDepth ikB, termDepth ikA, termDepth spk,
              termDepth pqpk, termDepth ek, termDepth ct, termDepth keys.rk, termDepth keys.ck,
              termDepth keys.pqr] ++ (opk.map termDepth).toList) := by
            have hfold : ∀ (acc x : Nat) (xs : List Nat),
                (x ≤ acc ∨ x ∈ xs) → x ≤ xs.foldl max acc := by
              intro acc x xs hxs
              induction xs generalizing acc with
              | nil => rcases hxs with h1 | h2; exact h1; cases h2
              | cons y ys ih =>
                simp only [List.foldl_cons]
                apply ih
                rcases hxs with h1 | h2
                · exact Or.inl (Nat.le_trans h1 (Nat.le_max_left _ _))
                · rcases List.mem_cons.mp h2 with rfl | hys
                  · exact Or.inl (Nat.le_max_right _ _)
                  · exact Or.inr hys
            exact hfold 0 _ _ (Or.inr (by simp))
          exact Nat.le_trans hle hd_ev
        exact gamma_projTerm cfg h ek hsafe hdep
      | _ => cases hi
  have hknown_iff : ∀ bk : HwBytes,
      (∃ ek' ∈ bobDoneBaseKeys tr0, ecKey (gamma cfg.interp' cfg.S0 (projGhost cfg) ek') = bk) ↔
      (∃ ek ∈ bobDoneBaseKeysKg trN, ecKey (gamma cfg.interp cfg.SN cfg.gN ek) = bk) := by
    intro bk
    rw [(traceRel_bobDoneBaseKeys hr).1]
    constructor
    · rintro ⟨ek', hek', hbk⟩
      obtain ⟨ek, hek, rfl⟩ := List.mem_map.mp hek'
      exact ⟨ek, hek, by rw [← hek_gam ek hek]; exact hbk⟩
    · rintro ⟨ek, hek, hbk⟩
      exact ⟨projTerm cfg ek, List.mem_map.mpr ⟨ek, hek, rfl⟩, by rw [hek_gam ek hek]; exact hbk⟩
  have hrecv_p : ∀ (peer : CryptoVerification.SignalSession.Address), evKg.cmd = .recv peer →
      ∀ p0, parsePreKeyWire ev0.input = some p0 →
        ∃ pKg, parsePreKeyWire evKg.input = some pKg ∧ pKg.baseKey = p0.baseKey ∧
          (pKg.version = 4 → pKg.kyberPreKeyId = some 1#32) := by
    intro peer hce p0 hp0
    unfold checkRunEventCompat at hcompat; rw [hce] at hcompat
    simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
    by_cases heq : evKg.input = ev0.input
    · have hpKg : parsePreKeyWire evKg.input = some p0 := by rwa [heq]
      refine ⟨p0, hpKg, rfl, fun hv4 => ?_⟩
      simp only [heq, ↓reduceIte, hp0, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true,
        beq_iff_eq] at hcompat
      rcases hcompat.2.2 with (hnot0 | hnv4) | hrest
      · obtain ⟨out, hex⟩ := hexit; rw [hex] at hnot0; exact absurd rfl hnot0
      · exact absurd hv4 hnv4
      · exact hrest.1.1.2
    · simp only [heq, ↓reduceIte] at hcompat
      cases hpKg : parsePreKeyWire evKg.input with
      | none => rw [hpKg] at hcompat; cases hcompat.2.2
      | some pKg =>
        rw [hpKg, hp0] at hcompat
        simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
        exact ⟨pKg, rfl, hcompat.2.2.1.1.1.1.1.1.1.1.1.1.2, fun _ => hcompat.2.2.1.1.2⟩
  intro p0 hp0
  cases s with
  | messageDecrypt me sI mI pqI sI' =>
    dsimp only [projStep]
    cases hce : evKg.cmd with
    | recv peer =>
      obtain ⟨pKg, hpKg, hbk, _⟩ := hrecv_p peer hce p0 hp0
      rw [← hbk]
      exact (hknown_iff _).mpr (hpf pKg hpKg).2
    | _ => rw [hce] at hfits; cases hfits
  | messageDecryptSkipped me sI mI skI pqI sI' =>
    dsimp only [projStep]
    cases hce : evKg.cmd with
    | recv peer =>
      obtain ⟨pKg, hpKg, hbk, _⟩ := hrecv_p peer hce p0 hp0
      rw [← hbk]
      exact (hknown_iff _).mpr (hpf pKg hpKg).2
    | _ => rw [hce] at hfits; cases hfits
  | bobStart b a kh regA mh pqI sI =>
    dsimp only [projStep]
    cases hce : evKg.cmd with
    | recv peer =>
      obtain ⟨pKg, hpKg, hbk, hkid⟩ := hrecv_p peer hce p0 hp0
      obtain ⟨pKg', hpKg', hv4'⟩ := hbob_v4
      have hpeq : pKg = pKg' := Option.some.inj (hpKg.symm.trans hpKg')
      have hkid1 : pKg.kyberPreKeyId = some 1#32 := hkid (hpeq ▸ hv4')
      have hfresh := (hpf pKg hpKg).2.1
      simp only [DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg, hkid1,
        ↓reduceIte, hlr_eq] at hfresh
      intro hkn
      obtain ⟨ek, hek, heq_ek⟩ := (hknown_iff _).mp hkn
      exact hfresh ek hek (by rw [hbk]; exact heq_ek.symm)
    | _ => rw [hce] at hfits; cases hfits
  | _ => simp [projStep]

private theorem parsePreKeyWire_whisper_none (body : HwBytes) :
    parsePreKeyWire (wireWhisperTag :: body) = none := by
  unfold parsePreKeyWire
  rfl

/-- Projects `ReadsFaithfullyKeygen` to legacy `ReadsFaithfully`. -/
private theorem readsFaithfully_proj {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {inp : VisEntry} {evKg ev0 : RunEvent}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hcmd : ∀ peer, evKg.cmd = .recv peer → (∃ out, evKg.exit = some (0, out)))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hrec_cmd : (inp.layout = .whisper ∨ (∃ eks, inp.layout = .preKeyInner eks) ∨
      inp.layout = .preKeyRecv) → ∃ peer, evKg.cmd = .recv peer)
    (hs_inp : ∀ t ∈ inp.terms, inp.layout ≠ .single → TermSafe cfg trN tr0 t ∧ termDepth t ≤ cfg.M)
    (hbme_inp : BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN (inputKindKg evKg) evKg.input inp)
    (hmac_inp :
      (match inp.layout, inp.terms with
       | .whisper, [t] => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | .preKeyInner _, [t] => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | .preKeyRecv, _ :: _ :: t :: _ => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | _, _ => True))
    (hrf : ReadsFaithfullyKeygen cfg.interp cfg.ks cfg.SN cfg.gN trN inp evKg.input) :
    ReadsFaithfully cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projVisEntry cfg inp) ev0.input := by
  unfold ReadsFaithfully
  dsimp only [projVisEntry, projVisLayout]
  cases hlay : inp.layout with
  | whisper =>
    cases hts : inp.terms with
    | nil => trivial
    | cons t rest =>
      cases rest with
      | cons _ _ => trivial
      | nil =>
        cases h0 : ev0.input with
        | nil => trivial
        | cons b0 body0 =>
          obtain ⟨peer, hce⟩ := hrec_cmd (Or.inl hlay)
          unfold BytesMatchEntryKeygen at hbme_inp
          unfold ReadsFaithfullyKeygen at hrf
          rw [hlay, hts] at hbme_inp hmac_inp hrf
          obtain ⟨t', ht', hevKg_eq⟩ := hbme_inp.2
          injection ht' with ht''; subst ht''
          have hinp_eq : evKg.input = ev0.input := by
            by_contra hne
            unfold checkRunEventCompat at hcompat; rw [hce] at hcompat
            simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
            rw [hevKg_eq, parsePreKeyWire_whisper_none] at hcompat
            cases hcompat.2.2
          rw [hinp_eq, h0] at hrf
          obtain ⟨msg, hp, hp0, hmac⟩ := hmac_inp
          have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; decide)
          exact recvRep_proj h hr hst.1 hst.2 hp hp0 hmac hrf
  | preKeyInner eks =>
    cases hts : inp.terms with
    | nil => trivial
    | cons t rest =>
      cases rest with
      | cons _ _ => trivial
      | nil =>
        intro p0 hp0
        obtain ⟨peer, hce⟩ := hrec_cmd (Or.inr (Or.inl ⟨eks, hlay⟩))
        unfold ReadsFaithfullyKeygen at hrf
        rw [hlay, hts] at hmac_inp hrf
        obtain ⟨msg, hp, hp0_tr, hmac⟩ := hmac_inp
        have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
        unfold checkRunEventCompat at hcompat; rw [hce] at hcompat
        simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
        by_cases heq : evKg.input = ev0.input
        · have hpKg : parsePreKeyWire evKg.input = some p0 := by rwa [heq]
          exact recvRep_proj h hr hst.1 hst.2 hp hp0_tr hmac (hrf p0 hpKg)
        · simp only [heq, ↓reduceIte] at hcompat
          cases hpKg : parsePreKeyWire evKg.input with
          | none => rw [hpKg] at hcompat; cases hcompat.2.2
          | some pKg =>
            rw [hpKg, hp0] at hcompat
            simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmsg_eq⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcompat.2.2
            rw [← hmsg_eq]
            exact recvRep_proj h hr hst.1 hst.2 hp hp0_tr hmac (hrf pKg hpKg)
  | preKeyRecv =>
    cases hts : inp.terms with
    | nil => trivial
    | cons ek r1 =>
      cases r1 with
      | nil => trivial
      | cons ct r2 =>
        cases r2 with
        | nil => trivial
        | cons t r3 =>
          obtain ⟨peer, hce⟩ := hrec_cmd (Or.inr (Or.inr hlay))
          obtain ⟨out, hex⟩ := hcmd peer hce
          unfold ReadsFaithfullyKeygen at hrf
          rw [hlay, hts] at hmac_inp hrf
          obtain ⟨hek_kn, hct_kn, ht_kn, hrec, pKg, hpKg, pm, hpm, hfaith⟩ := hrf
          obtain ⟨msg, hp, hp0_tr, hmac⟩ := hmac_inp
          have hpm_eq : pm = msg := Option.some.inj (hpm.symm.trans hp); subst pm
          have hsek := hs_inp ek (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
          have hsct := hs_inp ct (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
          have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
          have hsub_s := termSafe_parseTrSignalMsg cfg hp hst.1
          have hsub_d := parseTrSignalMsg_termDepth_lt hp
          have hrec0 := preKeyRecvMatches_proj h ⟨peer, hce⟩ ⟨out, hex⟩ hcompat
            hsek.1.1 hsek.2 hsct.1.1 hsct.2 hst.1.1 hst.2 hrec
          have hv4 : pKg.version = 4 := by
            obtain ⟨pKg', hpKg', _, _, _, hv4', _⟩ := hrec
            have := Option.some.inj (hpKg.symm.trans hpKg'); subst this; exact hv4'
          have hp0_ex : ∃ p0, parsePreKeyWire ev0.input = some p0 ∧
              p0.message = pKg.message ∧ p0.inner = pKg.inner := by
            unfold checkRunEventCompat at hcompat; rw [hce] at hcompat
            simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
            by_cases heq : evKg.input = ev0.input
            · exact ⟨pKg, by rwa [← heq], rfl, rfl⟩
            · simp only [heq, ↓reduceIte, hpKg] at hcompat
              cases hp0 : parsePreKeyWire ev0.input with
              | none => rw [hp0] at hcompat; cases hcompat.2.2
              | some p0 =>
                rw [hp0] at hcompat
                simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmsg_eq⟩, _⟩, _⟩, hinner_eq⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcompat.2.2
                exact ⟨p0, rfl, hmsg_eq.symm, hinner_eq.symm⟩
          obtain ⟨p0, hp0, hmsg0, hinner0⟩ := hp0_ex
          obtain ⟨a, b, hmac_eq⟩ := hmac
          have hspqr : spqrHeaded (projTRSignalMsg cfg msg).mac = false := by
            dsimp only [projTRSignalMsg]
            rw [hmac_eq, projTerm_trunc, projTerm_kdf]
            exact spqrHeaded_trunc8_kdf _ _
          refine ⟨(traceRel_attackerKnows_fwd hr hek_kn).2.2.2.2,
            (traceRel_attackerKnows_fwd hr hct_kn).2.2.2.2,
            (traceRel_attackerKnows_fwd hr ht_kn).2.2.2.2,
            hrec0, p0, hp0, projTRSignalMsg cfg msg, hp0_tr, ?_, ?_, hspqr, ?_⟩
          · rw [hmsg0]; exact (gamma_projTerm cfg h msg.wire hsub_s.1.1 (by omega)).trans hfaith.1
          · rw [hmsg0]; exact (gamma_projTerm cfg h msg.mac hsub_s.2.1.1 (by omega)).trans hfaith.2.1
          · rw [hinner0]
            exact ⟨(gamma_projTerm cfg h msg.ciphertext hsub_s.2.2.2.1.1 (by omega)).trans hfaith.2.2.2.1,
              (gamma_projTerm cfg h msg.ratchetKey hsub_s.2.2.1.1 (by omega)).trans hfaith.2.2.2.2.1,
              (gamma_projTerm cfg h msg.pqRatchet hsub_s.2.2.2.2.1 (by omega)).trans hfaith.2.2.2.2.2.1,
              hfaith.2.2.2.2.2.2.1, hfaith.2.2.2.2.2.2.2⟩
  | _ => trivial

/-! ## 3. `stepView` Safety, `RunMatches` / `EnvMatches` Projection -/

private theorem mem_newIndices_ge {tr tr' : ExecTrace} {i : Nat} (hi : i ∈ newIndices tr tr') :
    tr.length ≤ i := by
  unfold newIndices at hi
  rw [List.mem_range'] at hi
  omega

private theorem mem_newRandoms_randTerm {tr tr' : ExecTrace} {t : DY.Bytes} {sz : Nat}
    (hm : (t, sz) ∈ newRandoms tr tr') :
    ∃ i, tr.length ≤ i ∧ t = randTerm i sz := by
  unfold newRandoms at hm
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
  cases hat : (tr'.at? i : Option DY.Random.ExecEntryT) with
  | none => rw [hat] at he; cases he
  | some e =>
    rw [hat] at he; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨i, mem_newIndices_ge hi, by rw [← he.1, ← he.2]⟩

/-- Every term inside `stepView s trN wrapped` (for a succeeding step `s`) is `TermSafe` on the
post-step traces, every `.preKeyInner` base key is `SafeTerm`, and every `.rng` entry has layout
`.single` or `.kyberCoin` and terms of the form `randTerm ts n` with `baseTotal ≤ ts`. -/
theorem stepView_terms_safe {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    (wrapped : Bool) (hr : TraceRel cfg trN tr0)
    (hr' : TraceRel cfg (s.next trN) ((projStep cfg s).next tr0))
    (hokN : s.ok trN = true) :
    ∀ v ∈ stepView s trN wrapped,
      (∀ t ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t) ∧
      (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
      (v.kind = .rng →
        (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
        ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) := by
  have hmono : ∀ t, TermSafe cfg trN tr0 t →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t :=
    fun t ht => termSafe_mono cfg (step_le_next s trN) (step_le_next (projStep cfg s) tr0) ht
  have hrec_safe : ∀ hs t, t ∈ received trN hs →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t := by
    intro hs t ht
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
    exact hmono t (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi))
  have hrnd_info : ∀ t, (∃ sz, (t, sz) ∈ newRandoms trN (s.next trN)) →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t ∧
      ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts := by
    rintro t ⟨sz, hm⟩
    obtain ⟨i, hi, rfl⟩ := mem_newRandoms_randTerm hm
    have hge : baseTotal cfg.w.withOpk ≤ i := Nat.le_trans hr.base_le hi
    exact ⟨termSafe_randTerm_ge cfg _ _ hge, i, sz, rfl, hge⟩
  have hpt_safe : ∀ m, receivedPlaintext trN (s.next trN) = some m →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) m := by
    intro m hm
    unfold receivedPlaintext at hm
    obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hm
    cases hev : (s.next trN).getEventAt TREvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi
      cases ev with
      | Received _ _ _ _ m' =>
        injection hi with heq; subst heq
        exact (hr'.trEv_safe i _ hev).2
      | _ => cases hi
  have hbobOpk_safe : ∀ b kh opk, bobOpkPk b kh trN = some opk →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) opk := by
    intro b kh opk hopk
    unfold bobOpkPk at hopk
    cases hkh : kh.opk with
    | none => rw [hkh] at hopk; cases hopk
    | some idx =>
      rw [hkh] at hopk
      simp only [Option.bind_some] at hopk
      cases hgk : ((DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run trN).1 with
      | none => rw [hgk] at hopk; cases hopk
      | some sk =>
        rw [hgk] at hopk; injection hopk with hopk'; subst hopk'
        have hst := (getKey_run_cases b idx .oneTimePrekey trN).2 sk hgk
        rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
          ⟨hw, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
        have h22 := termSafe_randTerm_22 cfg trN tr0 hw
        exact hmono _ (termSafe_dhPk cfg h22.1 h22.2.2.1)
  have hlast_safe : ∀ w, lastSent trN (s.next trN) = some w →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) w := by
    intro w hw
    unfold lastSent at hw
    by_cases hlt : trN.length < (s.next trN).length
    · simp only [hlt, ↓reduceIte] at hw; exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' hw)
    · simp only [hlt, ↓reduceIte] at hw; cases hw
  have hpend_safe : ∀ stateIdx ek ct, pendingPreKey trN stateIdx = some (ek, ct) →
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) ek ∧
      TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) ct := by
    intro stateIdx ek ct hp
    unfold pendingPreKey at hp
    cases hls : trN.getLocalStateAt TRState stateIdx with
    | none => rw [hls] at hp; cases hp
    | some ls =>
      rw [hls] at hp; dsimp only at hp
      by_cases hdec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted trN
          (ls.state.sessionInfo ls.participant) stateIdx = true
      · simp only [hdec, ↓reduceIte] at hp; cases hp
      · simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨ev, hev_mem, hev_some⟩ := List.exists_of_findSome?_eq_some hp
        cases ev with
        | AliceDone _ _ _ _ _ _ _ ek' ct' _ =>
          injection hev_some with hp'; injection hp' with he1 he2; subst ek'; subst ct'
          unfold sessionHandshakeEvents at hev_mem
          obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hev_mem
          cases hc : trN.getEventAt ComposedEvent i with
          | none => rw [hc] at hi; cases hi
          | some cev =>
            rw [hc] at hi
            cases cev with
            | HandshakeSession s' d =>
              by_cases hs : s' = ls.state.sessionInfo ls.participant
              · simp only [hs, ↓reduceIte] at hi
                have hd_ok : d < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ d := by
                  by_cases h1 : d < baseLen cfg.w.withOpk
                  · exact Or.inl h1
                  · by_cases h2 : d < baseTotal cfg.w.withOpk
                    · rcases (hr.pqEv_mid d (Nat.not_lt.mp h1) h2).2 _ hi with
                        ⟨_, _, hc'⟩ | ⟨_, _, hc'⟩ <;> cases hc'
                    · exact Or.inr (Nat.not_lt.mp h2)
                have hs_ev := hr.pqEv_safe d _ hi hd_ok
                exact ⟨hmono _ hs_ev.2.2.2.2.2.1, hmono _ hs_ev.2.2.2.2.2.2.1⟩
              · simp only [hs, ↓reduceIte] at hi; cases hi
        | _ => cases hev_some
  have hsbk_safe : ∀ stateIdx ek, ek ∈ sessionBaseKeys trN stateIdx → SafeTerm cfg ek := by
    intro stateIdx ek hek
    unfold sessionBaseKeys at hek
    cases hls : trN.getLocalStateAt TRState stateIdx with
    | none => rw [hls] at hek; cases hek
    | some ls =>
      rw [hls] at hek
      obtain ⟨ev, hev_mem, hev_some⟩ := List.mem_filterMap.mp hek
      cases ev with
      | BobDone _ _ _ _ _ _ _ ek' _ _ =>
        injection hev_some with heq; subst ek'
        unfold sessionHandshakeEvents at hev_mem
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hev_mem
        cases hc : trN.getEventAt ComposedEvent i with
        | none => rw [hc] at hi; cases hi
        | some cev =>
          rw [hc] at hi
          cases cev with
          | HandshakeSession s' d =>
            by_cases hs : s' = ls.state.sessionInfo ls.participant
            · simp only [hs, ↓reduceIte] at hi
              have hd_ok : d < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ d := by
                by_cases h1 : d < baseLen cfg.w.withOpk
                · exact Or.inl h1
                · by_cases h2 : d < baseTotal cfg.w.withOpk
                  · rcases (hr.pqEv_mid d (Nat.not_lt.mp h1) h2).2 _ hi with
                      ⟨_, _, hc'⟩ | ⟨_, _, hc'⟩ <;> cases hc'
                  · exact Or.inr (Nat.not_lt.mp h2)
              exact (hr.pqEv_safe d _ hi hd_ok).2.2.2.2.2.1.1
            · simp only [hs, ↓reduceIte] at hi; cases hi
      | _ => cases hev_some
  have hexp_safe : ∀ v ∈ exposures trN (s.next trN),
      (∀ t ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t) ∧
      (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
      (v.kind = .rng →
        (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
        ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) := by
    intro v hv
    unfold exposures at hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv1
      unfold pqExposureAt at hj
      cases hev : (s.next trN).getEventAt PQXDHEvent j with
      | none => rw [hev] at hj; cases hj
      | some ev =>
        rw [hev] at hj
        cases ev <;> dsimp only at hj <;> cases hj <;> (
          refine ⟨fun t ht => ?_, fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
          rw [Option.mem_toList] at ht
          exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' ht))
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv2
      unfold trExposureAt at hj
      cases hev : (s.next trN).getEventAt TREvent j with
      | none => rw [hev] at hj; cases hj
      | some ev =>
        rw [hev] at hj
        cases ev <;> dsimp only at hj <;> cases hj <;> (
          refine ⟨fun t ht => ?_, fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
          rw [Option.mem_toList] at ht
          exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' ht))
  have hrngEntry_safe : ∀ {t : DY.Bytes} {anc : Option Nat},
      (∃ sz, (t, sz) ∈ newRandoms trN (s.next trN)) →
      let v : VisEntry := { rngEntry t with anchor := anc }
      (∀ t' ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t') ∧
      (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
      (v.kind = .rng →
        (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
        ∀ t' ∈ v.terms, ∃ ts n, t' = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) := by
    intro t anc hnr
    have hi := hrnd_info t hnr
    refine ⟨fun t' ht' => ?_, fun _ hl => ?_, fun _ => ⟨Or.inl rfl, fun t' ht' => ?_⟩⟩
    · simp only [rngEntry, List.mem_singleton] at ht'; subst t'; exact hi.1
    · dsimp only [rngEntry] at hl; cases hl
    · simp only [rngEntry, List.mem_singleton] at ht'; subst t'; exact hi.2
  have haliceDraws_safe : ∀ done (rs : List DY.Bytes),
      (∀ t ∈ rs, ∃ sz, (t, sz) ∈ newRandoms trN (s.next trN)) →
      ∀ v ∈ aliceDraws done rs,
        (∀ t ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t) ∧
        (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
        (v.kind = .rng →
          (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
          ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) := by
    intro done rs hrs v hv
    cases rs with
    | nil => cases hv
    | cons ek rest =>
      cases rest with
      | nil =>
        simp only [aliceDraws, List.mem_singleton] at hv; subst v
        exact hrngEntry_safe (anc := none) (hrs ek (by simp))
      | cons ent tail =>
        simp only [aliceDraws, List.mem_append, List.mem_cons] at hv
        rcases hv with (rfl | hv) | hv
        · exact hrngEntry_safe (anc := none) (hrs ek (by simp))
        · unfold kyberCoinEntries at hv
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
          have hi := hrnd_info ent (hrs ent (by simp))
          refine ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hi.1),
            fun _ hl => (by cases hl),
            fun _ => ⟨Or.inr ⟨j, rfl⟩, fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hi.2)⟩⟩
        · obtain ⟨dhs, hdhs, rfl⟩ := List.mem_map.mp hv
          exact hrngEntry_safe (anc := done) (hrs dhs (by right; right; exact List.mem_of_mem_take hdhs))
  intro v hv
  simp only [stepView, hokN, ↓reduceIte, List.mem_append] at hv
  rcases hv with hv | hv
  · cases s with
    | aliceStart a b idI regB bh =>
      simp only [aliceVis, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨fun t ht => hrec_safe _ t ht, fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
      · exact haliceDraws_safe _ _ (fun t ht => by
          obtain ⟨⟨t', sz⟩, hm, rfl⟩ := List.mem_map.mp ht; exact ⟨sz, hm⟩) v hv
    | bobStart b a kh regA mh pqI sI =>
      simp only [bobVis, List.cons_append, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hv | hv
      · refine ⟨fun t ht => ?_, fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
        rcases List.mem_append.mp ht with ht | ht
        · exact hrec_safe _ t ht
        · rw [Option.mem_toList] at ht; exact hbobOpk_safe b kh t ht
      · obtain ⟨⟨t, sz⟩, hm, rfl⟩ := List.mem_map.mp hv
        exact hrngEntry_safe (anc := none) ⟨sz, hm⟩
      · cases hpt : receivedPlaintext trN ((Step.bobStart b a kh regA mh pqI sI).next trN) with
        | none => rw [hpt] at hv; cases hv
        | some m =>
          rw [hpt] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
          subst v
          exact ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hpt_safe m hpt),
            fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
    | messageEncrypt me stateIdx coinsLen pqIdx =>
      rcases List.mem_append.mp hv with hv | hv
      · cases hnr : newRandoms trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) with
        | nil => rw [hnr] at hv; cases hv
        | cons r0 rest =>
          rw [hnr] at hv; cases r0 with | mk m sz =>
          simp only [encDraws, List.mem_cons] at hv
          rcases hv with rfl | hv
          · have hi := hrnd_info m ⟨sz, by rw [hnr]; simp⟩
            exact ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hi.1),
              fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
          · obtain ⟨⟨t, sz'⟩, hm, rfl⟩ := List.mem_map.mp hv
            have hm' : (t, sz') ∈ newRandoms trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) := by
              rw [hnr]; right; exact (List.mem_filter.mp hm).1
            exact hrngEntry_safe (anc := none) ⟨sz', hm'⟩
      · unfold encSendEntry at hv
        cases hls : lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) with
        | none => rw [hls] at hv; cases hv
        | some w =>
          rw [hls] at hv
          cases wrapped with
          | false =>
            cases hp : pendingPreKey trN stateIdx with
            | none =>
              simp only [hp, List.mem_singleton] at hv; subst v
              exact ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hlast_safe w hls),
                fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
            | some p => rw [hp] at hv; cases hv
          | true =>
            cases hp : pendingPreKey trN stateIdx with
            | none => rw [hp] at hv; cases hv
            | some p =>
              cases p with | mk ek ct =>
              simp only [hp, List.mem_singleton] at hv; subst v
              have ⟨hek, hct⟩ := hpend_safe stateIdx ek ct hp
              exact ⟨fun t ht => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                  rcases ht with ht | ht | ht
                  · subst t; exact hek
                  · subst t; exact hct
                  · subst t; exact hlast_safe w hls,
                fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
    | messageEncryptAbort me stateIdx =>
      rw [messageEncryptAbort_ok_false] at hokN; cases hokN
    | messageDecrypt me stateIdx msgIdx pqIdx sI' =>
      simp only [decVis, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · cases hget : trN.getMessageSentAt msgIdx with
        | none => rw [hget] at hv; cases hv
        | some b =>
          rw [hget] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
          subst v
          refine ⟨fun t ht => by
              simp only [List.mem_singleton] at ht; subst t
              exact hmono b (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hget)),
            fun eks hl ek hek => ?_, fun hk => (by cases hk)⟩
          cases wrapped <;> simp at hl
          subst hl; exact hsbk_safe stateIdx ek hek
      · obtain ⟨⟨t, sz⟩, hm, rfl⟩ := List.mem_map.mp hv
        exact hrngEntry_safe (anc := none) ⟨sz, hm⟩
      · cases hpt : receivedPlaintext trN ((Step.messageDecrypt me stateIdx msgIdx pqIdx sI').next trN) with
        | none => rw [hpt] at hv; cases hv
        | some m =>
          rw [hpt] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
          subst v
          exact ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hpt_safe m hpt),
            fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
    | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx sI' =>
      simp only [decVis, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · cases hget : trN.getMessageSentAt msgIdx with
        | none => rw [hget] at hv; cases hv
        | some b =>
          rw [hget] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
          subst v
          refine ⟨fun t ht => by
              simp only [List.mem_singleton] at ht; subst t
              exact hmono b (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hget)),
            fun eks hl ek hek => ?_, fun hk => (by cases hk)⟩
          cases wrapped <;> simp at hl
          subst hl; exact hsbk_safe stateIdx ek hek
      · obtain ⟨⟨t, sz⟩, hm, rfl⟩ := List.mem_map.mp hv
        exact hrngEntry_safe (anc := none) ⟨sz, hm⟩
      · cases hpt : receivedPlaintext trN ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx sI').next trN) with
        | none => rw [hpt] at hv; cases hv
        | some m =>
          rw [hpt] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv
          subst v
          exact ⟨fun t ht => (by simp only [List.mem_singleton] at ht; subst t; exact hpt_safe m hpt),
            fun _ hl => (by cases hl), fun hk => (by cases hk)⟩
    | _ => cases hv
  · exact hexp_safe v hv

/-- Any exposure emitted by `.exposeKey`, `.exposeSpqr`, or `.exposeSkipped` has `.leakRecord`
layout (these steps only append `TREvent` and `NetE`, never `PQXDHEvent`). -/
private theorem expose_layout_leakRecord {trN : ExecTrace} {s : Step} {v : VisEntry}
    (hs : (∃ me idx kc, s = .exposeKey me idx kc) ∨
          (∃ me idx, s = .exposeSpqr me idx) ∨
          (∃ idx, s = .exposeSkipped idx))
    (hvis : stepView s trN false = [v]) :
    v.layout = .leakRecord := by
  have hpq_none : ∀ j ∈ newIndices trN (s.next trN), pqExposureAt (s.next trN) j = none := by
    intro j hj
    have hj_ge := mem_newIndices_ge hj
    have hno_pq : (s.next trN).getEventAt PQXDHEvent j = none := by
      have hpair : ∀ (ev : TREvent) (val : DY.Bytes),
          (((trN.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).append (NetE val)).getEventAt
            PQXDHEvent j) = none := by
        intro ev val
        have htr1 : (trN.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)).length = trN.length + 1 := by
          simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        by_cases h1 : j = trN.length
        · subst h1
          rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE val) (by rw [htr1]; omega),
            Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj trN _ rfl none rfl]
        · by_cases h2 : j = trN.length + 1
          · subst h2
            rw [DY.Trace.getEventAt_eq_1, ← htr1,
              Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ (NetE val) rfl none rfl]
          · have hnot : ¬ (j ≤ trN.length + 1) := by omega
            rw [DY.Trace.getEventAt_eq_1]
            simp [DY.Trace.at?, hnot]
      have hok := expose_ok_of_stepView_cons hs hvis
      rcases hs with ⟨me, idx, kc, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨idx, rfl⟩
      · have hok' : ((DY.Libsignal.TripleRatchet.exposeKey me idx kc).run trN).1.isSome = true := by
          unfold Step.ok Step.toInput at hok
          rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, kc) trN] at hok
        obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
        unfold Step.next Step.toInput
        rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, kc) trN]
        dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, DY.Libsignal.TripleRatchet.exposeKey] at hrun ⊢
        obtain ⟨st, h1, h2, htr1⟩ := run_bind_some_fp hrun
        have hg := getLocalState_tr_eq TRState me idx trN
        rw [htr1, hg]; rw [hg] at h2
        cases kc with
        | rk => rw [(logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
        | dhs => rw [(logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
        | cks => rw [(logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
        | ckr pk =>
          dsimp only at h2 ⊢
          cases hf : DY.Libsignal.TripleRatchet.findRecvChain st.recv pk with
          | none => rw [hf] at h2; dsimp only at h2; rw [DY.Traceful.run_failure] at h2; cases h2
          | some c => dsimp only; rw [(logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
      · have hok' : ((DY.Libsignal.TripleRatchet.exposeSpqr me idx).run trN).1.isSome = true := by
          unfold Step.ok Step.toInput at hok
          rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) trN] at hok
        obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
        unfold Step.next Step.toInput
        rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) trN]
        dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, DY.Libsignal.TripleRatchet.exposeSpqr] at hrun ⊢
        obtain ⟨st, h1, _, htr1⟩ := run_bind_some_fp hrun
        have hg := getLocalState_tr_eq TRState me idx trN
        rw [htr1, hg, (logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
      · have hok' : ((DY.Libsignal.TripleRatchet.exposeSkipped idx).run trN).1.isSome = true := by
          unfold Step.ok Step.toInput at hok
          rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx trN] at hok
        obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp hok'
        unfold Step.next Step.toInput
        rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx trN]
        dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, DY.Libsignal.TripleRatchet.exposeSkipped] at hrun ⊢
        obtain ⟨e, _, h2, htr1⟩ := run_bind_some_fp hrun
        have hg : ((DY.getEntry idx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run trN).2.val = trN := by
          simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
        rw [htr1, hg]; rw [hg] at h2
        cases hev : e.ev with
        | SkippedKeyStored s pk n seed rIdx srcIdx =>
          rw [hev] at h2; dsimp only at h2 ⊢
          obtain ⟨_, h3, _, htr2⟩ := run_bind_some_fp h2
          have hgt := (guardTrace_run_eq
            (fun tr => !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr s seed n rIdx) trN).2
          rw [htr2, hgt, (logEvent_sendMessage_run _ _ trN).2]; exact hpair _ _
        | _ => rw [hev] at h2; dsimp only at h2; rw [DY.Traceful.run_failure] at h2; cases h2
    unfold pqExposureAt; rw [hno_pq]
  have hv_mem : v ∈ exposures trN (s.next trN) := by
    have hown : stepView s trN false = exposures trN (s.next trN) := by
      rcases hs with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [stepView]
    rw [← hown, hvis]; simp
  unfold exposures at hv_mem
  rcases List.mem_append.mp hv_mem with hv1 | hv2
  · obtain ⟨j, hj, hsome⟩ := List.mem_filterMap.mp hv1
    rw [hpq_none j hj] at hsome; cases hsome
  · obtain ⟨j, _, hsome⟩ := List.mem_filterMap.mp hv2
    unfold trExposureAt at hsome
    cases hev : (s.next trN).getEventAt TREvent j with
    | none => rw [hev] at hsome; cases hsome
    | some ev =>
      rw [hev] at hsome
      cases ev <;> (try cases hsome) <;> rfl

/-- Projects a single `RunMatchesKeygen` step (together with `StepsWF` and `TraceRel`) onto legacy
`RunMatches`, also returning the `.send` `parseTrSignalMsg` witness needed for `GhostWF`. -/
theorem runMatches_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hr : TraceRel cfg trN tr0)
    (hpre : s.PreCond trN) (hloc : s.LocalOk trN)
    (hd_next : TraceDepthLe cfg.M (s.next trN))
    (hvis_dep : ∀ v ∈ vis, (∀ t ∈ v.terms, termDepth t ≤ cfg.M) ∧
      ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ cfg.M)
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN s evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    (projStep cfg s).PreCond tr0 ∧
    (projStep cfg s).LocalOk tr0 ∧
    (projStep cfg s).ok tr0 = true ∧
    TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
    RunMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projStep cfg s) ev0 (vis.map (projVisEntry cfg)) ids0 ∧
    (∀ v ∈ vis, v.kind = .rng →
      ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) ∧
    (∀ v ∈ vis, v.kind = .send →
      (v.layout = .preKeySend →
        ∀ ek ct msg, v.terms = [ek, ct, msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧
            parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
            SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M) ∧
      (v.layout = .whisper →
        ∀ msg, v.terms = [msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧
            parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
            SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M)) := by
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (step_le_next s trN) hd_next
  obtain ⟨hcls, hpty, hfits, hpeer, hok, hexit, hvis, inp, drs, outs, hv_eq,
    hbme_inp, hdraws, houts, hrf, hpf⟩ := hRun
  have hcomp_hdr : evKg.party = ev0.party ∧ evKg.cmd = ev0.cmd ∧ evKg.coins = ev0.coins := by
    have hc := hcompat
    unfold checkRunEventCompat at hc
    simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2⟩
  -- Step-level simulation and auxiliary witnesses by case analysis on `s` (only party steps possible)
  have hstep_sim :
      (projStep cfg s).PreCond tr0 ∧
      (projStep cfg s).LocalOk tr0 ∧
      (projStep cfg s).ok tr0 = true ∧
      TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
      stepView (projStep cfg s) tr0 (runWrappedKg evKg) = vis.map (projVisEntry cfg) ∧
      (match s with
       | .aliceStart .. => inp.layout = .bundle
       | .bobStart .. => inp.layout = .preKeyRecv ∧ (∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4)
       | .messageEncrypt .. => inp.layout = .single
       | .messageDecrypt _ sI .. | .messageDecryptSkipped _ sI .. =>
           inp.layout = if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN sI) else .whisper
       | _ => False) ∧
      (∀ t ∈ inp.terms, inp.layout ≠ .single → TermSafe cfg trN tr0 t) ∧
      (match inp.layout, inp.terms with
       | .whisper, [t] => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | .preKeyInner _, [t] => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | .preKeyRecv, _ :: _ :: t :: _ => ∃ msg, parseTrSignalMsg t = some msg ∧
           parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
           ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | _, _ => True) ∧
      (∀ v ∈ vis, v.kind = .send →
        (v.layout = .preKeySend →
          ∀ ek ct msg, v.terms = [ek, ct, msg] →
            ∃ pm, parseTrSignalMsg msg = some pm ∧
              parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
              SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M) ∧
        (v.layout = .whisper →
          ∀ msg, v.terms = [msg] →
            ∃ pm, parseTrSignalMsg msg = some pm ∧
              parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
              SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M)) ∧
      (∀ v ∈ outs, v.kind = .send → v.layout = .preKeySend ∨ v.layout = .whisper) ∧
      (∀ v ∈ outs, v.kind = .accept → v.layout = .single) := by
    have hRun_full : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
        cfg.gN trN s evKg vis idsKg bobBk :=
      ⟨hcls, hpty, hfits, hpeer, hok, hexit, hvis, inp, drs, outs, hv_eq,
        hbme_inp, hdraws, houts, hrf, hpf⟩
    have hexp_kind : ∀ (trA trB : ExecTrace) (v : VisEntry), v ∈ exposures trA trB → v.kind = .leak := by
      intro trA trB v hv
      unfold exposures at hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv1
        unfold pqExposureAt at hj
        cases hge : trB.getEventAt PQXDHEvent j with
        | none => rw [hge] at hj; cases hj
        | some ev => rw [hge] at hj; cases ev <;> (dsimp only at hj; cases hj; try rfl)
      · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv2
        unfold trExposureAt at hj
        cases hge : trB.getEventAt TREvent j with
        | none => rw [hge] at hj; cases hj
        | some ev => rw [hge] at hj; cases ev <;> (dsimp only at hj; cases hj; try rfl)
    have houts_mem' : ∀ v ∈ outs, v ∈ stepView s trN (runWrappedKg evKg) :=
      fun v hv => by rw [← hvis, hv_eq]; right; exact List.mem_append_right _ hv
    cases s with
    | aliceStart a b idI regB bh =>
      have hnotOt := aliceStart_not_ot_of_compat h hr hRun_full hcompat
      obtain ⟨hpre0, hloc0, hok0, hr', hal⟩ := sim_aliceStart hr h.hNe hpeer hok hnotOt hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ heq => by injection heq with _ _ _ _ hbh; subst hbh; exact hal)
        (fun _ _ _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ hc => by cases hc)
      rw [← hvis] at hsv
      have hinp_eq : inp = ⟨.recv, received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
          .bundle, none⟩ := by
        rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, aliceVis, List.cons_append] at hvis
        injection hvis
      have hnot_sa : ∀ v' ∈ stepView (.aliceStart a b idI regB bh) trN (runWrappedKg evKg),
          v'.kind ≠ .send ∧ v'.kind ≠ .accept := by
        intro v' hv'
        simp only [stepView, hok, ↓reduceIte, aliceVis, List.mem_append, List.mem_cons] at hv'
        rcases hv' with (rfl | hv') | hv'
        · exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
        · cases hnr : (newRandoms trN _).map (·.1) with
          | nil => rw [hnr] at hv'; cases hv'
          | cons ek rest =>
            cases rest with
            | nil => rw [hnr] at hv'; simp [aliceDraws, rngEntry] at hv'; subst v'; exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
            | cons ent tail =>
              rw [hnr] at hv'; simp only [aliceDraws, List.mem_append, List.mem_cons] at hv'
              rcases hv' with (rfl | hv') | hv'
              · exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
              · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
        · have hk := hexp_kind _ _ v' hv'; rw [hk]; exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, by rw [hinp_eq], ?_, by rw [hinp_eq]; trivial,
        fun v hv hks => absurd hks (hnot_sa v (hvis ▸ hv)).1,
        fun v hv hks => absurd hks (hnot_sa v (houts_mem' v hv)).1,
        fun v hv hka => absurd hka (hnot_sa v (houts_mem' v hv)).2⟩
      intro t ht _
      rw [hinp_eq] at ht; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
      exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi)
    | bobStart b a kh regA mh pqI sI =>
      have hlr_st := bobStart_lr_of_compat hB hRun_full hcompat
      have hinp_eq : inp = ⟨.recv, received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList,
          .preKeyRecv, none⟩ := by
        rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, bobVis, List.cons_append] at hvis
        injection hvis
      have hp_ex : ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4 := by
        have hb := hbme_inp; rw [hinp_eq] at hb
        unfold BytesMatchEntryKeygen at hb
        rcases hterms : received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList with
          _ | ⟨ek, r1⟩
        · rw [hterms] at hb; cases hb.2
        · rcases r1 with _ | ⟨ct, r2⟩
          · rw [hterms] at hb; cases hb.2
          · rcases r2 with _ | ⟨msg, r3⟩
            · rw [hterms] at hb; cases hb.2
            · rcases r3 with _ | ⟨opk, r4⟩
              · rw [hterms] at hb; obtain ⟨⟨p, hp, _, _, _, hv4, _⟩, _⟩ := hb.2; exact ⟨p, hp, hv4⟩
              · rcases r4 with _ | ⟨_, _⟩
                · rw [hterms] at hb; obtain ⟨⟨p, hp, _, _, _, hv4, _⟩, _⟩ := hb.2; exact ⟨p, hp, hv4⟩
                · rw [hterms] at hb; cases hb.2
      have hb_eq : b = cfg.ks.bob := by
        have hce : ∃ peer, evKg.cmd = .recv peer := by
          cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
          exact ⟨_, rfl⟩
        obtain ⟨peer, hcmd⟩ := hce
        have hparty : b = evKg.party := Option.some.inj hpty
        obtain ⟨p, hp, hv4⟩ := hp_ex
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
        by_cases heq : evKg.input = ev0.input
        · have hp0' : parsePreKeyWire ev0.input = some p := by rwa [← heq]
          simp only [heq, ↓reduceIte, hp0', Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at hcompat
          rcases hcompat.2.2 with (hnot0 | hnv4) | hrest
          · obtain ⟨out, hex⟩ := hexit; rw [hex] at hnot0; exact absurd rfl hnot0
          · exact absurd hv4 hnv4
          · rw [hparty, hrest.1.1.1.1.1, hB]
        · simp only [heq, ↓reduceIte, hp] at hcompat
          cases hp0 : parsePreKeyWire ev0.input with
          | none => rw [hp0] at hcompat; cases hcompat.2.2
          | some p0 =>
            rw [hp0] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
            rw [hparty, hcompat.2.2.1.1.1.1.1.1.1.1.1.1.1, hB]
      have hpqLr : ((DY.Libsignal.PQXDH.getKey cfg.ks.bob kh.pqspk .pqPrekey).run trN).1 =
          some (randTerm 16 64) := by
        rw [← hb_eq]
        unfold DY.Libsignal.PQXDH.getKey
        rw [DY.Traceful.run_bind, DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind]
        have hgs := getGlobalState_run_eq (DY.PersistentLocalState.LocalState PQXDHState) kh.pqspk trN
        have hgs1 : ((DY.PersistentGlobalState.getGlobalState kh.pqspk :
            Traceful (DY.PersistentLocalState.LocalState PQXDHState)).run trN).1 =
            some ⟨b, { kind := .pqPrekey, sk := randTerm 16 64 }⟩ := by
          rw [hgs.1]; exact hlr_st
        cases h1 : (DY.PersistentGlobalState.getGlobalState kh.pqspk :
            Traceful (DY.PersistentLocalState.LocalState PQXDHState)).run trN with
        | mk o tr1 =>
          rw [h1] at hgs1; dsimp only at hgs1; subst o
          simp [_root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure]
      obtain ⟨hpre0, hloc0, hok0, hr', hbob, rawMsg, msg, hmsg_net, hp_msg, hp0_msg, hmac_msg⟩ :=
        sim_bobStart (by omega) hr h.hNe hb_eq hpqLr hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ _ heq => by injection heq with _ _ _ _ hmh _ _; subst hmh; exact hbob)
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ hc => by cases hc)
      rw [← hvis] at hsv
      have hrec_eq : ∃ ek ct, received trN [mh.ek, mh.ct, mh.msg] = [ek, ct, rawMsg] := by
        obtain ⟨ek, hek⟩ := Option.isSome_iff_exists.mp (hbob mh.ek (by simp))
        obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp (hbob mh.ct (by simp))
        exact ⟨ek, ct, by simp [received, hek, hct, hmsg_net]⟩
      obtain ⟨ek, ct, hrec3⟩ := hrec_eq
      have hbob_kinds : ∀ v' ∈ stepView (.bobStart b a kh regA mh pqI sI) trN (runWrappedKg evKg),
          v'.kind ≠ .send ∧ (v'.kind = .accept → v'.layout = .single) := by
        intro v' hv'
        simp only [stepView, hok, ↓reduceIte, bobVis, List.cons_append, List.mem_append,
          List.mem_cons] at hv'
        rcases hv' with rfl | ((hv' | hv') | hv')
        · exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · cases hpt : receivedPlaintext trN _ with
          | none => rw [hpt] at hv'; cases hv'
          | some m => rw [hpt] at hv'; simp at hv'; subst v'; exact ⟨fun hc => (by cases hc), fun _ => rfl⟩
        · have hk := hexp_kind _ _ v' hv'; rw [hk]; exact ⟨fun hc => (by cases hc), fun hk' => (by cases hk')⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, ⟨by rw [hinp_eq], hp_ex⟩, ?_,
        by rw [hinp_eq, hrec3]; exact ⟨msg, hp_msg, hp0_msg, hmac_msg⟩,
        fun v hv hks => absurd hks (hbob_kinds v (hvis ▸ hv)).1,
        fun v hv hks => absurd hks (hbob_kinds v (houts_mem' v hv)).1,
        fun v hv hka => (hbob_kinds v (houts_mem' v hv)).2 hka⟩
      intro t ht _
      rw [hinp_eq] at ht; rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
        exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi)
      · rw [Option.mem_toList] at ht
        unfold bobOpkPk at ht
        cases hkh : kh.opk with
        | none => rw [hkh] at ht; cases ht
        | some idx =>
          rw [hkh] at ht; simp only [Option.bind_some] at ht
          cases hgk : ((DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run trN).1 with
          | none => rw [hgk] at ht; cases ht
          | some sk =>
            rw [hgk] at ht; injection ht with ht'; subst ht'
            have hst := (getKey_run_cases b idx .oneTimePrekey trN).2 sk hgk
            rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
              ⟨hw, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
            have h22 := termSafe_randTerm_22 cfg trN tr0 hw
            exact termSafe_dhPk cfg h22.1 h22.2.2.1
    | messageEncrypt me stateIdx coinsLen pqIdx =>
      obtain ⟨hpre0, hloc0, hok0, hr', wire, mac, pm, hlast, hpm, hpm0, hpmw, hsw, hdw⟩ :=
        sim_messageEncrypt hr hpre hloc hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ hc => by cases hc)
      rw [← hvis] at hsv
      have hinp_lay : inp.layout = .single := by
        rw [hv_eq] at hvis
        simp only [stepView, hok, ↓reduceIte] at hvis
        cases hnr : newRandoms trN _ with
        | nil =>
          have hkpt : inp.kind = .pt := by
            have := hbme_inp.1
            cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
            unfold inputKindKg at this; rw [hcmd] at this; exact this.symm
          rw [hnr] at hvis; simp only [encDraws, List.nil_append] at hvis
          have hmem : inp ∈ encSendEntry trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
              stateIdx (runWrappedKg evKg) ++
              exposures trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) := by
            rw [← hvis]; simp
          rcases List.mem_append.mp hmem with h1 | h2
          · unfold encSendEntry at h1; rw [hlast] at h1
            cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;>
              simp only [hw, hp] at h1
            · simp only [List.mem_singleton] at h1; subst inp; cases hkpt
            · cases h1
            · cases h1
            · simp only [List.mem_singleton] at h1; subst inp; cases hkpt
          · have hk := hexp_kind _ _ inp h2; rw [hk] at hkpt; cases hkpt
        | cons r0 rest =>
          rw [hnr] at hvis; cases r0; simp only [encDraws, List.cons_append] at hvis
          injection hvis with hi _; rw [hi]
      have hv_send_shape : ∀ v ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) trN (runWrappedKg evKg),
          (v.kind = .send → v ∈ encSendEntry trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
            stateIdx (runWrappedKg evKg)) ∧ v.kind ≠ .accept := by
        intro v hv
        simp only [stepView, hok, ↓reduceIte, List.mem_append] at hv
        rcases hv with (h1 | h2) | h3
        · cases hnr : newRandoms trN _ with
          | nil => rw [hnr] at h1; cases h1
          | cons r0 rest =>
            rw [hnr] at h1; cases r0; simp only [encDraws, List.mem_cons] at h1
            rcases h1 with rfl | h1
            · exact ⟨fun hk => (by cases hk), fun hc => (by cases hc)⟩
            · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h1; exact ⟨fun hk => (by cases hk), fun hc => (by cases hc)⟩
        · refine ⟨fun _ => h2, ?_⟩
          unfold encSendEntry at h2; rw [hlast] at h2
          cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;>
            simp only [hw, hp] at h2
          · simp only [List.mem_singleton] at h2; subst v; exact fun hc => (by cases hc)
          · cases h2
          · cases h2
          · simp only [List.mem_singleton] at h2; subst v; exact fun hc => (by cases hc)
        · have hk := hexp_kind _ _ v h3; rw [hk]; exact ⟨fun h' => (by cases h'), fun hc => (by cases hc)⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, hinp_lay, fun _ _ hne => absurd hinp_lay hne,
        by rw [hinp_lay]; trivial, ?_, ?_, fun v hv hka => absurd hka (hv_send_shape v (houts_mem' v hv)).2⟩
      · intro v hv hks
        have hv_enc := (hv_send_shape v (hvis ▸ hv)).1 hks
        unfold encSendEntry at hv_enc; rw [hlast] at hv_enc
        cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hw, hp] at hv_enc
        · simp only [List.mem_singleton] at hv_enc; subst v
          refine ⟨fun hl => (by cases hl), fun _ msg hmsg => ?_⟩
          injection hmsg with hm; subst msg
          exact ⟨pm, hpm, hpm0, by rw [hpmw]; exact hsw, by rw [hpmw]; exact hdw⟩
        · cases hv_enc
        · cases hv_enc
        · simp only [List.mem_singleton] at hv_enc; subst v
          refine ⟨fun _ ek ct msg hts => ?_, fun hl => (by cases hl)⟩
          injection hts with _ hts1; injection hts1 with _ hts2; injection hts2 with hm; subst msg
          exact ⟨pm, hpm, hpm0, by rw [hpmw]; exact hsw, by rw [hpmw]; exact hdw⟩
      · intro v hv hks
        have hv_enc := (hv_send_shape v (houts_mem' v hv)).1 hks
        unfold encSendEntry at hv_enc; rw [hlast] at hv_enc
        cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hw, hp] at hv_enc
        · simp only [List.mem_singleton] at hv_enc; subst v; exact Or.inr rfl
        · cases hv_enc
        · cases hv_enc
        · simp only [List.mem_singleton] at hv_enc; subst v; exact Or.inl rfl
    | messageEncryptAbort me stateIdx =>
      rw [messageEncryptAbort_ok_false] at hok; cases hok
    | messageDecrypt me stateIdx msgIdx pqIdx sI' =>
      obtain ⟨hpre0, hloc0, hok0, hr', hmsg_some, rawMsg, msg, hmsg_net, hp_msg, hp0_msg, hmac_msg⟩ :=
        sim_messageDecrypt (by omega) hr hpre hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ heq => by injection heq with _ _ hmI _ _; subst hmI; exact hmsg_some)
        (fun _ _ _ _ _ _ hc => by cases hc)
      rw [← hvis] at hsv
      have hinp_eq : inp = ⟨.recv, [rawMsg],
          if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN stateIdx) else .whisper, none⟩ := by
        rw [hv_eq] at hvis
        simp only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append] at hvis
        injection hvis
      have hdec_kinds : ∀ v' ∈ stepView (.messageDecrypt me stateIdx msgIdx pqIdx sI') trN (runWrappedKg evKg),
          v'.kind ≠ .send ∧ (v'.kind = .accept → v'.layout = .single) := by
        intro v' hv'
        simp only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_append, List.mem_cons] at hv'
        rcases hv' with rfl | ((hv' | hv') | hv')
        · exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · cases hpt : receivedPlaintext trN _ with
          | none => rw [hpt] at hv'; cases hv'
          | some m => rw [hpt] at hv'; simp at hv'; subst v'; exact ⟨fun hc => (by cases hc), fun _ => rfl⟩
        · have hk := hexp_kind _ _ v' hv'; rw [hk]; exact ⟨fun hc => (by cases hc), fun hk' => (by cases hk')⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, by rw [hinp_eq],
        fun t ht _ => by rw [hinp_eq] at ht; simp at ht; subst t; exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hmsg_net),
        by rw [hinp_eq]; cases runWrappedKg evKg <;> exact ⟨msg, hp_msg, hp0_msg, hmac_msg⟩,
        fun v hv hks => absurd hks (hdec_kinds v (hvis ▸ hv)).1,
        fun v hv hks => absurd hks (hdec_kinds v (houts_mem' v hv)).1,
        fun v hv hka => (hdec_kinds v (houts_mem' v hv)).2 hka⟩
    | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx sI' =>
      obtain ⟨hpre0, hloc0, hok0, hr', hmsg_some, rawMsg, msg, hmsg_net, hp_msg, hp0_msg, hmac_msg⟩ :=
        sim_messageDecryptSkipped hr hpre hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ hc => by cases hc)
        (fun _ _ _ _ _ _ heq => by injection heq with _ _ hmI _ _ _; subst hmI; exact hmsg_some)
      rw [← hvis] at hsv
      have hinp_eq : inp = ⟨.recv, [rawMsg],
          if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN stateIdx) else .whisper, none⟩ := by
        rw [hv_eq] at hvis
        simp only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append] at hvis
        injection hvis
      have hdec_kinds : ∀ v' ∈ stepView (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx sI') trN
          (runWrappedKg evKg), v'.kind ≠ .send ∧ (v'.kind = .accept → v'.layout = .single) := by
        intro v' hv'
        simp only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_append, List.mem_cons] at hv'
        rcases hv' with rfl | ((hv' | hv') | hv')
        · exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨fun hc => (by cases hc), fun hk => (by cases hk)⟩
        · cases hpt : receivedPlaintext trN _ with
          | none => rw [hpt] at hv'; cases hv'
          | some m => rw [hpt] at hv'; simp at hv'; subst v'; exact ⟨fun hc => (by cases hc), fun _ => rfl⟩
        · have hk := hexp_kind _ _ v' hv'; rw [hk]; exact ⟨fun hc => (by cases hc), fun hk' => (by cases hk')⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, by rw [hinp_eq],
        fun t ht _ => by rw [hinp_eq] at ht; simp at ht; subst t; exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hmsg_net),
        by rw [hinp_eq]; cases runWrappedKg evKg <;> exact ⟨msg, hp_msg, hp0_msg, hmac_msg⟩,
        fun v hv hks => absurd hks (hdec_kinds v (hvis ▸ hv)).1,
        fun v hv hks => absurd hks (hdec_kinds v (houts_mem' v hv)).1,
        fun v hv hka => (hdec_kinds v (houts_mem' v hv)).2 hka⟩
    | _ => cases hcls
  obtain ⟨hpre0, hloc0, hok0, hr', hsv_kg, hinp_shape, hinp_safe_pre, hmac_inp,
    hsend_wit, houts_send_lay, houts_acc_lay⟩ := hstep_sim
  have hsafe_all := stepView_terms_safe (runWrappedKg evKg) hr hr' hok
  have hsafe_vis : ∀ v ∈ vis,
      (∀ t ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t) ∧
      (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
      (v.kind = .rng →
        (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
        ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) :=
    fun v hv => hsafe_all v (hvis ▸ hv)
  have hexit0 : ∃ out0, ev0.exit = some (0, out0) := by
    obtain ⟨outKg, hexKg⟩ := hexit
    cases hcmd : evKg.cmd with
    | keygen _ _ => unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp at hcompat
    | init _ _ =>
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      exact ⟨outKg, hcompat.2.1.1.1.1.1.1.1.1.symm.trans hexKg⟩
    | recv _ =>
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      exact ⟨outKg, hcompat.2.1.1.symm.trans hexKg⟩
    | send _ =>
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      rw [hexKg] at hcompat
      cases hex0 : ev0.exit with
      | none => rw [hex0] at hcompat; cases hcompat.2.2
      | some p =>
        cases p with | mk c out0 =>
        cases c with
        | zero => exact ⟨out0, rfl⟩
        | succ _ => rw [hex0] at hcompat; simp at hcompat
  have hsv0 : stepView (projStep cfg s) tr0 (runWrapped ev0) = vis.map (projVisEntry cfg) := by
    rw [← hsv_kg]
    cases s with
    | aliceStart _ _ _ _ _ => simp [projStep, stepView]
    | bobStart _ _ _ _ _ _ _ => simp [projStep, stepView]
    | messageEncrypt _ _ _ _ =>
      have hwrap : runWrapped ev0 = runWrappedKg evKg := by
        cases hcmd : evKg.cmd with
        | send peer =>
          have hcmd0 : ev0.cmd = .send peer := hcomp_hdr.2.1.symm.trans hcmd
          obtain ⟨outKg, hexKg⟩ := hexit
          obtain ⟨out0, hex0⟩ := hexit0
          unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
          simp only [hexKg, hex0, Bool.and_eq_true, beq_iff_eq] at hcompat
          unfold runWrapped runWrappedKg
          rw [hcmd, hcmd0, hexKg, hex0]
          by_cases htag : outKg.head? = some wirePrekeyTag
          · simp only [htag, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat ⊢
            rw [hcompat.2.2.1]
          · simp only [htag, beq_iff_eq, ↓reduceIte] at hcompat ⊢
            rw [← hcompat.2.2]
        | _ => rw [hcmd] at hfits; cases hfits
      rw [hwrap]
    | messageDecrypt _ _ _ _ _ =>
      have hwrap : runWrapped ev0 = runWrappedKg evKg := by
        cases hcmd : evKg.cmd with
        | recv _ =>
          unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
          exact hcompat.2.1.2.symm
        | _ => rw [hcmd] at hfits; cases hfits
      rw [hwrap]
    | messageDecryptSkipped _ _ _ _ _ _ =>
      have hwrap : runWrapped ev0 = runWrappedKg evKg := by
        cases hcmd : evKg.cmd with
        | recv _ =>
          unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
          exact hcompat.2.1.2.symm
        | _ => rw [hcmd] at hfits; cases hfits
      rw [hwrap]
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hinp_mem : inp ∈ vis := by rw [hv_eq]; simp
  have hdrs_mem : ∀ d ∈ drs, d ∈ vis := fun d hd => by rw [hv_eq]; right; exact List.mem_append_left _ hd
  have houts_mem : ∀ o ∈ outs, o ∈ vis := fun o ho => by rw [hv_eq]; right; exact List.mem_append_right _ ho
  have hrec_cmd : (inp.layout = .whisper ∨ (∃ eks, inp.layout = .preKeyInner eks) ∨
      inp.layout = .preKeyRecv) → ∃ peer, evKg.cmd = .recv peer := by
    intro hlo
    cases s with
    | bobStart _ _ _ _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits); exact ⟨_, rfl⟩
    | messageDecrypt _ _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits); exact ⟨_, rfl⟩
    | messageDecryptSkipped _ _ _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits); exact ⟨_, rfl⟩
    | aliceStart _ _ _ _ _ =>
      rw [hinp_shape] at hlo; rcases hlo with hc | ⟨_, hc⟩ | hc <;> cases hc
    | messageEncrypt _ _ _ _ =>
      rw [hinp_shape] at hlo; rcases hlo with hc | ⟨_, hc⟩ | hc <;> cases hc
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hbme_inp0 : BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0
      (projGhost cfg) (inputKind ev0) ev0.input (projVisEntry cfg inp) := by
    have hkind_eq : inputKind ev0 = inputKindKg evKg := by
      unfold inputKind inputKindKg; rw [← hcomp_hdr.2.1]; rfl
    rw [hkind_eq]
    refine bytesMatchEntry_proj h hregA
      (fun t ht => ⟨((hsafe_vis inp hinp_mem).1 t ht).1, (hvis_dep inp hinp_mem).1 t ht⟩) ?_ hbme_inp
    cases s with
    | aliceStart _ _ _ _ _ =>
      rw [hinp_shape]
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, hsp⟩, hss⟩, hkp⟩, hks⟩, hho⟩, hop⟩, _⟩ := hcompat.2
      exact ⟨hlen, hsp, hss, hkp, hks, hho, hop⟩
    | bobStart _ _ _ _ _ _ _ =>
      rw [hinp_shape.1]
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      have hcompat_none : checkRunEventCompat cfg.w none none evKg ev0 = true := by
        unfold checkRunEventCompat at hcompat ⊢; rw [hcmd] at hcompat ⊢; exact hcompat
      exact ⟨evKg, ev0, rfl, rfl, ⟨_, hcmd⟩, hexit, hcompat_none⟩
    | messageEncrypt _ _ _ _ =>
      rw [hinp_shape]
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      exact hcompat.2.1
    | messageDecrypt _ sI _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      cases hw : runWrappedKg evKg with
      | false =>
        have hl : inp.layout = .whisper := by rw [hinp_shape, hw]; rfl
        unfold BytesMatchEntryKeygen at hbme_inp
        rw [hl] at hbme_inp ⊢
        obtain ⟨t, _, hevKg_eq⟩ := hbme_inp.2
        by_contra hne
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
        rw [hevKg_eq, parsePreKeyWire_whisper_none] at hcompat; cases hcompat.2.2
      | true =>
        have hl : inp.layout = .preKeyInner (sessionBaseKeys trN sI) := by rw [hinp_shape, hw]; rfl
        rw [hl]
        refine ⟨fun ek hek => ⟨(hsafe_vis inp hinp_mem).2.1 _ hl ek hek,
            (hvis_dep inp hinp_mem).2 _ hl ek hek⟩, fun pKg hpKg => ?_⟩
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
        by_cases heq : evKg.input = ev0.input
        · exact ⟨pKg, by rwa [← heq], rfl, rfl, rfl, rfl⟩
        · simp only [heq, ↓reduceIte, hpKg] at hcompat
          cases hp0 : parsePreKeyWire ev0.input with
          | none => rw [hp0] at hcompat; cases hcompat.2.2
          | some p0 =>
            rw [hp0] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbk⟩, _⟩, hmsg⟩, hv⟩, hik⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcompat.2.2
            exact ⟨p0, rfl, hv.symm, hik.symm, hbk.symm, hmsg.symm⟩
    | messageDecryptSkipped _ sI _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      cases hw : runWrappedKg evKg with
      | false =>
        have hl : inp.layout = .whisper := by rw [hinp_shape, hw]; rfl
        unfold BytesMatchEntryKeygen at hbme_inp
        rw [hl] at hbme_inp ⊢
        obtain ⟨t, _, hevKg_eq⟩ := hbme_inp.2
        by_contra hne
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
        rw [hevKg_eq, parsePreKeyWire_whisper_none] at hcompat; cases hcompat.2.2
      | true =>
        have hl : inp.layout = .preKeyInner (sessionBaseKeys trN sI) := by rw [hinp_shape, hw]; rfl
        rw [hl]
        refine ⟨fun ek hek => ⟨(hsafe_vis inp hinp_mem).2.1 _ hl ek hek,
            (hvis_dep inp hinp_mem).2 _ hl ek hek⟩, fun pKg hpKg => ?_⟩
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
        by_cases heq : evKg.input = ev0.input
        · exact ⟨pKg, by rwa [← heq], rfl, rfl, rfl, rfl⟩
        · simp only [heq, ↓reduceIte, hpKg] at hcompat
          cases hp0 : parsePreKeyWire ev0.input with
          | none => rw [hp0] at hcompat; cases hcompat.2.2
          | some p0 =>
            rw [hp0] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbk⟩, _⟩, hmsg⟩, hv⟩, hik⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcompat.2.2
            exact ⟨p0, rfl, hv.symm, hik.symm, hbk.symm, hmsg.symm⟩
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hdraws0 : DrawsMatch cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      (drs.map (projVisEntry cfg)) ev0.coins := by
    obtain ⟨pieces, hne, hpref, hfa⟩ := hdraws
    refine ⟨pieces, hne, hcomp_hdr.2.2 ▸ hpref, ?_⟩
    have hfa_lift : ∀ {ps : List HwBytes} {ds : List VisEntry},
        (∀ d ∈ ds, d ∈ vis) →
        List.Forall₂ (fun p v => BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair
          cfg.ks cfg.SN cfg.gN .rng p v) ps ds →
        List.Forall₂ (fun p v => BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w)
          cfg.S0 (projGhost cfg) .rng p v) ps (ds.map (projVisEntry cfg)) := by
      intro ps ds hds hfa'
      induction hfa' with
      | nil => exact .nil
      | cons hhd htl ih =>
        rename_i p d ps' ds'
        have hd_vis : d ∈ vis := hds d (by simp)
        have hlay := ((hsafe_vis d hd_vis).2.2 hhd.1.symm).1
        refine .cons ?_ (ih fun d' hd' => hds d' (by right; exact hd'))
        refine bytesMatchEntry_proj h hregA
          (fun t ht => ⟨((hsafe_vis d hd_vis).1 t ht).1, (hvis_dep d hd_vis).1 t ht⟩) ?_ hhd
        rcases hlay with h1 | ⟨j, h2⟩
        · rw [h1]
        · rw [h2]
    exact hfa_lift hdrs_mem hfa
  have houts0 : OutputsMatch cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      ev0 (outs.map (projVisEntry cfg)) ids0 := by
    unfold OutputsMatch
    unfold OutputsMatchKeygen at houts
    obtain ⟨outKg, hexKg⟩ := hexit
    obtain ⟨out0, hex0⟩ := hexit0
    rw [hexKg] at houts; rw [hex0, ← hcomp_hdr.2.1]
    cases hcmd : evKg.cmd with
    | keygen _ _ => unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp at hcompat
    | init _ _ =>
      rw [hcmd] at houts; simp at houts; rw [houts]; rfl
    | recv _ =>
      rw [hcmd] at houts
      obtain ⟨v, hv_o, hbme_o⟩ := houts
      have hv_vis : v ∈ vis := houts_mem v (by rw [hv_o]; simp)
      have hv_lay : v.layout = .single := houts_acc_lay v (by rw [hv_o]; simp) hbme_o.1.symm
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      have hout_eq : outKg = out0 := by
        have := hcompat.2.1.1; rw [hexKg, hex0] at this; injection this with h'; injection h'
      refine ⟨projVisEntry cfg v, by rw [hv_o]; rfl, ?_⟩
      refine bytesMatchEntry_proj h hregA
        (fun t ht => ⟨((hsafe_vis v hv_vis).1 t ht).1, (hvis_dep v hv_vis).1 t ht⟩) ?_ hbme_o
      rw [hv_lay]; exact hout_eq
    | send _ =>
      rw [hcmd] at houts
      obtain ⟨v, hv_o, hbme_o⟩ := houts
      have hv_vis : v ∈ vis := houts_mem v (by rw [hv_o]; simp)
      have hv_lay := houts_send_lay v (by rw [hv_o]; simp) hbme_o.1.symm
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [hexKg, hex0, Bool.and_eq_true, beq_iff_eq] at hcompat
      refine ⟨projVisEntry cfg v, by rw [hv_o]; rfl, ?_⟩
      refine bytesMatchEntry_proj h hregA
        (fun t ht => ⟨((hsafe_vis v hv_vis).1 t ht).1, (hvis_dep v hv_vis).1 t ht⟩) ?_ hbme_o
      rcases hv_lay with hpk | hwh
      · unfold BytesMatchEntryKeygen at hbme_o
        rw [hpk] at hbme_o ⊢
        have htag : outKg.head? = some wirePrekeyTag := by
          rcases hts : v.terms with _ | ⟨ek, r1⟩
          · rw [hts] at hbme_o; cases hbme_o.2
          · rcases r1 with _ | ⟨ct, r2⟩
            · rw [hts] at hbme_o; cases hbme_o.2
            · rcases r2 with _ | ⟨msg, r3⟩
              · rw [hts] at hbme_o; cases hbme_o.2
              · rcases r3 with _ | ⟨_, _⟩
                · rw [hts] at hbme_o
                  obtain ⟨_, _, _, _, hout_eq⟩ := hbme_o.2
                  rw [hout_eq]; rfl
                · rw [hts] at hbme_o; cases hbme_o.2
        simp only [htag, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
        cases hidsKg : idsKg with
        | none => rw [hidsKg] at hcompat; cases hcompat.2.2.2
        | some pKg =>
          cases pKg with | mk preKg pKg' => cases pKg' with | mk spkKg kpkKg =>
          cases hids0 : ids0 with
          | none => rw [hidsKg, hids0] at hcompat; cases hcompat.2.2.2
          | some p0 =>
            cases p0 with | mk pre0 p0' => cases p0' with | mk spk0 kpk0 =>
            rw [hidsKg, hids0] at hcompat
            simp only [Bool.and_eq_true] at hcompat
            exact ⟨preKg, spkKg, kpkKg, pre0, spk0, kpk0, rfl, rfl, hcompat.2.2.2.1⟩
      · unfold BytesMatchEntryKeygen at hbme_o
        rw [hwh] at hbme_o ⊢
        obtain ⟨t, _, hout_eq⟩ := hbme_o.2
        have htag : outKg.head? ≠ some wirePrekeyTag := by
          rw [hout_eq]; intro hc; injection hc with hc; exact absurd hc (by decide)
        simp only [htag, ↓reduceIte] at hcompat
        exact beq_iff_eq.mp hcompat.2.2
  have hrf0 : ReadsFaithfully cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projVisEntry cfg inp) ev0.input := by
    refine readsFaithfully_proj h hr (fun _ _ => hexit) hcompat hrec_cmd
      (fun t ht hne => ⟨hinp_safe_pre t ht hne, (hvis_dep inp hinp_mem).1 t ht⟩)
      hbme_inp hmac_inp hrf
  have hpf0 : PathFaithfulAt cfg.interp' cfg.S0 (projGhost cfg) tr0 (projStep cfg s) ev0.input := by
    refine pathFaithfulAt_proj h hr hd_trN hfits hexit hcompat ?_ hpf
    cases s with
    | bobStart _ _ _ _ _ _ _ => exact hinp_shape.2
    | _ => trivial
  have hfits0 : (projStep cfg s).FitsCmd ev0.cmd := by
    rw [← hcomp_hdr.2.1]
    cases hcmd : evKg.cmd <;> rw [hcmd] at hfits <;>
      cases s <;> exact hfits
  have hpeer0 : (projStep cfg s).MatchesSetupPeer (compRecordsReal cfg.interp' cfg.w) := by
    cases s with
    | aliceStart _ b _ _ _ =>
      dsimp only [projStep, Step.MatchesSetupPeer, compRecordsReal]
      dsimp only [MatchesSetupPeerKg] at hpeer
      exact hpeer.trans hB
    | bobStart _ a _ _ _ _ _ =>
      dsimp only [projStep, Step.MatchesSetupPeer, compRecordsReal]
      dsimp only [MatchesSetupPeerKg] at hpeer
      exact hpeer.trans hA
    | _ => dsimp only [projStep]; trivial
  refine ⟨hpre0, hloc0, hok0, hr',
    ⟨by rw [projStep_cls]; exact hcls,
     by rw [projStep_party?, ← hcomp_hdr.1]; exact hpty,
     hfits0, hpeer0, hok0, hexit0, hsv0.symm,
     projVisEntry cfg inp, drs.map (projVisEntry cfg), outs.map (projVisEntry cfg),
     by rw [hv_eq, List.map_cons, List.map_append],
     hbme_inp0, hdraws0, houts0, hrf0, hpf0⟩,
    fun v hv hkr => ((hsafe_vis v hv).2.2 hkr).2, hsend_wit⟩

/-- Projects a single clean `EnvMatchesKeygen` step (`.leak p k` via `.exposeKey`/`.exposeSpqr`/
`.exposeSkipped`) onto legacy `EnvMatches`. -/
theorem envMatches_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {eKg e0 : EnvEvent} {vis : List VisEntry}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hr : TraceRel cfg trN tr0)
    (hloc : s.LocalOk trN)
    (hd_next : TraceDepthLe cfg.M (s.next trN))
    (hvis_dep : ∀ v ∈ vis, ∀ t ∈ v.terms, termDepth t ≤ cfg.M)
    (hEnv : EnvMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN s eKg vis)
    (heq : eKg = e0) (hclean : checkEnvEventClean cfg.ks cfg.w eKg = true) :
    (projStep cfg s).PreCond tr0 ∧
    (projStep cfg s).LocalOk tr0 ∧
    (projStep cfg s).ok tr0 = true ∧
    TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
    EnvMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projStep cfg s) e0 (vis.map (projVisEntry cfg)) ∧
    (∀ v ∈ vis, v.kind ≠ .rng ∧ v.kind ≠ .send) := by
  subst heq
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (step_le_next s trN) hd_next
  cases eKg with
  | leak p k =>
    have hexp := env_leak_is_expose h hr hclean hEnv
    obtain ⟨hcls, hleak, hpty, hvis, v, hv_eq, hbme⟩ := hEnv
    have hokN : s.ok trN = true := expose_ok_of_stepView_cons hexp (hv_eq ▸ hvis.symm)
    have hlay : v.layout = .leakRecord := expose_layout_leakRecord hexp (hv_eq ▸ hvis.symm)
    have hsim : (projStep cfg s).PreCond tr0 ∧ (projStep cfg s).LocalOk tr0 ∧
        (projStep cfg s).ok tr0 = true ∧ TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) := by
      rcases hexp with ⟨me, idx, kc, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨idx, rfl⟩
      · exact sim_exposeKey (by omega) hr hloc hokN hd_next
      · exact sim_exposeSpqr hr hloc hokN hd_next
      · exact sim_exposeSkipped (by omega) hr hloc hokN hd_next
    obtain ⟨hpre0, hloc0, hok0, hr'⟩ := hsim
    have hsv := stepView_projStep false (by omega) hr hd_trN hr' hokN hok0
      (fun _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
    rw [← hvis] at hsv
    have hsafe_v := stepView_terms_safe false hr hr' hokN v (by rw [← hvis, hv_eq]; simp)
    have hbme0 : BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0
        (projGhost cfg) .leak k (projVisEntry cfg v) := by
      refine bytesMatchEntry_proj h hregA
        (fun t ht => ⟨(hsafe_v.1 t ht).1, hvis_dep v (by rw [hv_eq]; simp) t ht⟩) ?_ hbme
      rw [hlay]
    have hleak0 : (projStep cfg s).IsLeak := by
      rcases hexp with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial
    refine ⟨hpre0, hloc0, hok0, hr',
      ⟨by rw [projStep_cls]; exact hcls, hleak0,
       fun q hq => hpty q (by rwa [projStep_party?] at hq),
       hsv.symm, projVisEntry cfg v, by rw [hv_eq]; rfl, hbme0⟩,
      fun v' hv' => by
        rw [hv_eq, List.mem_singleton] at hv'; subst hv'
        rw [← hbme.1]; exact ⟨by decide, by decide⟩⟩
  | breakDH | breakKEM | invertDH _ _ | invertKEM _ _ | registerCorrupt _ _ =>
    simp [checkEnvEventClean] at hclean

/-! ## 4. Lockstep Induction on `MatchesEventsAtKeygen`, `GhostWF`, `ModelRunWF` -/

private theorem stepsWF_append {ss1 ss2 : List Step} {tr : ExecTrace} :
    StepsWF (ss1 ++ ss2) tr ↔ StepsWF ss1 tr ∧ StepsWF ss2 (runSteps ss1 tr) := by
  induction ss1 generalizing tr with
  | nil => simp [StepsWF, runSteps]
  | cons s ss ih =>
    simp only [List.cons_append, StepsWF, runSteps, ih, and_assoc]

private theorem sim_invisible_steps {cfg : ProjCfg} {trN tr0 : ExecTrace} {pre : List Step}
    (hr : TraceRel cfg trN tr0)
    (hwf : StepsWF pre trN)
    (hinv : ∀ x ∈ pre, x.cls = .invisible)
    (hd_end : TraceDepthLe cfg.M (runSteps pre trN)) :
    StepsWF (pre.map (projStep cfg)) tr0 ∧
    TraceRel cfg (runSteps pre trN) (runSteps (pre.map (projStep cfg)) tr0) := by
  induction pre generalizing trN tr0 with
  | nil => exact ⟨trivial, hr⟩
  | cons s ss ih =>
    obtain ⟨hpre, _, hwf_rest⟩ := hwf
    have hcls : s.cls = .invisible := hinv s (by simp)
    cases s with
    | network msg =>
      have hd_next : TraceDepthLe cfg.M ((Step.network msg).next trN) :=
        traceDepthLe_of_le (runSteps_le ss _) hd_end
      obtain ⟨hpre0, hloc0, _, hr1⟩ := sim_network hr hpre hd_next
      obtain ⟨hwf0, hr_end⟩ := ih hr1 hwf_rest (fun x hx => hinv x (by right; exact hx)) hd_end
      exact ⟨⟨hpre0, hloc0, hwf0⟩, hr_end⟩
    | _ => cases hcls

private theorem matchesEventsAt_prepend_invisible {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids : Option BundlePreKeyIds} {tr : ExecTrace} {pre ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hm : MatchesEventsAt interp r S g ids (runSteps pre tr) ss evs vis) :
    MatchesEventsAt interp r S g ids tr (pre ++ ss) evs vis := by
  cases hm with
  | nil hss =>
    exact .nil (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hpre x h1
      · exact hss x h2)
  | run1 hpre' hrun hrest =>
    rename_i pre' s ss' ev evs' v vs
    rw [← List.append_assoc]
    refine .run1 (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpre x h1
        · exact hpre' x h2) ?_ ?_
    · rw [runSteps_append]; exact hrun
    · rw [runSteps_append]; exact hrest
  | run0 hpre' hrej hrest =>
    rename_i pre' ss' ev evs'
    rw [← List.append_assoc]
    refine .run0 (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpre x h1
        · exact hpre' x h2) hrej ?_
    rw [runSteps_append]; exact hrest
  | env hpre' henv hrest =>
    rename_i pre' s ss' ev evs' v vs
    rw [← List.append_assoc]
    refine .env (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpre x h1
        · exact hpre' x h2) ?_ ?_
    · rw [runSteps_append]; exact henv
    · rw [runSteps_append]; exact hrest

private theorem matchesEventsAtKeygen_party_ok {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {trN : ExecTrace} {ssN : List Step} {evsKg : List CliEventKg} {visN : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g idsKg bobBk trN ssN evsKg visN) :
    ∀ (i : Nat) (si : Step), ssN[i]? = some si → si.cls = .party →
      si.ok (runSteps (ssN.take i) trN) = true := by
  induction hm with
  | nil hss =>
    intro i si hi hcls
    have hmem : si ∈ _ := List.mem_of_getElem? hi
    rw [hss si hmem] at hcls; cases hcls
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' tr' pre s ss' ev evs' v vs
    intro i si hi hcls
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt] at hi
      have hmem : si ∈ pre := List.mem_of_getElem? hi
      rw [hpre si hmem] at hcls; cases hcls
    · have hge : pre.length ≤ i := Nat.not_lt.mp hlt
      rw [List.getElem?_append_right hge] at hi
      by_cases heq : i = pre.length
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_left]
        exact hrun.2.2.2.2.1
      · have hgt : pre.length < i := Nat.lt_of_le_of_ne hge (Ne.symm heq)
        have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hi
        have htake : (pre ++ s :: ss').take i = pre ++ s :: ss'.take (i - pre.length - 1) := by
          rw [List.take_append, List.take_of_length_le hge]
          congr 1; conv_lhs => rw [hsub, List.take_succ_cons]
        rw [htake, runSteps_append, runSteps]
        exact ih (i - pre.length - 1) si hi hcls
  | run0 hpre hrej hrest ih =>
    rename_i idsKg' bobBk' tr' pre ss' ev evs' vs
    intro i si hi hcls
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt] at hi
      have hmem : si ∈ pre := List.mem_of_getElem? hi
      rw [hpre si hmem] at hcls; cases hcls
    · have hge : pre.length ≤ i := Nat.not_lt.mp hlt
      rw [List.getElem?_append_right hge] at hi
      have htake : (pre ++ ss').take i = pre ++ ss'.take (i - pre.length) := by
        rw [List.take_append, List.take_of_length_le hge]
      rw [htake, runSteps_append]
      exact ih (i - pre.length) si hi hcls
  | env hpre henv hrest ih =>
    rename_i idsKg' bobBk' tr' pre s ss' ev evs' v vs
    intro i si hi hcls
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt] at hi
      have hmem : si ∈ pre := List.mem_of_getElem? hi
      rw [hpre si hmem] at hcls; cases hcls
    · have hge : pre.length ≤ i := Nat.not_lt.mp hlt
      rw [List.getElem?_append_right hge] at hi
      by_cases heq : i = pre.length
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exfalso
        cases ev with
        | leak _ _ => rw [henv.1] at hcls; cases hcls
        | breakDH => rw [henv.1] at hcls; cases hcls
        | breakKEM => rw [henv.1] at hcls; cases hcls
        | invertDH _ _ => obtain ⟨_, rfl, _⟩ := henv; cases hcls
        | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := henv; cases hcls
        | registerCorrupt _ _ => cases henv
      · have hgt : pre.length < i := Nat.lt_of_le_of_ne hge (Ne.symm heq)
        have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hi
        have htake : (pre ++ s :: ss').take i = pre ++ s :: ss'.take (i - pre.length - 1) := by
          rw [List.take_append, List.take_of_length_le hge]
          congr 1; conv_lhs => rw [hsub, List.take_succ_cons]
        rw [htake, runSteps_append, runSteps]
        exact ih (i - pre.length - 1) si hi hcls
  | clear _ ih => exact ih

/-- Core lockstep induction projecting `MatchesEventsAtKeygen` + `StepsWF` + `TraceRel` onto
legacy `MatchesEventsAt` + `StepsWF` + `TraceRel`, along with the `.rng` and `.send` metadata
needed for `GhostWF`. -/
theorem matchesEventsAtKeygen_proj {cfg : ProjCfg}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {trN : ExecTrace} {ssN : List Step} {evsKg : List CliEventKg} {visN : List VisEntry}
    (hm : MatchesEventsAtKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN idsKg bobBk trN ssN evsKg visN) :
    ∀ {tr0 : ExecTrace} {ids0 : Option BundlePreKeyIds} {evs0 : List CliEvent},
      TraceRel cfg trN tr0 →
      StepsWF ssN trN →
      TraceDepthLe cfg.M (runSteps ssN trN) →
      (∀ v ∈ visN, (∀ t ∈ v.terms, termDepth t ≤ cfg.M) ∧
        ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ cfg.M) →
      checkEventsCompatAt cfg.ks cfg.w idsKg ids0 evsKg evs0 = true →
      MatchesEventsAt cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
        ids0 tr0 (ssN.map (projStep cfg)) evs0 (visN.map (projVisEntry cfg)) ∧
      StepsWF (ssN.map (projStep cfg)) tr0 ∧
      TraceRel cfg (runSteps ssN trN) (runSteps (ssN.map (projStep cfg)) tr0) ∧
      (∀ v ∈ visN, v.kind = .rng →
        ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) ∧
      (∀ v ∈ visN, v.kind = .send →
        (v.layout = .preKeySend →
          ∀ ek ct msg, v.terms = [ek, ct, msg] →
            ∃ pm, parseTrSignalMsg msg = some pm ∧
              parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
              SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M) ∧
        (v.layout = .whisper →
          ∀ msg, v.terms = [msg] →
            ∃ pm, parseTrSignalMsg msg = some pm ∧
              parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
              SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M)) := by
  induction hm with
  | nil hss =>
    rename_i idsKg' bobBk' trN' ss'
    intro tr0 ids0 evs0 hr hwf hd_end _ hcompat
    cases evs0 with
    | cons _ _ => simp [checkEventsCompatAt] at hcompat
    | nil =>
      obtain ⟨hwf0, hr_end⟩ := sim_invisible_steps hr hwf hss hd_end
      refine ⟨.nil (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          rw [projStep_cls]; exact hss s hs),
        hwf0, hr_end, fun _ hv => (by cases hv), fun _ hv => (by cases hv)⟩
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' trN' pre s ss' evKg evsKg' v vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    cases evs0 with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0 rest0 =>
      cases e0 with
      | env _ => simp [checkEventsCompatAt] at hcompat
      | run ev0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat
        obtain ⟨hrun_c, hrest_c⟩ := hcompat
        obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
        have hd_pre : TraceDepthLe cfg.M (runSteps pre trN') :=
          traceDepthLe_of_le (by
            have h1 := step_le_next s (runSteps pre trN')
            have h2 := runSteps_le ss' (s.next (runSteps pre trN'))
            rw [runSteps_append, runSteps]; exact DY.Trace.le_trans _ _ _ h1 h2) hd_end
        obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre hd_pre
        have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre trN')) :=
          traceDepthLe_of_le (by rw [runSteps_append, runSteps]; exact runSteps_le ss' _) hd_end
        obtain ⟨hpre0, hloc0, _, hr_s, hrun0, hrng_v, hsend_v⟩ :=
          runMatches_proj h hM4 hA hB hregA hr_pre hpre_s hloc_s hd_next
            (fun u hu => hvis_dep u (List.mem_append_left _ hu)) hrun hrun_c
        -- Advance `idsKg'` and `ids0`
        have hidsKg_eq : (match evKg.exit, evKg.cmd with
            | some (0, _), .init _ _ => some (bundlePreKeyIdsKg evKg.input)
            | _, _ => idsKg') = nextBundleIdsKg idsKg' evKg := by
          obtain ⟨outKg, hexKg⟩ := hrun.2.2.2.2.2.1
          rw [hexKg]; unfold nextBundleIdsKg; cases evKg.cmd <;> rfl
        have hids0_eq : (match ev0.exit, ev0.cmd with
            | some (0, _), .init _ _ => some (bundlePreKeyIds ev0.input)
            | _, _ => ids0) = nextBundleIds ids0 ev0 := by
          obtain ⟨out0, hex0⟩ := hrun0.2.2.2.2.2.1
          rw [hex0]; unfold nextBundleIds; cases ev0.cmd <;> rfl
        have hrest_c' : checkEventsCompatAt cfg.ks cfg.w (nextBundleIdsKg idsKg' evKg)
            (nextBundleIds ids0 ev0) evsKg' rest0 = true := by
          rw [← hidsKg_eq, ← hids0_eq]; exact hrest_c
        obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
          ih hr_s hwf_ss (by rwa [runSteps_append, runSteps] at hd_end)
            (fun u hu => hvis_dep u (List.mem_append_right _ hu)) hrest_c'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_cons, List.map_append]
          exact .run1 (fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [projStep_cls]; exact hpre y hy)
            hrun0 hm_rest
        · rw [List.map_append, List.map_cons]
          exact stepsWF_append.mpr ⟨hwf_pre0, hpre0, hloc0, hwf_rest0⟩
        · rw [runSteps_append, runSteps, List.map_append, List.map_cons, runSteps_append, runSteps]
          exact hr_end
        · intro u hu hkr
          rcases List.mem_append.mp hu with h1 | h2
          · exact hrng_v u h1 hkr
          · exact hrng_vs u h2 hkr
        · intro u hu hks
          rcases List.mem_append.mp hu with h1 | h2
          · exact hsend_v u h1 hks
          · exact hsend_vs u h2 hks
  | run0 hpre hrej hrest ih =>
    rename_i idsKg' bobBk' trN' pre ss' evKg evsKg' vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    cases evs0 with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0 rest0 =>
      cases e0 with
      | env _ => simp [checkEventsCompatAt] at hcompat
      | run ev0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat
        obtain ⟨hrun_c, hrest_c⟩ := hcompat
        obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append.mp hwf
        have hd_pre : TraceDepthLe cfg.M (runSteps pre trN') :=
          traceDepthLe_of_le (by rw [runSteps_append]; exact runSteps_le ss' _) hd_end
        obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre hd_pre
        have hrej0 : RunRejected ev0 := by
          intro out0 hex0
          have hc := hrun_c
          unfold checkRunEventCompat at hc
          simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at hc
          cases hcmd : evKg.cmd with
          | keygen _ _ => rw [hcmd] at hc; cases hc.2
          | init _ _ =>
            rw [hcmd] at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact hrej out0 (hc.2.1.1.1.1.1.1.1.1.trans hex0)
          | recv _ =>
            rw [hcmd] at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact hrej out0 (hc.2.1.1.trans hex0)
          | send _ =>
            rw [hcmd] at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rw [hex0] at hc
            cases hexKg : evKg.exit with
            | none => rw [hexKg] at hc; cases hc.2.2
            | some p =>
              cases p with | mk c outKg =>
              cases c with
              | zero => exact hrej outKg hexKg
              | succ _ => rw [hexKg] at hc; simp at hc
        have hidsKg_eq : (match evKg.exit, evKg.cmd with
            | some (0, _), .init _ _ => some (bundlePreKeyIdsKg evKg.input)
            | _, _ => idsKg') = idsKg' := by
          cases hexKg : evKg.exit with
          | none => rfl
          | some p =>
            cases p with | mk c outKg =>
            cases c with
            | zero => exact absurd hexKg (hrej outKg)
            | succ _ => rfl
        have hids0_eq : (match ev0.exit, ev0.cmd with
            | some (0, _), .init _ _ => some (bundlePreKeyIds ev0.input)
            | _, _ => ids0) = ids0 := by
          cases hex0 : ev0.exit with
          | none => rfl
          | some p =>
            cases p with | mk c out0 =>
            cases c with
            | zero => exact absurd hex0 (hrej0 out0)
            | succ _ => rfl
        have hrest_c' : checkEventsCompatAt cfg.ks cfg.w idsKg' ids0 evsKg' rest0 = true := by
          rw [← hidsKg_eq, ← hids0_eq]; exact hrest_c
        obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
          ih hr_pre hwf_ss (by rwa [runSteps_append] at hd_end) hvis_dep hrest_c'
        refine ⟨?_, ?_, ?_, hrng_vs, hsend_vs⟩
        · rw [List.map_append]
          exact .run0 (fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [projStep_cls]; exact hpre y hy)
            hrej0 hm_rest
        · rw [List.map_append]; exact stepsWF_append.mpr ⟨hwf_pre0, hwf_rest0⟩
        · rw [runSteps_append, List.map_append, runSteps_append]; exact hr_end
  | env hpre henv hrest ih =>
    rename_i idsKg' bobBk' trN' pre s ss' eKg evsKg' v vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    cases evs0 with
    | nil => simp [checkEventsCompatAt] at hcompat
    | cons e0' rest0 =>
      cases e0' with
      | run _ => simp [checkEventsCompatAt] at hcompat
      | env e0 =>
        simp only [checkEventsCompatAt, Bool.and_eq_true, envEventEq_eq_true_iff] at hcompat
        obtain ⟨⟨heq_e, hclean⟩, hrest_c⟩ := hcompat
        obtain ⟨hwf_pre, _, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
        have hd_pre : TraceDepthLe cfg.M (runSteps pre trN') :=
          traceDepthLe_of_le (by
            have h1 := step_le_next s (runSteps pre trN')
            have h2 := runSteps_le ss' (s.next (runSteps pre trN'))
            rw [runSteps_append, runSteps]; exact DY.Trace.le_trans _ _ _ h1 h2) hd_end
        obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre hd_pre
        have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre trN')) :=
          traceDepthLe_of_le (by rw [runSteps_append, runSteps]; exact runSteps_le ss' _) hd_end
        obtain ⟨hpre0, hloc0, _, hr_s, henv0, hnot_rs⟩ :=
          envMatches_proj h hM4 hregA hr_pre hloc_s hd_next
            (fun u hu => (hvis_dep u (List.mem_append_left _ hu)).1)
            henv heq_e hclean
        obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
          ih hr_s hwf_ss (by rwa [runSteps_append, runSteps] at hd_end)
            (fun u hu => hvis_dep u (List.mem_append_right _ hu)) hrest_c
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_cons, List.map_append]
          exact .env (fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [projStep_cls]; exact hpre y hy)
            henv0 hm_rest
        · rw [List.map_append, List.map_cons]
          exact stepsWF_append.mpr ⟨hwf_pre0, hpre0, hloc0, hwf_rest0⟩
        · rw [runSteps_append, runSteps, List.map_append, List.map_cons, runSteps_append, runSteps]
          exact hr_end
        · intro u hu hkr
          rcases List.mem_append.mp hu with h1 | h2
          · exact absurd hkr (hnot_rs u h1).1
          · exact hrng_vs u h2 hkr
        · intro u hu hks
          rcases List.mem_append.mp hu with h1 | h2
          · exact absurd hks (hnot_rs u h1).2
          · exact hsend_vs u h2 hks
  | clear hrest ih =>
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    simp only [checkEventsCompatAt] at hcompat
    exact ih hr hwf hd_end hvis_dep hcompat

private theorem ghostWF_proj {cfg : ProjCfg} (h : ProjHyps cfg)
    (hAAddr : cfg.ks.aliceAddr = ⟨aliceUuid, 1⟩) (hBAddr : cfg.ks.bobAddr = ⟨bobUuid, 1⟩)
    {visN : List VisEntry}
    (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN)
    (hrng : ∀ v ∈ visN, v.kind = .rng →
      ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts)
    (hsend : ∀ v ∈ visN, v.kind = .send →
      (v.layout = .preKeySend →
        ∀ ek ct msg, v.terms = [ek, ct, msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧
            parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
            SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M) ∧
      (v.layout = .whisper →
        ∀ msg, v.terms = [msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧
            parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
            SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M)) :
    GhostWF (projGhost cfg) (visN.map (projVisEntry cfg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v0 hv0 hkr ts n hn hmem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv0
    dsimp only [projVisEntry] at hkr hmem
    obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hmem
    obtain ⟨ts', n', rfl, hge⟩ := hrng v hv hkr t ht_mem
    have hpt : projTerm cfg (randTerm ts' n') = randTerm ts' n' :=
      projTerm_randTerm cfg ts' n'
    rw [hpt] at ht_eq
    have hts_eq : ts' = ts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp ht_eq)
    have hn_eq : n' = n := congrArg DY.Random.Random.size (DY.BytesView.pack_inj.mp ht_eq)
    subst hts_eq; subst hn_eq
    have hnot11 : (ts', n') ≠ (11, 64) ∧ (ts', n') ≠ (16, 64) ∧ (ts', n') ≠ (17, 64) := by
      unfold baseTotal baseLen SetupBridge.extraDelta at hge
      cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hge <;>
        exact ⟨by intro hc; injection hc; omega, by intro hc; injection hc; omega,
               by intro hc; injection hc; omega⟩
    simp only [projGhost, hnot11.1, hnot11.2.1, hnot11.2.2, ↓reduceIte]
    exact hgwfN.1 v hv hkr ts' n' hn ht_mem
  · intro t
    dsimp only [projGhost]
    split
    · rw [← hAAddr, ← hBAddr]; exact hgwfN.2.1 _
    · exact Or.inl rfl
  · intro v0 hv0 hks
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv0
    dsimp only [projVisEntry] at hks ⊢
    constructor
    · intro hlay ek0 ct0 msg0 pm0 hts hpm0
      have hv_lay : v.layout = .preKeySend := by
        cases hl : v.layout <;> simp [hl, projVisLayout] at hlay ⊢
      rcases hvt : v.terms with _ | ⟨ek, r1⟩
      · rw [hvt] at hts; cases hts
      · rcases r1 with _ | ⟨ct, r2⟩
        · rw [hvt] at hts; cases hts
        · rcases r2 with _ | ⟨msg, r3⟩
          · rw [hvt] at hts; cases hts
          · rcases r3 with _ | ⟨_, _⟩
            · rw [hvt] at hts; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hts
              obtain ⟨_, _, hmsg_eq, _⟩ := hts; subst msg0
              obtain ⟨pm, hpm, hpm_proj, hsw, hdw⟩ := (hsend v hv hks).1 hv_lay ek ct msg hvt
              have hpm0_eq : pm0 = projTRSignalMsg cfg pm := Option.some.inj (hpm0.symm.trans hpm_proj)
              subst hpm0_eq
              dsimp only [projTRSignalMsg]
              rw [projGhost_addr_projTerm cfg h.hM hsw hdw]
              have := (hgwfN.2.2 v hv hks).1 hv_lay ek ct msg pm hvt hpm
              rwa [hAAddr, hBAddr] at this
            · rw [hvt] at hts; cases hts
    · intro hlay msg0 pm0 hts hpm0
      have hv_lay : v.layout = .whisper := by
        cases hl : v.layout <;> simp [hl, projVisLayout] at hlay ⊢
      rcases hvt : v.terms with _ | ⟨msg, r1⟩
      · rw [hvt] at hts; cases hts
      · rcases r1 with _ | ⟨_, _⟩
        · rw [hvt] at hts; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hts
          obtain ⟨hmsg_eq, _⟩ := hts; subst msg0
          obtain ⟨pm, hpm, hpm_proj, hsw, hdw⟩ := (hsend v hv hks).2 hv_lay msg hvt
          have hpm0_eq : pm0 = projTRSignalMsg cfg pm := Option.some.inj (hpm0.symm.trans hpm_proj)
          subst hpm0_eq
          dsimp only [projTRSignalMsg]
          rw [projGhost_addr_projTerm cfg h.hM hsw hdw]
          exact (hgwfN.2.2 v hv hks).2 hv_lay msg pm hvt hpm
        · rw [hvt] at hts; cases hts

private theorem stepsStateFaithful_proj {cfg : ProjCfg} {ssN : List Step}
    (hparty_ok : ∀ (i : Nat) (si : Step), ssN[i]? = some si → si.cls = .party →
      si.ok (runTraceN cfg.ks (ssN.take i)) = true)
    (hsfN : DY.Libsignal.Composed.Refinement.Keygen.StepsStateFaithfulN cfg.ks ssN) :
    StepsStateFaithful (compRecordsReal cfg.interp' cfg.w)
      (padNetSteps cfg ++ ssN.map (projStep cfg)) := by
  intro i j si0 sj0 p k b hij hi hj hload_i _ hload_j
  set P := padNetSteps cfg
  have hi_ge : P.length ≤ i := by
    by_contra hlt
    rw [List.getElem?_append_left (Nat.lt_of_not_le hlt)] at hi
    have hmem : si0 ∈ P := List.mem_of_getElem? hi
    rw [padNetSteps_stateLoad?_none cfg si0 hmem] at hload_i; cases hload_i
  have hj_ge : P.length ≤ j := Nat.le_trans hi_ge (Nat.le_of_lt hij)
  rw [List.getElem?_append_right hi_ge, List.getElem?_map] at hi
  rw [List.getElem?_append_right hj_ge, List.getElem?_map] at hj
  cases hsiN : ssN[i - P.length]? with
  | none => rw [hsiN] at hi; cases hi
  | some siN =>
    rw [hsiN] at hi; injection hi with hsi_eq; subst hsi_eq
    cases hsjN : ssN[j - P.length]? with
    | none => rw [hsjN] at hj; cases hj
    | some sjN =>
      rw [hsjN] at hj; injection hj with hsj_eq; subst hsj_eq
      rw [projStep_stateLoad?] at hload_i hload_j
      have hcls_i : siN.cls = .party := by
        cases siN <;> simp [Step.stateLoad?] at hload_i <;> rfl
      exact hsfN (i - P.length) (j - P.length) siN sjN p k b (by omega) hsiN hsjN
        hload_i (hparty_ok (i - P.length) siN hsiN hcls_i) hload_j

/-! ## 5. Top-Level Block 1 Theorems: `explainsKeygen_to_legacy` & `not_explainsKeygen_of_legacy` -/

/-- Fixed-depth projection bundle returned by `explainsKeygen_to_legacy`, giving both the legacy
`Explains` witness and the internal `ProjCfg` / `TraceRel` / depth bounds reused by Block 2–3. -/
structure ProjectedExplainsAt (M : Nat) (interp : ExternInterpretation) (ks : KeygenSetup)
    (w : PQXDHSpqrSetup) (gN : Ghost) (ssN : List Step) (visN : List VisEntry)
    (evs0 : List CliEvent) : Prop where
  hM4 : 4 ≤ M
  hHyps : ProjHyps ⟨interp, ks, w, gN, M⟩
  hExp0 : Explains (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩)
    (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
    (ProjCfg.S0 ⟨interp, ks, w, gN, M⟩)
    (projGhost ⟨interp, ks, w, gN, M⟩)
    (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩))
    (visN.map (projVisEntry ⟨interp, ks, w, gN, M⟩))
    evs0
  hRel : TraceRel ⟨interp, ks, w, gN, M⟩
    (runTraceN ks ssN)
    (runTrace (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
      (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩)))
  hDepth : TraceDepthLe M (runTraceN ks ssN)
  hVisDepth : maxDepthOfVis visN ≤ M

/-- Full projection bundle returned by `explainsKeygen_to_legacy`. -/
@[expose] def ProjectedExplains (interp : ExternInterpretation) (ks : KeygenSetup)
    (w : PQXDHSpqrSetup) (gN : Ghost) (ssN : List Step) (visN : List VisEntry)
    (evs0 : List CliEvent) : Prop :=
  ∃ M, ProjectedExplainsAt M interp ks w gN ssN visN evs0

/-- **Block 1 Main Theorem (`ExplainsKeygen → Explains`, 100% Black-Box for All 31 Bugs):**
Projects any directory-opaque `ExplainsKeygen` explanation `(gN, ssN, visN)` of `evsKg` onto a
legacy `Explains` explanation of compatible `evs0` under `patchInterpForKeygen`, `compRecordsReal`,
and `bridgeSem` (`RealSpqrMatch`). -/
theorem explainsKeygen_to_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evsKg) :
    ProjectedExplains interp ks w gN ssN visN evs0 := by
  let M : Nat := max 4 (max (maxDepthOfTrace (runTraceN ks ssN)) (maxDepthOfVis visN))
  let cfg : ProjCfg := ⟨interp, ks, w, gN, M⟩
  have hM4 : 4 ≤ M := Nat.le_max_left _ _
  have hTd : maxDepthOfTrace (runTraceN ks ssN) ≤ M :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hVd : maxDepthOfVis visN ≤ M :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hbobPub := extractBobPub_of_partyPublicMatches hc hcompat hexp.1.2
  have hHyps : ProjHyps cfg :=
    projHyps_of_compat hc (Nat.le_trans (by decide : 1 ≤ 4) hM4) hcompat hbobPub hexp.2.1.1
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hAAddr : ks.aliceAddr = ⟨aliceUuid, 1⟩ := hcompat.2.2.1
  have hBAddr : ks.bobAddr = ⟨bobUuid, 1⟩ := hcompat.2.2.2.1
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hregA : keygenRegId ks.coinsA = w.regIdA := hcompat.2.2.2.2.2.2.2.2.2.1
  let r0 := compRecordsReal cfg.interp' w
  have hr0_ne : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  have hr_setup : TraceRel cfg (setupTraceN ks) (runSteps (padNetSteps cfg) (setupTrace r0)) :=
    traceRel_setup cfg r0 hA hB hr0_ne rfl hnA hnB hM4
  have hd_end : TraceDepthLe M (runTraceN ks ssN) :=
    traceDepthLe_mono_M hTd (traceDepthLe_maxDepthOfTrace (runTraceN ks ssN))
  have hvis_dep : ∀ v ∈ visN, (∀ t ∈ v.terms, termDepth t ≤ M) ∧
      ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ M :=
    fun v hv => ⟨fun t ht => Nat.le_trans (visEntry_term_depth hv ht) hVd,
      fun eks hl ek hek => Nat.le_trans (visEntry_preKeyInner_depth hv hl hek) hVd⟩
  obtain ⟨hm0, hwf_ss0, hr_end, hrng, hsend⟩ :=
    matchesEventsAtKeygen_proj hHyps hM4 hA hB hregA hexp.2.2.2.2 hr_setup hexp.2.2.2.1.2.2.1
      hd_end hvis_dep hevs
  have hgas0 : GhostAndSemMatchSetup cfg.interp' r0 cfg.S0 (projGhost cfg) :=
    ghostAndSemMatchSetup_projGhost cfg hHyps hreal
  have hgwf0 : GhostWF (projGhost cfg) (visN.map (projVisEntry cfg)) :=
    ghostWF_proj hHyps hAAddr hBAddr hexp.2.2.1 hrng hsend
  have hmwf0 : ModelRunWF r0 (padNetSteps cfg ++ ssN.map (projStep cfg)) := by
    refine ⟨setupRandoms_length r0 hr0_ne, setupTrace_reachable r0,
      stepsWF_append.mpr ⟨stepsWF_padNetSteps cfg (setupTrace r0), hwf_ss0⟩,
      stepsStateFaithful_proj (matchesEventsAtKeygen_party_ok hexp.2.2.2.2) hexp.2.2.2.1.2.2.2⟩
  have hme0 : MatchesEvents cfg.interp' r0 cfg.S0 (projGhost cfg) (setupTrace r0)
      (padNetSteps cfg ++ ssN.map (projStep cfg)) evs0 (visN.map (projVisEntry cfg)) :=
    matchesEventsAt_prepend_invisible (padNetSteps_invisible cfg) hm0
  exact ⟨M, hM4, hHyps, ⟨hgas0, hgwf0, hmwf0, hme0⟩,
    by unfold runTrace; rw [runSteps_append]; exact hr_end, hd_end, hVd⟩

/-- **Block 1 Black-Box Refutation (`¬ Explains → ¬ ExplainsKeygen`, All 31 Bugs):**
Lifts any legacy `NoFullExplains` proof (quantified over `CliSetupMatchesRealPinned` and
`RealSpqrMatch`) directly to `¬ ExplainsKeygen` for `evsKg`. -/
theorem not_explainsKeygen_of_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hno : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (vis : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 →
      RealSpqrMatch S →
      ¬ Explains interp' r0 S g ss vis evs0) :
    ∀ (gN : Ghost) (ssN : List Step) (visN : List VisEntry),
      ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        gN ssN visN evsKg := by
  intro gN ssN visN hexp
  obtain ⟨M, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hevs hexp
  exact hno _ _ _ _ _ _
    (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
    (realSpqrMatch_bridgeSem interp ks)
    hp.hExp0

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
