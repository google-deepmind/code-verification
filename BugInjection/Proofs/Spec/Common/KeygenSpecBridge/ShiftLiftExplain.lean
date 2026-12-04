/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Clean-Prefix `+Δ` Shift Lift for `ExplainsKeygen` and `ModelAccepts` (`ShiftLiftExplain`)

Lifts any legacy clean explanation `Explains interp' r0 (bridgeSem interp ks) g0 ss0 vis0 evs0`
onto directory-opaque `ExplainsKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0,
ss0.map (shiftStep L₀ Δ), vis0.map (shiftVisEntry L₀ Δ))`:

1. `MacLenOk` and `shiftTerm_parseTrSignalMsg_of_macLenOk`, plus `spqrHeadedKg_shiftTerm` and
   `assumedInjectiveKg_shiftTerm`;
2. Zero-burden `StrictShiftSafe` and automatic trace invariant `TraceShiftSafe` (propagated across
   all clean protocol steps, giving `ShiftSafe` and `bobStart` key-handle alignment for free);
3. Automatic `stepsShiftOk_of_matchesEventsAt`, computable `checkBobBaseKeyConsistent`,
   `ghostAndSemMatchKeygenSetup_shiftGhost`, `ghostWFKeygen_shiftGhost`, `recvRep_mem_of_shift`,
   and `preKeyRep_mem_of_shift`;
4. Main lifts `explainsKeygen_of_shift`, `matchesEventsAtKeygen_vis_unique`, and
   `modelAccepts_of_shift` / `modelAccepts_of_step_shift`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles
   agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields kyberDecapsSymbol parsePreKeyWire preKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent MessageKeys RecvChain SessionInfo TREvent TRSignalMsg TRState
   chainKeyAt computeMac consumeMessageKey createChain findRecvChain hkdfBlock1
   hkdfBlock2 hkdfBlock3 hmac initAliceState initBobState kdfCk kdfRk lit litByte
   logMessageKeyAndStore logSkippedKeys parseTrSignalMsg pushRecvChain recvHalfStep
   setRecvChain skippedSeeds trHonestWireMsg trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch EnvMatches Explains FaithfulDecodedSignalMsg
   FaithfulInner FaithfulSignalMsgFields FaithfulWireMacAnd Ghost GhostAndSemMatchSetup GhostWF
   MatchesEvents MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OpkNamed OutputsMatch
   PathFaithfulAt PreKeyBundleLayoutMatches PreKeyRecvMatches PreKeyRecvOpkMatches PreKeyRep
   ProtocolSetup ReadsFaithfully RunMatches RunRejected SendMatches Step StepsWF VisByteLayout
   VisEntry VisEventKind aliceDraws aliceVis assumedInjective bobDoneBaseKeys bobOpkPk bobVis
   bundlePreKeyIds clamp decVis ecKey encDraws encSendEntry eventIdx exposures gamma gamma'
   inputKind kyberKey lastSent litOf newIndices newRandoms nextBundleIds pendingPreKey
   preKeyRepresentationsOn pubBytes randTerm received receivedPlaintext recvRepresentationsOn
   rngEntry runSteps runTrace runWrapped sessionBaseKeys setupRandomsAt setupTrace spqrHeaded
   stepIn stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot ModelAcceptsTermAfterAttackerSends aliceUuid bobUuid serializeAddresses)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen
   EnvMatchesKeygen ExplainsKeygen ExternContractsHoldKeygen FitsCmdKg FreshKyberPreKeyOnKg
   GhostAndSemMatchKeygenSetup GhostWFKeygen IsLeakKg KeygenBoot KeygenPublicMatches KeygenSetup
   KeygenSetupWF MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg
   ModelAcceptsTermAfterAttackerSendsKg ModelRunWFN OpkNamedKeygen OutputsMatchKeygen
   PathFaithfulAtKg PreKeyBundleLayoutMatchesKg PreKeyRecvMatchesKeygen PreKeyRecvOpkMatchesKeygen
   PreKeyRepKg RealPrimsMatchKg ReadsFaithfullyKeygen RunMatchesKeygen RunRejectedKg
   SendMatchesKeygen activeBobBaseKeyKg allKeygenKemSeeds assumedInjectiveKg bobDoneBaseKeysKg
   bobDoneLrBaseKeysKg bobOpkTerm? bobPqskTerm? bundlePreKeyIdsKg inputKindKg keygenCoinsLen
   keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenRegId keygenSpkNonce
   keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg preKeyRepresentationsOnKeygen realKemDecap
   realKemPk realOpaqueSem recvRepresentationsOnKg runTraceN runWrappedKg setupRandomsAtN
   setupTraceN spqrHeadedKg)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_cases at?_append_eq at?_append_of_lt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr4 setupTr5)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append runSteps_le step_le_next)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem checkEnvEventClean checkEventsCompat checkEventsCompatAt
   checkRunEventCompat cmdEq_eq_true_iff envEventEq_eq_true_iff extraDelta
   kyber1024KeyPair_snd_length patchInterpForKeygen patchInterpForKeygen_pubBytes
   preKeyWireReencodeIds_sound setupRandomsAtN_eq setupTrace_eq_explicit setupTrace_length_eq
   gamma'_patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized ShiftSafe dhNormalized_concat dhNormalized_dhPk dhNormalized_randTerm
   dhNormalized_trWire mapRandIdx mapRandIdx_assumedInjectiveKg mapRandIdx_concat mapRandIdx_dhPk
   mapRandIdx_kdf mapRandIdx_kemEncap mapRandIdx_kemPk mapRandIdx_kemRej mapRandIdx_kemSS
   mapRandIdx_lit mapRandIdx_literalToBytes mapRandIdx_randTerm mapRandIdx_spqrHeadedKg
   mapRandIdx_sym mapRandIdx_trWire mapRandIdx_trunc mapRandIdx_view?_rand
   shiftGhost shiftGhost_addr_shiftTerm shiftGhost_sigma_shiftIdx shiftIdx shiftIdx_inj
   shiftIdx_of_ge shiftIdx_of_lt shiftTRSignalMsg shiftTerm
   shiftTerm_parseTrSignalMsg_of_computeMac shiftTerm_parseTrSignalMsg_of_mac_length8
   shiftSafe_concat shiftSafe_dh shiftSafe_dhPk shiftSafe_dh_pack shiftSafe_kdf
   shiftSafe_kemEncap shiftSafe_kemPk shiftSafe_kemRej shiftSafe_kemSS shiftSafe_lit
   shiftSafe_randTerm shiftSafe_sign shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_sym shiftSafe_trWire shiftSafe_trunc shiftSafe_var shiftSafe_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma (gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_agree dhNormalized_of_attackerKnows dhNormalized_parseTrSignalMsg
   shiftBobKeyHandles shiftBundleHandles shiftPreKeyMsgHandles shiftStep shiftStep_cls
   shiftStep_decryptMsgIdx? shiftStep_party? shiftTraceRel_bobDoneBaseKeys
   shiftTraceRel_bobDoneLrBaseKeys shiftTraceRel_setup shiftVisEntry shiftVisLayout
   shiftTerm_attackerKnows stepView_shiftStep)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
  (IsShiftableStep StepsShiftOk modelRunWFN_of_shift sim_step sim_steps stepsShiftOk_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep MacLenOk StepsNetSafe StrictShiftSafe TraceShiftSafe
   assumedInjectiveKg_shiftTerm bobDoneBaseKeys_eq_of_ne_bobStart bobDoneBaseKeys_setupTrace
   bobStart_ok_extract messageDecryptSkipped_ok_macLenOk messageDecrypt_ok_macLenOk
   messageEncrypt_lastSent_macLenOk run_bind_some run_getKey_some run_getKey_tr_eq
   run_getLocalState_some run_guard_some run_logEvent_eq run_lookupIdentity_some
   run_pqGuardTrace_tr_eq run_receiveMessage_some run_receiveSignalMsg_props run_sendMessage_eq
   shiftTerm_parseTrSignalMsg_of_macLenOk spqrHeadedKg_shiftTerm stepIn_next_eq stepIn_ok_eq
   stepsNetSafe_append stepsNetSafe_cons stepsNetSafe_nil strictShiftSafe_dhPk
   strictShiftSafe_parseTrSignalMsg strictShiftSafe_randTerm_of_ge18 strictShiftSafe_to_shiftSafe
   traceShiftSafe_setup traceShiftSafe_step)

/-! ## 1. Automatic `StepsShiftOk`, `checkBobBaseKeyConsistent`, `Ghost`, and Rep Lifts -/

private theorem run_getKey_of_st {p : Participant} {i : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩) :
    ((DY.Libsignal.PQXDH.getKey p i k).run tr).1 = some sk := by
  unfold DY.ExecTrace.getLocalStateAt at h
  cases hat : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat, Option.map_some, Option.some.injEq] at h
    unfold DY.Libsignal.PQXDH.getKey
    rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
    simp only [DY.Traceful.run_bind, DY.Traceful.run_pure, DY.getEntry_eq_1, DY.Traceful.run_mk,
      hat, h, guard, ↓reduceIte]

private theorem compromise_ok_of_stepView_cons {s : Step} {tr : ExecTrace} {v : VisEntry}
    (hs : (∃ p idx, s = .compromiseIK p idx) ∨ (∃ b idx, s = .compromiseSPK b idx) ∨
          (∃ b idx, s = .compromisePQSPK b idx) ∨ (∃ b idx, s = .compromiseOPK b idx))
    (hvis : stepView s tr false = [v]) :
    s.ok tr = true := by
  by_contra hnok
  have hfalse : s.ok tr = false := Bool.eq_false_iff.mpr hnok
  have hnext_eq : s.next tr = tr := by
    have hcomp : ∀ (p : Participant) (idx : Nat) (k : KeyKind) (mkEv : DY.Bytes → PQXDHEvent),
        ((do let sk ← DY.Libsignal.PQXDH.getKey p idx k; DY.ProtocolEvent.logEvent (mkEv sk); DY.Network.sendMessage sk).run tr).1 = none →
        ((do let sk ← DY.Libsignal.PQXDH.getKey p idx k; DY.ProtocolEvent.logEvent (mkEv sk); DY.Network.sendMessage sk).run tr).2.val = tr := by
      intro p idx k mkEv hnone
      rw [DY.Traceful.run_bind] at hnone ⊢
      have hg := run_getKey_tr_eq p idx k tr
      cases h1 : (DY.Libsignal.PQXDH.getKey p idx k).run tr with
      | mk o tr1 =>
        rw [h1] at hg hnone; dsimp only at hg hnone
        cases o with
        | none => exact hg
        | some sk =>
          dsimp only at hnone ⊢; rw [hg] at hnone ⊢
          rw [DY.Traceful.run_bind] at hnone
          have he := run_logEvent_eq (mkEv sk) tr
          cases h2 : (DY.ProtocolEvent.logEvent (mkEv sk)).run tr with
          | mk o2 tr2 =>
            rw [h2] at he hnone; dsimp only at he hnone; rw [he.1] at hnone
            rw [(run_sendMessage_eq sk _).1] at hnone; cases hnone
    rcases hs with ⟨p, idx, rfl⟩ | ⟨b, idx, rfl⟩ | ⟨b, idx, rfl⟩ | ⟨b, idx, rfl⟩
    · have hnone : ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      have hn : (Step.compromiseIK p idx).next tr = ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr
      rw [hn]; exact hcomp p idx .identity (fun sk => .CompromisedIK p (DY.DiffieHellman.dhPk sk)) hnone
    · have hnone : ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      have hn : (Step.compromiseSPK b idx).next tr = ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr
      rw [hn]; exact hcomp b idx .signedPrekey (fun sk => .CompromisedSPK b (DY.DiffieHellman.dhPk sk)) hnone
    · have hnone : ((DY.Libsignal.PQXDH.compromisePQSPK b idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      have hn : (Step.compromisePQSPK b idx).next tr = ((DY.Libsignal.PQXDH.compromisePQSPK b idx).run tr).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr
      rw [hn]; exact hcomp b idx .pqPrekey (fun sk => .CompromisedPQSPK b (DY.PQKem.kemPk sk)) hnone
    · have hnone : ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr).1 = none := by
        unfold Step.ok Step.toInput at hfalse
        rw [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr] at hfalse
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hfalse)
      have hn : (Step.compromiseOPK b idx).next tr = ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr).2.val := by
        unfold Step.next Step.toInput
        exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr
      rw [hn]; unfold DY.Libsignal.PQXDH.compromiseOPK at hnone ⊢
      rw [DY.Traceful.run_bind] at hnone ⊢
      have hg := run_getKey_tr_eq b idx .oneTimePrekey tr
      cases h1 : (DY.Libsignal.PQXDH.getKey b idx .oneTimePrekey).run tr with
      | mk o tr1 =>
        rw [h1] at hg hnone; dsimp only at hg hnone
        cases o with
        | none => exact hg
        | some sk =>
          dsimp only at hnone ⊢; rw [hg] at hnone ⊢
          rw [DY.Traceful.run_bind] at hnone ⊢
          have hpg := run_pqGuardTrace_tr_eq (fun tr' => !DY.Libsignal.PQXDH.opkUsedB tr' b (DY.DiffieHellman.dhPk sk)) tr
          cases h2 : (DY.Libsignal.PQXDH.guardTrace fun tr' => !DY.Libsignal.PQXDH.opkUsedB tr' b (DY.DiffieHellman.dhPk sk)).run tr with
          | mk o2 tr2 =>
            rw [h2] at hpg hnone; dsimp only at hpg hnone
            cases o2 with
            | none => exact hpg
            | some u =>
              dsimp only at hnone ⊢; rw [hpg] at hnone ⊢
              rw [DY.Traceful.run_bind] at hnone
              have he := run_logEvent_eq (PQXDHEvent.CompromisedOPK b (DY.DiffieHellman.dhPk sk)) tr
              cases h3 : (DY.ProtocolEvent.logEvent (PQXDHEvent.CompromisedOPK b (DY.DiffieHellman.dhPk sk))).run tr with
              | mk o3 tr3 =>
                rw [h3] at he hnone; dsimp only at he hnone; rw [he.1] at hnone
                rw [(run_sendMessage_eq sk _).1] at hnone; cases hnone
  have hemp : stepView s tr false = [] := by
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [stepView, hnext_eq, exposures, newIndices]
  rw [hemp] at hvis; cases hvis

private theorem step_cls_invisible_iff {s : Step} : s.cls = .invisible ↔ ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls]

private theorem stepsShiftOk_of_invisible :
    ∀ {pre : List Step} {tr : ExecTrace}, (∀ x ∈ pre, x.cls = .invisible) → StepsShiftOk pre tr
  | [], _, _ => trivial
  | s :: ss, tr, hinv => by
    obtain ⟨msg, rfl⟩ := step_cls_invisible_iff.mp (hinv s List.mem_cons_self)
    exact ⟨trivial, fun h => False.elim (h rfl),
      stepsShiftOk_of_invisible (fun x hx => hinv x (List.mem_cons_of_mem _ hx))⟩

/-- Every legacy `MatchesEventsAt` run automatically satisfies `StepsShiftOk`. -/
theorem stepsShiftOk_of_matchesEventsAt {interp : ExternInterpretation} {r0 : ProtocolSetup}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} {initIds : Option BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAt interp r0 S0 g0 initIds tr ss evs vis) :
    StepsShiftOk ss tr := by
  induction hm with
  | nil hinv => exact stepsShiftOk_of_invisible hinv
  | @run1 _ tr' pre s ss' ev evs' v vs hpre hRun _ ih =>
    rw [stepsShiftOk_append]
    refine ⟨stepsShiftOk_of_invisible hpre, ?_, (fun _ => hRun.2.2.2.2.1), ih⟩
    have hfits := hRun.2.2.1
    have hok := hRun.2.2.2.2.1
    cases s with
    | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _ | messageEncrypt _ _ _ _
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ => trivial
    | messageEncryptAbort me si =>
      exact False.elim (by
        have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si (runSteps pre tr')
        rw [hf] at hok; cases hok)
    | _ => cases ev.cmd <;> exact False.elim hfits
  | run0 hpre _ _ ih =>
    rw [stepsShiftOk_append]
    exact ⟨stepsShiftOk_of_invisible hpre, ih⟩
  | @env _ _ pre s ss' ev evs' v vs hpre hEnv _ ih =>
    rw [stepsShiftOk_append]
    refine ⟨stepsShiftOk_of_invisible hpre, ?_, ?_, ih⟩
    · cases ev with
      | leak p k =>
        have hl := hEnv.2.1
        cases s <;> trivial
      | breakDH => rw [hEnv.1]; trivial
      | breakKEM => rw [hEnv.1]; trivial
      | invertDH _ _ => obtain ⟨_, rfl, _⟩ := hEnv; trivial
      | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hEnv; trivial
      | registerCorrupt _ _ => exact False.elim hEnv
    · intro _
      cases ev with
      | leak p k =>
        obtain ⟨_, hl, _, hvis, v, hv, _⟩ := hEnv
        rw [hv] at hvis
        cases s with
        | exposeKey me idx kc =>
          exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj.expose_ok_of_stepView_cons
            (Or.inl ⟨me, idx, kc, rfl⟩) hvis.symm
        | exposeSpqr me idx =>
          exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj.expose_ok_of_stepView_cons
            (Or.inr (Or.inl ⟨me, idx, rfl⟩)) hvis.symm
        | exposeSkipped idx =>
          exact BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj.expose_ok_of_stepView_cons
            (Or.inr (Or.inr ⟨idx, rfl⟩)) hvis.symm
        | compromiseIK q idx => exact compromise_ok_of_stepView_cons (Or.inl ⟨q, idx, rfl⟩) hvis.symm
        | compromiseSPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inl ⟨q, idx, rfl⟩)) hvis.symm
        | compromisePQSPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inr (Or.inl ⟨q, idx, rfl⟩))) hvis.symm
        | compromiseOPK q idx => exact compromise_ok_of_stepView_cons (Or.inr (Or.inr (Or.inr ⟨q, idx, rfl⟩))) hvis.symm
        | _ => exact False.elim hl
      | breakDH =>
        rw [hEnv.1]; unfold Step.ok Step.toInput
        exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakDH.reachability () _).trans
          (by dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, DY.Libsignal.PQXDH.breakDH]; rw [(run_logEvent_eq PQXDHEvent.BrokenDH _).1]; rfl)
      | breakKEM =>
        rw [hEnv.1]; unfold Step.ok Step.toInput
        exact (stepIn_ok_eq DY.Libsignal.PQXDH.breakKEM.reachability () _).trans
          (by dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, DY.Libsignal.PQXDH.breakKEM]; rw [(run_logEvent_eq PQXDHEvent.BrokenKEM _).1]; rfl)
      | invertDH _ _ => obtain ⟨_, rfl, hok, _⟩ := hEnv; exact hok
      | invertKEM _ _ => obtain ⟨_, rfl, hok, _⟩ := hEnv; exact hok
      | registerCorrupt _ _ => exact False.elim hEnv

/-- Computable checker verifying that every Bob exit-0 pre-key `recv` whose base key appeared
earlier in `evs` still has that base key active on disk (`ActiveBobBaseKeyMatchesKg`). Closed in
`< 1 ms` by `decide +kernel` on every bug trace (including `.clear "alice"`, multiple
`bobStart`s, and promoted pre-key replays). -/
@[expose] def checkBobBaseKeyConsistentAt (ks : KeygenSetup)
    (bobBk : Option HwBytes) (seenBks : List HwBytes) : List CliEventKg → Bool
  | [] => true
  | .clear p :: rest =>
    checkBobBaseKeyConsistentAt ks (nextBobBaseKeyKg ks bobBk (.clear p)) seenBks rest
  | .env _ :: rest =>
    checkBobBaseKeyConsistentAt ks bobBk seenBks rest
  | .run ev :: rest =>
    let okCur :=
      match ev.exit, ev.cmd with
      | some (0, _), .recv _ =>
        if ev.party = ks.bob then
          match parsePreKeyWire ev.input with
          | some p =>
            if seenBks.contains (p.baseKey.take 33) then
              (bobBk == some (p.baseKey.take 33)) && (p.version == 4)
            else true
          | none => true
        else true
      | _, _ => true
    let seenBks' :=
      match ev.exit, ev.cmd with
      | some (0, _), .recv _ =>
        if ev.party = ks.bob then
          match parsePreKeyWire ev.input with
          | some p => p.baseKey.take 33 :: seenBks
          | none => seenBks
        else seenBks
      | _, _ => seenBks
    okCur && checkBobBaseKeyConsistentAt ks (nextBobBaseKeyKg ks bobBk (.run ev)) seenBks' rest

@[expose] def checkBobBaseKeyConsistent (ks : KeygenSetup) (evs : List CliEventKg) : Bool :=
  checkBobBaseKeyConsistentAt ks none [] evs

theorem checkBobBaseKeyConsistentAt_prefix (ks : KeygenSetup) :
    ∀ (evs₁ evs₂ : List CliEventKg) (bobBk : Option HwBytes) (seenBks : List HwBytes),
      checkBobBaseKeyConsistentAt ks bobBk seenBks (evs₁ ++ evs₂) = true →
      checkBobBaseKeyConsistentAt ks bobBk seenBks evs₁ = true
  | [], _, _, _, _ => rfl
  | .clear p :: rest, evs₂, bobBk, seenBks, h =>
    checkBobBaseKeyConsistentAt_prefix ks rest evs₂ _ seenBks h
  | .env e :: rest, evs₂, bobBk, seenBks, h =>
    checkBobBaseKeyConsistentAt_prefix ks rest evs₂ bobBk seenBks h
  | .run ev :: rest, evs₂, bobBk, seenBks, h => by
    simp only [List.cons_append, checkBobBaseKeyConsistentAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkBobBaseKeyConsistentAt_prefix ks rest evs₂ _ _ h.2⟩

theorem checkBobBaseKeyConsistent_prefix {ks : KeygenSetup} {evs₁ evs₂ : List CliEventKg}
    (h : checkBobBaseKeyConsistent ks (evs₁ ++ evs₂) = true) :
    checkBobBaseKeyConsistent ks evs₁ = true :=
  checkBobBaseKeyConsistentAt_prefix ks evs₁ evs₂ none [] h

/-! ### Lifting `GhostAndSemMatchSetup` and `GhostWF` -/

theorem ghostAndSemMatchKeygenSetup_shiftGhost
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost}
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    GhostAndSemMatchKeygenSetup interp CryptoGames.MLKEM.kyber1024KeyPair ks
      (realOpaqueSem interp) (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) := by
  obtain ⟨hA, hB, _, _, hnA, hnB, _, _, hikA, _, hikB, _, hspk, hopk, _⟩ := hcompat
  have hNe : ks.alice ≠ ks.bob := by rw [hA, hB]; decide
  have hNeR : ("alice" : Participant) ≠ "bob" := by decide
  have hrN := setupRandomsAtN_eq ks hNe hnA hnB
  have hr0 : setupRandomsAt (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if w.withOpk then [(22, 32)] else [] :=
    Symbolic.Swarm.CREF.b1_setupRandomsAt_eq _ hNeR
  constructor
  · intro p hp
    rw [hrN] at hp
    cases hw : w.withOpk
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [baseLen, extraDelta, Bool.false_eq_true, ↓reduceIte]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 := hgs0.1 (0, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (0 : Nat) < 22 by omega, ↓reduceIte,
          show ¬ ((0 = 11 ∨ 0 = 16 ∨ 0 = 17) ∧ 32 = 64) by omega]
        rw [h0]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikA]
      · have h5 := hgs0.1 (5, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (5 : Nat) < 22 by omega, ↓reduceIte,
          show ¬ ((5 = 11 ∨ 5 = 16 ∨ 5 = 17) ∧ 32 = 64) by omega]
        rw [h5]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikB]
      · have h10 := hgs0.1 (10, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (10 : Nat) < 22 by omega, ↓reduceIte,
          show ¬ ((10 = 11 ∨ 10 = 16 ∨ 10 = 17) ∧ 32 = 64) by omega]
        rw [h10]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hspk]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
    · simp only [hw, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [baseLen, extraDelta, ↓reduceIte]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 := hgs0.1 (0, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (0 : Nat) < 26 by omega, ↓reduceIte,
          show ¬ ((0 = 11 ∨ 0 = 16 ∨ 0 = 17) ∧ 32 = 64) by omega]
        rw [h0]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikA]
      · have h5 := hgs0.1 (5, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (5 : Nat) < 26 by omega, ↓reduceIte,
          show ¬ ((5 = 11 ∨ 5 = 16 ∨ 5 = 17) ∧ 32 = 64) by omega]
        rw [h5]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hikB]
      · have h10 := hgs0.1 (10, 32) (by rw [hr0]; simp)
        simp only [shiftGhost, show (10 : Nat) < 26 by omega, ↓reduceIte,
          show ¬ ((10 = 11 ∨ 10 = 16 ∨ 10 = 17) ∧ 32 = 64) by omega]
        rw [h10]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hspk]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · have h22 := hgs0.1 (22, 32) (by rw [hr0, hw]; simp)
        simp only [shiftGhost, show (22 : Nat) < 26 by omega, ↓reduceIte,
          show ¬ ((22 = 11 ∨ 22 = 16 ∨ 22 = 17) ∧ 32 = 64) by omega]
        rw [h22]; simp [compRecordsReal, PQXDHSpqrSetup.fresh, KeygenSetup.fresh, hnB, hw, hopk hw]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
      · simp [shiftGhost]
  · intro seed _
    refine ⟨rfl, fun ct hct => ?_⟩
    have hskLen : (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 :=
      kyber1024KeyPair_snd_length seed
    have hdec := hreal.2.2.2.2.2.2
      ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ ⟨ct, hct⟩
    dsimp only [DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg] at hdec
    have hvec1 : List.Vector.toList (⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ :
        List.Vector (BitVec 8) 3168) = (CryptoGames.MLKEM.kyber1024KeyPair seed).2 := rfl
    have hvec2 : List.Vector.toList (⟨ct, hct⟩ : List.Vector (BitVec 8) 1568) = ct := rfl
    rw [hvec1, hvec2] at hdec
    rw [hdec, Option.getD_some]
    dsimp only [realOpaqueSem, realKemDecap]
    simp only [hct, ↓reduceIte]
    have hv1 : CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2 =
        ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ :=
      Subtype.ext (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs.toByteVec_toList_of_length hskLen)
    have hv2 : CryptoGames.MLKEM.toByteVec 1568 ct = ⟨ct, hct⟩ :=
      Subtype.ext (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs.toByteVec_toList_of_length hct)
    rw [hv1, hv2]

private theorem shiftGhost_fresh_64_len (ks : KeygenSetup) {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    {ts : Nat} (hts : ts = 11 ∨ ts = 16 ∨ ts = 17) :
    (ks.fresh ts 64).length = 64 := by
  have hcoinsB : ks.coinsB.length = keygenCoinsLen ks.nB := hcompat.2.2.2.2.2.2.2.1
  have hge : 452 ≤ ks.coinsB.length := by rw [hcoinsB]; unfold keygenCoinsLen; omega
  rcases hts with rfl | rfl | rfl
  · simp [KeygenSetup.fresh, keygenSpkNonce, DY.Libsignal.Refinement.slice]; omega
  · simp [KeygenSetup.fresh, keygenLrKyberSeed, DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]
  · simp [KeygenSetup.fresh, keygenLrKyberNonce, DY.Libsignal.Refinement.slice]; omega

theorem ghostWFKeygen_shiftGhost
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {vis0 : List VisEntry}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hGwf0 : GhostWF g0 vis0)
    (hSendOk : ∀ v ∈ vis0, v.kind = .send →
      (v.layout = .preKeySend → ∀ ek ct msg, v.terms = [ek, ct, msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
      (v.layout = .whisper → ∀ msg, v.terms = [msg] →
        ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) :
    GhostWFKeygen ks (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk))) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  have hAaddr : ks.aliceAddr = ⟨aliceUuid, 1⟩ := hcompat.2.2.1
  have hBaddr : ks.bobAddr = ⟨bobUuid, 1⟩ := hcompat.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv hkind tsN n hn hmem
    rw [List.mem_map] at hv
    obtain ⟨v0, hv0, rfl⟩ := hv
    have hk0 : v0.kind = .rng := hkind
    dsimp only [shiftVisEntry] at hmem
    rw [List.mem_map] at hmem
    obtain ⟨t0, ht0, hteq⟩ := hmem
    have hvr := mapRandIdx_view?_rand (shiftIdx L₀ Δ) t0
    change (shiftTerm L₀ Δ t0).view? DY.Random.Random = _ at hvr
    rw [hteq] at hvr
    have hvr_lhs : (randTerm tsN n).view? DY.Random.Random = some ⟨tsN, n⟩ := by
      unfold randTerm; exact @DY.BytesView.view_pack _ DY.Random.Random _ _ ⟨tsN, n⟩
    rw [hvr_lhs] at hvr
    obtain ⟨r0, hr0, heq_r⟩ := Option.map_eq_some_iff.mp hvr.symm
    have hpack := DY.Bytes.pack_view? DY.Random.Random t0
    rw [hr0] at hpack
    have ht0_eq : t0 = randTerm r0.timestamp r0.size := hpack.symm
    have hts_eq : shiftIdx L₀ Δ r0.timestamp = tsN := congrArg DY.Random.Random.timestamp heq_r
    have hsz_eq : r0.size = n := congrArg DY.Random.Random.size heq_r
    subst hts_eq; subst hsz_eq; rw [ht0_eq] at ht0
    by_cases h11 : (r0.timestamp = 11 ∨ r0.timestamp = 16 ∨ r0.timestamp = 17) ∧ r0.size = 64
    · rcases h11 with ⟨hts, h64⟩
      have hlt : r0.timestamp < L₀ := by omega
      rw [shiftIdx_of_lt hlt, h64]
      change ((shiftGhost ks L₀ Δ g0).σ r0.timestamp 64).length = 64
      simp only [shiftGhost, hlt, ↓reduceIte, hts, and_self]
      exact shiftGhost_fresh_64_len ks hcompat hts
    · rw [shiftGhost_sigma_shiftIdx ks g0 h11]
      exact hGwf0.1 v0 hv0 hk0 r0.timestamp r0.size hn ht0
  · intro t
    rw [hAaddr, hBaddr]
    exact hGwf0.2.1 (ShiftLiftCore.unshiftTerm L₀ Δ t)
  · intro v hv hkind
    rw [List.mem_map] at hv
    obtain ⟨v0, hv0, rfl⟩ := hv
    have hk0 : v0.kind = .send := hkind
    have hsok := hSendOk v0 hv0 hk0
    rw [hAaddr, hBaddr]
    constructor
    · intro hlay ek ct msg pm hterms hparse
      have hlay0 : v0.layout = .preKeySend := by
        cases hl : v0.layout <;> simp [shiftVisEntry, shiftVisLayout, hl] at hlay ⊢
      dsimp only [shiftVisEntry] at hterms
      rcases hv0t : v0.terms with _ | ⟨ek0, _ | ⟨ct0, _ | ⟨msg0, rest⟩⟩⟩ <;>
        simp [hv0t] at hterms
      · cases rest <;> simp at hterms
        rcases hterms with ⟨rfl, rfl, rfl⟩
        obtain ⟨pm0, hpm0, hmac0, hwdh0⟩ := hsok.1 hlay0 ek0 ct0 msg0 hv0t
        have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hpm0 hmac0
        rw [hpN] at hparse; injection hparse with hpm_eq; subst hpm_eq
        dsimp only [shiftTRSignalMsg]
        rw [shiftGhost_addr_shiftTerm ks L₀ Δ g0 hwdh0]
        exact (hGwf0.2.2 v0 hv0 hk0).1 hlay0 ek0 ct0 msg0 pm0 hv0t hpm0
    · intro hlay msg pm hterms hparse
      have hlay0 : v0.layout = .whisper := by
        cases hl : v0.layout <;> simp [shiftVisEntry, shiftVisLayout, hl] at hlay ⊢
      dsimp only [shiftVisEntry] at hterms
      rcases hv0t : v0.terms with _ | ⟨msg0, rest⟩ <;> simp [hv0t] at hterms
      · cases rest <;> simp at hterms
        subst hterms
        obtain ⟨pm0, hpm0, hmac0, hwdh0⟩ := hsok.2 hlay0 msg0 hv0t
        have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hpm0 hmac0
        rw [hpN] at hparse; injection hparse with hpm_eq; subst hpm_eq
        dsimp only [shiftTRSignalMsg]
        rw [shiftGhost_addr_shiftTerm ks L₀ Δ g0 hwdh0]
        exact (hGwf0.2.2 v0 hv0 hk0).2 hlay0 msg0 pm0 hv0t hpm0

/-! ### Lifting `recvRepresentationsOn` and `preKeyRepresentationsOn` -/

private theorem gamma_patch_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} {S : OpaqueSymbolSemantics} {g : Ghost} (t : DY.Bytes) :
    gamma (patchInterpForKeygen interp w seedB) S g t = gamma interp S g t := by
  unfold gamma; rw [gamma'_patchInterpForKeygen]

private theorem g0_sigma_11_16_17_of_match {interp : ExternInterpretation} {ks : KeygenSetup}
    {w : PQXDHSpqrSetup} {g0 : Ghost}
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    g0.σ 11 64 = fillFresh 11 64 ∧
    g0.σ 16 64 = fillFresh 16 64 ∧
    g0.σ 17 64 = fillFresh 17 64 := by
  have hNeR : ("alice" : Participant) ≠ "bob" := by decide
  have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq
    (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) hNeR
  refine ⟨?_, ?_, ?_⟩
  · have := hgs0.1 (11, 64) (by rw [hr0]; simp)
    simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using this
  · have := hgs0.1 (16, 64) (by rw [hr0]; simp)
    simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using this
  · have := hgs0.1 (17, 64) (by rw [hr0]; simp)
    simpa [compRecordsReal, PQXDHSpqrSetup.fresh] using this

/-- Lifts `t0 ∈ recvRepresentationsOn` on `tr0` to `shiftTerm L₀ Δ t0 ∈ recvRepresentationsOnKg`
on `trN`. -/
theorem recvRep_mem_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {g0 : Ghost} {tr0 trN : ExecTrace} {body : HwBytes} {t0 : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hs0 : StrictShiftSafe t0)
    (hmac : ∀ msg, parseTrSignalMsg t0 = some msg → MacLenOk msg.mac)
    (ht0 : t0 ∈ recvRepresentationsOn (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (bridgeSem interp ks) g0 tr0 body) :
    shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0 ∈
      recvRepresentationsOnKg interp (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN body := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  obtain ⟨hK0, hgam0, hsome0, hfaith0⟩ := ht0
  have hbase_dh : ∀ b, tr0.BaseAttackerKnows b → DhNormalized b := fun b hb =>
    let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi
  have hdh0 : DhNormalized t0 := dhNormalized_of_attackerKnows hbase_dh hK0
  obtain ⟨msg0, hp0⟩ := Option.isSome_iff_exists.mp hsome0
  have hdh_msg := dhNormalized_parseTrSignalMsg hdh0 hp0
  have hs_msg := strictShiftSafe_parseTrSignalMsg hp0 hs0
  have hpN : parseTrSignalMsg (shiftTerm L₀ Δ t0) = some (shiftTRSignalMsg L₀ Δ msg0) :=
    shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp0 (hmac msg0 hp0)
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (bridgeSem interp ks) g0 u := by
    intro u hdu hsu
    rw [gamma_patch_eq]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  refine ⟨shiftTerm_attackerKnows hr hK0, (hgam_eq hdh0 hs0).trans hgam0, by rw [hpN]; rfl, ?_⟩
  intro msgN hpN'
  rw [hpN] at hpN'; injection hpN' with hm_eq; subst hm_eq
  obtain ⟨hw, hm, hns, hdec⟩ := hfaith0 msg0 hp0
  dsimp only [shiftTRSignalMsg]
  refine ⟨(hgam_eq hdh_msg.1 hs_msg.1).trans hw,
    (hgam_eq hdh_msg.2.1 hs_msg.2.1).trans hm,
    by rw [spqrHeadedKg_shiftTerm]; exact hns,
    fun m hmTry => ?_⟩
  obtain ⟨hct, hrk, hpq, hctr, hver⟩ := hdec m hmTry
  exact ⟨(hgam_eq hdh_msg.2.2.2.1 hs_msg.2.2.2.1).trans hct,
    (hgam_eq hdh_msg.2.2.1 hs_msg.2.2.1).trans hrk,
    (hgam_eq hdh_msg.2.2.2.2 hs_msg.2.2.2.2).trans hpq, hctr, hver⟩

/-- Lifts `x0 ∈ preKeyRepresentationsOn` on `(tr0, b0)` to `PreKeyRepKg` on `(trN, bKg)` under
aligned pre-key wire fields. -/
theorem preKeyRep_mem_of_shift
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {bKg b0 : HwBytes} {x0 : PreKeyRep}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hek_s : StrictShiftSafe x0.ek) (hct_s : StrictShiftSafe x0.ct) (hmsg_s : StrictShiftSafe x0.msg)
    (hmac : ∀ msg, parseTrSignalMsg x0.msg = some msg → MacLenOk msg.mac)
    (hwire : ∀ p0, parsePreKeyWire b0 = some p0 → p0.version = 4 →
      ∃ pKg, parsePreKeyWire bKg = some pKg ∧
        pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
        pKg.message = p0.message ∧ pKg.version = p0.version ∧
        pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
        pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId)))
    (hx0 : x0 ∈ preKeyRepresentationsOn (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 b0) :
    (⟨shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ek,
      shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.ct,
      shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) x0.msg⟩ : PreKeyRepKg) ∈
      preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN bKg := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  obtain ⟨hKek, hKct, hKmsg, hmatch0, p0', hp0', hinner0⟩ := hx0
  obtain ⟨p0, hp0, hbk0, hct0, hmsg0, hver0, _, _, hik0, _⟩ := hmatch0
  have hp_same : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0)
  subst p0'
  obtain ⟨pKg, hpKg, hbk_eq, hct_eq, hmsg_eq, hver_eq, hik_eq, hinner_eq, hspk_eq, hkpk_eq, hopk_cases⟩ :=
    hwire p0 hp0 hver0
  have hbase_dh : ∀ b, tr0.BaseAttackerKnows b → DhNormalized b := fun b hb =>
    let ⟨i, hi⟩ := hr.base_knows b hb; hr.net_dh i b hi
  have hdh_ek := dhNormalized_of_attackerKnows hbase_dh hKek
  have hdh_ct := dhNormalized_of_attackerKnows hbase_dh hKct
  have hdh_msg := dhNormalized_of_attackerKnows hbase_dh hKmsg
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ u) =
      gamma (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) (bridgeSem interp ks) g0 u := by
    intro u hdu hsu
    rw [gamma_patch_eq]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  have hikA_eq : keygenIkSec ks.coinsA =
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w).ikASecBytes := by
    have h1 := hcompat.2.2.2.2.2.2.2.2.1
    have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (show ("alice" : Participant) ≠ "bob" by decide)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
      DY.Libsignal.Composed.Refinement.secretBytes
    rw [hr0]
    simp [compRecordsReal, PQXDHSpqrSetup.fresh, h1]
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  refine ⟨shiftTerm_attackerKnows hr hKek, shiftTerm_attackerKnows hr hKct,
    shiftTerm_attackerKnows hr hKmsg, ?_, pKg, hpKg, ?_⟩
  · refine ⟨pKg, hpKg, by rw [hbk_eq, hgam_eq hdh_ek hek_s]; exact hbk0,
      by rw [hct_eq, hgam_eq hdh_ct hct_s]; exact hct0,
      by rw [hmsg_eq, hgam_eq hdh_msg hmsg_s]; exact hmsg0,
      hver_eq.trans hver0, hspk_eq,
      ⟨1#32, hkpk_eq, by decide, by simp [hnB]⟩,
      by rw [hik_eq, hikA_eq, ← patchInterpForKeygen_pubBytes]; exact hik0, ?_⟩
    rcases hopk_cases with ⟨hpKg_none, _⟩ | ⟨hw, hpKg_one, _⟩
    · exact ⟨false, pKg, hpKg, hpKg_none⟩
    · exact ⟨true, pKg, hpKg, 1#32, hpKg_one, by decide, by simp [hnB, hw]⟩
  · obtain ⟨msg0, hp_m0, hw, hm, hns, hct, hrk, hpq, hctr, hver⟩ := hinner0
    have hdh_m0 := dhNormalized_parseTrSignalMsg hdh_msg hp_m0
    have hs_m0 := strictShiftSafe_parseTrSignalMsg hp_m0 hmsg_s
    refine ⟨shiftTRSignalMsg L₀ Δ msg0,
      shiftTerm_parseTrSignalMsg_of_macLenOk L₀ Δ hp_m0 (hmac msg0 hp_m0),
      by dsimp only [shiftTRSignalMsg]; rw [hmsg_eq, hgam_eq hdh_m0.1 hs_m0.1]; exact hw,
      by dsimp only [shiftTRSignalMsg]; rw [hmsg_eq, hgam_eq hdh_m0.2.1 hs_m0.2.1]; exact hm,
      by dsimp only [shiftTRSignalMsg]; rw [spqrHeadedKg_shiftTerm]; exact hns,
      by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.2.1 hs_m0.2.2.2.1]; exact hct,
      by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.1 hs_m0.2.2.1]; exact hrk,
      by dsimp only [shiftTRSignalMsg]; rw [hinner_eq, hgam_eq hdh_m0.2.2.2.2 hs_m0.2.2.2.2]; exact hpq,
      by rw [hinner_eq]; exact hctr,
      by rw [hinner_eq]; exact hver⟩

/-! ## 4. Main `ExplainsKeygen` Lift, `vis` Uniqueness, and `ModelAccepts` Lift -/

private theorem checkRunEventCompat_recv_prekey {w : PQXDHSpqrSetup}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    {evKg ev0 : RunEvent} {peer : CryptoVerification.SignalSession.Address}
    (hcmd : evKg.cmd = .recv peer)
    (hexit : ∃ out, evKg.exit = some (0, out))
    (hchk : checkRunEventCompat w idsKg ids0 evKg ev0 = true) :
    (∀ p0, parsePreKeyWire ev0.input = some p0 → p0.version = 4 →
      evKg.party = "bob" ∧
      ∃ pKg, parsePreKeyWire evKg.input = some pKg ∧
        pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
        pKg.message = p0.message ∧ pKg.version = p0.version ∧
        pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
        pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))) ∧
    (∀ pKg, parsePreKeyWire evKg.input = some pKg → pKg.version = 4 →
      evKg.party = "bob" ∧
      ∃ p0, parsePreKeyWire ev0.input = some p0 ∧
        pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
        pKg.message = p0.message ∧ pKg.version = p0.version ∧
        pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
        pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))) := by
  unfold checkRunEventCompat at hchk
  rw [hcmd] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, hrec⟩⟩ := hchk
  obtain ⟨out, hout⟩ := hexit
  by_cases hin : evKg.input = ev0.input
  · simp only [hin, ↓reduceIte] at hrec
    constructor
    · intro p0 hp0 hver0
      rw [hp0] at hrec
      simp only [hout, Option.map_some, bne_self_eq_false, Bool.false_or, hver0,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrec
      obtain ⟨⟨⟨⟨⟨hp, hspk1⟩, _⟩, hkpk1⟩, _⟩, hopk⟩ := hrec
      refine ⟨hp, p0, by rw [hin]; exact hp0, rfl, rfl, rfl, rfl, rfl, rfl, hspk1, hkpk1, ?_⟩
      rcases hopk with hn | ⟨⟨hw, h1⟩, hw1⟩
      · exact Or.inl ⟨hn, hn⟩
      · exact Or.inr ⟨hw, h1, hw1⟩
    · intro pKg hpKg hverKg
      rw [hin] at hpKg
      rw [hpKg] at hrec
      simp only [hout, Option.map_some, bne_self_eq_false, Bool.false_or, hverKg,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrec
      obtain ⟨⟨⟨⟨⟨hp, hspk1⟩, _⟩, hkpk1⟩, _⟩, hopk⟩ := hrec
      refine ⟨hp, pKg, hpKg, rfl, rfl, rfl, rfl, rfl, rfl, hspk1, hkpk1, ?_⟩
      rcases hopk with hn | ⟨⟨hw, h1⟩, hw1⟩
      · exact Or.inl ⟨hn, hn⟩
      · exact Or.inr ⟨hw, h1, hw1⟩
  · simp only [hin, ↓reduceIte] at hrec
    cases hpkKg : parsePreKeyWire evKg.input with
    | none => rw [hpkKg] at hrec; cases hrec
    | some pKg =>
      cases hpk0 : parsePreKeyWire ev0.input with
      | none => rw [hpkKg, hpk0] at hrec; cases hrec
      | some p0 =>
        rw [hpkKg, hpk0] at hrec
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrec
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hbk⟩, hct⟩, hmsg⟩, hver⟩, hik⟩, hinner⟩, hspk1⟩, _⟩, hkpk1⟩, _⟩, hopk⟩ := hrec
        constructor
        · intro p0' hp0' _
          injection hp0' with he; subst he
          refine ⟨hp, pKg, rfl, hbk, hct, hmsg, hver, hik, hinner, hspk1, hkpk1, ?_⟩
          rcases hopk with ⟨h1, h2⟩ | ⟨⟨hw, h1⟩, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨hw, h1, h2⟩
        · intro pKg' hpKg' _
          injection hpKg' with he; subst he
          refine ⟨hp, p0, rfl, hbk, hct, hmsg, hver, hik, hinner, hspk1, hkpk1, ?_⟩
          rcases hopk with ⟨h1, h2⟩ | ⟨⟨hw, h1⟩, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨hw, h1, h2⟩

private theorem parsePreKeyWire_head_eq {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) : b.head? = some wirePrekeyTag := by
  unfold parsePreKeyWire at hp
  cases b with
  | nil => cases hp
  | cons tag body =>
    dsimp only at hp
    split at hp
    · next ht => simp [ht]
    · cases hp

private theorem preKeyWire_head (preKeyId : Option (BitVec 32)) (spkId kpkId regId : BitVec 32)
    (ik ek ct msg : HwBytes) :
    (preKeyWire preKeyId spkId kpkId regId ik ek ct msg).head? = some wirePrekeyTag := rfl

/-- Core lockstep induction lifting `MatchesEventsAt` to `MatchesEventsAtKeygen`, simultaneously
collecting `SendMacOk` for `GhostWFKeygen`. -/
private theorem matchesEventsAtKeygen_of_shift_aux
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0) :
    ∀ (evsKg : List CliEventKg) (evs0 : List CliEvent)
      (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds)
      (bobBk : Option HwBytes) (seenBks : List HwBytes)
      (tr0 trN : ExecTrace) (ss0 : List Step) (vis0 : List VisEntry),
      checkEventsCompatAt ks w idsKg ids0 evsKg evs0 = true →
      checkBobBaseKeyConsistentAt ks bobBk seenBks evsKg = true →
      ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN →
      TraceShiftSafe (baseLen w.withOpk) tr0 →
      StepsWF ss0 tr0 →
      StepsNetSafe ss0 →
      (∀ bk, bobBk = some bk →
        ∃ ek ∈ bobDoneBaseKeys tr0, ecKey (gamma interp (bridgeSem interp ks) g0 ek) = bk) →
      (∀ ek ∈ bobDoneBaseKeys tr0,
        ecKey (gamma interp (bridgeSem interp ks) g0 ek) ∈ seenBks) →
      MatchesEventsAt (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 ids0 tr0 ss0 evs0 vis0 →
      MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) idsKg bobBk trN
        (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))) evsKg
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk))) ∧
      (∀ v ∈ vis0, v.kind = .send →
        (v.layout = .preKeySend → ∀ ek ct msg, v.terms = [ek, ct, msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
        (v.layout = .whisper → ∀ msg, v.terms = [msg] →
          ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire)) := by
  let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
  let r0 := compRecordsReal interp' w
  let S0 := bridgeSem interp ks
  let SN := realOpaqueSem interp
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  let gN := shiftGhost ks L₀ Δ g0
  have hL0 : 18 ≤ L₀ := by dsimp only [L₀, baseLen]; cases w.withOpk <;> decide
  obtain ⟨h11, h16, h17⟩ := g0_sigma_11_16_17_of_match hgs0
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hikA_eq : keygenIkSec ks.coinsA = w.aliceId := hcompat.2.2.2.2.2.2.2.2.1
  have hregA_eq : keygenRegId ks.coinsA = w.regIdA := hcompat.2.2.2.2.2.2.2.2.2.1
  have hgam_eq : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp' S0 g0 u := by
    intro u hdu hsu
    rw [gamma_patch_eq]
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  have hgam_eq0 : ∀ {u}, DhNormalized u → StrictShiftSafe u →
      gamma interp SN gN (shiftTerm L₀ Δ u) = gamma interp S0 g0 u := by
    intro u hdu hsu
    exact gamma_shiftTerm hc.1 hL0 h11 h16 h17 hdu (hsu interp ks g0)
  -- Helper: run invisible prefix `pre`
  have hRunPre : ∀ {pre : List Step} {tr0 trN : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) →
      ShiftTraceRel L₀ Δ tr0 trN →
      TraceShiftSafe L₀ tr0 →
      StepsWF pre tr0 →
      StepsNetSafe pre →
      ShiftTraceRel L₀ Δ (runSteps pre tr0) (runSteps (pre.map (shiftStep L₀ Δ)) trN) ∧
      TraceShiftSafe L₀ (runSteps pre tr0) ∧
      bobDoneBaseKeys (runSteps pre tr0) = bobDoneBaseKeys tr0 := by
    intro pre
    induction pre with
    | nil => intro tr0 trN _ hr hts _ _; exact ⟨hr, hts, rfl⟩
    | cons x xs ih =>
      intro tr0 trN hinv hr hts ⟨hpre, hloc, hwf⟩ hns
      obtain ⟨msg, rfl⟩ := step_cls_invisible_iff.mp (hinv x List.mem_cons_self)
      have ⟨hns_x, hns_xs⟩ := stepsNetSafe_cons.mp hns
      have ⟨_, _, _, hr'⟩ := sim_step (s := .network msg) hr trivial hpre hloc (fun h => False.elim (h rfl))
      have hts' := traceShiftSafe_step (s := .network msg) hts
        ⟨trivial, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
        hns_x (fun h => False.elim (h rfl))
      have hbd' := bobDoneBaseKeys_eq_of_ne_bobStart (tr0 := tr0) (s := .network msg)
        ⟨trivial, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
        (fun _ _ _ _ _ _ _ h => by cases h) (fun h => False.elim (h rfl))
      have ⟨hrf, htsf, hbdf⟩ := ih (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) hr' hts' hwf hns_xs
      exact ⟨hrf, htsf, hbdf.trans hbd'⟩
  -- Helper: `StepsWF` splits across `append`
  have hStepsWF_append : ∀ {xs ys : List Step} {tr : ExecTrace},
      StepsWF (xs ++ ys) tr ↔ StepsWF xs tr ∧ StepsWF ys (runSteps xs tr) := by
    intro xs; induction xs with
    | nil => intro _ _; simp [StepsWF, runSteps]
    | cons x xs ih => intro ys tr; simp only [List.cons_append, StepsWF, runSteps, ih, and_assoc]
  -- Helper: every `bobDoneBaseKeys` element on `tr0` is `DhNormalized` and `StrictShiftSafe`
  have hBdTermProps : ∀ {tr0 trN : ExecTrace} {ek : DY.Bytes},
      ShiftTraceRel L₀ Δ tr0 trN → TraceShiftSafe L₀ tr0 →
      ek ∈ bobDoneBaseKeys tr0 → DhNormalized ek ∧ StrictShiftSafe ek := by
    intro tr0 trN ek hr hts hek
    unfold bobDoneBaseKeys at hek
    rw [List.mem_filterMap] at hek
    obtain ⟨i, _, hi⟩ := hek
    cases hev : tr0.getEventAt PQXDHEvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi
      cases ev with
      | BobDone _ _ _ _ _ _ _ ek0 _ _ =>
        injection hi with he; subst he
        exact ⟨(hr.pqEv_dh i _ hev).2.2.2.2.2.1, (hts.pqEv_safe i _ hev).2.2.2.2.2.1⟩
      | _ => cases hi
  -- Induction on `evsKg`
  intro evsKg
  induction evsKg with
  | nil =>
    intro evs0 idsKg ids0 bobBk seenBks tr0 trN ss0 vis0 hEvC _ _ _ _ _ _ _ hm
    cases evs0 with
    | cons _ _ => simp [checkEventsCompatAt] at hEvC
    | nil =>
      cases hm with
      | nil hinv =>
        refine ⟨MatchesEventsAtKeygen.nil (fun x hx => ?_), fun _ h => nomatch h⟩
        rw [List.mem_map] at hx; obtain ⟨x0, hx0, rfl⟩ := hx
        rw [shiftStep_cls]; exact hinv x0 hx0
  | cons evKg restKg ih =>
    intro evs0 idsKg ids0 bobBk seenBks tr0 trN ss0 vis0 hEvC hBkC hr hts hwf hns hBkInv hSeen hm
    cases evKg with
    | clear p =>
      simp only [checkEventsCompatAt] at hEvC
      simp only [checkBobBaseKeyConsistentAt] at hBkC
      have hBkInv' : ∀ bk, nextBobBaseKeyKg ks bobBk (.clear p) = some bk →
          ∃ ek ∈ bobDoneBaseKeys tr0, ecKey (gamma interp S0 g0 ek) = bk := by
        intro bk hbk
        dsimp only [nextBobBaseKeyKg] at hbk
        split at hbk
        · cases hbk
        · exact hBkInv bk hbk
      have ⟨hmN, hSend⟩ := ih evs0 idsKg ids0 (nextBobBaseKeyKg ks bobBk (.clear p)) seenBks
        tr0 trN ss0 vis0 hEvC hBkC hr hts hwf hns hBkInv' hSeen hm
      exact ⟨MatchesEventsAtKeygen.clear hmN, hSend⟩
    | env eKg =>
      cases evs0 with
      | nil => simp [checkEventsCompatAt] at hEvC
      | cons e0' rest0 =>
        cases e0' with
        | run _ => simp [checkEventsCompatAt] at hEvC
        | env e0 =>
          simp only [checkEventsCompatAt, Bool.and_eq_true] at hEvC
          obtain ⟨⟨heq_e, hclean⟩, hEvRest⟩ := hEvC
          have he_eq : eKg = e0 := envEventEq_eq_true_iff.mp heq_e
          subst he_eq
          simp only [checkBobBaseKeyConsistentAt] at hBkC
          cases hm with
          | env hpre hEnv hRest =>
            rename_i pre s ss' v vs
            obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := hStepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_s_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns_s_ss
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            -- From `checkEnvEventClean ks w eKg = true`, `eKg = .leak p k` with `k.length ≠ 3169`
            cases eKg with
            | breakDH | breakKEM | invertDH _ _ | invertKEM _ _ | registerCorrupt _ _ =>
              simp [checkEnvEventClean] at hclean
            | leak p k =>
              have hcl_k : k.length ≠ 3169 := by
                unfold checkEnvEventClean at hclean
                simp only [Bool.and_eq_true, bne_iff_ne] at hclean
                exact hclean.1
              have hsh_all := stepsShiftOk_of_matchesEventsAt (MatchesEventsAt.env hpre hEnv hRest)
              obtain ⟨hcls_s, hleak_s, hparty_s, hvis_s, v0, hv0_eq, hbme0⟩ := hEnv
              obtain ⟨_, hsh_s, hok_s, _⟩ := stepsShiftOk_append.mp hsh_all
              have hok_s_t : s.ok (runSteps pre tr0) = true := hok_s (by rw [hcls_s]; decide)
              -- Rule out `compromisePQSPK` via `k.length ≠ 3169`
              have hne_pq : ∀ b idx, s ≠ .compromisePQSPK b idx := by
                intro b idx hseq; subst hseq
                -- If `compromisePQSPK`, `exposures` emits `.leakPq true`, so `BytesMatchEntry` gives `k = w.kyberSec` (length 3169)
                have ho : ((DY.Libsignal.PQXDH.compromisePQSPK b idx).run (runSteps pre tr0)).1.isSome = true := by
                  unfold Step.ok Step.toInput at hok_s_t
                  rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) _] at hok_s_t
                obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
                unfold DY.Libsignal.PQXDH.compromisePQSPK at hrun
                obtain ⟨sk, h1, h2, ht1⟩ := run_bind_some hrun
                obtain ⟨_, htrk⟩ := run_getKey_some h1; rw [htrk] at h2 ht1
                obtain ⟨_, h3, _, ht2⟩ := run_bind_some h2
                have hnext : (Step.compromisePQSPK b idx).next (runSteps pre tr0) =
                    ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk) := by
                  have hn : (Step.compromisePQSPK b idx).next (runSteps pre tr0) =
                      ((DY.Libsignal.PQXDH.compromisePQSPK b idx).run (runSteps pre tr0)).2.val := by
                    unfold Step.next Step.toInput
                    exact stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) _
                  rw [hn]; unfold DY.Libsignal.PQXDH.compromisePQSPK
                  rw [ht1, ht2, (run_logEvent_eq _ _).2, (run_sendMessage_eq sk _).2]
                have hvis_eq : stepView (Step.compromisePQSPK b idx) (runSteps pre tr0) false =
                    [⟨.leak, [sk], .leakPq true, some (runSteps pre tr0).length⟩] := by
                  unfold stepView; rw [hnext]; dsimp only [List.nil_append]
                  have hni : newIndices (runSteps pre tr0) (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)) =
                      [(runSteps pre tr0).length, (runSteps pre tr0).length + 1] := by
                    unfold newIndices
                    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
                    have hsub : (runSteps pre tr0).length + 1 + 1 - (runSteps pre tr0).length = 2 := by omega
                    rw [hsub]; rfl
                  unfold exposures; rw [hni]
                  have hlen1 : ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).length =
                      (runSteps pre tr0).length + 1 := by
                    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
                  have hpq1 : DY.Libsignal.Composed.Refinement.pqExposureAt (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk))
                      (runSteps pre tr0).length = some ⟨.leak, [sk], .leakPq true, some (runSteps pre tr0).length⟩ := by
                    unfold DY.Libsignal.Composed.Refinement.pqExposureAt
                    rw [DY.Trace.getEventAt_eq_1, DY.Trace.getMessageSentAt_eq_1]
                    have he1 : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                        (runSteps pre tr0).length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
                        some (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk))) := by
                      rw [at?_append_of_lt _ _ (by rw [hlen1]; omega), at?_append_eq]
                    have hm1 : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                        ((runSteps pre tr0).length + 1) : Option DY.Network.ExecEntryT) = some (NetE sk) := by
                      rw [← hlen1]; exact at?_append_eq _ _
                    rw [he1, hm1]; rfl
                  have hpq2 : DY.Libsignal.Composed.Refinement.pqExposureAt (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk))
                      ((runSteps pre tr0).length + 1) = none := by
                    unfold DY.Libsignal.Composed.Refinement.pqExposureAt
                    rw [DY.Trace.getEventAt_eq_1, ← hlen1]
                    have hnot : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                        ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).length :
                        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
                      cases hat : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                          ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).length :
                          Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
                      | none => rfl
                      | some e =>
                        rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
                        · omega
                        · cases hp
                    rw [hnot]
                  have htr1 : DY.Libsignal.Composed.Refinement.trExposureAt (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk))
                      (runSteps pre tr0).length = none := by
                    unfold DY.Libsignal.Composed.Refinement.trExposureAt
                    rw [DY.Trace.getEventAt_eq_1]
                    have hnot : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                        (runSteps pre tr0).length : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
                      rw [at?_append_of_lt _ _ (by rw [hlen1]; omega)]
                      cases hat : (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).at?
                          (runSteps pre tr0).length : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
                      | none => rfl
                      | some e =>
                        rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
                        · omega
                        · cases hp
                    rw [hnot]
                  have htr2 : DY.Libsignal.Composed.Refinement.trExposureAt (((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk))
                      ((runSteps pre tr0).length + 1) = none := by
                    unfold DY.Libsignal.Composed.Refinement.trExposureAt
                    rw [DY.Trace.getEventAt_eq_1, ← hlen1]
                    have hnot : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                        ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).length :
                        Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by
                      cases hat : ((((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk)).at?
                          ((runSteps pre tr0).append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).length :
                          Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
                      | none => rfl
                      | some e =>
                        rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
                        · omega
                        · cases hp
                    rw [hnot]
                  simp [hpq1, hpq2, htr1, htr2]
                rw [hv0_eq] at hvis_s
                have hv0_is := (List.cons.inj (hvis_s.trans hvis_eq)).1
                subst hv0_is
                have hk_eq : k = w.kyberSec := hbme0.2
                have hpl : w.Plausible := hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                exact hcl_k (by rw [hk_eq]; exact hpl.2.2.2.2.2.2.1)
              have hcl_s : IsCleanShiftStep s :=
                ⟨hsh_s, hne_pq, (fun _ h => by subst h; cases hleak_s), (fun _ h => by subst h; cases hleak_s)⟩
              have ⟨_, _, hokN, hr_s⟩ := sim_step hr_pre hsh_s hpre_s hloc_s (fun _ => hok_s_t)
              have hts_s := traceShiftSafe_step hts_pre hcl_s hns_s (fun _ => hok_s_t)
              have hbd_s := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by subst h; cases hleak_s) (fun _ => hok_s_t)
              -- Lift `BytesMatchEntry` on `v0` (which is a `.leak` entry from `exposures`)
              have hv0_props : ∀ t ∈ v0.terms, DhNormalized t ∧ StrictShiftSafe t := by
                intro t ht
                have hmem_exp : v0 ∈ exposures (runSteps pre tr0) (s.next (runSteps pre tr0)) := by
                  have h1 : v0 ∈ stepView s (runSteps pre tr0) false := by rw [← hvis_s, hv0_eq]; exact List.mem_cons_self
                  cases s <;> first | exact False.elim hleak_s | (simp only [stepView, hok_s_t, ↓reduceIte, List.nil_append] at h1; exact h1)
                unfold exposures at hmem_exp
                rcases List.mem_append.mp hmem_exp with hpq | htr
                · rw [List.mem_filterMap] at hpq
                  obtain ⟨j, _, hj⟩ := hpq
                  unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
                  cases hev : (s.next (runSteps pre tr0)).getEventAt PQXDHEvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases hnet : (s.next (runSteps pre tr0)).getMessageSentAt (j + 1) with
                    | none =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> simp at ht
                    | some m =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> (
                        simp only [Option.toList_some, List.mem_singleton] at ht
                        subst ht
                        exact ⟨hr_s.net_dh _ _ hnet, hts_s.net_safe _ _ hnet⟩)
                · rw [List.mem_filterMap] at htr
                  obtain ⟨j, _, hj⟩ := htr
                  unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
                  cases hev : (s.next (runSteps pre tr0)).getEventAt TREvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases hnet : (s.next (runSteps pre tr0)).getMessageSentAt (j + 1) with
                    | none =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> simp at ht
                    | some m =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> (
                        simp only [Option.toList_some, List.mem_singleton] at ht
                        subst ht
                        exact ⟨hr_s.net_dh _ _ hnet, hts_s.net_safe _ _ hnet⟩)
              have hv0_layout : v0.layout = .leakPq false ∨ v0.layout = .leakRecord := by
                have hmem_exp : v0 ∈ exposures (runSteps pre tr0) (s.next (runSteps pre tr0)) := by
                  have h1 : v0 ∈ stepView s (runSteps pre tr0) false := by rw [← hvis_s, hv0_eq]; exact List.mem_cons_self
                  cases s <;> first | exact False.elim hleak_s | (simp only [stepView, hok_s_t, ↓reduceIte, List.nil_append] at h1; exact h1)
                unfold exposures at hmem_exp
                rcases List.mem_append.mp hmem_exp with hpq | htr
                · rw [List.mem_filterMap] at hpq
                  obtain ⟨j, _, hj⟩ := hpq
                  unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
                  cases hev : (s.next (runSteps pre tr0)).getEventAt PQXDHEvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases ev with
                    | CompromisedIK _ _ | CompromisedSPK _ _ | CompromisedOPK _ _ =>
                      cases hj; exact Or.inl rfl
                    | CompromisedPQSPK _ _ =>
                      cases hj
                      have hk_eq : k = w.kyberSec := hbme0.2
                      have hpl : w.Plausible := hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      exact False.elim (hcl_k (by rw [hk_eq]; exact hpl.2.2.2.2.2.2.1))
                    | _ => cases hj
                · rw [List.mem_filterMap] at htr
                  obtain ⟨j, _, hj⟩ := htr
                  unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
                  cases hev : (s.next (runSteps pre tr0)).getEventAt TREvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases ev <;> cases hj <;> exact Or.inr rfl
              have hEnvN : EnvMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                  (runSteps (pre.map (shiftStep L₀ Δ)) trN) (shiftStep L₀ Δ s) (.leak p k)
                  (v.map (shiftVisEntry L₀ Δ)) := by
                refine ⟨by rw [shiftStep_cls]; exact hcls_s,
                  by cases s <;> trivial,
                  fun q hq => hparty_s q (by rwa [shiftStep_party?] at hq),
                  by rw [hvis_s, stepView_shiftStep false hr_pre hr_s hokN],
                  shiftVisEntry L₀ Δ v0, by rw [hv0_eq]; rfl, hbme0.1, ?_⟩
                rcases hv0_layout with hlp | hlr
                · unfold BytesMatchEntry at hbme0
                  simp only [shiftVisEntry, hlp, shiftVisLayout, Bool.false_eq_true, ↓reduceIte]
                  simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hbme0
                  rcases hts0 : v0.terms with _ | ⟨t0, rest⟩
                  · rw [hts0] at hbme0; simp at hbme0
                  · cases rest with
                    | cons _ _ => rw [hts0] at hbme0; simp at hbme0
                    | nil =>
                      rw [hts0] at hbme0
                      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbme0
                      have ⟨hd0, hs0⟩ := hv0_props t0 (by rw [hts0]; exact List.mem_cons_self)
                      exact ⟨shiftTerm L₀ Δ t0, rfl, Or.inl (by rw [hgam_eq hd0 hs0, hbme0.2])⟩
                · unfold BytesMatchEntry at hbme0
                  simp only [shiftVisEntry, hlr, shiftVisLayout]
                  simp only [hlr] at hbme0
                  obtain ⟨t0, ht0_eq, hk_or⟩ := hbme0.2
                  have ⟨hd0, hs0⟩ := hv0_props t0 (by rw [ht0_eq]; exact List.mem_cons_self)
                  refine ⟨shiftTerm L₀ Δ t0, by rw [ht0_eq]; rfl, ?_⟩
                  rw [hgam_eq hd0 hs0]; exact hk_or
              have hBkInv' : ∀ bk, bobBk = some bk →
                  ∃ ek ∈ bobDoneBaseKeys (s.next (runSteps pre tr0)),
                    ecKey (gamma interp S0 g0 ek) = bk := by
                rw [hbd_s, hbd_pre]; exact hBkInv
              have hSeen' : ∀ ek ∈ bobDoneBaseKeys (s.next (runSteps pre tr0)),
                  ecKey (gamma interp S0 g0 ek) ∈ seenBks := by
                rw [hbd_s, hbd_pre]; exact hSeen
              have ⟨hmRest, hSendRest⟩ := ih rest0 idsKg ids0 bobBk seenBks
                (s.next (runSteps pre tr0)) ((shiftStep L₀ Δ s).next (runSteps (pre.map (shiftStep L₀ Δ)) trN))
                ss' vs hEvRest hBkC hr_s hts_s hwf_ss hns_ss hBkInv' hSeen' hRest
              have hpreN : ∀ x ∈ pre.map (shiftStep L₀ Δ), x.cls = .invisible := by
                intro x hx; rw [List.mem_map] at hx; obtain ⟨x0, hx0, rfl⟩ := hx
                rw [shiftStep_cls]; exact hpre x0 hx0
              refine ⟨?_, ?_⟩
              · rw [List.map_append, List.map_cons, List.map_append]
                exact MatchesEventsAtKeygen.env hpreN hEnvN hmRest
              · intro v' hv' hk'
                rcases List.mem_append.mp hv' with h1 | h2
                · rw [hv0_eq, List.mem_singleton] at h1; subst h1
                  exact False.elim (by have := hbme0.1; rw [hk'] at this; cases this)
                · exact hSendRest v' h2 hk'
    | run evKg =>
      cases evs0 with
      | nil => simp [checkEventsCompatAt] at hEvC
      | cons e0' rest0 =>
        cases e0' with
        | env _ => simp [checkEventsCompatAt] at hEvC
        | run ev0 =>
          simp only [checkEventsCompatAt, Bool.and_eq_true] at hEvC
          obtain ⟨hRunC, hEvRest⟩ := hEvC
          simp only [checkBobBaseKeyConsistentAt, Bool.and_eq_true] at hBkC
          obtain ⟨hBkCur, hBkRest⟩ := hBkC
          have hRunBasic : evKg.party = ev0.party ∧ evKg.cmd = ev0.cmd ∧ evKg.coins = ev0.coins := by
            unfold checkRunEventCompat at hRunC
            simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at hRunC
            exact ⟨hRunC.1.1.1, hRunC.1.1.2, hRunC.1.2⟩
          have hExitSame : (∃ out, evKg.exit = some (0, out)) ↔ (∃ out, ev0.exit = some (0, out)) := by
            unfold checkRunEventCompat at hRunC
            cases hcmd : evKg.cmd with
            | keygen _ _ => rw [hcmd] at hRunC; simp at hRunC
            | init _ _ =>
              rw [hcmd] at hRunC
              simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
              rw [hRunC.2.1.1.1.1.1.1.1.1]
            | recv _ =>
              rw [hcmd] at hRunC
              simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
              rw [hRunC.2.1.1]
            | send _ =>
              rw [hcmd] at hRunC
              simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
              have hs := hRunC.2.2
              cases he1 : evKg.exit with
              | none =>
                cases he2 : ev0.exit with
                | none => simp
                | some p => rw [he1, he2] at hs; simp at hs
              | some p1 =>
                cases he2 : ev0.exit with
                | none => rw [he1, he2] at hs; simp at hs
                | some p2 =>
                  rcases p1 with ⟨c1, o1⟩; rcases p2 with ⟨c2, o2⟩
                  cases c1 with
                  | zero =>
                    cases c2 with
                    | zero => simp
                    | succ _ => rw [he1, he2] at hs; simp at hs
                  | succ n1 =>
                    cases c2 with
                    | zero => rw [he1, he2] at hs; simp at hs
                    | succ n2 => simp
          cases hm with
          | run0 hpre hRej hRest =>
            rename_i pre ss'
            obtain ⟨hwf_pre, hwf_ss⟩ := hStepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            have hRejKg : RunRejectedKg evKg := fun out hout =>
              let ⟨o0, ho0⟩ := hExitSame.mp ⟨out, hout⟩; hRej o0 ho0
            -- Rejected run does not update `idsKg`, `ids0`, `bobBk`, or `seenBks`
            have hEvRest' : checkEventsCompatAt ks w idsKg ids0 restKg rest0 = true := by
              cases he1 : evKg.exit with
              | none =>
                cases he2 : ev0.exit with
                | none => simpa [he1, he2] using hEvRest
                | some p2 =>
                  rcases p2 with ⟨c2, o2⟩; cases c2
                  · exact False.elim (hRej o2 he2)
                  · simpa [he1, he2] using hEvRest
              | some p1 =>
                rcases p1 with ⟨c1, o1⟩; cases c1
                · exact False.elim (hRejKg o1 he1)
                · cases he2 : ev0.exit with
                  | none => simpa [he1, he2] using hEvRest
                  | some p2 =>
                    rcases p2 with ⟨c2, o2⟩; cases c2
                    · exact False.elim (hRej o2 he2)
                    · simpa [he1, he2] using hEvRest
            have hBkRest' : checkBobBaseKeyConsistentAt ks bobBk seenBks restKg = true := by
              cases he : evKg.exit with
              | none => simpa [nextBobBaseKeyKg, he] using hBkRest
              | some p =>
                rcases p with ⟨code, out⟩; cases code
                · exact False.elim (hRejKg out he)
                · simpa [nextBobBaseKeyKg, he] using hBkRest
            have hBkInv' : ∀ bk, bobBk = some bk →
                ∃ ek ∈ bobDoneBaseKeys (runSteps pre tr0), ecKey (gamma interp S0 g0 ek) = bk := by
              rw [hbd_pre]; exact hBkInv
            have hSeen' : ∀ ek ∈ bobDoneBaseKeys (runSteps pre tr0),
                ecKey (gamma interp S0 g0 ek) ∈ seenBks := by
              rw [hbd_pre]; exact hSeen
            have ⟨hmRest, hSendRest⟩ := ih rest0 idsKg ids0 bobBk seenBks
              (runSteps pre tr0) (runSteps (pre.map (shiftStep L₀ Δ)) trN) ss' vis0
              hEvRest' hBkRest' hr_pre hts_pre hwf_ss hns_ss hBkInv' hSeen' hRest
            have hpreN : ∀ x ∈ pre.map (shiftStep L₀ Δ), x.cls = .invisible := by
              intro x hx; rw [List.mem_map] at hx; obtain ⟨x0, hx0, rfl⟩ := hx
              rw [shiftStep_cls]; exact hpre x0 hx0
            rw [List.map_append]
            exact ⟨MatchesEventsAtKeygen.run0 hpreN hRejKg hmRest, hSendRest⟩
          | run1 hpre hRun hRest =>
            rename_i pre s ss' v vs
            obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := hStepsWF_append.mp hwf
            obtain ⟨hns_pre, hns_s_ss⟩ := stepsNetSafe_append.mp hns
            obtain ⟨hns_s, hns_ss⟩ := stepsNetSafe_cons.mp hns_s_ss
            obtain ⟨hr_pre, hts_pre, hbd_pre⟩ := hRunPre hpre hr hts hwf_pre hns_pre
            obtain ⟨hcls_s, hparty_s, hfits_s, hpeer_s, hok_s, hexit0, hvis_s,
              inp0, drs0, outs0, hv_split, hbme_inp0, hdraws0, houts0, hreads0, hpath0⟩ := hRun
            have hexitKg : ∃ out, evKg.exit = some (0, out) := hExitSame.mpr hexit0
            have hsh_all := stepsShiftOk_of_matchesEventsAt
              (MatchesEventsAt.run1 hpre ⟨hcls_s, hparty_s, hfits_s, hpeer_s, hok_s, hexit0, hvis_s,
                inp0, drs0, outs0, hv_split, hbme_inp0, hdraws0, houts0, hreads0, hpath0⟩ hRest)
            obtain ⟨_, hsh_s, _, _⟩ := stepsShiftOk_append.mp hsh_all
            have hcl_s : IsCleanShiftStep s := by
              refine ⟨hsh_s, ?_, ?_, ?_⟩
              · intro _ _ h; subst h; cases hcls_s
              · intro _ h; subst h; cases hcls_s
              · intro _ h; subst h; cases hcls_s
            have ⟨_, _, hokN, hr_s⟩ := sim_step hr_pre hsh_s hpre_s hloc_s (fun _ => hok_s)
            have hts_s := traceShiftSafe_step hts_pre hcl_s hns_s (fun _ => hok_s)
            set tr0' := runSteps pre tr0
            set trN' := runSteps (pre.map (shiftStep L₀ Δ)) trN
            -- Check `nextBundleIdsKg` and `nextBundleIds` match `checkEventsCompatAt`
            have hEvRest : checkEventsCompatAt ks w (nextBundleIdsKg idsKg evKg) (nextBundleIds ids0 ev0) restKg rest0 = true := by
              obtain ⟨outKg, houtKg⟩ := hexitKg
              obtain ⟨out0, hout0⟩ := hexit0
              unfold nextBundleIdsKg nextBundleIds
              rw [houtKg, hout0] at hEvRest
              cases h1 : evKg.cmd <;> cases h2 : ev0.cmd <;> simp only [h1, h2] at hEvRest ⊢ <;> exact hEvRest
            -- `stepView` agreement on `runWrappedKg evKg` vs `runWrapped ev0`
            have hWrapView : stepView (shiftStep L₀ Δ s) trN' (runWrappedKg evKg) =
                (stepView s tr0' (runWrapped ev0)).map (shiftVisEntry L₀ Δ) := by
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | aliceStart a b idI regB bh =>
                  have hign : stepView (Step.aliceStart a b idI regB bh) tr0' (runWrappedKg evKg) =
                      stepView (Step.aliceStart a b idI regB bh) tr0' (runWrapped ev0) := rfl
                  rw [← hign]; exact stepView_shiftStep (runWrappedKg evKg) hr_pre hr_s hokN
                | _ => exact False.elim hfits_s
              | send _ =>
                have hwrap_eq : runWrappedKg evKg = runWrapped ev0 := by
                  unfold checkRunEventCompat at hRunC
                  rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  obtain ⟨out0, hout0⟩ := hexit0
                  have hs := hRunC.2.2
                  rw [houtKg, hout0] at hs
                  unfold runWrappedKg runWrapped
                  rw [hcmd, ← hRunBasic.2.1, hcmd, houtKg, hout0]
                  dsimp only
                  by_cases hhd : outKg.head? = some wirePrekeyTag
                  · simp only [hhd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs ⊢
                    simp [hs.1]
                  · have hbeq : (outKg.head? == some wirePrekeyTag) = false := beq_false_of_ne hhd
                    simp only [hhd, ↓reduceIte, beq_iff_eq] at hs
                    simp only [hbeq]
                    rw [← hs]; exact hbeq.symm
                rw [hwrap_eq]; exact stepView_shiftStep (runWrapped ev0) hr_pre hr_s hokN
              | recv _ =>
                have hwrap_eq : runWrappedKg evKg = runWrapped ev0 := by
                  unfold checkRunEventCompat at hRunC
                  rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  exact hRunC.2.1.2
                rw [hwrap_eq]; exact stepView_shiftStep (runWrapped ev0) hr_pre hr_s hokN
            -- Every term in `v` (`stepView s tr0' _`) is `DhNormalized` and `StrictShiftSafe`,
            -- and every `ek` in `.preKeyInner eks` is `DhNormalized` and `StrictShiftSafe`
            have hv_safe : ∀ ve ∈ v,
                (∀ t ∈ ve.terms, DhNormalized t ∧ StrictShiftSafe t) ∧
                (∀ eks, ve.layout = .preKeyInner eks → ∀ ek ∈ eks, DhNormalized ek ∧ StrictShiftSafe ek) := by
              intro ve hve
              rw [hvis_s] at hve
              have hOkT : s.ok tr0' = true := hok_s
              have hNewRnd : ∀ x ∈ newRandoms tr0' (s.next tr0'),
                  DhNormalized x.1 ∧ StrictShiftSafe x.1 := by
                intro x hx
                unfold newRandoms at hx
                rw [List.mem_filterMap] at hx
                obtain ⟨i, hi, hget⟩ := hx
                obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hget
                simp only [newIndices, List.mem_range'_1] at hi
                exact ⟨dhNormalized_randTerm i e.length,
                  strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hts_pre.hL0 (Nat.le_trans hts_pre.len_ge hi.1))⟩
              have hRecTerm : ∀ is t, t ∈ received tr0' is → DhNormalized t ∧ StrictShiftSafe t := by
                intro is t ht
                unfold received at ht; rw [List.mem_filterMap] at ht
                obtain ⟨i, _, hi⟩ := ht
                exact ⟨hr_pre.net_dh i t hi, hts_pre.net_safe i t hi⟩
              have hRecPt : ∀ t, receivedPlaintext tr0' (s.next tr0') = some t →
                  DhNormalized t ∧ StrictShiftSafe t := by
                intro t ht
                unfold receivedPlaintext at ht
                obtain ⟨_, i, _, _, hi, _⟩ := List.findSome?_eq_some_iff.mp ht
                cases hev : (s.next tr0').getEventAt TREvent i with
                | none => rw [hev] at hi; cases hi
                | some ev =>
                  rw [hev] at hi
                  cases ev with
                  | Received _ _ _ _ pt =>
                    injection hi with hpt; subst hpt
                    exact ⟨(hr_s.trEv_dh i _ hev).2, (hts_s.trEv_safe i _ hev).2⟩
                  | _ => cases hi
              have hExp : ∀ ve' ∈ exposures tr0' (s.next tr0'),
                  (∀ t ∈ ve'.terms, DhNormalized t ∧ StrictShiftSafe t) ∧
                  (∀ eks, ve'.layout = .preKeyInner eks → ∀ ek ∈ eks, DhNormalized ek ∧ StrictShiftSafe ek) := by
                intro ve' hve'
                unfold exposures at hve'
                rcases List.mem_append.mp hve' with hpq | htr
                · rw [List.mem_filterMap] at hpq
                  obtain ⟨j, _, hj⟩ := hpq
                  unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
                  cases hev : (s.next tr0').getEventAt PQXDHEvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases hnet : (s.next tr0').getMessageSentAt (j + 1) with
                    | none =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> exact ⟨fun _ h => by simp at h, fun _ h => by cases h⟩
                    | some m =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;>
                        exact ⟨fun t ht => by simp at ht; subst ht; exact ⟨hr_s.net_dh _ _ hnet, hts_s.net_safe _ _ hnet⟩,
                          fun _ h => by cases h⟩
                · rw [List.mem_filterMap] at htr
                  obtain ⟨j, _, hj⟩ := htr
                  unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
                  cases hev : (s.next tr0').getEventAt TREvent j with
                  | none => rw [hev] at hj; cases hj
                  | some ev =>
                    rw [hev] at hj
                    cases hnet : (s.next tr0').getMessageSentAt (j + 1) with
                    | none =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;> exact ⟨fun _ h => by simp at h, fun _ h => by cases h⟩
                    | some m =>
                      rw [hnet] at hj
                      cases ev <;> cases hj <;>
                        exact ⟨fun t ht => by simp at ht; subst ht; exact ⟨hr_s.net_dh _ _ hnet, hts_s.net_safe _ _ hnet⟩,
                          fun _ h => by cases h⟩
              unfold stepView at hve
              simp only [hOkT, ↓reduceIte, List.mem_append] at hve
              rcases hve with hown | hexp
              · cases s with
                | aliceStart a b idI regB bh =>
                  dsimp only [aliceVis] at hown
                  rcases List.mem_cons.mp hown with rfl | hdr
                  · exact ⟨fun t ht => hRecTerm _ t ht, fun _ h => by cases h⟩
                  · unfold aliceDraws at hdr
                    have hmem_nr : ∀ x ∈ (newRandoms tr0' ((Step.aliceStart a b idI regB bh).next tr0')).map Prod.fst,
                        DhNormalized x ∧ StrictShiftSafe x := by
                      intro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx; exact hNewRnd p hp
                    rcases hnr : (newRandoms tr0' ((Step.aliceStart a b idI regB bh).next tr0')).map Prod.fst with
                      _ | ⟨ek, _ | ⟨ent, rest⟩⟩
                    · rw [hnr] at hdr; cases hdr
                    · rw [hnr] at hdr; simp only [List.mem_singleton] at hdr; subst hdr
                      exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hmem_nr ek (by rw [hnr]; simp),
                        fun _ h => by cases h⟩
                    · rw [hnr] at hdr
                      simp only [List.mem_cons, List.mem_append, or_assoc] at hdr
                      rcases hdr with rfl | hkc | hrest
                      · exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hmem_nr ek (by rw [hnr]; simp),
                          fun _ h => by cases h⟩
                      · unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries at hkc
                        rw [List.mem_map] at hkc; obtain ⟨j, _, rfl⟩ := hkc
                        exact ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst t; exact hmem_nr ent (by rw [hnr]; simp),
                          fun _ h => by cases h⟩
                      · rw [List.mem_map] at hrest; obtain ⟨t1, ht1, rfl⟩ := hrest
                        have ht1' : t1 ∈ rest := List.mem_of_mem_take ht1
                        exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hmem_nr t1 (by rw [hnr]; simp [ht1']),
                          fun _ h => by cases h⟩
                | bobStart b a kh regA mh pqI sI =>
                  dsimp only [bobVis] at hown
                  simp only [List.mem_cons, List.mem_append, or_assoc] at hown
                  rcases hown with rfl | hdr | hpt
                  · refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
                    rcases List.mem_append.mp ht with hr1 | hr2
                    · exact hRecTerm _ t hr1
                    · simp only [Option.mem_toList] at hr2
                      unfold bobOpkPk at hr2
                      cases hko : kh.opk with
                      | none => rw [hko] at hr2; cases hr2
                      | some i =>
                        rw [hko] at hr2; simp only [Option.bind_some] at hr2
                        obtain ⟨sk, hgk, rfl⟩ := Option.map_eq_some_iff.mp hr2
                        obtain ⟨hSt, _⟩ := run_getKey_some hgk
                        exact ⟨dhNormalized_dhPk.mpr (hr_pre.pqSt_dh i _ hSt),
                          strictShiftSafe_dhPk.mpr ((hts_pre.pqSt_safe i _ hSt).2.2 (fun h => by cases h))⟩
                  · rw [List.mem_map] at hdr; obtain ⟨r, hr1, rfl⟩ := hdr
                    exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hNewRnd r hr1,
                      fun _ h => by cases h⟩
                  · cases hrp : receivedPlaintext tr0' ((Step.bobStart b a kh regA mh pqI sI).next tr0') with
                    | none => rw [hrp] at hpt; cases hpt
                    | some pt =>
                      rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt
                      exact ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst t; exact hRecPt pt hrp, fun _ h => by cases h⟩
                | messageEncrypt me stateIdx coinsLen pqIdx =>
                  dsimp only at hown
                  rcases List.mem_append.mp hown with hdr | hsnd
                  · unfold encDraws at hdr
                    cases hnr : newRandoms tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
                    | nil => rw [hnr] at hdr; cases hdr
                    | cons p0 rest =>
                      rcases p0 with ⟨m, n⟩
                      rw [hnr] at hdr
                      rcases List.mem_cons.mp hdr with rfl | hrest
                      · exact ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst t; exact hNewRnd (m, n) (by rw [hnr]; simp),
                          fun _ h => by cases h⟩
                      · rw [List.mem_map] at hrest; obtain ⟨r, hr1, rfl⟩ := hrest
                        have hr2 := (List.mem_filter.mp hr1).1
                        exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hNewRnd r (by rw [hnr]; simp [hr2]),
                          fun _ h => by cases h⟩
                  · unfold encSendEntry at hsnd
                    cases hls : lastSent tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
                    | none => rw [hls] at hsnd; cases hsnd
                    | some w0 =>
                      rw [hls] at hsnd
                      have hw0 : DhNormalized w0 ∧ StrictShiftSafe w0 := by
                        unfold lastSent at hls
                        split at hls
                        · exact ⟨hr_s.net_dh _ w0 hls, hts_s.net_safe _ w0 hls⟩
                        · cases hls
                      cases hpp : pendingPreKey tr0' stateIdx with
                      | none =>
                        cases hwr : runWrapped ev0 with
                        | true => rw [hpp, hwr] at hsnd; cases hsnd
                        | false =>
                          rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
                          exact ⟨fun t ht => by simp at ht; subst ht; exact hw0, fun _ h => by cases h⟩
                      | some p =>
                        cases hwr : runWrapped ev0 with
                        | false => rw [hpp, hwr] at hsnd; cases hsnd
                        | true =>
                          rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
                          have hp_props : DhNormalized p.1 ∧ StrictShiftSafe p.1 ∧ DhNormalized p.2 ∧ StrictShiftSafe p.2 := by
                            unfold pendingPreKey at hpp
                            cases hst0 : tr0'.getLocalStateAt TRState stateIdx with
                            | none => rw [hst0] at hpp; cases hpp
                            | some ls =>
                              rw [hst0] at hpp; dsimp only at hpp
                              split at hpp
                              · cases hpp
                              · obtain ⟨_, pe, _, hsp, hpe_eq, _⟩ := List.findSome?_eq_some_iff.mp hpp
                                have he_mem : pe ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr0' (ls.state.sessionInfo ls.participant) := by
                                  rw [hsp]; simp
                                unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at he_mem
                                rw [List.mem_filterMap] at he_mem
                                obtain ⟨j, _, hj⟩ := he_mem
                                cases hce : tr0'.getEventAt ComposedEvent j with
                                | none => rw [hce] at hj; cases hj
                                | some ce =>
                                  rw [hce] at hj
                                  cases ce with
                                  | HandshakeSession _ idx =>
                                    dsimp only at hj; split at hj
                                    · cases hpq : tr0'.getEventAt PQXDHEvent idx with
                                      | none => rw [hpq] at hj; cases hj
                                      | some pe' =>
                                        rw [hpq] at hj; injection hj with he_eq; subst he_eq
                                        cases pe' with
                                        | AliceDone _ _ _ _ _ _ _ ek ct _ =>
                                          injection hpe_eq with hp_eq; subst hp_eq
                                          have h1 := hr_pre.pqEv_dh idx _ hpq
                                          have h2 := hts_pre.pqEv_safe idx _ hpq
                                          exact ⟨h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1⟩
                                        | _ => cases hpe_eq
                                    · cases hj
                          refine ⟨fun t ht => ?_, fun _ h => by cases h⟩
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                          rcases ht with rfl | rfl | rfl
                          · exact ⟨hp_props.1, hp_props.2.1⟩
                          · exact ⟨hp_props.2.2.1, hp_props.2.2.2⟩
                          · exact hw0
                | messageDecrypt me stateIdx msgIdx pqI sI | messageDecryptSkipped me stateIdx msgIdx _ pqI sI =>
                  dsimp only [decVis] at hown
                  simp only [List.mem_append] at hown
                  rcases hown with (hmsg | hdr) | hpt
                  · cases hnet : tr0'.getMessageSentAt msgIdx with
                    | none => rw [hnet] at hmsg; cases hmsg
                    | some m =>
                      rw [hnet] at hmsg; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hmsg; subst hmsg
                      refine ⟨fun t ht => by simp at ht; subst ht; exact ⟨hr_pre.net_dh _ _ hnet, hts_pre.net_safe _ _ hnet⟩,
                        fun eks hlay ek hek => ?_⟩
                      cases hwr : runWrapped ev0
                      · simp [hwr] at hlay
                      · simp only [hwr, ↓reduceIte, VisByteLayout.preKeyInner.injEq] at hlay; subst hlay
                        unfold sessionBaseKeys at hek
                        cases hst0 : tr0'.getLocalStateAt TRState stateIdx with
                        | none => rw [hst0] at hek; cases hek
                        | some ls =>
                          rw [hst0] at hek; rw [List.mem_filterMap] at hek
                          obtain ⟨pe, hpe, hek_eq⟩ := hek
                          unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hpe
                          rw [List.mem_filterMap] at hpe
                          obtain ⟨j, _, hj⟩ := hpe
                          cases hce : tr0'.getEventAt ComposedEvent j with
                          | none => rw [hce] at hj; cases hj
                          | some ce =>
                            rw [hce] at hj
                            cases ce with
                            | HandshakeSession _ idx =>
                              dsimp only at hj; split at hj
                              · cases hpq : tr0'.getEventAt PQXDHEvent idx with
                                | none => rw [hpq] at hj; cases hj
                                | some pe' =>
                                  rw [hpq] at hj; injection hj with hpe_eq; subst hpe_eq
                                  cases pe' with
                                  | BobDone _ _ _ _ _ _ _ ek0 _ _ =>
                                    injection hek_eq with h1; subst h1
                                    exact ⟨(hr_pre.pqEv_dh idx _ hpq).2.2.2.2.2.1, (hts_pre.pqEv_safe idx _ hpq).2.2.2.2.2.1⟩
                                  | _ => cases hek_eq
                              · cases hj
                  · rw [List.mem_map] at hdr; obtain ⟨r, hr1, rfl⟩ := hdr
                    exact ⟨fun t ht => by simp only [rngEntry, List.mem_singleton] at ht; subst t; exact hNewRnd r hr1, fun _ h => by cases h⟩
                  · cases hrp : receivedPlaintext tr0' _ with
                    | none => rw [hrp] at hpt; cases hpt
                    | some pt =>
                      rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt
                      exact ⟨fun t ht => by simp only [List.mem_singleton] at ht; subst t; exact hRecPt pt hrp, fun _ h => by cases h⟩
                | messageEncryptAbort me si =>
                  have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si tr0'
                  rw [hf] at hok_s; cases hok_s
                | _ => exact False.elim (by cases hcls_s)
              · exact hExp ve hexp
            -- Helper: every `exposures` entry has `.kind = .leak`
            have hExpKind : ∀ ve ∈ exposures tr0' (s.next tr0'), ve.kind = .leak := by
              intro ve hexp; unfold exposures at hexp
              rcases List.mem_append.mp hexp with hpq | htr
              · rw [List.mem_filterMap] at hpq; obtain ⟨j, _, hj⟩ := hpq
                unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj
                cases hev : (s.next tr0').getEventAt PQXDHEvent j with
                | none => rw [hev] at hj; cases hj
                | some ev => rw [hev] at hj; cases ev <;> cases hj <;> rfl
              · rw [List.mem_filterMap] at htr; obtain ⟨j, _, hj⟩ := htr
                unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj
                cases hev : (s.next tr0').getEventAt TREvent j with
                | none => rw [hev] at hj; cases hj
                | some ev => rw [hev] at hj; cases ev <;> cases hj <;> rfl
            -- Helper: `SendMacOk` on `v`
            have hSend_v : ∀ ve ∈ v, ve.kind = .send →
                (ve.layout = .preKeySend → ∀ ek ct msg, ve.terms = [ek, ct, msg] →
                  ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) ∧
                (ve.layout = .whisper → ∀ msg, ve.terms = [msg] →
                  ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac ∧ DhNormalized pm.wire) := by
              intro ve hve hvk
              rw [hvis_s] at hve
              unfold stepView at hve; simp only [hok_s, ↓reduceIte, List.mem_append] at hve
              rcases hve with hown | hexp
              · cases s with
                | aliceStart _ _ _ _ _ =>
                  dsimp only [aliceVis] at hown
                  rcases List.mem_cons.mp hown with rfl | hdr
                  · cases hvk
                  · unfold aliceDraws at hdr
                    cases hnr : (newRandoms tr0' _).map Prod.fst with
                    | nil => rw [hnr] at hdr; cases hdr
                    | cons ek r1 =>
                      cases r1 with
                      | nil => rw [hnr] at hdr; simp only [List.mem_singleton] at hdr; subst hdr; cases hvk
                      | cons ent rest =>
                        rw [hnr] at hdr; simp only [List.mem_cons, List.mem_append, List.mem_map, or_assoc] at hdr
                        rcases hdr with rfl | hkc | ⟨_, _, rfl⟩
                        · cases hvk
                        · unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries at hkc
                          rw [List.mem_map] at hkc; obtain ⟨_, _, rfl⟩ := hkc; cases hvk
                        · cases hvk
                | bobStart _ _ _ _ _ _ _ =>
                  dsimp only [bobVis] at hown
                  simp only [List.mem_cons, List.mem_append, List.mem_map, or_assoc] at hown
                  rcases hown with rfl | ⟨_, _, rfl⟩ | hpt
                  · cases hvk
                  · cases hvk
                  · cases hrp : receivedPlaintext tr0' _ with
                    | none => rw [hrp] at hpt; cases hpt
                    | some _ => rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt; cases hvk
                | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
                  dsimp only [decVis] at hown
                  simp only [List.mem_append, List.mem_map] at hown
                  rcases hown with (h1 | ⟨_, _, rfl⟩) | h2
                  · cases hnet : tr0'.getMessageSentAt _ with
                    | none => rw [hnet] at h1; cases h1
                    | some _ => rw [hnet] at h1; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h1; subst h1; cases hvk
                  · cases hvk
                  · cases hrp : receivedPlaintext tr0' _ with
                    | none => rw [hrp] at h2; cases h2
                    | some _ => rw [hrp] at h2; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h2; subst h2; cases hvk
                | messageEncrypt me stateIdx coinsLen pqIdx =>
                  dsimp only at hown
                  rcases List.mem_append.mp hown with hdr | hsnd
                  · unfold encDraws at hdr
                    cases hnr : newRandoms tr0' _ with
                    | nil => rw [hnr] at hdr; cases hdr
                    | cons p0 rest =>
                      rw [hnr] at hdr
                      rcases List.mem_cons.mp hdr with rfl | hrest
                      · cases hvk
                      · rw [List.mem_map] at hrest; obtain ⟨_, _, rfl⟩ := hrest; cases hvk
                  · unfold encSendEntry at hsnd
                    cases hls : lastSent tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
                    | none => rw [hls] at hsnd; cases hsnd
                    | some w0 =>
                      rw [hls] at hsnd
                      obtain ⟨pm0, hpm0, hmac0⟩ := messageEncrypt_lastSent_macLenOk hok_s hls
                      have hdh_w0 : DhNormalized w0 := by
                        unfold lastSent at hls
                        split at hls
                        · exact hr_s.net_dh _ w0 hls
                        · cases hls
                      have hwdh0 := (dhNormalized_parseTrSignalMsg hdh_w0 hpm0).1
                      cases hpp : pendingPreKey tr0' stateIdx with
                      | none =>
                        cases hwr : runWrapped ev0 with
                        | true => rw [hpp, hwr] at hsnd; cases hsnd
                        | false =>
                          rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
                          exact ⟨(fun h => by cases h), (fun _ msg hm => by
                            injection hm with h; subst h; exact ⟨pm0, hpm0, hmac0, hwdh0⟩)⟩
                      | some p =>
                        cases hwr : runWrapped ev0 with
                        | false => rw [hpp, hwr] at hsnd; cases hsnd
                        | true =>
                          rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd
                          exact ⟨(fun _ _ _ msg hm => by
                              injection hm with _ h2; injection h2 with _ h3; injection h3 with h4; subst h4
                              exact ⟨pm0, hpm0, hmac0, hwdh0⟩),
                            (fun h => by cases h)⟩
                | messageEncryptAbort me si =>
                  have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si tr0'
                  rw [hf] at hok_s; cases hok_s
                | _ => exact False.elim (by cases hcls_s)
              · cases (hExpKind _ hexp).symm.trans hvk
            -- Helper: every `.rng` entry in `v` has layout `.single`, `.fresh _`, or `.kyberCoin _`
            have hv_rng_lay : ∀ ve ∈ v, ve.kind = .rng →
                ve.layout = .single ∨ (∃ n, ve.layout = .fresh n) ∨ (∃ j, ve.layout = .kyberCoin j) := by
              intro ve hve hvk
              rw [hvis_s] at hve; unfold stepView at hve
              simp only [hok_s, ↓reduceIte, List.mem_append] at hve
              rcases hve with hown | hexp
              · cases s with
                | aliceStart _ _ _ _ _ =>
                  dsimp only [aliceVis] at hown
                  rcases List.mem_cons.mp hown with rfl | hdr
                  · cases hvk
                  · unfold aliceDraws at hdr
                    cases hnr : (newRandoms tr0' _).map Prod.fst with
                    | nil => rw [hnr] at hdr; cases hdr
                    | cons ek r1 =>
                      cases r1 with
                      | nil => rw [hnr] at hdr; simp only [List.mem_singleton] at hdr; subst hdr; exact Or.inl rfl
                      | cons ent rest =>
                        rw [hnr] at hdr; simp only [List.mem_cons, List.mem_append, List.mem_map, or_assoc] at hdr
                        rcases hdr with rfl | hkc | ⟨_, _, rfl⟩
                        · exact Or.inl rfl
                        · unfold DY.Libsignal.Composed.Refinement.kyberCoinEntries at hkc
                          rw [List.mem_map] at hkc; obtain ⟨j, _, rfl⟩ := hkc
                          exact Or.inr (Or.inr ⟨j, rfl⟩)
                        · exact Or.inl rfl
                | bobStart _ _ _ _ _ _ _ =>
                  dsimp only [bobVis] at hown
                  simp only [List.mem_cons, List.mem_append, List.mem_map, or_assoc] at hown
                  rcases hown with rfl | ⟨_, _, rfl⟩ | hpt
                  · cases hvk
                  · exact Or.inl rfl
                  · cases hrp : receivedPlaintext tr0' _ with
                    | none => rw [hrp] at hpt; cases hpt
                    | some _ => rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt; cases hvk
                | messageEncrypt me stateIdx coinsLen pqIdx =>
                  dsimp only at hown
                  rcases List.mem_append.mp hown with hdr | hsnd
                  · unfold encDraws at hdr
                    cases hnr : newRandoms tr0' _ with
                    | nil => rw [hnr] at hdr; cases hdr
                    | cons p0 rest =>
                      rw [hnr] at hdr
                      rcases List.mem_cons.mp hdr with rfl | hrest
                      · cases hvk
                      · rw [List.mem_map] at hrest; obtain ⟨_, _, rfl⟩ := hrest; exact Or.inl rfl
                  · unfold encSendEntry at hsnd
                    cases hls : lastSent tr0' _ with
                    | none => rw [hls] at hsnd; cases hsnd
                    | some _ =>
                      rw [hls] at hsnd
                      cases hpp : pendingPreKey tr0' stateIdx with
                      | none =>
                        cases hwr : runWrapped ev0 with
                        | true => rw [hpp, hwr] at hsnd; cases hsnd
                        | false => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; cases hvk
                      | some _ =>
                        cases hwr : runWrapped ev0 with
                        | false => rw [hpp, hwr] at hsnd; cases hsnd
                        | true => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; cases hvk
                | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
                  dsimp only [decVis] at hown
                  simp only [List.mem_append, List.mem_map] at hown
                  rcases hown with (h1 | ⟨_, _, rfl⟩) | h2
                  · cases hnet : tr0'.getMessageSentAt _ with
                    | none => rw [hnet] at h1; cases h1
                    | some _ => rw [hnet] at h1; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h1; subst h1; cases hvk
                  · exact Or.inl rfl
                  · cases hrp : receivedPlaintext tr0' _ with
                    | none => rw [hrp] at h2; cases h2
                    | some _ => rw [hrp] at h2; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h2; subst h2; cases hvk
                | messageEncryptAbort me si =>
                  have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si tr0'
                  rw [hf] at hok_s; cases hok_s
                | _ => exact False.elim (by cases hcls_s)
              · cases (hExpKind _ hexp).symm.trans hvk
            -- Lift `DrawsMatch` on `drs0`
            have hDrawsN : DrawsMatchKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                (drs0.map (shiftVisEntry L₀ Δ)) evKg.coins := by
              rw [hRunBasic.2.2]
              obtain ⟨pieces, hne, hpref, hfa⟩ := hdraws0
              refine ⟨pieces, hne, hpref, ?_⟩
              have hsub : ∀ d ∈ drs0, d ∈ v := fun d hd => by
                rw [hv_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)
              have hLiftF : ∀ {ps ds}, (∀ d ∈ ds, d ∈ v) →
                  List.Forall₂ (fun p ve => BytesMatchEntry interp' r0 S0 g0 .rng p ve) ps ds →
                  List.Forall₂ (fun p ve => BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN .rng p ve)
                    ps (ds.map (shiftVisEntry L₀ Δ)) := by
                intro ps ds hmem hfl
                induction hfl with
                | nil => exact List.Forall₂.nil
                | cons hhd htl ih_f =>
                  rename_i p1 d1 ps' ds'
                  refine List.Forall₂.cons ?_ (ih_f (fun d hd => hmem d (List.mem_cons_of_mem _ hd)))
                  have hd1 := (hv_safe d1 (hmem d1 List.mem_cons_self)).1
                  obtain ⟨hk, hb⟩ := hhd
                  have hlay_or := hv_rng_lay d1 (hmem d1 List.mem_cons_self) hk.symm
                  refine ⟨hk, ?_⟩
                  rcases hlay_or with hlay | ⟨n, hlay⟩ | ⟨j, hlay⟩
                  · rw [hlay] at hb; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    rcases ht1 : d1.terms with _ | ⟨t1, rest⟩
                    · rw [ht1] at hb; simp at hb
                    · cases rest with
                      | cons _ _ => rw [ht1] at hb; simp at hb
                      | nil =>
                        rw [ht1] at hb; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
                        have ⟨hd, hs⟩ := hd1 t1 (by rw [ht1]; exact List.mem_cons_self)
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                        exact (hgam_eq hd hs).trans hb
                  · rw [hlay] at hb; simp only [shiftVisEntry, shiftVisLayout, hlay]; exact hb
                  · rw [hlay] at hb; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    obtain ⟨hlen, t1, ht1, ht1_len, hhead⟩ := hb
                    have ⟨hd, hs⟩ := hd1 t1 (by rw [ht1]; exact List.mem_cons_self)
                    exact ⟨hlen, shiftTerm L₀ Δ t1, by rw [ht1]; rfl,
                      by rw [hgam_eq hd hs]; exact ht1_len, by rw [hgam_eq hd hs]; exact hhead⟩
              exact hLiftF hsub hfa
            -- Helper: `r0`'s Alice IK secret bytes equal `keygenIkSec ks.coinsA`
            have hik_r0 : DY.Libsignal.Composed.Refinement.secretBytes r0 0 = keygenIkSec ks.coinsA := by
              have hNeR : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
              have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 hNeR
              unfold DY.Libsignal.Composed.Refinement.secretBytes
              rw [hr0]
              simp [r0, compRecordsReal, PQXDHSpqrSetup.fresh, hikA_eq]
            -- Lift `OutputsMatch` on `outs0`
            have hOutsN : OutputsMatchKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                evKg (outs0.map (shiftVisEntry L₀ Δ)) idsKg := by
              have hsub : ∀ d ∈ outs0, d ∈ v := fun d hd => by
                rw [hv_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hd)
              unfold OutputsMatch at houts0
              unfold OutputsMatchKeygen
              obtain ⟨outKg, houtKg⟩ := hexitKg
              obtain ⟨out0, hout0⟩ := hexit0
              rw [houtKg]; rw [hout0] at houts0
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ =>
                rw [hRunBasic.2.1.symm, hcmd] at houts0
                rw [houts0]; rfl
              | recv _ =>
                rw [hRunBasic.2.1.symm, hcmd] at houts0
                obtain ⟨vout, hvout_eq, hk_out, hb_out⟩ := houts0
                have hExitEq : outKg = out0 := by
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  have := hRunC.2.1.1; rw [houtKg, hout0] at this
                  injection this with hp; exact (Prod.mk.inj hp).2
                subst hExitEq
                have hvout_mem : vout ∈ v := hsub vout (by rw [hvout_eq]; exact List.mem_cons_self)
                have hvout_lay : vout.layout = .single := by
                  rw [hvis_s] at hvout_mem; unfold stepView at hvout_mem
                  simp only [hok_s, ↓reduceIte, List.mem_append] at hvout_mem
                  rcases hvout_mem with hown | hexp
                  · rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                    cases s with
                    | bobStart _ _ _ _ _ _ _ =>
                      dsimp only [bobVis] at hown
                      simp only [List.mem_cons, List.mem_append, List.mem_map, or_assoc] at hown
                      rcases hown with rfl | ⟨_, _, rfl⟩ | hpt
                      · cases hk_out
                      · cases hk_out
                      · cases hrp : receivedPlaintext tr0' _ with
                        | none => rw [hrp] at hpt; cases hpt
                        | some _ => rw [hrp] at hpt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hpt; subst hpt; rfl
                    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
                      dsimp only [decVis] at hown
                      simp only [List.mem_append, List.mem_map] at hown
                      rcases hown with (h1 | ⟨_, _, rfl⟩) | h2
                      · cases hnet : tr0'.getMessageSentAt _ with
                        | none => rw [hnet] at h1; cases h1
                        | some _ => rw [hnet] at h1; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h1; subst h1; cases hk_out
                      · cases hk_out
                      · cases hrp : receivedPlaintext tr0' _ with
                        | none => rw [hrp] at h2; cases h2
                        | some _ => rw [hrp] at h2; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h2; subst h2; rfl
                    | _ => exact False.elim hfits_s
                  · cases (hExpKind _ hexp).symm.trans hk_out.symm
                refine ⟨shiftVisEntry L₀ Δ vout, by rw [hvout_eq]; rfl, hk_out, ?_⟩
                rw [hvout_lay] at hb_out; simp only [shiftVisEntry, shiftVisLayout, hvout_lay]
                rcases ht1 : vout.terms with _ | ⟨t1, rest⟩
                · rw [ht1] at hb_out; simp at hb_out
                · cases rest with
                  | cons _ _ => rw [ht1] at hb_out; simp at hb_out
                  | nil =>
                    rw [ht1] at hb_out; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb_out
                    have ⟨hd, hs⟩ := (hv_safe vout hvout_mem).1 t1 (by rw [ht1]; exact List.mem_cons_self)
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                    exact (hgam_eq hd hs).trans hb_out
              | send _ =>
                rw [hRunBasic.2.1.symm, hcmd] at houts0
                obtain ⟨vout, hvout_eq, hk_out, hb_out⟩ := houts0
                have hvout_mem : vout ∈ v := hsub vout (by rw [hvout_eq]; exact List.mem_cons_self)
                have hvout_lay : vout.layout = .whisper ∨ vout.layout = .preKeySend := by
                  rw [hvis_s] at hvout_mem; unfold stepView at hvout_mem
                  simp only [hok_s, ↓reduceIte, List.mem_append] at hvout_mem
                  rcases hvout_mem with hown | hexp
                  · rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                    cases s with
                    | messageEncrypt me stateIdx coinsLen pqIdx =>
                      dsimp only at hown
                      rcases List.mem_append.mp hown with hdr | hsnd
                      · unfold encDraws at hdr
                        cases hnr : newRandoms tr0' _ with
                        | nil => rw [hnr] at hdr; cases hdr
                        | cons p0 rest =>
                          rw [hnr] at hdr
                          rcases List.mem_cons.mp hdr with rfl | hrest
                          · cases hk_out
                          · rw [List.mem_map] at hrest; obtain ⟨_, _, rfl⟩ := hrest; cases hk_out
                      · unfold encSendEntry at hsnd
                        cases hls : lastSent tr0' _ with
                        | none => rw [hls] at hsnd; cases hsnd
                        | some _ =>
                          rw [hls] at hsnd
                          cases hpp : pendingPreKey tr0' stateIdx with
                          | none =>
                            cases hwr : runWrapped ev0 with
                            | true => rw [hpp, hwr] at hsnd; cases hsnd
                            | false => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; exact Or.inl rfl
                          | some _ =>
                            cases hwr : runWrapped ev0 with
                            | false => rw [hpp, hwr] at hsnd; cases hsnd
                            | true => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; exact Or.inr rfl
                    | messageEncryptAbort me si =>
                      have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si tr0'
                      rw [hf] at hok_s; cases hok_s
                    | _ => exact False.elim hfits_s
                  · cases (hExpKind _ hexp).symm.trans hk_out.symm
                refine ⟨shiftVisEntry L₀ Δ vout, by rw [hvout_eq]; rfl, hk_out, ?_⟩
                unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                have hsendC := hRunC.2.2; rw [houtKg, hout0] at hsendC
                rcases hvout_lay with hlay | hlay
                · rw [hlay] at hb_out; simp only [shiftVisEntry, shiftVisLayout, hlay]
                  obtain ⟨t1, ht1, hout0_eq⟩ := hb_out
                  have hne_pk : out0.head? ≠ some wirePrekeyTag := by
                    rw [hout0_eq]; intro h; injection h with h2; exact (by decide : wireWhisperTag ≠ wirePrekeyTag) h2
                  have hout_eq : outKg = out0 := by
                    by_cases hhd : outKg.head? = some wirePrekeyTag
                    · simp only [hhd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hsendC
                      exact False.elim (hne_pk hsendC.1)
                    · simp only [hhd, ↓reduceIte, beq_iff_eq] at hsendC
                      exact hsendC
                  have ⟨hd, hs⟩ := (hv_safe vout hvout_mem).1 t1 (by rw [ht1]; exact List.mem_cons_self)
                  exact ⟨shiftTerm L₀ Δ t1, by rw [ht1]; rfl, by rw [hout_eq, hout0_eq, hgam_eq hd hs]⟩
                · rw [hlay] at hb_out; simp only [shiftVisEntry, shiftVisLayout, hlay]
                  cases ht1 : vout.terms with
                  | nil => rw [ht1] at hb_out; exact False.elim hb_out
                  | cons ek0 r1 =>
                    cases r1 with
                    | nil => rw [ht1] at hb_out; exact False.elim hb_out
                    | cons ct0 r2 =>
                      cases r2 with
                      | nil => rw [ht1] at hb_out; exact False.elim hb_out
                      | cons msg0 rest =>
                        cases rest with
                        | cons _ _ => rw [ht1] at hb_out; exact False.elim hb_out
                        | nil =>
                          rw [ht1] at hb_out
                          obtain ⟨pre0, spk0, kpk0, hids0_eq, hout0_eq⟩ := hb_out
                          have hhd0 : out0.head? = some wirePrekeyTag := by rw [hout0_eq]; rfl
                          have hhdKg : outKg.head? = some wirePrekeyTag := by
                            by_contra hne
                            simp only [hne, ↓reduceIte, beq_iff_eq] at hsendC
                            exact hne (by rw [hsendC]; exact hhd0)
                          simp only [hhdKg, ↓reduceIte, hhd0, beq_self_eq_true, Bool.true_and] at hsendC
                          cases hidsKg : idsKg with
                          | none => rw [hidsKg] at hsendC; cases hsendC
                          | some pKg =>
                            rcases pKg with ⟨preKg, spkKg, kpkKg⟩
                            rw [hidsKg, hids0_eq] at hsendC
                            simp only [Bool.and_eq_true] at hsendC
                            have houtKg_eq := preKeyWireReencodeIds_sound hout0_eq hsendC.2
                            have ⟨hdek, hsek⟩ := (hv_safe vout hvout_mem).1 ek0 (by rw [ht1]; simp)
                            have ⟨hdct, hsct⟩ := (hv_safe vout hvout_mem).1 ct0 (by rw [ht1]; simp)
                            have ⟨hdmsg, hsmsg⟩ := (hv_safe vout hvout_mem).1 msg0 (by rw [ht1]; simp)
                            have hreg_r0 : r0.regIdA = keygenRegId ks.coinsA := by
                              simp [r0, compRecordsReal, hregA_eq]
                            simp only [List.map_cons, List.map_nil, SendMatchesKeygen]
                            refine ⟨preKg, spkKg, kpkKg, rfl, ?_⟩
                            rw [houtKg_eq, hreg_r0,
                              show r0.ikASecBytes = keygenIkSec ks.coinsA from hik_r0,
                              patchInterpForKeygen_pubBytes,
                              hgam_eq hdek hsek, hgam_eq hdct hsct, hgam_eq hdmsg hsmsg]
            -- Lift `BytesMatchEntry`, `ReadsFaithfully`, `PathFaithfulAt`, and update `(bobBk, seenBks)`
            have hinp_mem : inp0 ∈ v := by rw [hv_split]; exact List.mem_cons_self
            have hInKindEq : inputKindKg evKg = inputKind ev0 := by
              unfold inputKindKg inputKind; rw [hRunBasic.2.1]; cases ev0.cmd <;> rfl
            have hCoreStep :
                BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                  (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) ∧
                ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input ∧
                PathFaithfulAtKg interp ks SN gN trN' bobBk (shiftStep L₀ Δ s) evKg.input ∧
                (∀ bk, nextBobBaseKeyKg ks bobBk (.run evKg) = some bk →
                  ∃ ek ∈ bobDoneBaseKeys (s.next tr0'), ecKey (gamma interp S0 g0 ek) = bk) ∧
                (∀ ek ∈ bobDoneBaseKeys (s.next tr0'),
                  ecKey (gamma interp S0 g0 ek) ∈
                    (match evKg.exit, evKg.cmd with
                     | some (0, _), .recv _ =>
                       if evKg.party = ks.bob then
                         match parsePreKeyWire evKg.input with
                         | some p => p.baseKey.take 33 :: seenBks
                         | none => seenBks
                       else seenBks
                     | _, _ => seenBks)) := by
              cases hcmd : evKg.cmd with
              | keygen _ _ => unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC; simp at hRunC
              | init _ _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | aliceStart a b idI regB bh =>
                  have hinp_eq : inp0 = ⟨.recv, received tr0' ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ := by
                    have h1 : inp0 :: (drs0 ++ outs0) = stepView (Step.aliceStart a b idI regB bh) tr0' (runWrapped ev0) := by
                      rw [← hv_split, hvis_s]
                    unfold stepView at h1; simp only [hok_s, ↓reduceIte] at h1
                    dsimp only [aliceVis] at h1
                    exact (List.cons.inj h1).1
                  unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRunC
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hlen_eq⟩, hspk_eq⟩, hssig_eq⟩, hkpk_eq⟩, hksig_eq⟩, hhas_eq⟩, hopk_eq⟩, _⟩ := hRunC.2
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                    have hb0 := hbme_inp0.2
                    have hlay : inp0.layout = .bundle := by rw [hinp_eq]
                    rw [hlay] at hb0; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    cases ht0 : inp0.terms with
                    | nil => rw [ht0] at hb0; exact False.elim hb0
                    | cons t1 r1 =>
                      cases r1 with
                      | nil => rw [ht0] at hb0; exact False.elim hb0
                      | cons t2 r2 =>
                        cases r2 with
                        | nil => rw [ht0] at hb0; exact False.elim hb0
                        | cons t3 r3 =>
                          cases r3 with
                          | nil => rw [ht0] at hb0; exact False.elim hb0
                          | cons t4 rest =>
                            rw [ht0] at hb0
                            cases rest with
                            | nil =>
                              obtain ⟨⟨hl, hs1, hs2, hs3, hs4⟩, hhas⟩ := hb0
                              have ⟨hd1, hst1⟩ := (hv_safe inp0 hinp_mem).1 t1 (by rw [ht0]; simp)
                              have ⟨hd2, hst2⟩ := (hv_safe inp0 hinp_mem).1 t2 (by rw [ht0]; simp)
                              have ⟨hd3, hst3⟩ := (hv_safe inp0 hinp_mem).1 t3 (by rw [ht0]; simp)
                              have ⟨hd4, hst4⟩ := (hv_safe inp0 hinp_mem).1 t4 (by rw [ht0]; simp)
                              simp only [List.map_cons, List.map_nil, PreKeyBundleLayoutMatchesKg,
                                DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
                              refine ⟨⟨hlen_eq.trans hl, hspk_eq.trans (by rw [hgam_eq hd1 hst1]; exact hs1),
                                hssig_eq.trans (by rw [hgam_eq hd2 hst2]; exact hs2),
                                hkpk_eq.trans (by rw [hgam_eq hd3 hst3]; exact hs3),
                                hksig_eq.trans (by rw [hgam_eq hd4 hst4]; exact hs4)⟩, hhas_eq.trans hhas⟩
                            | cons t5 rest2 =>
                              cases rest2 with
                              | cons _ _ => exact False.elim hb0
                              | nil =>
                                obtain ⟨⟨hl, hs1, hs2, hs3, hs4⟩, hhas, hop⟩ := hb0
                                have ⟨hd1, hst1⟩ := (hv_safe inp0 hinp_mem).1 t1 (by rw [ht0]; simp)
                                have ⟨hd2, hst2⟩ := (hv_safe inp0 hinp_mem).1 t2 (by rw [ht0]; simp)
                                have ⟨hd3, hst3⟩ := (hv_safe inp0 hinp_mem).1 t3 (by rw [ht0]; simp)
                                have ⟨hd4, hst4⟩ := (hv_safe inp0 hinp_mem).1 t4 (by rw [ht0]; simp)
                                have ⟨hd5, hst5⟩ := (hv_safe inp0 hinp_mem).1 t5 (by rw [ht0]; simp)
                                simp only [List.map_cons, List.map_nil, PreKeyBundleLayoutMatchesKg,
                                  DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg]
                                refine ⟨⟨hlen_eq.trans hl, hspk_eq.trans (by rw [hgam_eq hd1 hst1]; exact hs1),
                                  hssig_eq.trans (by rw [hgam_eq hd2 hst2]; exact hs2),
                                  hkpk_eq.trans (by rw [hgam_eq hd3 hst3]; exact hs3),
                                  hksig_eq.trans (by rw [hgam_eq hd4 hst4]; exact hs4)⟩,
                                  hhas_eq.trans hhas, hopk_eq.trans (by rw [hgam_eq hd5 hst5]; exact hop)⟩
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  refine ⟨hbme_inpN, by simp [ReadsFaithfullyKeygen, shiftVisEntry, shiftVisLayout, hinp_eq],
                    fun _ _ => trivial, ?_, ?_⟩
                  · obtain ⟨outKg, houtKg⟩ := hexitKg
                    intro bk hbk; simp only [nextBobBaseKeyKg, houtKg, hcmd] at hbk; rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk
                  · obtain ⟨outKg, houtKg⟩ := hexitKg
                    intro ek hek; simp only [houtKg]; rw [hbd_eq, hbd_pre] at hek; exact hSeen ek hek
                | _ => exact False.elim hfits_s
              | send _ =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                cases s with
                | messageEncrypt me stateIdx coinsLen pqIdx =>
                  have hinp_eq : inp0.layout = .single := by
                    have h1 : inp0 :: (drs0 ++ outs0) = stepView (Step.messageEncrypt me stateIdx coinsLen pqIdx) tr0' (runWrapped ev0) := by
                      rw [← hv_split, hvis_s]
                    unfold stepView at h1; simp only [hok_s, ↓reduceIte] at h1
                    unfold encDraws at h1
                    cases hnr : newRandoms tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') with
                    | nil =>
                      have hpt : inp0.kind = .pt := hbme_inp0.1.symm.trans (by unfold inputKind; rw [← hRunBasic.2.1, hcmd])
                      rw [hnr] at h1; simp only [List.nil_append] at h1
                      have hmem_rest : inp0 ∈ encSendEntry tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') stateIdx (runWrapped ev0) ++
                          exposures tr0' ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0') := by
                        rw [← h1]; exact List.mem_cons_self
                      rcases List.mem_append.mp hmem_rest with hsnd | hexp
                      · unfold encSendEntry at hsnd
                        cases hls : lastSent tr0' _ with
                        | none => rw [hls] at hsnd; cases hsnd
                        | some _ =>
                          rw [hls] at hsnd
                          cases hpp : pendingPreKey tr0' stateIdx with
                          | none =>
                            cases hwr : runWrapped ev0 with
                            | true => rw [hpp, hwr] at hsnd; cases hsnd
                            | false => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; cases hpt
                          | some _ =>
                            cases hwr : runWrapped ev0 with
                            | false => rw [hpp, hwr] at hsnd; cases hsnd
                            | true => rw [hpp, hwr] at hsnd; simp only [List.mem_singleton] at hsnd; subst hsnd; cases hpt
                      · cases (hExpKind _ hexp).symm.trans hpt
                    | cons r rest =>
                      rw [hnr] at h1; simp only [List.cons_append] at h1
                      have hcons := (List.cons.inj h1).1; rw [hcons]
                  have hin_eq : evKg.input = ev0.input := by
                    unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                    simp only [Bool.and_eq_true, beq_iff_eq] at hRunC; exact hRunC.2.1
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0
                    simp only [shiftVisEntry, shiftVisLayout, hinp_eq]
                    rcases ht0 : inp0.terms with _ | ⟨t0, rest⟩
                    · rw [ht0] at hb0; simp at hb0
                    · cases rest with
                      | cons _ _ => rw [ht0] at hb0; simp at hb0
                      | nil =>
                        rw [ht0] at hb0; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb0
                        have ⟨hd, hs⟩ := (hv_safe inp0 hinp_mem).1 t0 (by rw [ht0]; exact List.mem_cons_self)
                        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
                        rw [hin_eq, hgam_eq hd hs]; exact hb0
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  refine ⟨hbme_inpN, by simp [ReadsFaithfullyKeygen, shiftVisEntry, shiftVisLayout, hinp_eq],
                    fun _ _ => trivial, ?_, ?_⟩
                  · obtain ⟨outKg, houtKg⟩ := hexitKg
                    intro bk hbk; simp only [nextBobBaseKeyKg, houtKg, hcmd] at hbk; rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk
                  · obtain ⟨outKg, houtKg⟩ := hexitKg
                    intro ek hek; simp only [houtKg]; rw [hbd_eq, hbd_pre] at hek; exact hSeen ek hek
                | messageEncryptAbort me si =>
                  have hf := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns.messageEncryptAbort_ok_false me si tr0'
                  rw [hf] at hok_s; cases hok_s
                | _ => exact False.elim hfits_s
              | recv peer =>
                rw [hRunBasic.2.1.symm, hcmd] at hfits_s
                have hpk_compat := checkRunEventCompat_recv_prekey hcmd hexitKg hRunC
                cases s with
                | bobStart b a kh regA mh pqI sI =>
                  have hinp_eq : inp0 = ⟨.recv, received tr0' [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr0').toList, .preKeyRecv, none⟩ := by
                    have h1 : inp0 :: (drs0 ++ outs0) = stepView (Step.bobStart b a kh regA mh pqI sI) tr0' (runWrapped ev0) := by
                      rw [← hv_split, hvis_s]
                    unfold stepView at h1; simp only [hok_s, ↓reduceIte] at h1
                    dsimp only [bobVis] at h1
                    exact (List.cons.inj h1).1
                  have hlay : inp0.layout = .preKeyRecv := by rw [hinp_eq]
                  obtain ⟨hPqKey0, hOpkKey0, hMsgMac0, ek_bd, hEkNet0, hEkBdMem, hEkBdAll⟩ :=
                    bobStart_ok_extract hts_pre hok_s
                  have hb0 := hbme_inp0.2; rw [hlay] at hb0
                  have hRecv0 : ∃ ek0 ct0 msg0,
                      (inp0.terms = [ek0, ct0, msg0] ∨ ∃ opk0, inp0.terms = [ek0, ct0, msg0, opk0]) ∧
                      PreKeyRecvMatches interp' r0 S0 g0 ev0.input [ek0, ct0, msg0] := by
                    cases ht0 : inp0.terms with
                    | nil => rw [ht0] at hb0; exact False.elim hb0
                    | cons ek0 r1 =>
                      cases r1 with
                      | nil => rw [ht0] at hb0; exact False.elim hb0
                      | cons ct0 r2 =>
                        cases r2 with
                        | nil => rw [ht0] at hb0; exact False.elim hb0
                        | cons msg0 rest =>
                          rw [ht0] at hb0
                          cases rest with
                          | nil => exact ⟨ek0, ct0, msg0, Or.inl rfl, hb0.1⟩
                          | cons opk0 rest2 =>
                            cases rest2 with
                            | cons _ _ => exact False.elim hb0
                            | nil => exact ⟨ek0, ct0, msg0, Or.inr ⟨opk0, rfl⟩, hb0.1⟩
                  obtain ⟨ek0, ct0, msg0, hterms_or, p0, hp0, hbk0, hct0, hmsg0, hver0, _, _, hik0, _⟩ := hRecv0
                  obtain ⟨hparty_bob, pKg, hpKg, hbk_eq, hct_eq, hmsg_eq, hver_eq, hik_eq, hinner_eq,
                    hspk1, hkpk1, hopk_cases⟩ := hpk_compat.1 p0 hp0 hver0
                  have hb_eq : b = ks.bob := by
                    have h1 : some b = some ev0.party := hparty_s
                    injection h1 with h2; rw [h2, ← hRunBasic.1, hparty_bob, hB]
                  have hEk0_eq : ek0 = ek_bd ∧ tr0'.getMessageSentAt mh.msg = some msg0 := by
                    have hlen_rec : (received tr0' [mh.ek, mh.ct, mh.msg]).length ≤ 3 := by
                      unfold received; exact (List.length_filterMap_le _ _).trans (by simp)
                    have hrec_eq : received tr0' [mh.ek, mh.ct, mh.msg] = [ek0, ct0, msg0] := by
                      rcases hterms_or with h3 | ⟨opk0, h4⟩
                      · rw [hinp_eq] at h3; dsimp only at h3
                        cases hopk_v : bobOpkPk b kh tr0' with
                        | none => rw [hopk_v] at h3; simpa using h3
                        | some o =>
                          rw [hopk_v] at h3; simp only [Option.toList_some] at h3
                          have hgt : (received tr0' [mh.ek, mh.ct, mh.msg]).length + 1 = 3 := by
                            have := congrArg List.length h3; simp at this; omega
                          have : (received tr0' [mh.ek, mh.ct, mh.msg]).length = 3 := by
                            have ho : ((DY.Libsignal.Composed.bobStart b a kh regA mh pqI sI).run tr0').1.isSome = true := by
                              unfold Step.ok Step.toInput at hok_s
                              rwa [stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqI, sI) tr0'] at hok_s
                            obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
                            unfold DY.Libsignal.Composed.bobStart at hrun
                            obtain ⟨o', hhs', hrest', _⟩ := run_bind_some hrun
                            have hhs_res : ((DY.Libsignal.PQXDH.bobHandshake b a kh regA mh.ek mh.ct).run tr0').2.val = tr0' ∧
                                ∃ ct', tr0'.getMessageSentAt mh.ct = some ct' := by
                              unfold DY.Libsignal.PQXDH.bobHandshake at hhs' ⊢
                              obtain ⟨ikB', h1, h2, ht1⟩ := run_bind_some hhs'; rw [(run_getKey_some h1).2] at h2 ht1
                              obtain ⟨spk', h3, h4, ht2⟩ := run_bind_some h2; rw [(run_getKey_some h3).2] at h4 ht2
                              obtain ⟨pqsk', h5, h6, ht3⟩ := run_bind_some h4; rw [(run_getKey_some h5).2] at h6 ht3
                              have htail : ∀ (opkSk : Option DY.Bytes),
                                  let rest : Traceful DY.Libsignal.PQXDH.BobHandshakeOut := do
                                    let (ikA, _) ← DY.Libsignal.PQXDH.lookupIdentity a regA
                                    let ek ← DY.Network.receiveMessage mh.ek
                                    let ct ← DY.Network.receiveMessage mh.ct
                                    guard (DY.X25519.isCanonicalKey ek)
                                    let some keys := DY.Libsignal.PQXDH.bobAgreement ikB' spk' pqsk' opkSk ikA ek ct | failure
                                    pure { ikB := DY.DiffieHellman.dhPk ikB', ikA, spk := DY.DiffieHellman.dhPk spk',
                                           pqpk := DY.PQKem.kemPk pqsk', opk := opkSk.map DY.DiffieHellman.dhPk,
                                           ek, ct, spkSk := spk', keys }
                                  (rest.run tr0').1 = some o' →
                                  (rest.run tr0').2.val = tr0' ∧ ∃ ct', tr0'.getMessageSentAt mh.ct = some ct' := by
                                intro opkSk rest h8
                                obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8; rw [(run_lookupIdentity_some h9).2] at h10 ht5
                                obtain ⟨_, h11, h12, ht6⟩ := run_bind_some h10; rw [(run_receiveMessage_some h11).2] at h12 ht6
                                obtain ⟨ct', h13, h14, ht7⟩ := run_bind_some h12
                                obtain ⟨hctNet, htr_ct⟩ := run_receiveMessage_some h13; rw [htr_ct] at h14 ht7
                                obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14; rw [(run_guard_some h15).2] at h16 ht8
                                exact ⟨(by
                                    rw [ht5, ht6, ht7, ht8]; unfold DY.Libsignal.PQXDH.bobAgreement
                                    rw [show (pure _ : Option HandshakeKeys) = some _ from rfl]; dsimp only
                                    rw [DY.Traceful.run_pure]), ⟨ct', hctNet⟩⟩
                              rw [ht1, ht2, ht3]
                              cases hko : kh.opk with
                              | none =>
                                simp only [hko] at h6 ⊢
                                rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h6 ⊢; dsimp only at h6 ⊢
                                exact htail none h6
                              | some i =>
                                simp only [hko] at h6 ⊢
                                obtain ⟨x, hx, h7, htx⟩ := run_bind_some h6
                                rw [(run_getKey_some hx).2] at h7 htx
                                rw [htx]; rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h7 ⊢; dsimp only at h7 ⊢
                                exact htail (some x) h7
                            rw [hhs_res.1] at hrest'
                            obtain ⟨_, hrm', _, _⟩ := run_bind_some hrest'
                            obtain ⟨⟨msg', hmsg_net, _⟩, _⟩ := run_receiveSignalMsg_props hrm'
                            obtain ⟨ct', hct_net⟩ := hhs_res.2
                            simp [received, hEkNet0, hct_net, hmsg_net]
                          omega
                      · rw [hinp_eq] at h4; dsimp only at h4
                        cases hopk_v : bobOpkPk b kh tr0' with
                        | none =>
                          rw [hopk_v] at h4; simp only [Option.toList_none, List.append_nil] at h4
                          have := congrArg List.length h4; simp at this; omega
                        | some o =>
                          rw [hopk_v] at h4; simp only [Option.toList_some] at h4
                          have hlen3 : (received tr0' [mh.ek, mh.ct, mh.msg]).length = 3 := by
                            have := congrArg List.length h4; simp at this; omega
                          cases hr_eq : received tr0' [mh.ek, mh.ct, mh.msg] with
                          | nil => rw [hr_eq] at hlen3; cases hlen3
                          | cons a1 r1 =>
                            cases r1 with
                            | nil => rw [hr_eq] at hlen3; cases hlen3
                            | cons a2 r2 =>
                              cases r2 with
                              | nil => rw [hr_eq] at hlen3; cases hlen3
                              | cons a3 rest =>
                                cases rest with
                                | cons _ _ => rw [hr_eq] at hlen3; simp at hlen3
                                | nil =>
                                  rw [hr_eq] at h4
                                  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h4
                                  obtain ⟨rfl, rfl, rfl, _⟩ := h4; rfl
                    unfold received at hrec_eq
                    simp only [List.filterMap_cons, hEkNet0] at hrec_eq
                    cases hct_get : tr0'.getMessageSentAt mh.ct with
                    | none =>
                      rw [hct_get] at hrec_eq
                      cases hmsg_get : tr0'.getMessageSentAt mh.msg <;> simp [hmsg_get] at hrec_eq
                    | some ct' =>
                      rw [hct_get] at hrec_eq
                      cases hmsg_get : tr0'.getMessageSentAt mh.msg with
                      | none => simp [hmsg_get] at hrec_eq
                      | some msg' =>
                        simp only [hmsg_get, List.filterMap_nil, List.cons.injEq, and_true] at hrec_eq
                        exact ⟨hrec_eq.1.symm, congrArg some hrec_eq.2.2⟩
                  have ⟨hdek, hsek⟩ := (hv_safe inp0 hinp_mem).1 ek0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have ⟨hdct, hsct⟩ := (hv_safe inp0 hinp_mem).1 ct0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have ⟨hdmsg, hsmsg⟩ := (hv_safe inp0 hinp_mem).1 msg0 (by rcases hterms_or with h | ⟨_, h⟩ <;> simp [h])
                  have hMsgMac : ∀ pm, parseTrSignalMsg msg0 = some pm → MacLenOk pm.mac := by
                    intro pm hpm
                    obtain ⟨pm', hpm', hmac'⟩ := hMsgMac0 msg0 hEk0_eq.2
                    rw [hpm] at hpm'; injection hpm' with he; subst he; exact hmac'
                  have hPreKeyMatchN : PreKeyRecvMatchesKeygen interp ks SN gN evKg.input
                      [shiftTerm L₀ Δ ek0, shiftTerm L₀ Δ ct0, shiftTerm L₀ Δ msg0] := by
                    refine ⟨pKg, hpKg,
                      by rw [hbk_eq, hgam_eq hdek hsek]; exact hbk0,
                      by rw [hct_eq, hgam_eq hdct hsct]; exact hct0,
                      by rw [hmsg_eq, hgam_eq hdmsg hsmsg]; exact hmsg0,
                      hver_eq.trans hver0, hspk1,
                      ⟨1#32, hkpk1, by decide, by rw [hnB]; cases w.withOpk <;> decide⟩,
                      by rw [hik_eq, ← show r0.ikASecBytes = keygenIkSec ks.coinsA from hik_r0, ← patchInterpForKeygen_pubBytes]; exact hik0, ?_⟩
                    rcases hopk_cases with ⟨hn, _⟩ | ⟨hw, h1, _⟩
                    · exact ⟨false, pKg, hpKg, hn⟩
                    · exact ⟨true, pKg, hpKg, 1#32, h1, by decide, by simp [hnB, hw]⟩
                  have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                      (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                    refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                    simp only [shiftVisEntry, shiftVisLayout, hlay]
                    rcases hterms_or with h3 | ⟨opk0, h4⟩
                    · rw [h3] at hb0 ⊢
                      simp only [List.map_cons, List.map_nil, PreKeyRecvOpkMatchesKeygen]
                      refine ⟨hPreKeyMatchN, pKg, hpKg, ?_⟩
                      obtain ⟨p0', hp0', hnone0⟩ := hb0.2
                      have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0)
                      subst hp_s
                      rcases hopk_cases with ⟨hn, _⟩ | ⟨_, _, hsome0⟩
                      · exact hn
                      · rw [hnone0] at hsome0; cases hsome0
                    · rw [h4] at hb0 ⊢
                      simp only [List.map_cons, List.map_nil, PreKeyRecvOpkMatchesKeygen]
                      obtain ⟨p0', hp0', hsome0, hw_true⟩ := hb0.2
                      have hw_true' : w.withOpk = true := by simpa [r0, compRecordsReal] using hw_true
                      have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0)
                      subst hp_s
                      rcases hopk_cases with ⟨_, hnone0⟩ | ⟨_, h1Kg, _⟩
                      · rw [hnone0] at hsome0; cases hsome0
                      · have hopk0_eq : opk0 = DY.DiffieHellman.dhPk (randTerm 22 32) := by
                          rw [hinp_eq] at h4; dsimp only at h4
                          cases hopk_v : bobOpkPk b kh tr0' with
                          | none =>
                            rw [hopk_v] at h4; simp only [Option.toList_none, List.append_nil] at h4
                            have hle : (received tr0' [mh.ek, mh.ct, mh.msg]).length ≤ 3 := by
                              unfold received; exact (List.length_filterMap_le _ _).trans (by simp)
                            have := congrArg List.length h4; simp at this; omega
                          | some o =>
                            rw [hopk_v] at h4; simp only [Option.toList_some] at h4
                            have hlen3 : (received tr0' [mh.ek, mh.ct, mh.msg]).length = 3 := by
                              have := congrArg List.length h4; simp at this; omega
                            cases hr_eq : received tr0' [mh.ek, mh.ct, mh.msg] with
                            | nil => rw [hr_eq] at hlen3; cases hlen3
                            | cons _ r1 =>
                              cases r1 with
                              | nil => rw [hr_eq] at hlen3; cases hlen3
                              | cons _ r2 =>
                                cases r2 with
                                | nil => rw [hr_eq] at hlen3; cases hlen3
                                | cons _ rest =>
                                  cases rest with
                                  | cons _ _ => rw [hr_eq] at hlen3; simp at hlen3
                                  | nil =>
                                    rw [hr_eq] at h4
                                    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at h4
                                    have ho_eq : o = opk0 := h4.2.2.2
                                    subst ho_eq
                                    unfold bobOpkPk at hopk_v
                                    cases hko : kh.opk with
                                    | none => rw [hko] at hopk_v; cases hopk_v
                                    | some h_idx =>
                                      rw [hko] at hopk_v; simp only [Option.bind_some] at hopk_v
                                      rw [hOpkKey0 h_idx hko] at hopk_v
                                      injection hopk_v with h; exact h.symm
                        have hopk_gam : gamma interp SN gN (shiftTerm L₀ Δ opk0) =
                            pubBytes interp (keygenOpkSec ks.coinsB 0) := by
                          have hL26 : L₀ = 26 := by simp [L₀, baseLen, hw_true']
                          rw [hopk0_eq]; unfold shiftTerm; rw [mapRandIdx_dhPk, mapRandIdx_randTerm,
                            shiftIdx_of_lt (by omega : 22 < L₀)]
                          have hNeR : r0.alice ≠ r0.bob := by simp [r0, compRecordsReal]
                          have hr0 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0 hNeR
                          have h22_g0 : g0.σ 22 32 = w.opk := by
                            have := hgs0.1 (22, 32) (by rw [hr0]; simp [r0, compRecordsReal, hw_true'])
                            simpa [r0, compRecordsReal, PQXDHSpqrSetup.fresh] using this
                          have h22_gN : gN.σ 22 32 = keygenOpkSec ks.coinsB 0 := by
                            have hhopk := hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_true'
                            simp only [gN, shiftGhost, show (22 : Nat) < L₀ by omega, ↓reduceIte,
                              show ¬ ((22 = 11 ∨ 22 = 16 ∨ 22 = 17) ∧ 32 = 64) by omega]
                            rw [h22_g0, hhopk]
                          have h22_gam : gamma interp SN gN (DY.DiffieHellman.dhPk (randTerm 22 32)) =
                              pubBytes interp (gN.σ 22 32) := by
                            have hd22 : DhNormalized (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
                              dhNormalized_dhPk.mpr (dhNormalized_randTerm 22 32)
                            have hs22 : StrictShiftSafe (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
                              strictShiftSafe_dhPk.mpr (strictShiftSafe_randTerm_of_ge18 (by decide))
                            have hsh22 : shiftTerm L₀ Δ (DY.DiffieHellman.dhPk (randTerm 22 32)) =
                                DY.DiffieHellman.dhPk (randTerm 22 32) := by
                              unfold shiftTerm; rw [mapRandIdx_dhPk, mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 22 < L₀)]
                            rw [← hsh22, hgam_eq0 hd22 hs22]
                            rw [show gamma interp S0 g0 (DY.DiffieHellman.dhPk (randTerm 22 32)) =
                                pubBytes interp (g0.σ 22 32) by
                              unfold gamma gamma'
                              change (((({ sk := randTerm 22 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
                                (DY.Libsignal.Composed.Refinement.concretizeAll interp S0 g0)).bytes) = _
                              rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk interp)]
                              dsimp only [DY.Libsignal.Composed.Refinement.concretizeDhPk,
                                DY.Libsignal.Composed.Refinement.node]
                              change pubBytes interp ((((({ timestamp := 22, size := 32 } : DY.Random.Random DY.Bytes).pack).rec
                                (DY.Libsignal.Composed.Refinement.concretizeAll interp S0 g0)).bytes)) = _
                              rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeRandom g0)]
                              simp [DY.Libsignal.Composed.Refinement.concretizeRandom, DY.Libsignal.Composed.Refinement.node]]
                            rw [h22_gN, h22_g0, hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_true']
                          rw [h22_gam, h22_gN]
                        exact ⟨hPreKeyMatchN, pKg, 1#32, hpKg, h1Kg, by decide, by simp [hnB, hw_true'], hopk_gam⟩
                  have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                    unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hlay]
                    have hx0_mem : (⟨ek0, ct0, msg0⟩ : PreKeyRep) ∈ preKeyRepresentationsOn interp' r0 S0 g0 tr0' ev0.input := by
                      unfold ReadsFaithfully at hreads0; rw [hlay] at hreads0
                      rcases hterms_or with h3 | ⟨opk0, h4⟩
                      · rw [h3] at hreads0; exact hreads0
                      · rw [h4] at hreads0; exact hreads0
                    have hxN := preKeyRep_mem_of_shift hc hcompat hgs0 hr_pre hsek hsct hsmsg hMsgMac
                      (fun p0' hp0' hv0' => (hpk_compat.1 p0' hp0' hv0').2) hx0_mem
                    rcases hterms_or with h3 | ⟨opk0, h4⟩
                    · simp only [h3, List.map_cons, List.map_nil]; exact hxN
                    · simp only [h4, List.map_cons, List.map_nil]; exact hxN
                  have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                      (shiftStep L₀ Δ (Step.bobStart b a kh regA mh pqI sI)) evKg.input := by
                    intro pKg' hpKg'
                    rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                    have hnotK0 : ¬ ∃ ek ∈ bobDoneBaseKeys tr0', ecKey (gamma interp' S0 g0 ek) = p0.baseKey.take 33 :=
                      hpath0 p0 hp0
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · intro ⟨hbk_eq', _⟩
                      obtain ⟨ek, hek, hek_eq⟩ := hBkInv (pKg.baseKey.take 33) hbk_eq'
                      rw [← hbd_pre] at hek
                      exact hnotK0 ⟨ek, hek, by rw [gamma_patch_eq, ← hbk_eq]; exact hek_eq⟩
                    · unfold FreshKyberPreKeyOnKg
                      rw [hkpk1]; simp only [↓reduceIte]
                      intro ekN hekN
                      have hekN_all : ekN ∈ bobDoneBaseKeysKg trN' := by
                        unfold bobDoneBaseKeysKg; unfold bobDoneLrBaseKeysKg at hekN
                        rw [List.mem_filterMap] at hekN ⊢
                        obtain ⟨i, hi, hget⟩ := hekN
                        refine ⟨i, hi, ?_⟩
                        cases hev : trN'.getEventAt PQXDHEvent i with
                        | none => rw [hev] at hget; cases hget
                        | some ev =>
                          rw [hev] at hget
                          cases ev with
                          | BobDone _ _ _ _ _ _ _ _ _ _ =>
                            dsimp only at hget; split at hget
                            · exact hget
                            · cases hget
                          | _ => cases hget
                      rw [shiftTraceRel_bobDoneBaseKeys hr_pre, List.mem_map] at hekN_all
                      obtain ⟨ek, hek_bd, rfl⟩ := hekN_all
                      have ⟨hdek', hsek'⟩ := hBdTermProps hr_pre hts_pre hek_bd
                      intro heq
                      exact hnotK0 ⟨ek, hek_bd, by rw [← hgam_eq hdek' hsek', ← heq, hbk_eq]⟩
                    · intro kid pqskTerm hkid hpqsk
                      rw [hkpk1] at hkid; injection hkid with hk1; subst hk1
                      unfold bobPqskTerm? at hpqsk; simp only [↓reduceIte, Option.some.injEq] at hpqsk; subst hpqsk
                      obtain ⟨hStPq, _⟩ := run_getKey_some hPqKey0
                      have hStPqN : trN'.getLocalStateAt PQXDHState (shiftIdx L₀ Δ kh.pqspk) =
                          some ⟨ks.bob, { kind := .pqPrekey, sk := randTerm 16 64 }⟩ := by
                        rw [hr_pre.pqSt_eq kh.pqspk, hStPq, hb_eq]
                        simp only [Option.map_some, ShiftLiftTrace.shiftLocalPQXDH]
                        have h16_s : shiftTerm L₀ Δ (randTerm 16 64) = randTerm 16 64 := by
                          unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 16 < L₀)]
                        rw [h16_s]
                      exact run_getKey_of_st hStPqN
                    · intro id opkTerm hid hopkT
                      rcases hopk_cases with ⟨hn, _⟩ | ⟨hw, h1Kg, hsome0⟩
                      · rw [hn] at hid; cases hid
                      · rw [h1Kg] at hid; injection hid with hid1; subst hid1
                        unfold bobOpkTerm? at hopkT
                        have h1le : (1 : Nat) ≤ (1#32 : BitVec 32).toNat ∧ (1#32 : BitVec 32).toNat ≤ ks.nB := by
                          simp [hnB, hw]
                        simp only [h1le] at hopkT
                        injection hopkT with hopk_eq
                        have hopk_eq' : opkTerm = randTerm 22 32 := by simpa using hopk_eq.symm
                        subst hopk_eq'
                        have hkh_some : ∃ h0, kh.opk = some h0 := by
                          rcases hterms_or with h3 | ⟨opk0, h4⟩
                          · rw [h3] at hb0
                            obtain ⟨p0', hp0', hn0⟩ := hb0.2
                            have hp_s : p0' = p0 := Option.some.inj (hp0'.symm.trans hp0)
                            subst hp_s; rw [hn0] at hsome0; cases hsome0
                          · rw [hinp_eq] at h4; dsimp only at h4
                            cases hko : kh.opk with
                            | some h0 => exact ⟨h0, rfl⟩
                            | none =>
                              have hbopk : bobOpkPk b kh tr0' = none := by simp [bobOpkPk, hko]
                              rw [hbopk] at h4; simp only [Option.toList_none, List.append_nil] at h4
                              have hle : (received tr0' [mh.ek, mh.ct, mh.msg]).length ≤ 3 := by
                                unfold received; exact (List.length_filterMap_le _ _).trans (by simp)
                              have := congrArg List.length h4; simp at this; omega
                        obtain ⟨h0, hkh0⟩ := hkh_some
                        obtain ⟨hStOpk, _⟩ := run_getKey_some (hOpkKey0 h0 hkh0)
                        refine ⟨shiftIdx L₀ Δ h0, by dsimp only [shiftBobKeyHandles]; rw [hkh0]; rfl, ?_⟩
                        have hL26 : L₀ = 26 := by simp [L₀, baseLen, hw]
                        have hStOpkN : trN'.getLocalStateAt PQXDHState (shiftIdx L₀ Δ h0) =
                            some ⟨ks.bob, { kind := .oneTimePrekey, sk := randTerm 22 32 }⟩ := by
                          rw [hr_pre.pqSt_eq h0, hStOpk, hb_eq]
                          simp only [Option.map_some, ShiftLiftTrace.shiftLocalPQXDH]
                          have h22_s : shiftTerm L₀ Δ (randTerm 22 32) = randTerm 22 32 := by
                            unfold shiftTerm; rw [mapRandIdx_randTerm, shiftIdx_of_lt (by omega : 22 < L₀)]
                          rw [h22_s]
                        exact run_getKey_of_st hStOpkN
                  -- Update `bobBk` and `seenBks` after `bobStart`
                  obtain ⟨outKg, houtKg⟩ := hexitKg
                  have hPartyKgBob : evKg.party = ks.bob := by rw [hparty_bob, hB]
                  have hek_gam : ecKey (gamma interp S0 g0 ek_bd) = pKg.baseKey.take 33 := by
                    rw [← hEk0_eq.1, hbk_eq, ← gamma_patch_eq]; exact hbk0.symm
                  refine ⟨hbme_inpN, hreadsN, hpathN, ?_, ?_⟩
                  · intro bk hbk
                    unfold nextBobBaseKeyKg at hbk
                    simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hbk
                    injection hbk with hbk_eq'; subst hbk_eq'
                    exact ⟨ek_bd, hEkBdMem, hek_gam⟩
                  · intro ek' hek'
                    simp only [houtKg, hPartyKgBob, ↓reduceIte, hpKg]
                    rcases hEkBdAll ek' hek' with hprev | rfl
                    · rw [hbd_pre] at hprev; exact List.mem_cons_of_mem _ (hSeen ek' hprev)
                    · rw [hek_gam]; exact List.mem_cons_self
                | messageDecrypt me stateIdx msgIdx pqI sI =>
                  have hMsgMac : ∀ raw, tr0'.getMessageSentAt msgIdx = some raw →
                      ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac :=
                    fun raw hraw => messageDecrypt_ok_macLenOk hok_s hraw
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  -- Extract `inp0` from `decVis`
                  have hmsg_at : ∃ raw, tr0'.getMessageSentAt msgIdx = some raw ∧
                      inp0 = ⟨.recv, [raw],
                        if runWrapped ev0 then .preKeyInner (sessionBaseKeys tr0' stateIdx) else .whisper, none⟩ := by
                    have ho : ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqI sI).run tr0').1.isSome = true := by
                      unfold Step.ok Step.toInput at hok_s
                      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqI, sI) tr0'] at hok_s
                    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
                    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hrun
                    obtain ⟨_, h1, h2, _⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2
                    obtain ⟨_, h3, _, _⟩ := run_bind_some h2
                    obtain ⟨⟨raw, hraw, _⟩, _⟩ := run_receiveSignalMsg_props h3
                    have h1' : inp0 :: (drs0 ++ outs0) = stepView (Step.messageDecrypt me stateIdx msgIdx pqI sI) tr0' (runWrapped ev0) := by
                      rw [← hv_split, hvis_s]
                    unfold stepView at h1'; simp only [hok_s, ↓reduceIte] at h1'
                    dsimp only [decVis] at h1'; rw [hraw] at h1'
                    simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at h1'
                    exact ⟨raw, hraw, (List.cons.inj h1').1⟩
                  obtain ⟨raw, hraw, hinp_eq⟩ := hmsg_at
                  have hRawMac : ∀ pm, parseTrSignalMsg raw = some pm → MacLenOk pm.mac := by
                    intro pm hpm; obtain ⟨pm', hpm', hmac'⟩ := hMsgMac raw hraw
                    rw [hpm] at hpm'; injection hpm' with he; subst he; exact hmac'
                  have ⟨hdraw, hsraw⟩ := (hv_safe inp0 hinp_mem).1 raw (by rw [hinp_eq]; exact List.mem_cons_self)
                  cases hwr : runWrapped ev0
                  · -- Whisper decrypt
                    rw [hwr] at hinp_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, ht0, hev0_w⟩ := hb0
                    injection ht0 with ht0_eq; subst ht0_eq
                    have hparse0_none : parsePreKeyWire ev0.input = none := by
                      rw [hev0_w]; unfold parsePreKeyWire; simp [show wireWhisperTag ≠ wirePrekeyTag by decide]
                    have hin_eq : evKg.input = ev0.input := by
                      by_contra hne
                      unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                      simp only [Bool.and_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hparse0_none] at hRunC
                      have hfalse := hRunC.2.2
                      cases hp : parsePreKeyWire evKg.input <;> simp [hp] at hfalse
                    have hparseKg_none : parsePreKeyWire evKg.input = none := by rw [hin_eq]; exact hparse0_none
                    have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                        (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                      refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                      simp only [shiftVisEntry, shiftVisLayout, hinp_eq]
                      exact ⟨shiftTerm L₀ Δ raw, rfl, by rw [hin_eq, hev0_w, hgam_eq hdraw hsraw]⟩
                    have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                      unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      rw [hin_eq, hev0_w]
                      unfold ReadsFaithfully at hreads0; rw [hinp_eq, hev0_w] at hreads0
                      exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac hreads0
                    have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                        (shiftStep L₀ Δ (Step.messageDecrypt me stateIdx msgIdx pqI sI)) evKg.input := by
                      intro p hp; rw [hparseKg_none] at hp; cases hp
                    obtain ⟨outKg, houtKg⟩ := hexitKg
                    refine ⟨hbme_inpN, hreadsN, hpathN, ?_, ?_⟩
                    · intro bk hbk; unfold nextBobBaseKeyKg at hbk
                      simp only [houtKg, hcmd, hparseKg_none] at hbk
                      have hbk' : bobBk = some bk := by split at hbk <;> exact hbk
                      rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk'
                    · intro ek hek; simp only [houtKg, hparseKg_none]
                      rw [hbd_eq, hbd_pre] at hek
                      split <;> exact hSeen ek hek
                  · -- Promoted PreKey decrypt
                    rw [hwr] at hinp_eq; simp only [↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, p0, ht0, hp0, hver0, hik0, ⟨ek0, hek0_mem, hbk0⟩, hmsg0⟩ := hb0
                    injection ht0 with ht0_eq; subst ht0_eq
                    obtain ⟨hparty_bob, pKg, hpKg, hbk_eq, _, hmsg_eq, hver_eq, hik_eq, _, _, _, _⟩ :=
                      hpk_compat.1 p0 hp0 hver0
                    have ⟨hdek0, hsek0⟩ := (hv_safe inp0 hinp_mem).2 (sessionBaseKeys tr0' stateIdx)
                      (by rw [hinp_eq]) ek0 hek0_mem
                    have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                        (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                      refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                      simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      exact ⟨shiftTerm L₀ Δ raw, pKg, rfl, hpKg, hver_eq.trans hver0,
                        by rw [hik_eq, ← hik_r0, ← patchInterpForKeygen_pubBytes]; exact hik0,
                        ⟨shiftTerm L₀ Δ ek0, List.mem_map_of_mem hek0_mem, by rw [hbk_eq, hgam_eq hdek0 hsek0]; exact hbk0⟩,
                        by rw [hmsg_eq, hgam_eq hdraw hsraw]; exact hmsg0⟩
                    have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                      unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      intro pKg' hpKg'
                      rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                      unfold ReadsFaithfully at hreads0; rw [hinp_eq] at hreads0
                      rw [hmsg_eq]
                      exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac (hreads0 p0 hp0)
                    have hPartyKgBob : evKg.party = ks.bob := by rw [hparty_bob, hB]
                    obtain ⟨outKg, houtKg⟩ := hexitKg
                    have hKnown0 : ∃ ek ∈ bobDoneBaseKeys tr0', ecKey (gamma interp' S0 g0 ek) = p0.baseKey.take 33 :=
                      hpath0 p0 hp0
                    obtain ⟨ek_kn, hek_kn, hek_kn_eq⟩ := hKnown0
                    have hInSeen : pKg.baseKey.take 33 ∈ seenBks := by
                      have hek' : ek_kn ∈ bobDoneBaseKeys tr0 := by rwa [← hbd_pre]
                      have hs' := hSeen ek_kn hek'
                      rwa [← gamma_patch_eq (interp := interp) (w := w) (seedB := keygenLrKyberSeed ks.coinsB),
                           hek_kn_eq, ← hbk_eq] at hs'
                    have hActiveN : ActiveBobBaseKeyMatchesKg bobBk pKg := by
                      simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hBkCur
                      have hcont : seenBks.contains (pKg.baseKey.take 33) = true := by
                        simpa using hInSeen
                      simp only [hcont, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBkCur
                      exact hBkCur
                    have ⟨hdek_kn, hsek_kn⟩ := hBdTermProps hr_pre hts_pre hek_kn
                    have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                        (shiftStep L₀ Δ (Step.messageDecrypt me stateIdx msgIdx pqI sI)) evKg.input := by
                      intro pKg' hpKg'; rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                      refine ⟨hActiveN, shiftTerm L₀ Δ ek_kn, ?_, ?_⟩
                      · rw [shiftTraceRel_bobDoneBaseKeys hr_pre]; exact List.mem_map_of_mem hek_kn
                      · rw [hgam_eq hdek_kn hsek_kn, hbk_eq]; exact hek_kn_eq
                    refine ⟨hbme_inpN, hreadsN, hpathN, ?_, ?_⟩
                    · intro bk hbk; unfold nextBobBaseKeyKg at hbk
                      simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hbk
                      injection hbk with he; subst he
                      exact ⟨ek_kn, by rw [hbd_eq]; exact hek_kn, by rw [← gamma_patch_eq, hbk_eq]; exact hek_kn_eq⟩
                    · intro ek hek; simp only [houtKg, hPartyKgBob, ↓reduceIte, hpKg]
                      rw [hbd_eq, hbd_pre] at hek
                      exact List.mem_cons_of_mem _ (hSeen ek hek)
                | messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI =>
                  have hMsgMac : ∀ raw, tr0'.getMessageSentAt msgIdx = some raw →
                      ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac :=
                    fun raw hraw => messageDecryptSkipped_ok_macLenOk hok_s hraw
                  have hbd_eq := bobDoneBaseKeys_eq_of_ne_bobStart hcl_s (fun _ _ _ _ _ _ _ h => by cases h) (fun _ => hok_s)
                  have hmsg_at : ∃ raw, tr0'.getMessageSentAt msgIdx = some raw ∧
                      inp0 = ⟨.recv, [raw],
                        if runWrapped ev0 then .preKeyInner (sessionBaseKeys tr0' stateIdx) else .whisper, none⟩ := by
                    have ho : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI).run tr0').1.isSome = true := by
                      unfold Step.ok Step.toInput at hok_s
                      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqI, sI) tr0'] at hok_s
                    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
                    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hrun
                    obtain ⟨_, h1, h2, _⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2
                    obtain ⟨_, h3, _, _⟩ := run_bind_some h2
                    obtain ⟨⟨raw, hraw, _⟩, _⟩ := run_receiveSignalMsg_props h3
                    have h1' : inp0 :: (drs0 ++ outs0) = stepView (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI) tr0' (runWrapped ev0) := by
                      rw [← hv_split, hvis_s]
                    unfold stepView at h1'; simp only [hok_s, ↓reduceIte] at h1'
                    dsimp only [decVis] at h1'; rw [hraw] at h1'
                    simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append] at h1'
                    exact ⟨raw, hraw, (List.cons.inj h1').1⟩
                  obtain ⟨raw, hraw, hinp_eq⟩ := hmsg_at
                  have hRawMac : ∀ pm, parseTrSignalMsg raw = some pm → MacLenOk pm.mac := by
                    intro pm hpm; obtain ⟨pm', hpm', hmac'⟩ := hMsgMac raw hraw
                    rw [hpm] at hpm'; injection hpm' with he; subst he; exact hmac'
                  have ⟨hdraw, hsraw⟩ := (hv_safe inp0 hinp_mem).1 raw (by rw [hinp_eq]; exact List.mem_cons_self)
                  cases hwr : runWrapped ev0
                  · rw [hwr] at hinp_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, ht0, hev0_w⟩ := hb0
                    injection ht0 with ht0_eq; subst ht0_eq
                    have hparse0_none : parsePreKeyWire ev0.input = none := by
                      rw [hev0_w]; unfold parsePreKeyWire; simp [show wireWhisperTag ≠ wirePrekeyTag by decide]
                    have hin_eq : evKg.input = ev0.input := by
                      by_contra hne
                      unfold checkRunEventCompat at hRunC; rw [hcmd] at hRunC
                      simp only [Bool.and_eq_true, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hparse0_none] at hRunC
                      have hfalse := hRunC.2.2
                      cases hp : parsePreKeyWire evKg.input <;> simp [hp] at hfalse
                    have hparseKg_none : parsePreKeyWire evKg.input = none := by rw [hin_eq]; exact hparse0_none
                    have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                        (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                      refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                      simp only [shiftVisEntry, shiftVisLayout, hinp_eq]
                      exact ⟨shiftTerm L₀ Δ raw, rfl, by rw [hin_eq, hev0_w, hgam_eq hdraw hsraw]⟩
                    have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                      unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      rw [hin_eq, hev0_w]
                      unfold ReadsFaithfully at hreads0; rw [hinp_eq, hev0_w] at hreads0
                      exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac hreads0
                    have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                        (shiftStep L₀ Δ (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI)) evKg.input := by
                      intro p hp; rw [hparseKg_none] at hp; cases hp
                    obtain ⟨outKg, houtKg⟩ := hexitKg
                    refine ⟨hbme_inpN, hreadsN, hpathN, ?_, ?_⟩
                    · intro bk hbk; unfold nextBobBaseKeyKg at hbk
                      simp only [houtKg, hcmd, hparseKg_none] at hbk
                      have hbk' : bobBk = some bk := by split at hbk <;> exact hbk
                      rw [hbd_eq, hbd_pre]; exact hBkInv bk hbk'
                    · intro ek hek; simp only [houtKg, hparseKg_none]
                      rw [hbd_eq, hbd_pre] at hek
                      split <;> exact hSeen ek hek
                  · rw [hwr] at hinp_eq; simp only [↓reduceIte] at hinp_eq
                    have hb0 := hbme_inp0.2; rw [hinp_eq] at hb0; dsimp only at hb0
                    obtain ⟨t0, p0, ht0, hp0, hver0, hik0, ⟨ek0, hek0_mem, hbk0⟩, hmsg0⟩ := hb0
                    injection ht0 with ht0_eq; subst ht0_eq
                    obtain ⟨hparty_bob, pKg, hpKg, hbk_eq, _, hmsg_eq, hver_eq, hik_eq, _, _, _, _⟩ :=
                      hpk_compat.1 p0 hp0 hver0
                    have ⟨hdek0, hsek0⟩ := (hv_safe inp0 hinp_mem).2 (sessionBaseKeys tr0' stateIdx)
                      (by rw [hinp_eq]) ek0 hek0_mem
                    have hbme_inpN : BytesMatchEntryKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                        (inputKindKg evKg) evKg.input (shiftVisEntry L₀ Δ inp0) := by
                      refine ⟨hInKindEq.trans hbme_inp0.1, ?_⟩
                      simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      exact ⟨shiftTerm L₀ Δ raw, pKg, rfl, hpKg, hver_eq.trans hver0,
                        by rw [hik_eq, ← hik_r0, ← patchInterpForKeygen_pubBytes]; exact hik0,
                        ⟨shiftTerm L₀ Δ ek0, List.mem_map_of_mem hek0_mem, by rw [hbk_eq, hgam_eq hdek0 hsek0]; exact hbk0⟩,
                        by rw [hmsg_eq, hgam_eq hdraw hsraw]; exact hmsg0⟩
                    have hreadsN : ReadsFaithfullyKeygen interp ks SN gN trN' (shiftVisEntry L₀ Δ inp0) evKg.input := by
                      unfold ReadsFaithfullyKeygen; simp only [shiftVisEntry, shiftVisLayout, hinp_eq, List.map_cons, List.map_nil]
                      intro pKg' hpKg'
                      rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                      unfold ReadsFaithfully at hreads0; rw [hinp_eq] at hreads0
                      rw [hmsg_eq]
                      exact recvRep_mem_of_shift hc hgs0 hr_pre hsraw hRawMac (hreads0 p0 hp0)
                    have hPartyKgBob : evKg.party = ks.bob := by rw [hparty_bob, hB]
                    obtain ⟨outKg, houtKg⟩ := hexitKg
                    have hKnown0 : ∃ ek ∈ bobDoneBaseKeys tr0', ecKey (gamma interp' S0 g0 ek) = p0.baseKey.take 33 :=
                      hpath0 p0 hp0
                    obtain ⟨ek_kn, hek_kn, hek_kn_eq⟩ := hKnown0
                    have hInSeen : pKg.baseKey.take 33 ∈ seenBks := by
                      have hek' : ek_kn ∈ bobDoneBaseKeys tr0 := by rwa [← hbd_pre]
                      have hs' := hSeen ek_kn hek'
                      rwa [← gamma_patch_eq (interp := interp) (w := w) (seedB := keygenLrKyberSeed ks.coinsB),
                           hek_kn_eq, ← hbk_eq] at hs'
                    have hActiveN : ActiveBobBaseKeyMatchesKg bobBk pKg := by
                      simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hBkCur
                      have hcont : seenBks.contains (pKg.baseKey.take 33) = true := by
                        simpa using hInSeen
                      simp only [hcont, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hBkCur
                      exact hBkCur
                    have ⟨hdek_kn, hsek_kn⟩ := hBdTermProps hr_pre hts_pre hek_kn
                    have hpathN : PathFaithfulAtKg interp ks SN gN trN' bobBk
                        (shiftStep L₀ Δ (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqI sI)) evKg.input := by
                      intro pKg' hpKg'; rw [hpKg] at hpKg'; injection hpKg' with he; subst he
                      refine ⟨hActiveN, shiftTerm L₀ Δ ek_kn, ?_, ?_⟩
                      · rw [shiftTraceRel_bobDoneBaseKeys hr_pre]; exact List.mem_map_of_mem hek_kn
                      · rw [hgam_eq hdek_kn hsek_kn, hbk_eq]; exact hek_kn_eq
                    refine ⟨hbme_inpN, hreadsN, hpathN, ?_, ?_⟩
                    · intro bk hbk; unfold nextBobBaseKeyKg at hbk
                      simp only [houtKg, hcmd, hPartyKgBob, ↓reduceIte, hpKg] at hbk
                      injection hbk with he; subst he
                      exact ⟨ek_kn, by rw [hbd_eq]; exact hek_kn, by rw [← gamma_patch_eq, hbk_eq]; exact hek_kn_eq⟩
                    · intro ek hek; simp only [houtKg, hPartyKgBob, ↓reduceIte, hpKg]
                      rw [hbd_eq, hbd_pre] at hek
                      exact List.mem_cons_of_mem _ (hSeen ek hek)
                | _ => exact False.elim hfits_s
            have hRunN : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks SN gN
                trN' (shiftStep L₀ Δ s) evKg (v.map (shiftVisEntry L₀ Δ)) idsKg bobBk := by
              refine ⟨by rw [shiftStep_cls]; exact hcls_s,
                by rw [shiftStep_party?, hRunBasic.1]; exact hparty_s,
                by rw [hRunBasic.2.1]; cases hce : ev0.cmd <;> (rw [hce] at hfits_s; cases s <;> exact hfits_s),
                by cases s with
                   | aliceStart _ _ _ _ _ => dsimp only [MatchesSetupPeerKg, shiftStep]; rw [hB]; exact hpeer_s
                   | bobStart _ _ _ _ _ _ _ => dsimp only [MatchesSetupPeerKg, shiftStep]; rw [hA]; exact hpeer_s
                   | _ => trivial,
                by rw [hokN]; exact hok_s,
                hexitKg,
                by rw [hvis_s, hWrapView],
                shiftVisEntry L₀ Δ inp0, drs0.map (shiftVisEntry L₀ Δ), outs0.map (shiftVisEntry L₀ Δ),
                by rw [hv_split]; simp [List.map_cons, List.map_append],
                hCoreStep.1, hDrawsN, hOutsN, hCoreStep.2.1, hCoreStep.2.2.1⟩
            have ⟨hmRest, hSendRest⟩ := ih rest0 (nextBundleIdsKg idsKg evKg) (nextBundleIds ids0 ev0)
              (nextBobBaseKeyKg ks bobBk (.run evKg))
              (match evKg.exit, evKg.cmd with
               | some (0, _), .recv _ =>
                 if evKg.party = ks.bob then
                   match parsePreKeyWire evKg.input with
                   | some p => p.baseKey.take 33 :: seenBks
                   | none => seenBks
                 else seenBks
               | _, _ => seenBks)
              (s.next tr0') ((shiftStep L₀ Δ s).next trN') ss' vs
              hEvRest hBkRest hr_s hts_s hwf_ss hns_ss hCoreStep.2.2.2.1 hCoreStep.2.2.2.2 hRest
            have hpreN : ∀ x ∈ pre.map (shiftStep L₀ Δ), x.cls = .invisible := by
              intro x hx; rw [List.mem_map] at hx; obtain ⟨x0, hx0, rfl⟩ := hx
              rw [shiftStep_cls]; exact hpre x0 hx0
            refine ⟨?_, ?_⟩
            · rw [List.map_append, List.map_cons, List.map_append]
              exact MatchesEventsAtKeygen.run1 hpreN hRunN hmRest
            · intro v' hv' hk'
              rcases List.mem_append.mp hv' with h1 | h2
              · exact hSend_v v' h1 hk'
              · exact hSendRest v' h2 hk'

/-- **Main Explanation Shift Lift:**
Lifts ANY legacy clean explanation
`Explains (patchInterpForKeygen interp w seedB) (compRecordsReal interp' w) (bridgeSem interp ks) g0 ss0 vis0 evs0`
onto `ExplainsKeygen` on `(realOpaqueSem interp, shiftGhost ks L₀ Δ g0, ss0.map (shiftStep L₀ Δ), vis0.map (shiftVisEntry L₀ Δ))`.
Handles `withOpk ∈ {false, true}`, `.clear "alice"`, `.env (.leak ...)`, and arbitrary `seed`. -/
theorem explainsKeygen_of_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevCompat : checkEventsCompat ks w evsKg evs0 = true)
    (hBobBk : checkBobBaseKeyConsistent ks evsKg = true)
    (hNetSafe : StepsNetSafe ss0)
    (hex0 : Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 ss0 vis0 evs0) :
    ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))
      (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      evsKg := by
  obtain ⟨hgs0, hGwf0, hRun0, hMatch0⟩ := hex0
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hNe : ("alice" : Participant) ≠ "bob" := by decide
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hsetup := shiftTraceRel_setup ks
    (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
    hA hB hNe hnA hnB
  have hts0 := traceShiftSafe_setup
    (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) hNe
  have hbd0 := bobDoneBaseKeys_setupTrace
    (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) hNe
  have hsh0 := stepsShiftOk_of_matchesEventsAt hMatch0
  have ⟨hMatchN, hSendOk⟩ := matchesEventsAtKeygen_of_shift_aux hc hcompat hgs0
    evsKg evs0 none none none []
    (setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w))
    (setupTraceN ks) ss0 vis0
    hevCompat hBobBk hsetup hts0 hRun0.2.2.1 hNetSafe
    (fun _ h => by cases h) (fun _ h => by rw [hbd0] at h; cases h) hMatch0
  exact ⟨hPub,
    ghostAndSemMatchKeygenSetup_shiftGhost hreal hcompat hgs0,
    ghostWFKeygen_shiftGhost hcompat hGwf0 hSendOk,
    modelRunWFN_of_shift hKwf hA hB hNe hnA hnB hRun0 hsh0,
    hMatchN⟩

/-! ### Determinism of `vis` in `MatchesEventsAtKeygen` (for `¬ ReadCollisionKeygen`) -/

private theorem split_invisible_unique {pre1 pre2 ss1 ss2 : List Step} {s1 s2 : Step}
    (h1 : ∀ x ∈ pre1, x.cls = .invisible) (h2 : ∀ x ∈ pre2, x.cls = .invisible)
    (hs1 : s1.cls ≠ .invisible) (hs2 : s2.cls ≠ .invisible)
    (heq : pre1 ++ s1 :: ss1 = pre2 ++ s2 :: ss2) :
    pre1 = pre2 ∧ s1 = s2 ∧ ss1 = ss2 := by
  induction pre1 generalizing pre2 with
  | nil =>
    cases pre2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hs1 (heq.1 ▸ h2 x List.mem_cons_self))
  | cons y ys ih =>
    cases pre2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (hs2 (heq.1.symm ▸ h1 y List.mem_cons_self))
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      obtain ⟨rfl, rfl, rfl⟩ := ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) htail
      exact ⟨rfl, rfl, rfl⟩

theorem matchesEventsAtKeygen_prepend_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {pre ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps pre tr) ss evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ ss) evs vis := by
  generalize htr : runSteps pre tr = tr' at hm
  induction hm generalizing pre tr with
  | nil hinv =>
    refine MatchesEventsAtKeygen.nil (fun x hx => ?_)
    rcases List.mem_append.mp hx with h1 | h2
    · exact hpre x h1
    · exact hinv x h2
  | run1 hpre' hRun hRest =>
    rename_i initIds' bobBk' tr'' pre' s ss' ev evs' v vs
    subst htr
    rw [← List.append_assoc]
    refine MatchesEventsAtKeygen.run1 (fun x hx => ?_) ?_ ?_
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hpre x h1
      · exact hpre' x h2
    · rwa [runSteps_append]
    · rwa [runSteps_append]
  | run0 hpre' hRej hRest =>
    rename_i initIds' bobBk' tr'' pre' ss' ev evs' vs
    subst htr
    rw [← List.append_assoc]
    refine MatchesEventsAtKeygen.run0 (fun x hx => ?_) hRej ?_
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hpre x h1
      · exact hpre' x h2
    · rwa [runSteps_append]
  | env hpre' hEnv hRest =>
    rename_i initIds' bobBk' tr'' pre' s ss' ev evs' v vs
    subst htr
    rw [← List.append_assoc]
    refine MatchesEventsAtKeygen.env (fun x hx => ?_) ?_ ?_
    · rcases List.mem_append.mp hx with h1 | h2
      · exact hpre x h1
      · exact hpre' x h2
    · rwa [runSteps_append]
    · rwa [runSteps_append]
  | clear _ ih =>
    exact MatchesEventsAtKeygen.clear (ih hpre htr)

private theorem envMatchesKeygen_cls_ne_inv
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hEnv : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v) :
    s.cls ≠ .invisible := by
  cases ev with
  | leak _ _ => rw [hEnv.1]; decide
  | breakDH => rw [hEnv.1]; decide
  | breakKEM => rw [hEnv.1]; decide
  | invertDH _ _ => obtain ⟨_, rfl, _⟩ := hEnv; intro h; cases h
  | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := hEnv; intro h; cases h
  | registerCorrupt _ _ => exact False.elim hEnv

private theorem envMatchesKeygen_vis_eq
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : EnvEvent} {v1 v2 : List VisEntry}
    (h1 : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v1)
    (h2 : EnvMatchesKeygen interp kemKeyGen ks S g tr s ev v2) :
    v1 = v2 := by
  cases ev with
  | leak _ _ => rw [h1.2.2.2.1, h2.2.2.2.1]
  | breakDH => rw [h1.2, h2.2]
  | breakKEM => rw [h1.2, h2.2]
  | invertDH _ _ =>
    obtain ⟨_, rfl, _, _, hv1, _⟩ := h1
    obtain ⟨_, _, _, _, hv2, _⟩ := h2
    rw [hv1, hv2]
  | invertKEM _ _ =>
    obtain ⟨_, rfl, _, _, hv1, _⟩ := h1
    obtain ⟨_, _, _, _, hv2, _⟩ := h2
    rw [hv1, hv2]
  | registerCorrupt _ _ => exact False.elim h1

/-- `MatchesEventsAtKeygen` uniquely determines `vis` from `(tr, ss, evs)`. -/
theorem matchesEventsAtKeygen_vis_unique
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {evs : List CliEventKg} {ids1 ids2 : Option BundlePreKeyIdsKg}
      {bk1 bk2 : Option HwBytes} {tr : ExecTrace} {ss : List Step} {vis1 vis2 : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g ids1 bk1 tr ss evs vis1 →
      MatchesEventsAtKeygen interp kemKeyGen ks S g ids2 bk2 tr ss evs vis2 →
      vis1 = vis2
  | [], _, _, _, _, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | .clear p :: rest, _, _, _, _, _, _, _, _, h1, h2 => by
    cases h1 with
    | clear h1' =>
      cases h2 with
      | clear h2' => exact matchesEventsAtKeygen_vis_unique h1' h2'
  | .env e :: rest, _, _, _, _, _, _, _, _, h1, h2 => by
    cases h1 with
    | env hpre1 hEnv1 hRest1 =>
      rename_i pre1 s1 ss1 v1 vs1
      generalize hss : pre1 ++ s1 :: ss1 = ssAll at h2
      cases h2 with
      | env hpre2 hEnv2 hRest2 =>
        rename_i pre2 s2 ss2 v2 vs2
        obtain ⟨rfl, rfl, rfl⟩ := split_invisible_unique hpre1 hpre2
          (envMatchesKeygen_cls_ne_inv hEnv1) (envMatchesKeygen_cls_ne_inv hEnv2) hss
        rw [envMatchesKeygen_vis_eq hEnv1 hEnv2, matchesEventsAtKeygen_vis_unique hRest1 hRest2]
  | .run ev :: rest, _, _, _, _, _, _, _, _, h1, h2 => by
    cases h1 with
    | run1 hpre1 hRun1 hRest1 =>
      rename_i pre1 s1 ss1 v1 vs1
      generalize hss : pre1 ++ s1 :: ss1 = ssAll at h2
      cases h2 with
      | run0 _ hRej2 _ =>
        obtain ⟨out, hout⟩ := hRun1.2.2.2.2.2.1
        exact False.elim (hRej2 out hout)
      | run1 hpre2 hRun2 hRest2 =>
        rename_i pre2 s2 ss2 v2 vs2
        obtain ⟨rfl, rfl, rfl⟩ := split_invisible_unique hpre1 hpre2
          (by rw [hRun1.1]; decide) (by rw [hRun2.1]; decide) hss
        have hv : v1 = v2 := hRun1.2.2.2.2.2.2.1.trans hRun2.2.2.2.2.2.2.1.symm
        rw [hv, matchesEventsAtKeygen_vis_unique hRest1 hRest2]
    | run0 hpre1 hRej1 hRest1 =>
      rename_i pre1 ss1
      generalize hss : pre1 ++ ss1 = ssAll at h2
      cases h2 with
      | run1 _ hRun2 _ =>
        obtain ⟨out, hout⟩ := hRun2.2.2.2.2.2.1
        exact False.elim (hRej1 out hout)
      | run0 hpre2 _ hRest2 =>
        rename_i pre2 ss2
        have hm1 := matchesEventsAtKeygen_prepend_invisible hpre1 hRest1
        have hm2 := matchesEventsAtKeygen_prepend_invisible hpre2 hRest2
        rw [← hss] at hm2
        exact matchesEventsAtKeygen_vis_unique hm1 hm2

theorem matchesEventsKeygen_vis_unique
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis1 vis2 : List VisEntry}
    (h1 : MatchesEventsKeygen interp kemKeyGen ks S g tr ss evs vis1)
    (h2 : MatchesEventsKeygen interp kemKeyGen ks S g tr ss evs vis2) :
    vis1 = vis2 :=
  matchesEventsAtKeygen_vis_unique h1 h2

/-! ### Lifting `ModelAcceptsTermAfterAttackerSends` (`ext = []` and arbitrary `ext`) -/

/-- Direct `ext = []` lift for `ModelAcceptsTermAfterAttackerSendsKg` when `ss0 ++ [m]` explains
`evs₁0 ++ [.run ev0]` (covers `EvictedChainSkippedKey`, `RecvChainPrivRetained`, etc.). -/
theorem modelAccepts_of_step_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {g0 g₁ : Ghost} {ss0 : List Step} {m : Step} {msgIdx : Nat} {vis₁ : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {evKg ev0 : RunEvent} {t0 : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevCompat : checkEventsCompat ks w (evs₁Kg ++ [.run evKg]) (evs₁0 ++ [.run ev0]) = true)
    (hBobBk : checkBobBaseKeyConsistent ks (evs₁Kg ++ [.run evKg]) = true)
    (hNetSafe : StepsNetSafe (ss0 ++ [m]))
    (hdec : m.decryptMsgIdx? = some msgIdx)
    (haddr : g₁.addr = g0.addr)
    (hsigma : ∀ i < (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length,
      g₁.σ i = g0.σ i)
    (hsent : (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).getMessageSentAt msgIdx = some t0)
    (hexNext : Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g₁ (ss0 ++ [m]) vis₁ (evs₁0 ++ [.run ev0])) :
    ModelAcceptsTermAfterAttackerSendsKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))
      evs₁Kg evKg (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hNe : ("alice" : Participant) ≠ "bob" := by decide
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  have hsh_all := stepsShiftOk_of_matchesEventsAt hexNext.2.2.2
  have hsh0 := (stepsShiftOk_append.mp hsh_all).1
  have hwf0 : StepsWF ss0 (setupTrace r0) := by
    have hsplit : ∀ {xs ys : List Step} {tr : ExecTrace}, StepsWF (xs ++ ys) tr → StepsWF xs tr := by
      intro xs; induction xs with
      | nil => intro _ _ _; trivial
      | cons _ _ ih => intro _ _ ⟨h1, h2, h3⟩; exact ⟨h1, h2, ih h3⟩
    exact hsplit hexNext.2.2.1.2.2.1
  have hr_ss0 := (sim_steps ss0 hsetup hwf0 hsh0).2
  have hexKg := explainsKeygen_of_shift hc hreal hKwf hPub hcompat hevCompat hBobBk hNetSafe hexNext
  refine ⟨[], shiftStep L₀ Δ m, shiftIdx L₀ Δ msgIdx, shiftGhost ks L₀ Δ g₁,
    vis₁.map (shiftVisEntry L₀ Δ), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shiftStep_decryptMsgIdx?, hdec]; rfl
  · funext t; dsimp only [shiftGhost]; rw [haddr]
  · intro i hi
    funext sz
    unfold shiftGhost; dsimp only [L₀, Δ]
    have hlenN : (runTraceN ks (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))).length =
        (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length + extraDelta w.withOpk := hr_ss0.lenN_eq
    have hlen0_ge : baseLen w.withOpk ≤ (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length := hr_ss0.len0_ge
    rw [hlenN] at hi
    by_cases hlt : i < baseLen w.withOpk
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · exact congrFun (hsigma i (by omega)) sz
    · by_cases hlt2 : i < baseLen w.withOpk + extraDelta w.withOpk
      · simp only [hlt, hlt2, ↓reduceIte]
      · simp only [hlt, hlt2, ↓reduceIte]
        exact congrFun (hsigma (i - extraDelta w.withOpk) (by omega)) sz
  · simp only [List.map_nil, List.append_nil]
    have hnet := hr_ss0.net_eq msgIdx
    change (runTraceN ks (ss0.map (shiftStep L₀ Δ))).getMessageSentAt (shiftIdx L₀ Δ msgIdx) =
      ((runTrace r0 ss0).getMessageSentAt msgIdx).map (shiftTerm L₀ Δ) at hnet
    rw [hnet, hsent]; rfl
  · simp only [List.map_nil, List.append_nil]
    simpa [List.map_append, List.map_cons, List.map_nil] using hexKg

/-- General black-box lift for `ModelAcceptsTermAfterAttackerSends` when `ext` is `StrictShiftSafe`
(or `ext = []`). -/
theorem modelAccepts_of_shift
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks}
    {g0 : Ghost} {ss0 : List Step}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {evKg ev0 : RunEvent} {t0 : DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hKwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevCompat : checkEventsCompat ks w (evs₁Kg ++ [.run evKg]) (evs₁0 ++ [.run ev0]) = true)
    (hBobBk : checkBobBaseKeyConsistent ks (evs₁Kg ++ [.run evKg]) = true)
    (hNetSafe : StepsNetSafe ss0)
    (hAcc0 : ∃ (ext : List DY.Bytes) (m : Step) (msgIdx : Nat) (g₁ : Ghost) (vis₁ : List VisEntry),
      (∀ x ∈ ext, x.AttackerKnows (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0) ∧
        StrictShiftSafe x) ∧
      m.decryptMsgIdx? = some msgIdx ∧
      g₁.addr = g0.addr ∧
      (∀ i < (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length,
        g₁.σ i = g0.σ i) ∧
      (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (ss0 ++ ext.map .network)).getMessageSentAt msgIdx = some t0 ∧
      Explains (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g₁ (ss0 ++ ext.map .network ++ [m]) vis₁ (evs₁0 ++ [.run ev0])) :
    ModelAcceptsTermAfterAttackerSendsKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))
      evs₁Kg evKg (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) := by
  let L₀ := baseLen w.withOpk
  let Δ := extraDelta w.withOpk
  let r0 := compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w
  have hA : ks.alice = "alice" := hcompat.1
  have hB : ks.bob = "bob" := hcompat.2.1
  have hNe : ("alice" : Participant) ≠ "bob" := by decide
  have hnA : ks.nA = 0 := hcompat.2.2.2.2.1
  have hnB : ks.nB = if w.withOpk then 1 else 0 := hcompat.2.2.2.2.2.1
  obtain ⟨ext, m, msgIdx, g₁, vis₁, hext, hdec, haddr, hsigma, hsent, hexNext⟩ := hAcc0
  have hNetAll : StepsNetSafe (ss0 ++ ext.map .network ++ [m]) := by
    rw [stepsNetSafe_append, stepsNetSafe_append]
    refine ⟨⟨hNetSafe, fun s hs msg hm => ?_⟩, fun s hs msg hm => ?_⟩
    · rw [List.mem_map] at hs; obtain ⟨x, hx, rfl⟩ := hs
      injection hm with hx_eq; subst hx_eq; exact (hext x hx).2
    · rw [List.mem_singleton] at hs; subst hs; subst hm; cases hdec
  have hsetup := shiftTraceRel_setup ks r0 hA hB hNe hnA hnB
  have hsh_all := stepsShiftOk_of_matchesEventsAt hexNext.2.2.2
  have hsh_pre := (stepsShiftOk_append.mp hsh_all).1
  have hsh0 := (stepsShiftOk_append.mp hsh_pre).1
  have hwf_split : ∀ {xs ys : List Step} {tr : ExecTrace}, StepsWF (xs ++ ys) tr → StepsWF xs tr := by
    intro xs; induction xs with
    | nil => intro _ _ _; trivial
    | cons _ _ ih => intro _ _ ⟨h1, h2, h3⟩; exact ⟨h1, h2, ih h3⟩
  have hwf_pre := hwf_split hexNext.2.2.1.2.2.1
  have hwf0 := hwf_split hwf_pre
  have hr_ss0 := (sim_steps ss0 hsetup hwf0 hsh0).2
  have hr_pre := (sim_steps (ss0 ++ ext.map .network) hsetup hwf_pre hsh_pre).2
  have hexKg := explainsKeygen_of_shift hc hreal hKwf hPub hcompat hevCompat hBobBk hNetAll hexNext
  have hmap_ext : (ext.map Step.network).map (shiftStep L₀ Δ) = (ext.map (shiftTerm L₀ Δ)).map Step.network := by
    rw [List.map_map, List.map_map]; rfl
  refine ⟨ext.map (shiftTerm L₀ Δ), shiftStep L₀ Δ m, shiftIdx L₀ Δ msgIdx, shiftGhost ks L₀ Δ g₁,
    vis₁.map (shiftVisEntry L₀ Δ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [List.mem_map] at hx; obtain ⟨x0, hx0, rfl⟩ := hx
    exact shiftTerm_attackerKnows hr_ss0 (hext x0 hx0).1
  · rw [shiftStep_decryptMsgIdx?, hdec]; rfl
  · funext t; dsimp only [shiftGhost]; rw [haddr]
  · intro i hi; funext sz; unfold shiftGhost; dsimp only [L₀, Δ]
    have hlenN : (runTraceN ks (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk)))).length =
        (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length + extraDelta w.withOpk := hr_ss0.lenN_eq
    have hlen0_ge : baseLen w.withOpk ≤ (runTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ss0).length := hr_ss0.len0_ge
    rw [hlenN] at hi
    by_cases hlt : i < baseLen w.withOpk
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · exact congrFun (hsigma i (by omega)) sz
    · by_cases hlt2 : i < baseLen w.withOpk + extraDelta w.withOpk
      · simp only [hlt, hlt2, ↓reduceIte]
      · simp only [hlt, hlt2, ↓reduceIte]
        exact congrFun (hsigma (i - extraDelta w.withOpk) (by omega)) sz
  · have hnet := hr_pre.net_eq msgIdx
    change (runTraceN ks ((ss0 ++ ext.map Step.network).map (shiftStep L₀ Δ))).getMessageSentAt (shiftIdx L₀ Δ msgIdx) =
      ((runTrace r0 (ss0 ++ ext.map Step.network)).getMessageSentAt msgIdx).map (shiftTerm L₀ Δ) at hnet
    rw [List.map_append, hmap_ext] at hnet
    rw [hnet, hsent]; rfl
  · rw [List.map_append, List.map_append, hmap_ext, List.map_singleton] at hexKg
    exact hexKg

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
