/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Files
import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.NodesHelper
import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.NodesLeakCert
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.Blobs
import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Trace23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import DyLeanLemmas.DY.EquationalTheory.Concat
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N39SignalMessageVersionLowNibbleMaskCli` witness `traceKg` under
`natural-39-signal-message-version-low-nibble-mask`. The companion direct-ELF implementation half
lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeySpqrIndex wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TREvent TRSignalMsg messageVersion parseTrSignalMsg trHonestWireMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (availableStates ecKey gamma kyberKey lastSent plaintextTerms pubBytes randTerm storedRatchetKeys
   storedStates whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen activeBobBaseKeyKg keygenIkSec keygenLrKyberSeed nextBobBaseKeyKg
   realOpaqueSem runTraceN spqrHeadedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files
  (n39KgFilesA n39KgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesHelper
  (dhNormalized_tMut3_23209 extraAndDhDisjoint_n39_clean5 macLenOk_msgMut3_23209
   n39DhKeys n39_dhFlipKeysOk_all n39_shiftTermOk_all no_pqxdh_post_t9Clean
   parseTrSignalMsg_tMut3_23209 strictShiftSafe_tMut3_23209)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.NodesLeakCert
  (leakCk1Fast_eq_cksA1 leakSpqr1Fast_eq_spqrA1)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encMac encOut encSalt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encCiphertext encMsgKeys encPqMsg encSalt_iniAliceStartState_eq_spqrChainKey)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs
  (coins3Fast in3Fast leakCk1Fast leakSpqr1Fast n39WitnessTrace out3Fast)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
  (ev0 ev1 ev2 ev3 n39Events n39Events_eq not_explains_n39_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec cert_pSent23209_props cksA1_23209 dhsAPub_23209 hbSetup pSent23209
   spkBPub_23209 spqrA1_23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (gClean23209 gamma_gClean23209_pks gamma_gClean23209_rands ghostAndSemMatchSetup_gClean23209
   honestSaltsOf_ssClean5 m3Leak m4Leak noSkippedKeys_t9Clean plaintextTerms_visClean5
   runTrace_ssClean5 sendTerms_visClean5 ssClean5 storedStates_t9Clean t9Clean visClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean2_23209_real explains_clean5_23209_real prefix5Events23209)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (body3Fast_n39 msgMut3_23209 not_recvCollisionOn_tMut3_clean5_23209_real
   tMut3_mem_recvReps_clean5_23209_real)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_symEnc_real hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (noCandCollisionHsBool not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (SameSetupAsHB buildDagAndAnchor38Fast_eq canonicalOut canonicalStA cBBytes encCipFast encMacFast
   encOutFast hbAliceId inDag_core38 pkDhsFast sentWireInnerBytes spqr0Fast spqr0_cB_fuelOk
   whisperMsgKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrSendMsg_real spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (getMessageSentAt_le lastSent_t5_t6Clean m1Clean m1Clean_props runTrace_ssClean2 ssClean2
   t5_sent_25_26 t6Clean xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (m2Clean ssClean3)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cBPure encMsg1Pure o1Pure stA0Pure stA1Pure stB1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (NoSkippedKeys)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (trunc8Length_eq_8 view_pack_none)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSt ratchetState)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy checkNoCollision38Kg
   keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (baseLen bridgeSem checkEventsCompatAt cliSetupMatchesRealPinned_of_keygen cmdEq cmdEq_eq_true_iff
   extraDelta extractBobPub_of_partyPublicMatches patchInterpForKeygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   noBareRand16_agree_dhPk noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk
   noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf noBareRand16_serializedIk noBareRand16_trMsgKeys
   pqxdhSerNameBytes realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (cleanGhost38Kg cleanPrefix38EventsKg_of_check cleanPrefix38Kg_explains
   not_bobStartCollidesKeygen_clean38_of_encWire realCoins38_swap16_clean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38 encOutVal38_eq hbAliceId_len32 pk0Val38 pk0Val38_eq pkEkVal38 pkEkVal38_eq
   ptBytes_lt32 sentWireFast_inner_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 setupTraceN_length_34 ssClean38 step0Clean38 step1Clean38_ok_and_next
   visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_env noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   not_nextEventCollidesKeygen_prekey_start not_nextEventCollidesKeygen_whisper_of_noFullExplains
   specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_randTerm length_kdfExtract length_trunc8)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
   strictShiftSafe_randTerm_of_ge18)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent explainsKeygen_of_shift recvRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_recvSplits
   not_reselectCollisionOnKeygen_of_shift_rk_inj not_stepReadsCollision_bobStart_of_shift
   recvSplits shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (not_recvCollisionOnKeygen_of_shift_noOrd)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def dummyEnvEvent : EnvEvent := .leak "" []

private def n39Ev0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent

private def n39Ev1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent

private def n39Ev2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private def n39Leak0Kg : EnvEvent :=
  match traceKg with | _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent

private def n39Leak1Kg : EnvEvent :=
  match traceKg with | _ :: _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent

private def n39Ev3Kg : RunEvent :=
  match traceKg with | _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private def evs5Kg : List CliEventKg :=
  [CliEventKg.run n39Ev0Kg, .run n39Ev1Kg, .run n39Ev2Kg, .env n39Leak0Kg, .env n39Leak1Kg]

private theorem traceKg_eq :
    traceKg = [CliEventKg.run n39Ev0Kg, .run n39Ev1Kg, .run n39Ev2Kg,
      .env n39Leak0Kg, .env n39Leak1Kg, .run n39Ev3Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_n39 : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N39SignalMessageVersionLowNibbleMaskCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem n39_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n39KgFilesA) (filesOf n39KgFilesB) = true := by
  rfl_kernel

private theorem n39_events_compat_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 setup.kyberPk fun kpk =>
     forceListBV8 setup.kyberSec fun ksec =>
      checkEventsCompat
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩
        ⟨setup.aliceId, setup.bobId, setup.spk, setup.spkSig, kpk, setup.kyberPkSig, ksec,
          setup.regIdA, setup.regIdB, setup.spkId, setup.kpkId, setup.kyberCts,
          setup.torsionShifts, setup.withOpk, setup.opkId, setup.opk⟩
        traceKg
        [DY.Libsignal.HwEvents.CliEvent.run
          { party := "alice",
            cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
            input := Symbolic.BugInjection.hexBytes.go
              Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit
              Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunChars,
            coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC0Coins,
            exit := some (0, []) },
         DY.Libsignal.HwEvents.CliEvent.run
          { party := "alice",
            cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
            input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Pt,
            coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Coins,
            exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out) },
         DY.Libsignal.HwEvents.CliEvent.run
          { party := "bob",
            cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out,
            coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Coins,
            exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Out) },
         DY.Libsignal.HwEvents.CliEvent.env (.leak "alice" leakCk1Fast),
         DY.Libsignal.HwEvents.CliEvent.env (.leak "alice" leakSpqr1Fast),
         DY.Libsignal.HwEvents.CliEvent.run
          { party := "bob",
            cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
            input := in3Fast,
            coins := coins3Fast,
            exit := some (0, out3Fast) }]) = true := by
  rfl_kernel

private theorem n39_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg n39WitnessTrace = true
  rw [← n39Events_eq]
  unfold n39Events ev0 ev1 ev2 ev3 evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  have h := n39_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem checkEventsCompatAt_prefix_noClear
    (ks : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup)
    (w : Symbolic.BugInjection.PQXDHSpqrSetup) :
    ∀ (xs ys : List CliEventKg) (xs0 ys0 : List DY.Libsignal.HwEvents.CliEvent)
      (idsKg : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg)
      (ids0 : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds),
      (∀ e ∈ xs, ∀ p, e ≠ .clear p) →
      xs.length = xs0.length →
      checkEventsCompatAt ks w idsKg ids0 (xs ++ ys) (xs0 ++ ys0) = true →
      checkEventsCompatAt ks w idsKg ids0 xs xs0 = true
  | [], _, [], _, _, _, _, _, _ => rfl
  | [], _, _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, _, _, _, hlen, _ => by simp at hlen
  | .clear p :: _, _, _ :: _, _, _, _, hnc, _, _ =>
      absurd rfl (hnc (.clear p) List.mem_cons_self p)
  | .env eKg :: restKg, ys, .env e0 :: rest0, ys0, idsKg, ids0, hnc, hlen, h => by
      simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkEventsCompatAt_prefix_noClear ks w restKg ys rest0 ys0 idsKg ids0
        (fun e he => hnc e (List.mem_cons_of_mem _ he)) (by simpa using hlen) h.2⟩
  | .env _ :: _, _, .run _ :: _, _, _, _, _, _, h => by
      simp [List.cons_append, checkEventsCompatAt] at h
  | .run _ :: _, _, .env _ :: _, _, _, _, _, _, h => by
      simp [List.cons_append, checkEventsCompatAt] at h
  | .run evKg :: restKg, ys, .run ev0 :: rest0, ys0, idsKg, ids0, hnc, hlen, h => by
      simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkEventsCompatAt_prefix_noClear ks w restKg ys rest0 ys0 _ _
        (fun e he => hnc e (List.mem_cons_of_mem _ he)) (by simpa using hlen) h.2⟩

private theorem n39_prefix5_compat :
    checkEventsCompat keygenSetup setup evs5Kg prefix5Events23209 = true := by
  have h := n39_events_compat
  change checkEventsCompat keygenSetup setup traceKg n39WitnessTrace = true at h
  rw [traceKg_eq, ← n39Events_eq] at h
  unfold n39Events at h
  have h5 := checkEventsCompatAt_prefix_noClear keygenSetup setup evs5Kg [.run n39Ev3Kg]
    [.run ev0, .run ev1, .run ev2, .env (.leak "alice" leakCk1Fast), .env (.leak "alice" leakSpqr1Fast)]
    [.run ev3] none none
    (by intro e he p; simp [evs5Kg] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp) rfl h
  unfold prefix5Events23209
  rw [← leakCk1Fast_eq_cksA1, ← leakSpqr1Fast_eq_spqrA1]
  exact h5

private theorem n39_bobBk5 :
    checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by
  rfl_kernel

private theorem n39_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup n39Ev0Kg n39Ev1Kg = true := by
  rfl_kernel

private def checkHonestRecv38Kg (evRecvKg : RunEvent) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input, parsePreKeyWire sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) &&
    (p.signedPreKeyId == 1#32) &&
    (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) &&
    (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) &&
    (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (p.message == encOutVal38) &&
    ((preKeySpqrIndex p == 0) || (preKeySpqrIndex p == 1))
  | _, _ => false

private theorem n39_recv_check :
    checkHonestRecv38Kg n39Ev2Kg = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

private theorem mem_trieBucket_insert_mono {α : Type} :
    ∀ (t : Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.Trie α) (h k : Nat) (x y : α),
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket t k →
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket
        (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert t h x) k
  | .leaf _, _, _, _, _, hy => List.mem_cons_of_mem _ hy
  | .branch lo hi, h, k, x, y, hy => by
    cases hbit : Nat.beq (h % 2) 0 <;> cases kbit : Nat.beq (k % 2) 0 <;>
      simp only [Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert,
        Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket, hbit, kbit,
        Bool.false_eq_true, ↓reduceIte] at hy ⊢
    · exact mem_trieBucket_insert_mono hi (h / 2) (k / 2) x y hy
    · exact hy
    · exact hy
    · exact mem_trieBucket_insert_mono lo (h / 2) (k / 2) x y hy

private theorem mem_trieBucket_foldl_mono {α : Type} (f : α → Nat) :
    ∀ (zs : List α) (t : Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.Trie α) (k : Nat) {y : α},
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket t k →
      y ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieBucket
        (zs.foldl (fun acc x => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert acc (f x) x) t) k
  | [], _, _, _, hy => hy
  | z :: zs, t, k, _, hy =>
    mem_trieBucket_foldl_mono f zs _ k (mem_trieBucket_insert_mono t (f z) k z _ hy)

private theorem noCandCollisionHsBool_prefix_nil
    {base extra proxyCs : List Symbolic.BugInjection.Proofs.RealPrims.NoCollision.CandEntry}
    {sfxs : List HwBytes}
    (h : noCandCollisionHsBool (base ++ extra) proxyCs sfxs = true) :
    noCandCollisionHsBool (base ++ []) proxyCs sfxs = true := by
  unfold noCandCollisionHsBool at h ⊢
  simp only [Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.withForcedList_eq,
    Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.forceTrieOnce_eq,
    List.reverse_nil, List.nil_append, List.append_nil, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun c₁ hc₁ => h1 c₁ (List.mem_append_left _ hc₁), fun c₁ hc₁ c₂ hc₂ => ?_⟩
  have hfold : (proxyCs ++ (base ++ extra)).foldl
      (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
        (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
      (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.emptyTrie 8) =
      extra.foldl
        (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
          (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
        ((proxyCs ++ base).foldl
          (fun mt c => Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.trieInsert mt
            (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes) c)
          (Symbolic.Proofs.Tests.CliNonvacuity.SessionEval.emptyTrie 8)) := by
    rw [← List.append_assoc, List.foldl_append]
  have hc₂' := mem_trieBucket_foldl_mono
    (fun c => Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c.bytes)
    extra _ (Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.firstTwoBytesKey c₁.bytes) hc₂
  rw [← hfold] at hc₂'
  exact h2 c₁ (List.mem_append_left _ hc₁) c₂ hc₂'

private theorem n39_col_extra :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++ [])
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

private theorem n39_col_check :
    checkNoCollision38Kg [] keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true]
  refine ⟨noCandCollisionHsBool_prefix_nil
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.noCandCollisionHs38_vms, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  have h := n39_col_extra
  rw [forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

private theorem pubBytes_eq_x25519PubBytesFast {interp : ExternInterpretation} {sk : HwBytes}
    (hreal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp) (hlen : sk.length = 32) :
    pubBytes interp sk = Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.x25519PubBytesFast sk :=
  Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hreal hlen

private theorem spqrHeadedKg_trunc8 (x : DY.Bytes) :
    spqrHeadedKg (DY.Trunc.trunc8 x) = false := by
  change spqrHeadedKg (({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack) = false
  unfold spqrHeadedKg
  simp (disch := decide) only [view_pack_none, Option.isSome_none, Bool.or_self]

private theorem encMacFast_len8 : encMacFast.length = 8 := by
  unfold encMacFast Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encHmacFast
  rw [List.length_take, hmacSha256Fast_length]
  decide

private theorem noBareRand16_clean38_local {interp : ExternInterpretation}
    {ks : DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob") (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := DY.Libsignal.Composed.Refinement.Keygen.setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let o := canonicalOut tr₁
    let stA := canonicalStA tr₁
    let pq := tr₂.length + 2
    NoBareRand16 interp ks g o.ek ∧
    NoBareRand16 interp ks g o.ct ∧
    NoBareRand16 interp ks g o.keys.pqr ∧
    NoBareRand16 interp ks g stA.dhs ∧
    NoBareRand16 interp ks g stA.cks ∧
    NoBareRand16 interp ks g stA.spqr ∧
    NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) ∧
    NoBareRand16 interp ks g (randTerm tr₂.length 32) := by
  intro tr₁ tr₂ o stA pq
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have nr0 : NoBareRand16 interp ks g (randTerm 0 32) := .rand 0 32 (by omega)
  have nr5 : NoBareRand16 interp ks g (randTerm 5 32) := .rand 5 32 (by omega)
  have nr10 : NoBareRand16 interp ks g (randTerm 10 32) := .rand 10 32 (by omega)
  have nrEk : NoBareRand16 interp ks g (randTerm tr₁.length 32) := .rand _ 32 (by omega)
  have nrE0 : NoBareRand16 interp ks g (randTerm (tr₁.length + 1) 32) := .rand _ 32 (by omega)
  have nrDhs : NoBareRand16 interp ks g (randTerm (tr₁.length + 2) 32) := .rand _ 32 (by omega)
  have nrPt : NoBareRand16 interp ks g (randTerm tr₂.length 32) := .rand _ 32 (by omega)
  have nrC : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64) := .rand _ 64 (by omega)
  have nEk : NoBareRand16 interp ks g o.ek := NoBareRand16.dhPk nrEk
  have nCt : NoBareRand16 interp ks g o.ct := .kemEncap .kemPk_rand16 nrE0
  have nSs : NoBareRand16 interp ks g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 :=
    .kemSS .kemPk_rand16 nrE0
  have nIkm := noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
    (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk) (fun _ h => by cases h) nSs
  have nRk0 : NoBareRand16 interp ks g o.keys.rk := (noBareRand16_pqxdhKdf nIkm).1
  have nPqr0 : NoBareRand16 interp ks g o.keys.pqr := (noBareRand16_pqxdhKdf nIkm).2.2
  have nMyIk : NoBareRand16 interp ks g stA.myIk := noBareRand16_serializedIk (NoBareRand16.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g stA.peerIk := noBareRand16_serializedIk (NoBareRand16.dhPk nr5)
  have nDh4 := noBareRand16_agree_dhPk nr10 nrDhs
  have nCks0 : NoBareRand16 interp ks g stA.cks := (noBareRand16_kdfRk nRk0 nDh4).2
  have nSpqr0 : NoBareRand16 interp ks g stA.spqr := .spqrInit nPqr0 (.lit _)
  have nEncSalt : NoBareRand16 interp ks g (encSalt tr₂ stA 64 pq) := by
    dsimp only [stA, canonicalStA]
    rw [encSalt_iniAliceStartState_eq_spqrChainKey]
    exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  have nSeed0 : NoBareRand16 interp ks g (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2 :=
    (noBareRand16_kdfCk nCks0).2
  have nAkCk := (noBareRand16_trMsgKeys nEncSalt nSeed0).1
  have nAkMk := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.1
  have nAkIv := (noBareRand16_trMsgKeys nEncSalt nSeed0).2.2
  have nWire : NoBareRand16 interp ks g (encWire tr₂ stA 64 pq) :=
    .trWire _ _ _ _ (NoBareRand16.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ stA 64 pq) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  have nOut : NoBareRand16 interp ks g (encOut tr₂ stA 64 pq) :=
    NoBareRand16.concat nWire nMac
  exact ⟨nEk, nCt, nPqr0, nrDhs, nCks0, nSpqr0, nWire, nMac, nOut, nrPt⟩

private theorem n39Ev3Kg_cmd :
    n39Ev3Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl

private theorem n39Ev3Kg_input_eq :
    n39Ev3Kg.input = wireWhisperTag :: body3Fast_n39 :=
  beq_iff_eq.mp (by rfl_kernel)

private theorem parsePreKeyWire_n39Ev3 :
    parsePreKeyWire (wireWhisperTag :: body3Fast_n39) = none := by
  have hne : wireWhisperTag ≠ wirePrekeyTag := by decide
  simp [parsePreKeyWire, hne]

private theorem hbSetup_kyberPk_eq_comp :
    hbSetup.kyberPk = compKyberPk :=
  beq_iff_eq.mp (by rfl_kernel)

private theorem hbSetup_kyberSec_drop1_eq_comp :
    hbSetup.kyberSec.drop 1 = compKyberSk :=
  beq_iff_eq.mp (by rfl_kernel)

private theorem spkBPub_ne_dhsAPub_23209 :
    spkBPub_23209 ≠ dhsAPub_23209 :=
  bne_iff_ne.mp (by rfl_kernel)

private theorem storedRatchetKeys_of_noSkippedKeys {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    {tr : DY.ExecTrace} (hno : NoSkippedKeys tr) (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

/-- `N39SignalMessageVersionLowNibbleMaskCli.traceKg` admits no valid symbolic explanation or
collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record
state permitted by `KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation via `ForwardProj.not_explainsKeygen_of_legacy`
    intro interp r hfit gN ssN visN hexp
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hks hdirA hdirB hexp
    subst hks
    have hcompat : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.KeygenCompatLegacy
        keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n39_compat
    refine not_explainsKeygen_of_legacy hc hreal hcompat n39_events_compat ?_ gN ssN visN hexp
    intro interp' r0 S g0 ss0 vis0 _ _ hexp0
    exact not_explains_n39_real hexp0
  · -- `NoCollisionFromKg` over the 6 events
    intro interp r hfit
    obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hwf hks hdirA hdirB
    subst hks
    have hcompat : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.KeygenCompatLegacy
        keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n39_compat
    have hpre := cleanPrefix38EventsKg_of_check n39_pre_check
    have hA : keygenSetup.alice = "alice" := hcompat.1
    have hB : keygenSetup.bob = "bob" := hcompat.2.1
    have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
    have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_n39.hopk]; rfl
    have hNoFull : ∀ g' ss' vis', ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
        CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) g' ss' vis'
        traceKg :=
      not_explainsKeygen_of_legacy hc hreal hcompat n39_events_compat
        (fun _ _ _ _ _ _ _ _ hexp0 => not_explains_n39_real hexp0)
    rw [traceKg_eq]
    -- Call 0: `alice init`
    refine noCollisionFromKg_init hpre.2.1 ?_
    simp only [List.nil_append]
    -- Call 1: `alice send "hello bob"` (`len = 9 < 32`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hnoSR : checkNoExit0SendRecv [CliEventKg.run n39Ev0Kg] = true := by
        unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl
      have hpt : n39Ev1Kg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hex
    -- Call 2: `bob recv` (canonical clean PreKey `encOut`, fresh `bobStart`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hrecv := n39_recv_check
      unfold checkHonestRecv38Kg at hrecv
      simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
      obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
      rcases hp : parsePreKeyWire n39Ev2Kg.input with _ | p
      · rw [hp] at hmatch; cases hmatch
      rcases hq₀ : parsePreKeyWire sentWireFast with _ | q₀
      · rw [hp, hq₀] at hmatch; cases hmatch
      rw [hp, hq₀] at hmatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
        hver_i⟩, hpq_i⟩, hpm⟩, hspqrIdx⟩ := hmatch
      obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
      rcases hinp : n39Ev2Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hp; cases hp
      have htag : tag ≠ wireWhisperTag := by
        rw [hinp] at hRecvHead; simpa using hRecvHead
      have hnotAct : ¬ DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg
          (activeBobBaseKeyKg keygenSetup ([.run n39Ev0Kg] ++ [.run n39Ev1Kg])) p := by
        have hbobBk : activeBobBaseKeyKg keygenSetup ([.run n39Ev0Kg] ++ [.run n39Ev1Kg]) = none := by
          unfold activeBobBaseKeyKg nextBobBaseKeyKg
          simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
          rw [hpre.2.2.2.1, hpre.2.1,
            hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          rfl
        rw [hbobBk]; simp [DY.Libsignal.Composed.Refinement.Keygen.ActiveBobBaseKeyMatchesKg]
      have hPub := hex.1
      have hBob := extractBobPub_of_partyPublicMatches hc hcompat hPub.2
      have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat sameSetupAsHB_n39 hBob
      obtain ⟨hCleanExp, hCleanNoRC⟩ :=
        cleanPrefix38Kg_explains hc hreal hwf hPub hcompat sameSetupAsHB_n39 hpre
      let tr₁ := DY.Libsignal.Composed.Refinement.Keygen.setupTraceN keygenSetup
      let tr₂ := step0Clean38.next tr₁
      let o := canonicalOut tr₁
      let stA := canonicalStA tr₁
      let g := cleanGhost38Kg keygenSetup
      let S := realOpaqueSem interp
      let Ssw := swap16Sem interp keygenSetup
      let gsw := swap16Ghost g
      have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
      have h45 : (45 : Nat) = tr₂.length + 2 := by omega
      have h16 : g.σ 16 64 = keygenLrKyberSeed keygenSetup.coinsB := by
        simp [g, cleanGhost38Kg, DY.Libsignal.Composed.Refinement.Keygen.KeygenSetup.fresh]
      have hNBs := noBareRand16_clean38_local (interp := interp) (ks := keygenSetup) (g := g)
        hA hB hnA hnB
      have hSpqrSwap := realSpqrSemantics_swap16Sem interp keygenSetup
      have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
      let xMsg := encOut tr₂ stA 64 45
      let msg : TRSignalMsg :=
        { wire := encWire tr₂ stA 64 45
          mac := encMac tr₂ stA 64 45
          version := messageVersion
          ratchetKey := dhPk stA.dhs
          counter := 0
          ciphertext := encCiphertext tr₂ stA 64 45
          pqRatchet := encPqMsg tr₂ stA 64 }
      have hmac_len : (encMac tr₂ stA 64 45).length = DY.Trunc.trunc8Length := by
        unfold encMac DY.Libsignal.TripleRatchet.computeMac DY.Libsignal.TripleRatchet.hmac
        rw [length_trunc8, length_kdfExtract, trunc8Length_eq_8]
        rfl
      have hparse_xMsg : parseTrSignalMsg xMsg = some msg := by
        have hl : (DY.Concat.concat (encWire tr₂ stA 64 45) (encMac tr₂ stA 64 45)).length -
            DY.Trunc.trunc8Length = (encWire tr₂ stA 64 45).length := by
          rw [DY.Concat.length_concat, hmac_len, Nat.add_sub_cancel]
        unfold parseTrSignalMsg
        dsimp only [xMsg, encOut]
        rw [hl, DY.Concat.split_concat]
        simp only [bind, Option.bind, encWire, trHonestWireMsg,
          DY.TrWire.trWireMsgFields?_trWireMsg]
        rfl
      have hNB_wire : NoBareRand16 interp keygenSetup g (encWire tr₂ stA 64 45) := by
        rw [h45]; exact hNBs.2.2.2.2.2.2.1
      have hNB_mac : NoBareRand16 interp keygenSetup g (encMac tr₂ stA 64 45) := by
        rw [h45]; exact hNBs.2.2.2.2.2.2.2.1
      have hNB_xMsg : NoBareRand16 interp keygenSetup g xMsg := by
        dsimp only [xMsg]; rw [h45]; exact hNBs.2.2.2.2.2.2.2.2.1
      have hCov_xMsg :
          Symbolic.BugInjection.Proofs.RealPrims.NoCollision.ListCovers
            [randTerm tr₂.length 32]
            (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.shapeFn38 interp Ssw gsw tr₁ tr₂ 64)
            (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.allDagCands38 ++ [])
            (DY.Libsignal.Composed.Refinement.gamma' interp Ssw gsw xMsg).memo := by
        rw [List.append_nil]; dsimp only [xMsg]; rw [h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
      have hNoBob := not_bobStartCollidesKeygen_clean38_of_encWire hc hreal hcompat
        sameSetupAsHB_n39 hBob hopk hkpkId hspqrIdx hparse_xMsg rfl rfl rfl rfl
        hNB_xMsg hCov_xMsg n39_col_check
      obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
      obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ :=
        Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.gamma_o_ek_ct_real hreal hPinsSwap
      have hγ_ek : gamma interp S g o.ek = pkEkVal38 := by
        rw [gamma_swap16_eq h16 hNBs.1, hγ_ek_sw, pkEkVal38_eq]
      have hγ_ct : gamma interp S g o.ct = compKyberCt0 := by
        rw [gamma_swap16_eq h16 hNBs.2.1, hγ_ct_sw]
      have hγ_wire : gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes := by
        rw [gamma_swap16_eq h16 hNB_wire, h45]; exact hPinsSwap.hencWire
      have hγ_mac : gamma interp S g (encMac tr₂ stA 64 45) = encMacFast := by
        rw [gamma_swap16_eq h16 hNB_mac, h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hγ_xMsg : gamma interp S g xMsg = encOutVal38 := by
        rw [gamma_swap16_eq h16 hNB_xMsg, encOutVal38_eq]
        dsimp only [xMsg]; rw [h45]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hpubA : pubBytes interp (keygenIkSec keygenSetup.coinsA) = pk0Val38 := by
        have hikA : keygenIkSec keygenSetup.coinsA = hbAliceId :=
          hcompat.2.2.2.2.2.2.2.2.1.trans sameSetupAsHB_n39.haliceId
        rw [hikA, pubBytes_eq_x25519PubBytesFast hreal hbAliceId_len32]
        exact pk0Val38_eq.symm
      have hγ_cip : gamma interp S g msg.ciphertext = encCipFast := by
        have hNB_cip : NoBareRand16 interp keygenSetup g msg.ciphertext := by
          have hNB_seed := (noBareRand16_kdfCk hNBs.2.2.2.2.1).2
          have hNB_salt : NoBareRand16 interp keygenSetup g (encSalt tr₂ stA 64 45) := by
            dsimp only [stA, canonicalStA]
            rw [h45, encSalt_iniAliceStartState_eq_spqrChainKey]
            exact .spqrChainKey hNBs.2.2.1 (.lit _) (.lit _)
          exact .sym ((noBareRand16_trMsgKeys hNB_salt hNB_seed).1)
            ((noBareRand16_trMsgKeys hNB_salt hNB_seed).2.2)
            hNBs.2.2.2.2.2.2.2.2.2
        rw [gamma_swap16_eq h16 hNB_cip]
        dsimp only [msg, encCiphertext]
        rw [h45]
        have dAkCk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have dAkIv := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hk32 : (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).cipherKey).length = 32 := by
          rw [dAkCk.1]; exact hmacSha256Fast_length _ _
        have hiv16 : 16 ≤ (gamma interp Ssw gsw (encMsgKeys tr₂ stA 64 (tr₂.length + 2)).iv).length := by
          rw [dAkIv.1]
          change 16 ≤ (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast _ _).length
          unfold Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock3Fast
          rw [forceListBV8_eq]
          have := hmacSha256Fast_length
            Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
            (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.hkdfBlock2Fast
              Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast
              whisperMsgKeysBytes ++ (whisperMsgKeysBytes ++ [3#8]))
          omega
        rw [gamma_symEnc_real Ssw gsw hreal hk32 hiv16, dAkCk.1, dAkIv.1, hPinsSwap.hpt]; rfl
      have hγ_rk : gamma interp S g msg.ratchetKey = pkDhsFast := by
        rw [gamma_swap16_eq h16 (NoBareRand16.dhPk hNBs.2.2.2.1)]
        exact hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hγ_pq : gamma interp S g msg.pqRatchet = spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
        have hNB_pq : NoBareRand16 interp keygenSetup g msg.pqRatchet :=
          .spqrSendMsg hNBs.2.2.2.2.2.1 (.rand _ 64 (by omega))
        rw [gamma_swap16_eq h16 hNB_pq]
        have hspqr0 := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
        have hfuel : Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.spqrSendFuelOk
            defaultKyberFuel (gamma interp Ssw gsw stA.spqr)
            (gamma interp Ssw gsw (randTerm (tr₂.length + 1) 64)) = true := by
          rw [hspqr0, hPinsSwap.hcoins]; exact spqr0_cB_fuelOk
        have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp gsw hSpqrSwap hfuel)
        dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode, gsw, tr₂, tr₁] at hsm
        rw [← gamma, ← gamma, ← gamma, hspqr0, hPinsSwap.hcoins] at hsm
        exact hsm
      have hpm_eq : p.message = sentWireInnerBytes ++ encMacFast := by
        rw [hpm, encOutVal38_eq]; rfl
      have hRep :
          (⟨o.ek, o.ct, xMsg⟩ : DY.Libsignal.Composed.Refinement.Keygen.PreKeyRepKg) ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
              interp keygenSetup S g (runTraceN keygenSetup ssClean38) (tag :: body) := by
        have hp' : parsePreKeyWire (tag :: body) = some p := hinp ▸ hp
        refine ⟨hk_ek, hk_ct, hk_encOut, ?_, p, hp', msg, hparse_xMsg, ?_, ?_,
          spqrHeadedKg_trunc8 _, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨p, hp', hbk.trans (congrArg ecKey hγ_ek.symm),
            hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
            hpm.trans hγ_xMsg.symm, hver, hspkId,
            ⟨1#32, hkpkId, by decide, by change 1 ≤ keygenSetup.nB + 1; omega⟩,
            hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp', hopk⟩⟩
        · rw [hpm_eq, List.length_append, encMacFast_len8, Nat.add_sub_cancel, List.take_left' rfl]
          exact hγ_wire
        · rw [hpm_eq, List.length_append, encMacFast_len8, Nat.add_sub_cancel, List.drop_left' rfl]
          exact hγ_mac
        · rw [hγ_cip, hct_i, hq_ct]
        · rw [hγ_rk, hrk_i, hq_rk]
        · rw [hγ_pq, hpq_i, hq_pq]
        · rw [hcnt_i, hq_cnt]; rfl
        · rw [hver_i, hq_ver]; rfl
      exact not_nextEventCollidesKeygen_prekey_start hRecvCmd hinp htag (hinp ▸ hp) hnotAct
        (by simpa using hCleanExp) (by simpa using hCleanNoRC) hRep hNoBob
    -- Leaks 0 and 1 (`.env (.leak "alice" ...)`)
    refine noCollisionFromKg_env ?_
    refine noCollisionFromKg_env ?_
    -- Call 3: `bob recv` forged `0x04` Whisper (`ShiftLift` on `ssClean5 64`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hevs5_eq :
          ((([CliEventKg.run n39Ev0Kg] ++ [.run n39Ev1Kg]) ++ [.run n39Ev2Kg]) ++ [.env n39Leak0Kg]) ++
            [.env n39Leak1Kg] = evs5Kg := rfl
      rw [hevs5_eq] at hex ⊢
      let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
      let r0 := compRecordsReal interp' setup
      let S0 := bridgeSem interp keygenSetup
      have hf : CliSetupMatchesRealPinned setup (interp', realCliHooks) r0 :=
        cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
      have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp', realCliHooks) r0 := by
        change CliSetupMatchesRealPinned hbSetup (interp', realCliHooks) r0
        dsimp only [hbSetup]
        rw [← setup_eq_hb]
        exact hf
      have hSpqr : RealSpqrSemantics S0 := realSpqrMatch_bridgeSem interp keygenSetup
      have hc0 := hf_hb.1.2.1
      have hReal0 := hf_hb.1.2.2
      have ha : r0.alice = "alice" := hf_hb.2.2.1
      have hb : r0.bob = "bob" := hf_hb.2.2.2
      have hopk : r0.withOpk = false := hf_hb.1.1.2.1
      obtain ⟨_, hp5⟩ := explainsKeygen_to_legacy hc hreal hcompat n39_prefix5_compat hex
      have hgs0_proj := hp5.hExp0.1
      obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf_hb hgs0_proj
      have hex0_5 := explains_clean5_23209_real hf_hb hSpqr hgs0_proj
      have hex0_2 := explains_clean2_23209_real hf_hb hSpqr hgs0_proj
      have hNet5 : StepsNetSafe (ssClean5 64) := by
        intro s hs msg hm; subst hm
        simp [ssClean5, ssClean3, m0Of, m1Clean, m2Clean, m3Leak, m4Leak] at hs
      have hNet2 : StepsNetSafe (ssClean2 64) := by
        intro s hs msg hm; subst hm
        simp [ssClean2, m0Of, m1Clean] at hs
      have hClean5 := stepsClean_of_bool (ss := ssClean5 64) (by decide)
      have hClean2 := stepsClean_of_bool (ss := ssClean2 64) (by decide)
      have hexKg5 := explainsKeygen_of_shift hc hreal hwf hex.1 hcompat n39_prefix5_compat
        n39_bobBk5 hNet5 hex0_5
      obtain ⟨hr5, hts5, hsalts5, hsalts_ok5, hpref0_5, hprefN_5⟩ :=
        shift_context_of_explains hcompat hClean5 hNet5 hex0_5
      obtain ⟨hr2, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat hClean2 hNet2 hex0_2
      have htr0_5 : DY.Libsignal.Composed.Refinement.runTrace r0 (ssClean5 64) = t9Clean 64 :=
        runTrace_ssClean5 ha hb hopk 64
      have htr0_2 : DY.Libsignal.Composed.Refinement.runTrace r0 (ssClean2 64) = t6Clean 64 :=
        runTrace_ssClean2 ha hb hopk 64
      have hsalts0_5 : DY.Libsignal.Composed.Refinement.honestSaltsOf r0 (ssClean5 64) =
          [DY.Spqr.zeroKey, Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.key0Pure] :=
        honestSaltsOf_ssClean5 ha hb hopk 64
      have hNoRead5 : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
          (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost keygenSetup
            (baseLen setup.withOpk) (extraDelta setup.withOpk) gClean23209)
          ((ssClean5 64).map
            (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep
              (baseLen setup.withOpk) (extraDelta setup.withOpk)))
          evs5Kg := by
        refine not_readCollisionKeygen_of_recvSplits (fun p hp evs₁ ev evs₂ vis₁N out hevs hcmd _ _ _ => ?_)
        have hsp_eq : recvSplits (ssClean5 64) = [(ssClean2 64, m2Clean, [m3Leak, m4Leak])] := rfl
        rw [hsp_eq, List.mem_singleton] at hp; subst hp
        dsimp only
        have hev_eq : ev = n39Ev2Kg := by
          obtain ⟨peer, hpeer⟩ := hcmd
          rcases evs₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩⟩
          · simp only [evs5Kg, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rw [← hevs.1] at hpeer; cases hpeer
          · simp only [evs5Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            rw [← hevs.2.1] at hpeer; cases hpeer
          · simp only [evs5Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            exact hevs.2.2.1.symm
          · simp [evs5Kg] at hevs
          · simp [evs5Kg] at hevs
          · have hlen := congrArg List.length hevs; simp [evs5Kg] at hlen
        subst hev_eq
        have hrecv := n39_recv_check
        unfold checkHonestRecv38Kg at hrecv
        simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
        obtain ⟨_, hmatch⟩ := hrecv
        rcases hpKg : parsePreKeyWire n39Ev2Kg.input with _ | pKg
        · rw [hpKg] at hmatch; cases hmatch
        rcases hq₀ : parsePreKeyWire sentWireFast with _ | q₀
        · rw [hpKg, hq₀] at hmatch; cases hmatch
        rw [hpKg, hq₀] at hmatch
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hkpkId⟩, _⟩, _⟩, _⟩, hkc⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hmatch
        have hct_eq : pKg.kyberCiphertext = pSent23209.kyberCiphertext :=
          hkc.trans cert_pSent23209_props.2.2.2.2.1.symm
        have hs25 : (t6Clean 64).getMessageSentAt 25 = some o1Pure.ek :=
          getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.1
        have hs26 : (t6Clean 64).getMessageSentAt 26 = some o1Pure.ct :=
          getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.2
        have hs37 : (t6Clean 64).getMessageSentAt 37 = some (encMsg1Pure 64) := by
          have hls := lastSent_t5_t6Clean 64
          unfold lastSent at hls
          rw [(m1Clean_props 64).2.2.2.1] at hls
          simp only [show Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5.length <
              Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5.length + 7 by omega,
            ↓reduceIte] at hls
          simpa [t5_length] using hls
        have hr2' : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.ShiftTraceRel
            (baseLen setup.withOpk) (extraDelta setup.withOpk) (t6Clean 64)
            (runTraceN keygenSetup ((ssClean2 64).map
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep
                (baseLen setup.withOpk) (extraDelta setup.withOpk)))) := by
          dsimp only [r0] at htr0_2
          rw [← htr0_2]
          exact hr2
        have hdh_ct : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.DhNormalized
            (xClean 64).ct :=
          dhNormalized_kemEncap.mpr
            ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64), dhNormalized_randTerm 23 32⟩
        have hs_ct : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.StrictShiftSafe
            (xClean 64).ct :=
          strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
            (strictShiftSafe_randTerm_of_ge18 (by decide))
        have hNoKyber0 : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp' r0 S0
            gClean23209 pSent23209 (xClean 64) := by
          have hpk : r0.opaqueBytes r0.pqpkPubTerm = compKyberPk :=
            hf_hb.1.1.2.2.2.2.2.2.2.2.2.2.1.trans hbSetup_kyberPk_eq_comp
          have hsk : r0.kyberSecB.drop 1 = compKyberSk := by
            rw [hf_hb.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hbSetup_kyberSec_drop1_eq_comp
          have hr23 := (gamma_gClean23209_rands interp' S0).2.2.2.2.2.1
          have hct_eq_pq : (xClean 64).ct = (DY.PQKem.kemEncap r0.pqpkPubTerm (tRnd 23 32)).1 := by
            dsimp only [xClean, o1Pure, DY.Libsignal.PQXDH.aliceAgreement,
              DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]
            rw [Symbolic.Swarm.CREF.b1_setupPublic_6 r0 hf_hb.1.1.1.1]; rfl
          exact not_kyberMismatchOn_compKyberRow0 hReal0 hct_eq_pq hpk hsk hr23
        have hNoKyberKg := not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hgc
          hkpkId hct_eq hdh_ct hs_ct hNoKyber0
        exact not_stepReadsCollision_bobStart_of_shift (x0 := xClean 64) hr2' hpKg hs25 hs26 hs37
          hNoKyberKg
      have hRep0 := tMut3_mem_recvReps_clean5_23209_real hc0 hReal0 hSpqr hkpk
      have hRepKg := recvRep_mem_of_shift hc hgc hr5 strictShiftSafe_tMut3_23209
        (fun m hm => by
          rw [parseTrSignalMsg_tMut3_23209] at hm; injection hm with hm; subst hm
          exact macLenOk_msgMut3_23209)
        (by rw [htr0_5]; exact hRep0)
      have ⟨hEx39, hDh39⟩ := extraAndDhDisjoint_n39_clean5 hc hReal0 hc0 hSpqr hkpk ha hb hopk
      have hNoRecvKg := not_recvCollisionOnKeygen_of_shift_noOrd (dhKeys := n39DhKeys)
        hc hcompat hgc hpref0_5 hprefN_5 hr5 hts5
        (by rw [htr0_5]; exact no_pqxdh_post_t9Clean 64)
        hsalts_ok5 parseTrSignalMsg_tMut3_23209 macLenOk_msgMut3_23209
        (by
          rw [htr0_5]
          have hwt : whisperTrials interp' r0 S0 gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
          rw [hwt, List.flatMap_nil]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_shiftTermOk_all.1)
        (by
          rw [htr0_5]
          have hwt : whisperTrials interp' r0 S0 gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
          rw [hwt, List.flatMap_nil]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_dhFlipKeysOk_all.1)
        (by rw [sendTerms_visClean5]; exact n39_shiftTermOk_all.2.1)
        (by rw [sendTerms_visClean5]; exact n39_dhFlipKeysOk_all.2.1)
        (by rw [htr0_5, storedStates_t9Clean ha hb hopk]; exact n39_shiftTermOk_all.2.2.1)
        (by rw [htr0_5, storedStates_t9Clean ha hb hopk]; exact n39_dhFlipKeysOk_all.2.2.1)
        (by
          rw [plaintextTerms_visClean5]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_shiftTermOk_all.2.2.2)
        (by
          rw [plaintextTerms_visClean5]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact n39_dhFlipKeysOk_all.2.2.2)
        (by rw [htr0_5, hsalts0_5]
            exact not_recvCollisionOn_tMut3_clean5_23209_real hc0 hReal0 hSpqr hkpk ha hb hopk)
        (by
          rw [htr0_5]
          have hwt : whisperTrials interp' r0 S0 gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
          rw [hwt, List.flatMap_nil]; exact hEx39)
        (by
          rw [htr0_5]
          have hwt : whisperTrials interp' r0 S0 gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
          rw [hwt, List.flatMap_nil]; exact hDh39)
      have hNoReselKg := not_reselectCollisionOnKeygen_of_shift_rk_inj
        (visN := (visClean5 64).map
          (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftVisEntry
            (baseLen setup.withOpk) (extraDelta setup.withOpk)))
        (saltsN := (DY.Libsignal.Composed.Refinement.honestSaltsOf r0 (ssClean5 64)).map
          (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftTerm
            (baseLen setup.withOpk) (extraDelta setup.withOpk)))
        hc hcompat hgc hr5 hts5 dhNormalized_tMut3_23209 strictShiftSafe_tMut3_23209
        parseTrSignalMsg_tMut3_23209 macLenOk_msgMut3_23209
        (fun rk hrk hgam => by
          rw [htr0_5, storedRatchetKeys_of_noSkippedKeys (noSkippedKeys_t9Clean 64)] at hrk
          have hav : availableStates r0 (t9Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
            unfold availableStates; rw [storedStates_t9Clean ha hb hopk]; rfl
          rw [hav] at hrk
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.append_nil, List.map, stA0Pure, stA1Pure, stB1Pure, cB'Pure, encSt,
            ratchetState, cBPure, aliceSt, o1Pure, List.mem_cons, List.not_mem_nil,
            or_false] at hrk
          have hmrk : msgMut3_23209.ratchetKey = dhPk (tRnd 24 32) := rfl
          obtain ⟨_, _, hspk10, _, hdhs24, _⟩ := gamma_gClean23209_pks S0 hReal0
          rw [hmrk] at hgam ⊢
          rcases hrk with rfl | rfl | rfl
          · rw [hspk10, hdhs24] at hgam; exact absurd hgam spkBPub_ne_dhsAPub_23209
          · rw [hspk10, hdhs24] at hgam; exact absurd hgam spkBPub_ne_dhsAPub_23209
          · rfl)
      have hNoFull5 : ∀ g' ss' vis', ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen
          interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp)
          g' ss' vis' (evs5Kg ++ [.run n39Ev3Kg]) := by
        simpa [evs5Kg, traceKg_eq] using hNoFull
      rw [← hsalts5] at hNoRecvKg hNoReselKg
      exact not_nextEventCollidesKeygen_whisper_of_noFullExplains n39Ev3Kg_cmd n39Ev3Kg_input_eq
        parsePreKeyWire_n39Ev3 hexKg5 hNoRead5 hRepKg hNoFull5 hNoRecvKg hNoReselKg
    exact noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Nodes
