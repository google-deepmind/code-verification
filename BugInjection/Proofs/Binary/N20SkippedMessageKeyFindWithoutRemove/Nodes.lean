/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Files
import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.NodesHelper
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanB
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2CleanState
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Comparse
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Part2DSetup
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Trials

/-!
ELF-independent directory-opaque `keygen` specification premise (`spec_half_keygen`) and
coin-freshness theorem (`coinsFresh_keygen`) for `N20SkippedMessageKeyFindWithoutRemoveCli`
(`natural-20-skipped-message-key-find-without-remove`).

`spec_half_keygen` works for any `elf : ElfImage` with zero `GeneratedLean.BugInjectionMutant*`
imports, lifting the full-trace double-leak contradiction via
`ForwardProj.not_explainsKeygen_of_legacy` and refuting collisions across all 8 events
(`alice init`, `alice send "first"`, `alice send "second"`, `bob recv` PreKey 2, promoted
`bob recv` PreKey 1 via `messageDecryptSkipped`, two Bob `.leak` events, and rejected
`bob recv ""`) via `KeygenSpecBridge.ShiftLift` and `N20SkippedMessageKeyFindWithoutRemove.NodesHelper`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn BundlePreKeyIds PreKeyFields PreKeyRep
   availableStates honestSaltsOf plaintextTerms randTerm runTrace storedRatchetKeys)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BundlePreKeyIdsKg CliEventKg CoinsFreshKeygen KeygenSetup
   activeBobBaseKeyKg keygenLrKyberSeed realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned PQXDHSpqrSetup cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli (
  keygenSetup setup trace traceKg
)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files (
  n20KgFilesA n20KgFilesB
)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (
  CliSetupMatchesRealPinned compRecordsReal
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace (
  coins1 coins2 coins3 pt1 pt2
)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs (
  evStop leakSeed0 leakSpqr skrSetup trace_eq
)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal (
  coins4N20 coins5N20 ev4_coins_eq ev4_exit_eq evStop_coins_eq evStop_in_eq
  leakSeed0Fast leakSeed0_eq leakSpqrFast leakSpqr_eq pt4Out
)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
  (not_explains_trace_real)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay (
  attackerKnows_c1_tr4Clean availableStates_tr4Clean_mem c1Fast c2Fast cleanPts
  cleanTmplBundle_of_fits ev0 ev0CoinsLit ev0InFast ev0_coins_eq_lit ev0_input_eq_fast
  ev1 ev1_exit_eq_fast ev2 ev2_exit_eq_fast ev2_input_len ev3 ev3_exit_eq_ev2_input
  ev3_input_eq_fast ev4 ev4_input_eq_fast explains_clean_ev01234_real
  explains_clean_ev0123_real explains_clean_ev012_real explains_prefix_real
  fitsPins_of_realPinned gClean gamma'_randTerm
  hat37_tr4Clean honestSaltsOf_ss3Clean honestSaltsOf_ss4Clean
  m1Clean m1Clean_mem_recvReps_of_ak_real m2Clean msg1Clean msg2Clean
  not_bobSessionStartCollides_c2_real not_recvCollisionOn_c1_of_clean_real
  oClean p_c1 p_c2 parsePreKeyWire_ev3 parsePreKeyWire_ev4 parse_m1Clean parse_m2Clean
  plaintextTerms_vis3Clean plaintextTerms_vis4Clean prefixTerms_memoInjNe6At_ev0_ev1
  r0 recvChainB3Clean runTrace_ss3Clean runTrace_ss4Clean
  s0Clean s1Clean s2Clean s3Clean s4Clean salt1Clean salt2Clean
  sendTerms_vis3Clean sendTerms_vis4Clean skippedKeyStored_tr4Clean_only spkBPkClean
  ss3Clean ss4Clean ss5Clean stA0Clean stA1Clean stA2Clean stB3Clean stB4Clean
  storedRatchetKeys_eq_of_parties storedSecrets_tr4Clean_eq storedStates_eq_of_parties
  storedStates_tr3Clean_eq storedStates_tr4Clean_eq tr3Clean tr4Clean vis3Clean vis4Clean
)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.NodesHelper (
  bobTrials_c2_eq_local extraAndDhDisjoint_n20_call3 extraAndDhDisjoint_n20_call4
  macLenOk_m1Clean macLenOk_m2Clean n20DhKeys3 n20DhKeys4 n20_dhFlipKeysOk_all
  n20_shiftTermOk_all no_pqxdh_post_tr3Clean no_pqxdh_post_tr4Clean tr3Clean_sent_25_26_44
  whisperTrials_c1_cases_local
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge (
  checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (
  KeygenCompatLegacy baseLen bridgeSem checkEventsCompatAt cliSetupMatchesRealPinned_of_keygen
  extraDelta patchInterpForKeygen realSpqrMatch_bridgeSem
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (
  explainsKeygen_to_legacy not_explainsKeygen_of_legacy
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift (
  checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift (
  noCollisionFromKg_env noCollisionFromKg_init noCollisionFromKg_nil
  noCollisionFromKg_recv_rejected noCollisionFromKg_run noCollisionFromKg_send_of_legacy
  not_nextEventCollidesKeygen_prekey_promoted_of_accepts
  not_nextEventCollidesKeygen_prekey_start specHalfKeygen_of_noFull_and_noCol
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (StepsNetSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain (
  checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix explainsKeygen_of_shift
  modelAccepts_of_step_shift preKeyRep_mem_of_shift recvRep_mem_of_shift
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol (
  not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_no_recv_steps
  not_readCollisionKeygen_of_recvSplits not_reselectCollisionOnKeygen_of_shift_rk_inj
  not_stepReadsCollision_bobStart_of_shift recvSplits shift_context_of_explains
  stepsClean_of_bool
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd (
  dhFlipKeysOk_mono not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
  not_recvCollisionOnKeygen_of_shift_noOrd
)

/-! ## 1. Event Extractors, Coin Freshness, & Fast Kernel Certificates -/

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def dummyEnvEvent : EnvEvent := .leak "" []

private def n20Ev0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def n20Ev1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def n20Ev2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def n20Ev3Kg : RunEvent := match traceKg with | _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def n20Ev4Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def n20Leak0Kg : EnvEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent
private def n20Leak1Kg : EnvEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent
private def n20Ev5Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private abbrev evs2Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg]
private abbrev evs3Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg]
private abbrev evs4Kg : List CliEventKg := [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg]
private abbrev evs5Kg : List CliEventKg :=
  [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg, .run n20Ev4Kg]

private theorem traceKg_eq :
    traceKg =
      [.run n20Ev0Kg, .run n20Ev1Kg, .run n20Ev2Kg, .run n20Ev3Kg, .run n20Ev4Kg,
       .env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg] := rfl

/-- Dual-list coin freshness for `N20SkippedMessageKeyFindWithoutRemoveCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem n20_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n20KgFilesA) (filesOf n20KgFilesB) = true := by
  rfl_kernel

private theorem ev0_exit_eq : ev0.exit = some (0, []) := by
  change some (0, Symbolic.BugInjection.hexBytes "") = some (0, []); decide +kernel
private theorem ev1_in_eq : ev1.input = pt1 := by decide +kernel
private theorem ev1_coins_eq : ev1.coins = coins1 := by decide +kernel
private theorem ev2_in_eq : ev2.input = pt2 := by decide +kernel
private theorem ev2_coins_eq : ev2.coins = coins2 := by decide +kernel
private theorem ev3_coins_eq : ev3.coins = coins3 := by decide +kernel
private theorem evStop_exit_eq : evStop.exit = some (1, []) := by
  unfold evStop; change some (1, Symbolic.BugInjection.hexBytes "") = some (1, []); decide +kernel

private theorem runEvent_eta (e : RunEvent) :
    e = RunEvent.mk e.party e.cmd e.input e.coins e.exit := rfl

private theorem ev0_eq_fast :
    ev0 =
      { party := "alice"
        cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
        input := ev0InFast, coins := ev0CoinsLit, exit := some (0, []) } := by
  rw [runEvent_eta ev0, ev0_input_eq_fast, ev0_coins_eq_lit, ev0_exit_eq]; rfl

private theorem ev1_eq_fast :
    ev1 =
      { party := "alice"
        cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := pt1, coins := coins1, exit := some (0, c1Fast) } := by
  rw [runEvent_eta ev1, ev1_in_eq, ev1_coins_eq, ev1_exit_eq_fast]; rfl

private theorem ev2_eq_fast :
    ev2 =
      { party := "alice"
        cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := pt2, coins := coins2, exit := some (0, c2Fast) } := by
  rw [runEvent_eta ev2, ev2_in_eq, ev2_coins_eq, ev2_exit_eq_fast]; rfl

private theorem ev3_eq_fast :
    ev3 =
      { party := "bob"
        cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := c2Fast, coins := coins3, exit := some (0, pt2) } := by
  rw [runEvent_eta ev3, ev3_input_eq_fast, ev3_coins_eq, ev3_exit_eq_ev2_input, ev2_in_eq]; rfl

private theorem ev4_eq_fast :
    ev4 =
      { party := "bob"
        cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := c1Fast, coins := coins4N20, exit := some (0, pt4Out) } := by
  rw [runEvent_eta ev4, ev4_input_eq_fast, ev4_coins_eq, ev4_exit_eq]; rfl

private theorem evStop_eq_fast :
    evStop =
      { party := "bob"
        cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := [], coins := coins5N20, exit := some (1, []) } := by
  rw [runEvent_eta evStop, evStop_in_eq, evStop_coins_eq, evStop_exit_eq]; rfl

private theorem n20_events_compat_forced :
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
        [ CliEvent.run
            { party := "alice"
              cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
              input := ev0InFast, coins := ev0CoinsLit, exit := some (0, []) },
          .run
            { party := "alice"
              cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
              input := pt1, coins := coins1, exit := some (0, c1Fast) },
          .run
            { party := "alice"
              cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
              input := pt2, coins := coins2, exit := some (0, c2Fast) },
          .run
            { party := "bob"
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
              input := c2Fast, coins := coins3, exit := some (0, pt2) },
          .run
            { party := "bob"
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
              input := c1Fast, coins := coins4N20, exit := some (0, pt4Out) },
          .env (.leak "bob" leakSeed0Fast),
          .env (.leak "bob" leakSpqrFast),
          .run
            { party := "bob"
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
              input := [], coins := coins5N20, exit := some (1, []) } ]) = true := by
  rfl_kernel

private theorem n20_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true
  rw [trace_eq, ev0_eq_fast, ev1_eq_fast, ev2_eq_fast, ev3_eq_fast, ev4_eq_fast,
      leakSeed0_eq, leakSpqr_eq, evStop_eq_fast]
  have h := n20_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h
  exact h

private theorem checkEventsCompatAt_prefix_noClear
    (ks : KeygenSetup) (w : PQXDHSpqrSetup) :
    ∀ (xs ys : List CliEventKg) (xs0 ys0 : List CliEvent)
      (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds),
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

private theorem n20_events2_compat :
    checkEventsCompat keygenSetup setup evs2Kg [.run ev0, .run ev1] = true := by
  have h := n20_events_compat
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true at h
  rw [traceKg_eq, trace_eq] at h
  exact checkEventsCompatAt_prefix_noClear keygenSetup setup evs2Kg
    [.run n20Ev2Kg, .run n20Ev3Kg, .run n20Ev4Kg, .env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg]
    [.run ev0, .run ev1]
    [.run ev2, .run ev3, .run ev4, .env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr),
     .run evStop]
    none none (by intro e he p; simp [evs2Kg] at he; rcases he with rfl | rfl <;> simp) rfl h

private theorem n20_events3_compat :
    checkEventsCompat keygenSetup setup evs3Kg [.run ev0, .run ev1, .run ev2] = true := by
  have h := n20_events_compat
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true at h
  rw [traceKg_eq, trace_eq] at h
  exact checkEventsCompatAt_prefix_noClear keygenSetup setup evs3Kg
    [.run n20Ev3Kg, .run n20Ev4Kg, .env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg]
    [.run ev0, .run ev1, .run ev2]
    [.run ev3, .run ev4, .env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]
    none none
    (by intro e he p; simp [evs3Kg] at he; rcases he with rfl | rfl | rfl <;> simp) rfl h

private theorem n20_events4_compat :
    checkEventsCompat keygenSetup setup evs4Kg [.run ev0, .run ev1, .run ev2, .run ev3] = true := by
  have h := n20_events_compat
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true at h
  rw [traceKg_eq, trace_eq] at h
  exact checkEventsCompatAt_prefix_noClear keygenSetup setup evs4Kg
    [.run n20Ev4Kg, .env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg]
    [.run ev0, .run ev1, .run ev2, .run ev3]
    [.run ev4, .env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]
    none none
    (by intro e he p; simp [evs4Kg] at he; rcases he with rfl | rfl | rfl | rfl <;> simp) rfl h

private theorem n20_events5_compat :
    checkEventsCompat keygenSetup setup evs5Kg
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] = true := by
  have h := n20_events_compat
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.trace = true at h
  rw [traceKg_eq, trace_eq] at h
  exact checkEventsCompatAt_prefix_noClear keygenSetup setup evs5Kg
    [.env n20Leak0Kg, .env n20Leak1Kg, .run n20Ev5Kg]
    [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]
    [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]
    none none
    (by intro e he p; simp [evs5Kg] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
    rfl h

private theorem n20_bobBk5 :
    checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by
  rfl_kernel

private theorem n20_bobBk3 :
    checkBobBaseKeyConsistent keygenSetup evs3Kg = true :=
  checkBobBaseKeyConsistent_prefix (evs₁ := evs3Kg) (evs₂ := [.run n20Ev3Kg, .run n20Ev4Kg])
    n20_bobBk5

private theorem n20_bobBk4 :
    checkBobBaseKeyConsistent keygenSetup evs4Kg = true :=
  checkBobBaseKeyConsistent_prefix (evs₁ := evs4Kg) (evs₂ := [.run n20Ev4Kg]) n20_bobBk5

private theorem n20Ev1Kg_len_lt32 : n20Ev1Kg.input.length < 32 := by decide +kernel
private theorem n20Ev2Kg_len_ne32 : n20Ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem n20Ev2Kg_len_ne64 : n20Ev2Kg.input.length ≠ 64 := by decide +kernel
private theorem n20Ev2Kg_len_eq6 : n20Ev2Kg.input.length = 6 := by decide +kernel

private def checkPreKeyAligned (bKg b0 : HwBytes) : Bool :=
  match parsePreKeyWire bKg, parsePreKeyWire b0 with
  | some pKg, some p0 =>
    (pKg.baseKey == p0.baseKey) &&
    (pKg.kyberCiphertext == p0.kyberCiphertext) &&
    (pKg.message == p0.message) &&
    (pKg.version == p0.version) &&
    (pKg.identityKey == p0.identityKey) &&
    (pKg.inner == p0.inner) &&
    (pKg.signedPreKeyId == 1#32) &&
    (pKg.kyberPreKeyId == some 1#32) &&
    (pKg.preKeyId == none) &&
    (p0.preKeyId == none)
  | _, _ => false

private theorem n20Ev3_wire_check :
    checkPreKeyAligned n20Ev3Kg.input c2Fast = true := by
  rfl_kernel

private theorem n20Ev3_wire_aligned :
    ∃ pKg : PreKeyFields,
      parsePreKeyWire n20Ev3Kg.input = some pKg ∧
      pKg.baseKey = p_c2.baseKey ∧
      pKg.kyberCiphertext = p_c2.kyberCiphertext ∧
      pKg.message = p_c2.message ∧
      pKg.version = p_c2.version ∧
      pKg.identityKey = p_c2.identityKey ∧
      pKg.inner = p_c2.inner ∧
      pKg.signedPreKeyId = 1#32 ∧
      pKg.kyberPreKeyId = some 1#32 ∧
      pKg.preKeyId = none ∧
      p_c2.preKeyId = none := by
  have hc := n20Ev3_wire_check
  unfold checkPreKeyAligned at hc
  rw [← ev3_input_eq_fast, parsePreKeyWire_ev3] at hc
  cases hKg : parsePreKeyWire n20Ev3Kg.input with
  | none => rw [hKg] at hc; cases hc
  | some pKg =>
    rw [hKg] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨pKg, rfl,
      hc.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2,
      hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2,
      hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

private def checkN20Ev4Promoted (ks : KeygenSetup) (evs4 : List CliEventKg)
    (bKg b0 : HwBytes) : Bool :=
  match parsePreKeyWire bKg, parsePreKeyWire b0 with
  | some pKg, some p0 =>
    (pKg.message == p0.message) &&
    (pKg.version == 4) &&
    (activeBobBaseKeyKg ks evs4 == some (pKg.baseKey.take 33))
  | _, _ => false

private theorem n20Ev4_promoted_check :
    checkN20Ev4Promoted keygenSetup evs4Kg n20Ev4Kg.input c1Fast = true := by
  rfl_kernel

private theorem n20Ev4_promoted_aligned :
    ∃ pKg : PreKeyFields,
      parsePreKeyWire n20Ev4Kg.input = some pKg ∧
      pKg.message = p_c1.message ∧
      ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup evs4Kg) pKg := by
  have hc := n20Ev4_promoted_check
  unfold checkN20Ev4Promoted at hc
  rw [← ev4_input_eq_fast, parsePreKeyWire_ev4] at hc
  cases hKg : parsePreKeyWire n20Ev4Kg.input with
  | none => rw [hKg] at hc; cases hc
  | some pKg =>
    rw [hKg] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨pKg, rfl, hc.1.1, ⟨hc.2, hc.1.2⟩⟩

private theorem n20Ev3_head_ne_whisper : n20Ev3Kg.input.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n20Ev4_head_ne_whisper : n20Ev4Kg.input.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem activeBobBaseKey_evs3_none :
    activeBobBaseKeyKg keygenSetup evs3Kg = none := by
  rfl_kernel

private theorem n20_netSafe_3 : StepsNetSafe (ss3Clean 64 64) := by
  intro s hs msg hm; subst hm
  simp [ss3Clean, s0Clean, s1Clean, s2Clean] at hs

private theorem n20_netSafe_4 : StepsNetSafe (ss4Clean 64 64) := by
  intro s hs msg hm; subst hm
  simp [ss4Clean, s0Clean, s1Clean, s2Clean, s3Clean] at hs

private theorem n20_netSafe_5 : StepsNetSafe (ss5Clean 64 64) := by
  intro s hs msg hm; subst hm
  simp [ss5Clean, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean] at hs

/-! ## 2. ELF-Independent Directory-Opaque `keygen` Specification Half -/

/-- `N20SkippedMessageKeyFindWithoutRemoveCli.traceKg` admits no valid directory-opaque `keygen`
symbolic explanation or collision excuse under any real-primitive interpretation permitted by
`KeygenFitsPinned`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n20KgFilesA) (filesOf n20KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation lifted from `Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof`
    intro interp r hfit g ss vis hex
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hks hdirA hdirB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n20_compat
    refine not_explainsKeygen_of_legacy hc hreal hcompat n20_events_compat ?_ g ss vis hex
    intro interp' r0 S g0 ss0 vis0 hf _ hex0
    exact not_explains_trace_real hf S g0 ss0 vis0 hex0
  · -- `NoCollisionFromKg` over the 8 events of `traceKg`
    intro interp r hfit
    obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hwf hks hdirA hdirB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check n20_compat
    have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
    have hnB : keygenSetup.nB = 0 := hcompat.2.2.2.2.2.1
    let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
    let r0' := compRecordsReal interp' setup
    let S0 := bridgeSem interp keygenSetup
    have hf : CliSetupMatchesRealPinned setup (interp', realCliHooks) r0' :=
      cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    have hf_skr : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.CliSetupMatchesRealPinned
        skrSetup (interp', realCliHooks) r0' := hf
    have hp0 := fitsPins_of_realPinned hf_skr
    have hc0 := hf.1.2.1
    have hReal0 := hf.1.2.2
    have hSpqr : RealSpqrSemantics S0 := realSpqrMatch_bridgeSem interp keygenSetup
    rw [traceKg_eq]
    -- Call 0: `alice init`
    refine noCollisionFromKg_init rfl ?_
    simp only [List.nil_append]
    -- Call 1: `alice send "first"` (`len = 5 < 32`, no prior exit-0 send/recv)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        (by rfl : checkNoExit0SendRecv [.run n20Ev0Kg] = true) rfl n20Ev1Kg_len_lt32 hex
    -- Call 2: `alice send "second"` (`len = 6 ∉ {32, 64}`, via `RealStep1.prefixTerms_memoInjNe6At_ev0_ev1`)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat n20_events2_compat rfl
      n20Ev2Kg_len_ne32 n20Ev2Kg_len_ne64 ?_ ?_
    · intro interp0 r0'' S' g0 ss0 vis0 hf0 _ hex0 hσ hmc
      set tr := runTrace r0'' ss0
      have hrand := gamma'_randTerm interp0 S' g0 tr.length 32 (by decide)
      obtain ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩ := hmc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand,
        List.mem_singleton] at hx₁
      subst hx₁
      have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis0 ++ [randTerm tr.length 32] :=
        List.mem_append_right _ (List.mem_singleton.mpr rfl)
      obtain ⟨_, hinj₂, _⟩ := hpts₁ hx₁_pts
      rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
      · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
        have hne6 : x₂.2.2.length ≠ 6 :=
          prefixTerms_memoInjNe6At_ev0_ev1 hf0.1.2.1 hf0.1.2.2 hf0.1.1.1 hex0 t ht_mem x₂
            hx₂_mem hinj₂
        have hlen6 : x₂.2.2.length = 6 := by
          rw [← hbytes_eq, hσ, n20Ev2Kg_len_eq6]
        exact hne6 hlen6
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand,
          List.mem_singleton] at hx₂_new
        subst hx₂_new
        exact hsh_ne rfl
    -- Call 3: `bob recv` PreKey message 2 (fresh `bobStart` via `ShiftLift`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · change ¬ DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs3Kg
          n20Ev3Kg
      change DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs3Kg
          at hex
      obtain ⟨pKg, hpKg, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId, hopkKg, hopk0⟩ :=
        n20Ev3_wire_aligned
      rcases hinp : n20Ev3Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hpKg; cases hpKg
      have htag : tag ≠ wireWhisperTag := by
        intro h; apply n20Ev3_head_ne_whisper; rw [hinp, h]; rfl
      have hnotAct : ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup evs3Kg) pKg := by
        rw [activeBobBaseKey_evs3_none]; simp [ActiveBobBaseKeyMatchesKg]
      obtain ⟨_, hp3⟩ := explainsKeygen_to_legacy hc hreal hcompat n20_events3_compat hex
      refine (fun {g0_3 ss0_3 vis0_3} (hExp0_3 : DY.Libsignal.Composed.Refinement.Explains
          interp' r0' S0 g0_3 ss0_3 vis0_3 [.run ev0, .run ev1, .run ev2]) => ?_) hp3.hExp0
      obtain ⟨hex0_3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr hp0 hExp0_3
      have hgs3 := hex0_3.1
      have hClean3 := stepsClean_of_bool (ss := ss3Clean 64 64) (by decide)
      have hexKg3 := explainsKeygen_of_shift hc hreal hwf hex.1 hcompat n20_events3_compat
        n20_bobBk3 n20_netSafe_3 hex0_3
      obtain ⟨hr3, _, hsalts3, hsalts_ok3, hpref0_3, hprefN_3⟩ :=
        shift_context_of_explains hcompat hClean3 n20_netSafe_3 hex0_3
      have hNoRead3 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
        (ks := keygenSetup) (S := realOpaqueSem interp)
        (g := shiftGhost keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) (gClean g0_3))
        (L₀ := baseLen setup.withOpk) (Δ := extraDelta setup.withOpk)
        (ss0 := ss3Clean 64 64) (evsKg := evs3Kg)
        (by intro s hs; simp [ss3Clean, s0Clean, s1Clean, s2Clean] at hs
            rcases hs with rfl | rfl | rfl <;> rfl)
      have hsm := n20_shiftTermOk_all
      have hdk := n20_dhFlipKeysOk_all
      have ⟨hEx3, hDh3⟩ := extraAndDhDisjoint_n20_call3 hc0 hReal0 hSpqr hp0 hExp0_3.1
      have hRepKg := preKeyRep_mem_of_shift hc hcompat hgs3 hr3
        hsm.1.2.2.1 hsm.2.1.2.2.1 hsm.2.2.2.1.2.2.1
        (fun m hm => by rw [parse_m2Clean] at hm; injection hm with hm; subst hm; exact macLenOk_m2Clean)
        (fun p0' hp0' _ => by
          rw [parsePreKeyWire_ev3] at hp0'; injection hp0' with hp_eq; subst hp_eq
          exact ⟨pKg, hinp ▸ hpKg, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId,
            Or.inl ⟨hopkKg, hopk0⟩⟩)
        hrep0_3
      have hNoBobKg := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
        (dhKeys := n20DhKeys3)
        hc hreal hex.1 hcompat hgs3 hpref0_3 hprefN_3 hr3
        (by rw [runTrace_ss3Clean hp0]; exact no_pqxdh_post_tr3Clean 64 64)
        hkpkId (Or.inl ⟨hopkKg, hopk0⟩) (congrArg (List.take 33) hbk) hct hinner
        hsalts_ok3 (parse_m2Clean 64 64) macLenOk_m2Clean
        (by
          intro u hu
          obtain ⟨ownS, hbob⟩ := bobTrials_c2_eq_local (tr := tr3Clean 64 64) hp0
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0, hbob] at hu
          simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | htr
          · exact hsm.1
          · exact hsm.2.1
          · exact hsm.2.2.2.1
          · exact hsm.2.2.2.2.2.2.1 ownS u htr)
        (by
          intro u hu
          obtain ⟨ownS, hbob⟩ := bobTrials_c2_eq_local (tr := tr3Clean 64 64) hp0
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0, hbob] at hu
          simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | htr
          · exact hdk.1
          · exact hdk.2.1
          · exact hdk.2.2.2.1
          · exact hdk.2.2.2.2.2.2.1 ownS u htr)
        (by
          rw [sendTerms_vis3Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsm.1
          · exact hsm.2.1
          · exact hsm.2.2.1
          · exact hsm.1
          · exact hsm.2.1
          · exact hsm.2.2.2.1)
        (by
          rw [sendTerms_vis3Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hdk.1
          · exact hdk.2.1
          · exact hdk.2.2.1
          · exact hdk.1
          · exact hdk.2.1
          · exact hdk.2.2.2.1)
        (by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq]
          intro ls hls
          exact hsm.2.2.2.2.2.2.2.2 ls (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢
            rcases hls with rfl | rfl | rfl <;> simp))
        (by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq]
          exact hdk.2.2.2.2.2.2.2.2.1)
        (by
          rw [plaintextTerms_vis3Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hsm.2.2.2.2.1
          · exact hsm.2.2.2.2.2.1)
        (by
          rw [plaintextTerms_vis3Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hdk.2.2.2.2.1
          · exact hdk.2.2.2.2.2.1)
        (not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr hp0 hExp0_3.1)
        hEx3 hDh3
      rw [← hsalts3] at hNoBobKg
      exact not_nextEventCollidesKeygen_prekey_start rfl hinp htag (hinp ▸ hpKg) hnotAct
        hexKg3 hNoRead3 hRepKg hNoBobKg
    -- Call 4: `bob recv` Promoted PreKey message 1 (`messageDecryptSkipped` via `ShiftLift`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · change ¬ DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs4Kg
          n20Ev4Kg
      change DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs4Kg
          at hex
      obtain ⟨pKg, hpKg, hmsg4, hAct4⟩ := n20Ev4_promoted_aligned
      rcases hinp : n20Ev4Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hpKg; cases hpKg
      have htag : tag ≠ wireWhisperTag := by
        intro h; apply n20Ev4_head_ne_whisper; rw [hinp, h]; rfl
      obtain ⟨_, hp4⟩ := explainsKeygen_to_legacy hc hreal hcompat n20_events4_compat hex
      refine (fun {g0_4 ss0_4 vis0_4} (hExp0_4 : DY.Libsignal.Composed.Refinement.Explains
          interp' r0' S0 g0_4 ss0_4 vis0_4 [.run ev0, .run ev1, .run ev2, .run ev3]) => ?_) hp4.hExp0
      obtain ⟨_, _, hex_pre3⟩ := explains_prefix_real
        (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hExp0_4
      have hex0_3 := (explains_clean_ev012_real hc0 hReal0 hSpqr hp0 hex_pre3).1
      have hex0_4 := explains_clean_ev0123_real hc0 hReal0 hSpqr hp0 hex_pre3
      have hex0_5 := explains_clean_ev01234_real hc0 hReal0 hSpqr hp0 hex_pre3
      have hgs4 := hex0_4.1
      have hClean3 := stepsClean_of_bool (ss := ss3Clean 64 64) (by decide)
      have hClean4 := stepsClean_of_bool (ss := ss4Clean 64 64) (by decide)
      have hexKg4 := explainsKeygen_of_shift hc hreal hwf hex.1 hcompat n20_events4_compat
        n20_bobBk4 n20_netSafe_4 hex0_4
      obtain ⟨hr3, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat hClean3 n20_netSafe_3 hex0_3
      obtain ⟨hr4, hts4, hsalts4, hsalts_ok4, hpref0_4, hprefN_4⟩ :=
        shift_context_of_explains hcompat hClean4 n20_netSafe_4 hex0_4
      have hsm := n20_shiftTermOk_all
      have hdk := n20_dhFlipKeysOk_all
      have h34 : ∀ {t : DY.Bytes},
          BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd.DhFlipKeysOk (· ∈ n20DhKeys3) t →
          BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd.DhFlipKeysOk (· ∈ n20DhKeys4) t :=
        dhFlipKeysOk_mono fun _ h => by simp [n20DhKeys3, n20DhKeys4] at h ⊢; tauto
      have ⟨hEx4, hDh4⟩ := extraAndDhDisjoint_n20_call4 hc0 hReal0 hSpqr hp0 hex_pre3.1
      -- `¬ ReadCollisionKeygen` on `ss4Clean 64 64` (single `.bobStart` split at Call 3)
      have hNoRead4 : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
          (shiftGhost keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) (gClean g0_4))
          ((ss4Clean 64 64).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk)))
          evs4Kg := by
        refine not_readCollisionKeygen_of_recvSplits
          (fun p hp evs₁ ev' evs₂ vis₁N out hevs hcmd _ _ _ => ?_)
        have hsp_eq : recvSplits (ss4Clean 64 64) = [(ss3Clean 64 64, s3Clean, [])] := rfl
        rw [hsp_eq, List.mem_singleton] at hp; subst hp
        dsimp only
        have hev_eq : ev' = n20Ev3Kg := by
          obtain ⟨peer, hpeer⟩ := hcmd
          rcases evs₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp only [evs4Kg, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rw [← hevs.1] at hpeer; cases hpeer
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            rw [← hevs.2.1] at hpeer; cases hpeer
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            rw [← hevs.2.2.1] at hpeer; cases hpeer
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            exact hevs.2.2.2.1.symm
          · have hlen := congrArg List.length hevs; simp [evs4Kg] at hlen
        subst hev_eq
        obtain ⟨pKg3, hpKg3, _, hct3, _, _, _, _, _, hkpkId3, _, _⟩ := n20Ev3_wire_aligned
        obtain ⟨hs25, hs26, hs44⟩ := tr3Clean_sent_25_26_44
        have hr3' : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.ShiftTraceRel
            (baseLen setup.withOpk) (extraDelta setup.withOpk) (tr3Clean 64 64)
            (runTraceN keygenSetup ((ss3Clean 64 64).map
              (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk)))) := by
          rw [← runTrace_ss3Clean hp0]; exact hr3
        have hNoKyber0 : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp' r0' S0
            (gClean g0_4) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ := by
          intro hkm
          apply not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr hp0 hex_pre3.1
          unfold BobSessionStartCollidesOrImplicitRejectsOn
          dsimp only; rw [parse_m2Clean]; exact Or.inl hkm
        have hNoKyberKg := not_kyberMismatchOnKeygen_of_shift (x0 := ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩)
          hc hreal hex.1 hcompat hgs4 hkpkId3 hct3 hsm.2.1.1 hsm.2.1.2.2.1 hNoKyber0
        exact not_stepReadsCollision_bobStart_of_shift (x0 := ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩)
          hr3' hpKg3 hs25 hs26 hs44 hNoKyberKg
      have hRep0 : m1Clean 64 ∈ DY.Libsignal.Composed.Refinement.recvRepresentationsOn interp' S0
          (gClean g0_4) (runTrace r0' (ss4Clean 64 64)) pKg.message := by
        rw [hmsg4, runTrace_ss4Clean hp0]
        exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr hp0 hex_pre3.1
          (attackerKnows_c1_tr4Clean 64 64)
      have hRepKg := recvRep_mem_of_shift hc hgs4 hr4 hsm.2.2.1.2.2.1
        (fun m hm => by rw [parse_m1Clean] at hm; injection hm with hm; subst hm; exact macLenOk_m1Clean)
        hRep0
      have hAccKg := modelAccepts_of_step_shift
        (g0 := gClean g0_4) (g₁ := gClean g0_4)
        (ss0 := ss4Clean 64 64) (m := s4Clean) (msgIdx := 37)
        (evs₁Kg := evs4Kg) (evs₁0 := [.run ev0, .run ev1, .run ev2, .run ev3])
        (evKg := n20Ev4Kg) (ev0 := ev4) (t0 := m1Clean 64)
        hc hreal hwf hex.1 hcompat n20_events5_compat n20_bobBk5 n20_netSafe_5
        rfl rfl (fun _ _ => rfl)
        (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean 64 64])
        hex0_5
      have hb4 := cleanTmplBundle_of_fits (pts := cleanPts) hc0 hReal0 hSpqr hp0 hex_pre3.1
        (by simp) (by simp)
      have hspk_ne_dhs_γ :
          DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean g0_4) oClean.spk ≠
            DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean g0_4) (msg1Clean 64).ratchetKey := by
        change DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean g0_4) spkBPkClean ≠
          DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean g0_4) (dhPk stA0Clean.dhs)
        rw [hb4.spkBPk.1, hb4.dhsAPk.1]; decide +kernel
      have hNoRecv0 : ¬ DY.Libsignal.Composed.Refinement.RecvCollisionOn interp' r0' S0
          (gClean g0_4) (runTrace r0' (ss4Clean 64 64)) (vis4Clean 64 64)
          (honestSaltsOf r0' (ss4Clean 64 64)) (m1Clean 64) := by
        rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
        exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr hp0 hex_pre3.1
          (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
          (fun ls hls => by
            rw [storedStates_tr4Clean_eq] at hls
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
            rcases hls with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (storedSecrets_tr4Clean_eq 64 64)
          (availableStates_tr4Clean_mem 64 64)
          (skippedKeyStored_tr4Clean_only 64 64)
      have hNoRecvKg := not_recvCollisionOnKeygen_of_shift_noOrd (dhKeys := n20DhKeys4)
        hc hcompat hgs4 hpref0_4 hprefN_4 hr4 hts4
        (by rw [runTrace_ss4Clean hp0]; exact no_pqxdh_post_tr4Clean 64 64)
        hsalts_ok4 (parse_m1Clean 64) macLenOk_m1Clean
        (by
          intro u hu
          rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
          rcases List.mem_cons.mp hu with rfl | htr
          · exact hsm.2.2.1
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp htr
            exact hsm.2.2.2.2.2.2.2.1 ctx (whisperTrials_c1_cases_local hp0 hspk_ne_dhs_γ ctx hctx)
              u hu_ctx)
        (by
          intro u hu
          rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
          rcases List.mem_cons.mp hu with rfl | htr
          · exact h34 hdk.2.2.1
          · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp htr
            exact h34 (hdk.2.2.2.2.2.2.2.1 ctx (whisperTrials_c1_cases_local hp0 hspk_ne_dhs_γ ctx hctx)
              u hu_ctx))
        (by
          rw [sendTerms_vis4Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsm.1
          · exact hsm.2.1
          · exact hsm.2.2.1
          · exact hsm.1
          · exact hsm.2.1
          · exact hsm.2.2.2.1)
        (by
          rw [sendTerms_vis4Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h34 hdk.1
          · exact h34 hdk.2.1
          · exact h34 hdk.2.2.1
          · exact h34 hdk.1
          · exact h34 hdk.2.1
          · exact h34 hdk.2.2.2.1)
        (by
          rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr4Clean_eq]
          exact hsm.2.2.2.2.2.2.2.2)
        (by
          rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr4Clean_eq]
          intro ls hls r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
          rcases hls with rfl | rfl | rfl | rfl
          · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
          · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
          · exact h34 (hdk.2.2.2.2.2.2.2.2.1 _ (by simp) r hr)
          · exact hdk.2.2.2.2.2.2.2.2.2 r hr)
        (by
          rw [plaintextTerms_vis4Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hsm.2.2.2.2.1
          · exact hsm.2.2.2.2.2.1)
        (by
          rw [plaintextTerms_vis4Clean]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact h34 hdk.2.2.2.2.1
          · exact h34 hdk.2.2.2.2.2.1)
        hNoRecv0 hEx4 hDh4
      have hNoReselKg := not_reselectCollisionOnKeygen_of_shift_rk_inj
        (visN := (vis4Clean 64 64).map
          (shiftVisEntry (baseLen setup.withOpk) (extraDelta setup.withOpk)))
        (saltsN := (honestSaltsOf r0' (ss4Clean 64 64)).map
          (shiftTerm (baseLen setup.withOpk) (extraDelta setup.withOpk)))
        hc hcompat hgs4 hr4 hts4 hsm.2.2.1.1 hsm.2.2.1.2.2.1 (parse_m1Clean 64) macLenOk_m1Clean
        (fun rk hrk hgam => by
          rw [runTrace_ss4Clean hp0, storedRatchetKeys_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hrk
          unfold storedRatchetKeys at hrk
          rcases List.mem_append.mp hrk with hrk_av | hrk_sk
          · obtain ⟨st, hst_mem, hrk_recv⟩ := List.mem_flatMap.mp hrk_av
            rcases availableStates_tr4Clean_mem 64 64 st hst_mem with rfl | rfl | rfl | rfl | rfl
            · simp only [stA0Clean, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.localAliceStartState,
                List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
              subst hrk_recv; exact absurd hgam hspk_ne_dhs_γ
            · simp only [stA1Clean, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.localEncState,
                stA0Clean, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.localAliceStartState,
                List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
              subst hrk_recv; exact absurd hgam hspk_ne_dhs_γ
            · simp only [stA2Clean, stA1Clean,
                Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.localEncState,
                stA0Clean, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.localAliceStartState,
                List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
              subst hrk_recv; exact absurd hgam hspk_ne_dhs_γ
            · simp only [stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil,
                List.mem_singleton] at hrk_recv
              exact hrk_recv
            · simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil,
                List.mem_singleton] at hrk_recv
              exact hrk_recv
          · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hrk_sk
            have hi_lt : i < (tr4Clean 64 64).length := List.mem_range.mp hi_mem
            cases hev : (tr4Clean 64 64).getEventAt DY.Libsignal.TripleRatchet.TREvent i with
            | none => rw [hev] at hi_eq; cases hi_eq
            | some ev =>
              rw [hev] at hi_eq
              cases ev with
              | SkippedKeyStored s pk n seed rIdx srcIdx =>
                dsimp only at hi_eq
                split at hi_eq
                · injection hi_eq with hrk_pk
                  have ⟨hpk, _, _⟩ := skippedKeyStored_tr4Clean_only 64 64 i hi_lt s pk n seed rIdx srcIdx hev
                  exact hrk_pk.symm.trans hpk
                · cases hi_eq
              | _ => cases hi_eq)
      rw [← hsalts4] at hNoRecvKg hNoReselKg
      exact not_nextEventCollidesKeygen_prekey_promoted_of_accepts rfl hinp htag (hinp ▸ hpKg)
        hAct4 hexKg4 hNoRead4 hRepKg hAccKg hNoRecvKg hNoReselKg
    -- Leaks 0 and 1 (`.env (.leak "bob" ...)`)
    refine noCollisionFromKg_env ?_
    refine noCollisionFromKg_env ?_
    -- Call 5: rejected `bob recv ""` (`exit = some (1, [])`)
    refine noCollisionFromKg_recv_rejected rfl (fun _ h => by cases h) ?_
    exact noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Nodes
