/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
meta import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Files
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
import BugInjection.Proofs.Binary.RecvChainPrivRetained.NodesHelper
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
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysis
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
ELF-independent directory-opaque `keygen` specification premise (`spec_half_keygen`) and
coin-freshness theorem (`coinsFresh_keygen`) for the `RecvChainPrivRetainedCli` carrier trace
`rcprEventsKg` under `synthetic-recv-chain-priv-retained`.

`spec_half_keygen` works for any `elf : ElfImage` with zero `GeneratedLean.BugInjectionMutant*`
imports, lifting the full-trace leak contradiction via `ForwardProj.not_explainsKeygen_of_legacy`
and refuting collisions across all 8 events (`init`, `alice send "m0"`, `bob recv` PreKey,
`bob send "m1"`, `alice recv` Whisper, two Alice `.leak` events, and rejected `bob recv ""`)
via `KeygenSpecBridge.ShiftLift` and `RecvChainPrivRetained.NodesHelper`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds PreKeyFields PreKeyRep honestSaltsOf randTerm runTrace)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BundlePreKeyIdsKg CliCallKg CliEventKg CoinsFreshKeygen
   KeygenSetup activeBobBaseKeyKg keygenLrKyberSeed realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned PQXDHSpqrSetup cliCompShapeKeygen hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (bundleFromPublicList runEventOfFastKg)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files (
  rcprKgFilesA rcprKgFilesB
  rcprFastInp0 rcprFastInp1 rcprFastOut1 rcprFastInp2 rcprFastOut2
  rcprFastInp3 rcprFastOut3 rcprFastInp4 rcprFastOut4 rcprFastInp5
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (
  CliSetupMatchesRealPinned rcprLeakKey1 rcprSetup rcprSpqrState1 rcprStopEv rcprTrace
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained (
  cA0Clean cleanCallSteps coins0Clean coins1Clean dhsB1Clean ev
  ev0CoinsFast ev0Coins_eq ev0_cmd_and_exit
  ev1_party_cmd ev1_to_ev2 ev2CoinsFast ev2Coins_eq ev2_party_cmd ev2_pt_eq_ev1
  ev3_party_cmd ev3_to_ev4 ev4CoinsFast ev4Coins_eq ev4_party_cmd ev4_pt_eq_ev3
  gClean ghostAndSemMatchSetup_gClean_real hexBytes_ofList hexDigit
  key0Clean key1Clean m0Clean m1Clean pt0Clean pt1Clean
  rcprTrace_take_succ s0Clean s1Clean s2Clean s3Clean s4Clean
  ssClean stA1Clean stB2Clean stB3Clean trClean2 trClean4
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysis
  (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision (
  cleanPreKeyRep_mem_2_real explains_ssClean_le5_real m1Clean_mem_recvRepresentationsOn_4_real
  not_bobStartCollides_real not_kyberMismatchOn_o1_real not_recvCollisionOn_real
  pk29_pk69_ne_pk116_real rcprTrace_eq_list storedRatchetKeys_trClean4_real
  visClean_2_terms_real visClean_4_terms_real
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision (
  bobCtx2 bobTrials_at_2 summary_at_2 summary_at_4 trClean2_sent_eqs trClean4_sent_53 visClean
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData (sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex (
  ev1CoinsFast ev1Coins_eq ev1InFast ev1In_eq ev2InFast ev2In_eq
  ev3CoinsFast ev3Coins_eq ev3InFast ev3In_eq ev4InFast ev4In_eq
)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk (
  bobTrials_eq_r0_real cls₀ honestSaltsOf_eq_r0_real runTrace_eq_r0_real
  storedStates_eq_r0_real walk_calls_0_to_3_real whisperTrials_eq_r0_real
)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper (
  extraAndDhDisjoint_rcpr_call2 extraAndDhDisjoint_rcpr_call4
  macLenOk_m0Clean macLenOk_m1Clean no_pqxdh_post_trClean2 no_pqxdh_post_trClean4
  not_memoCollisionOn_ev3_rcpr rcprDhKeys2 rcprDhKeys4 rcpr_dhFlipKeysOk_call2
  rcpr_dhFlipKeysOk_call4 rcpr_shiftTermOk_all rcpr_shiftTermOk_whisperTrials4
)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (dhsA o1 spkB stA0)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig parse_encMsg)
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
  not_nextEventCollidesKeygen_prekey_start not_nextEventCollidesKeygen_whisper_of_accepts
  specHalfKeygen_of_noFull_and_noCol
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe (StepsNetSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain (
  checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix explainsKeygen_of_shift
  modelAccepts_of_step_shift preKeyRep_mem_of_shift recvRep_mem_of_shift
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol (
  not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift not_kyberMismatchOnKeygen_of_shift
  not_readCollisionKeygen_of_no_recv_steps not_readCollisionKeygen_of_recvSplits
  not_recvCollisionOnKeygen_of_shift not_reselectCollisionOnKeygen_of_shift_rk_inj
  not_stepReadsCollision_bobStart_of_shift recvSplits shift_context_of_explains
  stepsClean_of_bool
)

/-! ## 1. ELF-Independent Carrier Trace (`rcprEventsKg`, Matching `ImplPlaced.rcprEventsKg`) -/

@[expose] def rcprCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList rcprKgFilesB (.inl ()) none
  stdin := rcprFastInp0.stdin
  coins := (rcprFastInp0.files.lookup "coins").getD []

@[expose] def rcprCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := rcprFastInp1.stdin
  coins := (rcprFastInp1.files.lookup "coins").getD []

@[expose] def rcprCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp2.stdin
  coins := (rcprFastInp2.files.lookup "coins").getD []

@[expose] def rcprCall3 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp3.stdin
  coins := (rcprFastInp3.files.lookup "coins").getD []

@[expose] def rcprCall4 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := rcprFastInp4.stdin
  coins := (rcprFastInp4.files.lookup "coins").getD []

@[expose] def rcprCall5 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp5.stdin
  coins := (rcprFastInp5.files.lookup "coins").getD []

@[expose] def rcprEventsKg : List CliEventKg :=
  [ .run (runEventOfFastKg rcprCall0 (some (0, [])))
  , .run (runEventOfFastKg rcprCall1 (some (0, rcprFastOut1)))
  , .run (runEventOfFastKg rcprCall2 (some (0, rcprFastOut2)))
  , .run (runEventOfFastKg rcprCall3 (some (0, rcprFastOut3)))
  , .run (runEventOfFastKg rcprCall4 (some (0, rcprFastOut4)))
  , .env (.leak "alice" rcprLeakKey1)
  , .env (.leak "alice" rcprSpqrState1)
  , .run (runEventOfFastKg rcprCall5 (some (1, []))) ]

private abbrev rcprEv0 : RunEvent := runEventOfFastKg rcprCall0 (some (0, []))
private abbrev rcprEv1 : RunEvent := runEventOfFastKg rcprCall1 (some (0, rcprFastOut1))
private abbrev rcprEv2 : RunEvent := runEventOfFastKg rcprCall2 (some (0, rcprFastOut2))
private abbrev rcprEv3 : RunEvent := runEventOfFastKg rcprCall3 (some (0, rcprFastOut3))
private abbrev rcprEv4 : RunEvent := runEventOfFastKg rcprCall4 (some (0, rcprFastOut4))
private abbrev rcprEv5 : RunEvent := runEventOfFastKg rcprCall5 (some (1, []))

private abbrev evs2Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1]
private abbrev evs3Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1, .run rcprEv2]
private abbrev evs4Kg : List CliEventKg := [.run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3]
private abbrev evs5Kg : List CliEventKg :=
  [.run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3, .run rcprEv4]

/-! ## 2. Coin Freshness & Fast Kernel Certificates -/

/-- Dual-list coin freshness for `RecvChainPrivRetainedCli.keygenSetup` and `rcprEventsKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup rcprEventsKg := by
  decide +kernel

private theorem rcpr_compat :
    checkKeygenCompatLegacy keygenSetup rcprSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) = true := by
  rfl_kernel

section FastHexLocal
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def ev0InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 0).input)
private theorem ev0In_eq : (ev 0).input = ev0InFast := by
  rw [show (ev 0).input = hexBytes (nfe_str_of_hex (ev 0).input) from rfl,
      show (nfe_str_of_hex (ev 0).input) = String.ofList (nfe_chars_of_hex (ev 0).input) from rfl,
      hexBytes_ofList]
  rfl

private def rcprLeakKey1Fast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex rcprLeakKey1)
private theorem rcprLeakKey1_eq : rcprLeakKey1 = rcprLeakKey1Fast := by
  rw [show rcprLeakKey1 = hexBytes (nfe_str_of_hex rcprLeakKey1) from rfl,
      show (nfe_str_of_hex rcprLeakKey1) = String.ofList (nfe_chars_of_hex rcprLeakKey1) from rfl,
      hexBytes_ofList]
  rfl

end FastHexLocal

private theorem runEvent_eta (e : RunEvent) :
    e = RunEvent.mk e.party e.cmd e.input e.coins e.exit := rfl

private theorem ev0_eq_fast :
    ev 0 =
      { party := "alice"
        cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
        input := ev0InFast
        coins := ev0CoinsFast
        exit := some (0, []) } := by
  rw [runEvent_eta (ev 0), ev0_cmd_and_exit.1, ev0_cmd_and_exit.2.1, ev0In_eq, ev0Coins_eq,
      ev0_cmd_and_exit.2.2.1]

private theorem ev1_eq_fast :
    ev 1 =
      { party := "alice"
        cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := ev1InFast
        coins := ev1CoinsFast
        exit := some (0, ev2InFast) } := by
  rw [runEvent_eta (ev 1), ev1_party_cmd.1, ev1_party_cmd.2, ev1In_eq, ev1Coins_eq, ev1_to_ev2,
      ev2In_eq]

private theorem ev2_eq_fast :
    ev 2 =
      { party := "bob"
        cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := ev2InFast
        coins := ev2CoinsFast
        exit := some (0, ev1InFast) } := by
  rw [runEvent_eta (ev 2), ev2_party_cmd.1, ev2_party_cmd.2, ev2In_eq, ev2Coins_eq, ev2_pt_eq_ev1,
      ev1In_eq]

private theorem ev3_eq_fast :
    ev 3 =
      { party := "bob"
        cmd := .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := ev3InFast
        coins := ev3CoinsFast
        exit := some (0, ev4InFast) } := by
  rw [runEvent_eta (ev 3), ev3_party_cmd.1, ev3_party_cmd.2, ev3In_eq, ev3Coins_eq, ev3_to_ev4,
      ev4In_eq]

private theorem ev4_eq_fast :
    ev 4 =
      { party := "alice"
        cmd := .recv ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := ev4InFast
        coins := ev4CoinsFast
        exit := some (0, ev3InFast) } := by
  rw [runEvent_eta (ev 4), ev4_party_cmd.1, ev4_party_cmd.2, ev4In_eq, ev4Coins_eq, ev4_pt_eq_ev3,
      ev3In_eq]

private theorem rcpr_events_compat_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 rcprSetup.kyberPk fun kpk =>
     forceListBV8 rcprSetup.kyberSec fun ksec =>
      checkEventsCompat
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩
        ⟨rcprSetup.aliceId, rcprSetup.bobId, rcprSetup.spk, rcprSetup.spkSig, kpk,
          rcprSetup.kyberPkSig, ksec, rcprSetup.regIdA, rcprSetup.regIdB, rcprSetup.spkId,
          rcprSetup.kpkId, rcprSetup.kyberCts, rcprSetup.torsionShifts, rcprSetup.withOpk,
          rcprSetup.opkId, rcprSetup.opk⟩
        [ .run rcprEv0, .run rcprEv1, .run rcprEv2, .run rcprEv3, .run rcprEv4,
          .env (.leak "alice" rcprLeakKey1Fast),
          .env (.leak "alice" rcprSpqrState1),
          .run rcprEv5 ]
        [ CliEvent.run
            { party := "alice"
              cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
              input := ev0InFast, coins := ev0CoinsFast, exit := some (0, []) },
          .run
            { party := "alice"
              cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
              input := ev1InFast, coins := ev1CoinsFast, exit := some (0, ev2InFast) },
          .run
            { party := "bob"
              cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
              input := ev2InFast, coins := ev2CoinsFast, exit := some (0, ev1InFast) },
          .run
            { party := "bob"
              cmd := .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
              input := ev3InFast, coins := ev3CoinsFast, exit := some (0, ev4InFast) },
          .run
            { party := "alice"
              cmd := .recv ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
              input := ev4InFast, coins := ev4CoinsFast, exit := some (0, ev3InFast) },
          .env (.leak "alice" rcprLeakKey1Fast),
          .env (.leak "alice" rcprSpqrState1),
          .run rcprStopEv ]) = true := by
  rfl_kernel

private theorem rcpr_events_compat :
    checkEventsCompat keygenSetup rcprSetup rcprEventsKg rcprTrace = true := by
  unfold rcprEventsKg
  rw [rcprTrace_eq_list, ev0_eq_fast, ev1_eq_fast, ev2_eq_fast, ev3_eq_fast, ev4_eq_fast,
      rcprLeakKey1_eq]
  have h := rcpr_events_compat_forced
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

private theorem rcpr_events2_compat :
    checkEventsCompat keygenSetup rcprSetup evs2Kg (rcprTrace.take 2) = true := by
  have h := rcpr_events_compat
  rw [rcprTrace_eq_list] at h
  have htake : rcprTrace.take 2 = [.run (ev 0), .run (ev 1)] := by
    rw [rcprTrace_eq_list]; rfl
  rw [htake]
  exact checkEventsCompatAt_prefix_noClear keygenSetup rcprSetup evs2Kg
    [.run rcprEv2, .run rcprEv3, .run rcprEv4, .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprEv5]
    [.run (ev 0), .run (ev 1)]
    [.run (ev 2), .run (ev 3), .run (ev 4), .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprStopEv]
    none none (by intro e he p; simp [evs2Kg] at he; rcases he with rfl | rfl <;> simp) rfl h

private theorem rcpr_events3_compat :
    checkEventsCompat keygenSetup rcprSetup evs3Kg [.run (ev 0), .run (ev 1), .run (ev 2)] = true := by
  have h := rcpr_events_compat
  rw [rcprTrace_eq_list] at h
  exact checkEventsCompatAt_prefix_noClear keygenSetup rcprSetup evs3Kg
    [.run rcprEv3, .run rcprEv4, .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprEv5]
    [.run (ev 0), .run (ev 1), .run (ev 2)]
    [.run (ev 3), .run (ev 4), .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprStopEv]
    none none
    (by intro e he p; simp [evs3Kg] at he; rcases he with rfl | rfl | rfl <;> simp) rfl h

private theorem rcpr_events4_compat :
    checkEventsCompat keygenSetup rcprSetup evs4Kg (rcprTrace.take 4) = true := by
  have h := rcpr_events_compat
  rw [rcprTrace_eq_list] at h
  have htake : rcprTrace.take 4 = [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)] := by
    rw [rcprTrace_eq_list]; rfl
  rw [htake]
  exact checkEventsCompatAt_prefix_noClear keygenSetup rcprSetup evs4Kg
    [.run rcprEv4, .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprEv5]
    [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)]
    [.run (ev 4), .env (.leak "alice" rcprLeakKey1),
     .env (.leak "alice" rcprSpqrState1), .run rcprStopEv]
    none none
    (by intro e he p; simp [evs4Kg] at he; rcases he with rfl | rfl | rfl | rfl <;> simp) rfl h

private theorem rcpr_events5_compat :
    checkEventsCompat keygenSetup rcprSetup evs5Kg (rcprTrace.take 5) = true := by
  have h := rcpr_events_compat
  rw [rcprTrace_eq_list] at h
  have htake : rcprTrace.take 5 =
      [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4)] := by
    rw [rcprTrace_eq_list]; rfl
  rw [htake]
  exact checkEventsCompatAt_prefix_noClear keygenSetup rcprSetup evs5Kg
    [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1), .run rcprEv5]
    [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4)]
    [.env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1), .run rcprStopEv]
    none none
    (by intro e he p; simp [evs5Kg] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
    rfl h

private theorem rcpr_bobBk5 :
    checkBobBaseKeyConsistent keygenSetup evs5Kg = true := by
  rfl_kernel

private theorem rcpr_bobBk2 :
    checkBobBaseKeyConsistent keygenSetup evs2Kg = true :=
  checkBobBaseKeyConsistent_prefix
    (evs₁ := evs2Kg) (evs₂ := [.run rcprEv2, .run rcprEv3, .run rcprEv4]) rcpr_bobBk5

private theorem rcpr_bobBk4 :
    checkBobBaseKeyConsistent keygenSetup evs4Kg = true :=
  checkBobBaseKeyConsistent_prefix
    (evs₁ := evs4Kg) (evs₂ := [.run rcprEv4]) rcpr_bobBk5

private theorem rcprEv1_input_lt32 : rcprEv1.input.length < 32 := by decide +kernel
private theorem rcprEv3_input_len32 : rcprEv3.input.length ≠ 32 := by decide +kernel
private theorem rcprEv3_input_len64 : rcprEv3.input.length ≠ 64 := by decide +kernel

private theorem rcprEv3_input_eq : rcprEv3.input = (ev 3).input := by
  rw [ev3In_eq]; decide +kernel

private theorem rcprEv4_input_eq : rcprEv4.input = (ev 4).input := by
  rw [ev4In_eq]; exact beq_iff_eq.mp (by rfl_kernel)

private theorem rcprEv4_input_head :
    rcprEv4.input = wireWhisperTag :: rcprEv4.input.drop 1 := by
  cases h : rcprEv4.input with
  | nil => exact absurd (congrArg List.length h) (by decide)
  | cons hd tl =>
    have hhd : hd = wireWhisperTag := by
      have hc : rcprEv4.input.head? = some wireWhisperTag := by decide +kernel
      rw [h] at hc; exact Option.some.inj hc
    subst hhd; rfl

private theorem parsePreKeyWire_rcprEv4 : parsePreKeyWire rcprEv4.input = none := by
  rw [rcprEv4_input_head]
  unfold parsePreKeyWire
  simp [wireWhisperTag, DY.Libsignal.PQXDH.Refinement.wirePrekeyTag]

private def checkRcprEv2Wire (bKg b0 : HwBytes) : Bool :=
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

private theorem rcprEv2_wire_check :
    checkRcprEv2Wire rcprEv2.input ev2InFast = true := by
  rfl_kernel

private theorem rcprEv2_wire_aligned :
    ∃ pKg p0 : PreKeyFields,
      parsePreKeyWire rcprEv2.input = some pKg ∧
      parsePreKeyWire (ev 2).input = some p0 ∧
      pKg.baseKey = p0.baseKey ∧
      pKg.kyberCiphertext = p0.kyberCiphertext ∧
      pKg.message = p0.message ∧
      pKg.version = p0.version ∧
      pKg.identityKey = p0.identityKey ∧
      pKg.inner = p0.inner ∧
      pKg.signedPreKeyId = 1#32 ∧
      pKg.kyberPreKeyId = some 1#32 ∧
      pKg.preKeyId = none ∧
      p0.preKeyId = none := by
  have hc := rcprEv2_wire_check
  unfold checkRcprEv2Wire at hc
  rw [← ev2In_eq] at hc
  cases hKg : parsePreKeyWire rcprEv2.input with
  | none => rw [hKg] at hc; cases hc
  | some pKg =>
    cases h0 : parsePreKeyWire (ev 2).input with
    | none => rw [hKg, h0] at hc; cases hc
    | some p0 =>
      rw [hKg, h0] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨pKg, p0, rfl, rfl,
        hc.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2,
        hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2,
        hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

private theorem rcprEv2_head_ne_whisper :
    rcprEv2.input.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem activeBobBaseKey_evs2_none :
    activeBobBaseKeyKg keygenSetup evs2Kg = none := by
  rfl_kernel

private theorem rcpr_netSafe_2 : StepsNetSafe (ssClean cls₀ 2) := by
  intro s hs msg hm; subst hm
  simp [ssClean, cleanCallSteps, s0Clean, s1Clean] at hs

private theorem rcpr_netSafe_4 : StepsNetSafe (ssClean cls₀ 4) := by
  intro s hs msg hm; subst hm
  simp [ssClean, cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean] at hs

private theorem rcpr_netSafe_5 : StepsNetSafe (ssClean cls₀ 5) := by
  intro s hs msg hm; subst hm
  simp [ssClean, cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean] at hs

/-! ## 3. ELF-Independent Directory-Opaque `keygen` Specification Half -/

/-- `rcprEventsKg` admits no valid directory-opaque `keygen` symbolic explanation or collision
excuse under any real-primitive interpretation permitted by `KeygenFitsPinned`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) elf)
      rcprEventsKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation lifted from `LeakStepAnalysis.not_explains_full_real`
    intro interp r hfit g ss vis hex
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hks hdirA hdirB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup rcprSetup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check rcpr_compat
    refine not_explainsKeygen_of_legacy hc hreal hcompat rcpr_events_compat ?_ g ss vis hex
    intro interp' r0 S g0 ss0 vis0 hf _ hex0
    exact not_explains_full_real (interp', realCliHooks) r0 S g0 ss0 vis0 hf hex0
  · -- `NoCollisionFromKg` over the 8 events of `rcprEventsKg`
    intro interp r hfit
    obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩
    dsimp only at hwf hks hdirA hdirB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup rcprSetup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check rcpr_compat
    have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
    have hnB : keygenSetup.nB = 0 := hcompat.2.2.2.2.2.1
    let interp' := patchInterpForKeygen interp rcprSetup (keygenLrKyberSeed keygenSetup.coinsB)
    let r0 := compRecordsReal interp' rcprSetup
    let S0 := bridgeSem interp keygenSetup
    have hf : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r0 :=
      cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    have hSpqr : RealSpqrSemantics S0 := realSpqrMatch_bridgeSem interp keygenSetup
    unfold rcprEventsKg
    -- Call 0: `alice init`
    refine noCollisionFromKg_init rfl ?_
    simp only [List.nil_append]
    -- Call 1: `alice send "m0"` (`len = 2 < 32`, no prior exit-0 send/recv)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        (by rfl : checkNoExit0SendRecv [.run rcprEv0] = true) rfl rcprEv1_input_lt32 hex
    -- Call 2: `bob recv` PreKey message 0 (fresh `bobStart` via `ShiftLift`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · change ¬ DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs2Kg
          rcprEv2
      change DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs2Kg
          at hex
      obtain ⟨pKg, p0, hpKg, hp0, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId, hopkKg,
        hopk0⟩ := rcprEv2_wire_aligned
      rcases hinp : rcprEv2.input with _ | ⟨tag, body⟩
      · rw [hinp] at hpKg; cases hpKg
      have htag : tag ≠ wireWhisperTag := by
        intro h; apply rcprEv2_head_ne_whisper; rw [hinp, h]; rfl
      have hnotAct : ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup evs2Kg) pKg := by
        rw [activeBobBaseKey_evs2_none]; simp [ActiveBobBaseKeyMatchesKg]
      obtain ⟨_, hp2⟩ := explainsKeygen_to_legacy hc hreal hcompat rcpr_events2_compat hex
      have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hf hp2.hExp0.1
      have hex0_2 := explains_ssClean_le5_real (k := 2) (by decide) hf hSpqr hghost
      have hClean2 := stepsClean_of_bool (ss := ssClean cls₀ 2) (by decide)
      have hexKg2 := explainsKeygen_of_shift hc hreal hwf hex.1 hcompat rcpr_events2_compat
        rcpr_bobBk2 rcpr_netSafe_2 hex0_2
      obtain ⟨hr2, _, hsalts2, hsalts_ok2, hpref0_2, hprefN_2⟩ :=
        shift_context_of_explains hcompat hClean2 rcpr_netSafe_2 hex0_2
      have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
        (ks := keygenSetup) (S := realOpaqueSem interp)
        (g := shiftGhost keygenSetup 22 12 (gClean r0 cls₀))
        (L₀ := 22) (Δ := 12) (ss0 := ssClean cls₀ 2) (evsKg := evs2Kg)
        (by intro s hs; simp [ssClean, cleanCallSteps, s0Clean, s1Clean] at hs
            rcases hs with rfl | rfl <;> rfl)
      have hst := rcpr_shiftTermOk_all
      have hdk2 := rcpr_dhFlipKeysOk_call2
      have hparse0 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (m0Clean cls₀) =
          some (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) := parse_encMsg _ _ _ _
      have hRep0 := (cleanPreKeyRep_mem_2_real hf hSpqr hghost).1
      have hRepKg := preKeyRep_mem_of_shift hc hcompat hghost hr2
        hst.1.2.2.1 hst.2.1.2.2.1 hst.2.2.1.2.2.1
        (fun m hm => by rw [hparse0] at hm; injection hm with hm; subst hm; exact macLenOk_m0Clean)
        (fun p0' hp0' _ => by
          rw [hp0] at hp0'; injection hp0' with hp_eq; subst hp_eq
          exact ⟨pKg, hinp ▸ hpKg, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId,
            Or.inl ⟨hopkKg, hopk0⟩⟩)
        hRep0
      have hrun2 : runTrace r0 (ssClean cls₀ 2) = trClean2 cls₀ :=
        (runTrace_eq_r0_real hf (ssClean cls₀ 2)).trans (summary_at_2 cls₀).1
      have hsalts_eq2 : honestSaltsOf r0 (ssClean cls₀ 2) = [DY.Spqr.zeroKey, key0Clean cls₀] :=
        (honestSaltsOf_eq_r0_real hf (ssClean cls₀ 2)).trans (summary_at_2 cls₀).2.2.2
      obtain ⟨hEx2, hDh2⟩ := extraAndDhDisjoint_rcpr_call2 hf hSpqr hghost hopk0
      have hNoBobKg :=
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd.not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
        (dhKeys := rcprDhKeys2)
        hc hreal hex.1 hcompat hghost hpref0_2 hprefN_2 hr2
        (by rw [hrun2]; exact no_pqxdh_post_trClean2 cls₀)
        hkpkId (Or.inl ⟨hopkKg, hopk0⟩) (congrArg (List.take 33) hbk) hct hinner
        hsalts_ok2 hparse0 macLenOk_m0Clean
        (by
          intro u hu
          rw [bobTrials_eq_r0_real hf, hrun2, hsalts_eq2] at hu
          rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p0 hopk0 with hbt | hbt <;> rw [hbt] at hu
          · simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hst.1
            · exact hst.2.1
            · exact hst.2.2.1
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
            rcases hu with (rfl | rfl | rfl) | htr
            · exact hst.1
            · exact hst.2.1
            · exact hst.2.2.1
            · exact hst.2.2.2.2.2.2.1 p0 u htr)
        (by
          intro u hu
          rw [bobTrials_eq_r0_real hf, hrun2, hsalts_eq2] at hu
          rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p0 hopk0 with hbt | hbt <;> rw [hbt] at hu
          · simp only [List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hu
            rcases hu with rfl | rfl | rfl
            · exact hdk2.1
            · exact hdk2.2.1
            · exact hdk2.2.2.1
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
            rcases hu with (rfl | rfl | rfl) | htr
            · exact hdk2.1
            · exact hdk2.2.1
            · exact hdk2.2.2.1
            · exact hdk2.2.2.2.2.1 p0 u htr)
        (by
          rw [(visClean_2_terms_real hf).2]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hst.1
          · exact hst.2.1
          · exact hst.2.2.1)
        (by
          rw [(visClean_2_terms_real hf).2]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hdk2.1
          · exact hdk2.2.1
          · exact hdk2.2.2.1)
        (by
          rw [storedStates_eq_r0_real hf, hrun2, (summary_at_2 cls₀).2.1]
          intro ls hls
          exact hst.2.2.2.2.2.2.2 ls (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢; rcases hls with rfl | rfl <;> simp))
        (by
          rw [storedStates_eq_r0_real hf, hrun2, (summary_at_2 cls₀).2.1]
          exact hdk2.2.2.2.2.2)
        (by
          rw [(visClean_2_terms_real hf).1]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact hst.2.2.2.2.1)
        (by
          rw [(visClean_2_terms_real hf).1]
          intro u hu; rw [List.mem_singleton] at hu; subst hu; exact hdk2.2.2.2.1)
        (not_bobStartCollides_real hf hSpqr hghost hp0)
        hEx2 hDh2
      rw [← hsalts2] at hNoBobKg
      exact not_nextEventCollidesKeygen_prekey_start rfl hinp htag (hinp ▸ hpKg) hnotAct
        hexKg2 hNoRead2 hRepKg hNoBobKg
    -- Call 3: `bob send "m1"` (`len = 2 ∉ {32, 64}`, lifted via `noCollisionFromKg_send_of_legacy`)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat rcpr_events3_compat rfl
      rcprEv3_input_len32 rcprEv3_input_len64
      (fun _ _ _ _ _ _ hf0 _ hex0 hσ =>
        not_memoCollisionOn_ev3_rcpr hf0 hex0 (hσ.trans rcprEv3_input_eq)) ?_
    -- Call 4: `alice recv` Whisper message 1 (`messageDecrypt`, accepted in Call 4 via `ShiftLift`)
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · change ¬ DY.Libsignal.Composed.Refinement.Keygen.NextEventCollidesKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs4Kg
          rcprEv4
      change DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp) _ _ _ evs4Kg
          at hex
      obtain ⟨_, hp4⟩ := explainsKeygen_to_legacy hc hreal hcompat rcpr_events4_compat hex
      have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hf hp4.hExp0.1
      have hex0_2 := explains_ssClean_le5_real (k := 2) (by decide) hf hSpqr hghost
      have hex0_4 := explains_ssClean_le5_real (k := 4) (by decide) hf hSpqr hghost
      have hex0_5 := explains_ssClean_le5_real (k := 5) (by decide) hf hSpqr hghost
      have hClean2 := stepsClean_of_bool (ss := ssClean cls₀ 2) (by decide)
      have hClean4 := stepsClean_of_bool (ss := ssClean cls₀ 4) (by decide)
      have hexKg4 := explainsKeygen_of_shift hc hreal hwf hex.1 hcompat rcpr_events4_compat
        rcpr_bobBk4 rcpr_netSafe_4 hex0_4
      obtain ⟨hr2, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat hClean2 rcpr_netSafe_2 hex0_2
      obtain ⟨hr4, hts4, hsalts4, hsalts_ok4, hpref0_4, hprefN_4⟩ :=
        shift_context_of_explains hcompat hClean4 rcpr_netSafe_4 hex0_4
      have hrun2 : runTrace r0 (ssClean cls₀ 2) = trClean2 cls₀ :=
        (runTrace_eq_r0_real hf (ssClean cls₀ 2)).trans (summary_at_2 cls₀).1
      have hrun4 : runTrace r0 (ssClean cls₀ 4) = trClean4 cls₀ :=
        (runTrace_eq_r0_real hf (ssClean cls₀ 4)).trans (summary_at_4 cls₀).1
      have hsalts_eq4 : honestSaltsOf r0 (ssClean cls₀ 4) =
          [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀] :=
        (honestSaltsOf_eq_r0_real hf (ssClean cls₀ 4)).trans (summary_at_4 cls₀).2.2.2.2
      have hst := rcpr_shiftTermOk_all
      have hdk4 := rcpr_dhFlipKeysOk_call4
      -- `¬ ReadCollisionKeygen` on `ssClean cls₀ 4` (single `.bobStart` split at Call 2)
      have hNoRead4 : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
          CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
          (shiftGhost keygenSetup 22 12 (gClean r0 cls₀))
          ((ssClean cls₀ 4).map (shiftStep 22 12)) evs4Kg := by
        refine not_readCollisionKeygen_of_recvSplits
          (fun p hp evs₁ ev' evs₂ vis₁N out hevs hcmd _ _ _ => ?_)
        have hsp_eq : recvSplits (ssClean cls₀ 4) =
            [(ssClean cls₀ 2, s2Clean, [s3Clean cls₀])] := rfl
        rw [hsp_eq, List.mem_singleton] at hp; subst hp
        dsimp only
        have hev_eq : ev' = rcprEv2 := by
          obtain ⟨peer, hpeer⟩ := hcmd
          rcases evs₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp only [evs4Kg, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rw [← hevs.1] at hpeer; cases hpeer
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            rw [← hevs.2.1] at hpeer; cases hpeer
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            exact hevs.2.2.1.symm
          · simp only [evs4Kg, List.cons_append, List.nil_append, List.cons.injEq,
              CliEventKg.run.injEq] at hevs
            rw [← hevs.2.2.2.1] at hpeer; cases hpeer
          · have hlen := congrArg List.length hevs; simp [evs4Kg] at hlen
        subst hev_eq
        obtain ⟨pKg, p0, hpKg, _, _, hct, _, _, _, _, _, hkpkId, _, _⟩ := rcprEv2_wire_aligned
        obtain ⟨hs25, hs26, hs37⟩ := trClean2_sent_eqs cls₀
        have hr2' : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.ShiftTraceRel
            (baseLen rcprSetup.withOpk) (extraDelta rcprSetup.withOpk) (trClean2 cls₀)
            (runTraceN keygenSetup ((ssClean cls₀ 2).map
              (shiftStep (baseLen rcprSetup.withOpk) (extraDelta rcprSetup.withOpk)))) := by
          rw [← hrun2]; exact hr2
        have hNoKyberKg := not_kyberMismatchOnKeygen_of_shift (x0 := ⟨o1.ek, o1.ct, m0Clean cls₀⟩)
          hc hreal hex.1 hcompat hghost hkpkId hct hst.2.1.1 hst.2.1.2.2.1
          (not_kyberMismatchOn_o1_real hf rfl)
        exact not_stepReadsCollision_bobStart_of_shift (x0 := ⟨o1.ek, o1.ct, m0Clean cls₀⟩)
          hr2' hpKg hs25 hs26 hs37 hNoKyberKg
      have hparse1 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (m1Clean cls₀) =
          some (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) :=
        parse_encMsg _ _ _ _
      have hRep0 := m1Clean_mem_recvRepresentationsOn_4_real hf hSpqr hghost
      rw [← rcprEv4_input_eq] at hRep0
      have hRepKg := recvRep_mem_of_shift hc hghost hr4 hst.2.2.2.1.2.2.1
        (fun m hm => by rw [hparse1] at hm; injection hm with hm; subst hm; exact macLenOk_m1Clean)
        hRep0
      have hAccKg := modelAccepts_of_step_shift
        (g0 := gClean r0 cls₀) (g₁ := gClean r0 cls₀)
        (ss0 := ssClean cls₀ 4) (m := s4Clean) (msgIdx := 53)
        (evs₁Kg := evs4Kg) (evs₁0 := rcprTrace.take 4) (evKg := rcprEv4) (ev0 := ev 4)
        (t0 := m1Clean cls₀)
        hc hreal hwf hex.1 hcompat
        (by rw [← rcprTrace_take_succ (by decide : 4 < 5)]; exact rcpr_events5_compat)
        rcpr_bobBk5
        (by change StepsNetSafe (ssClean cls₀ 5); exact rcpr_netSafe_5)
        rfl rfl (fun _ _ => rfl)
        (by rw [hrun4]; exact trClean4_sent_53 cls₀)
        (by rw [← rcprTrace_take_succ (by decide : 4 < 5)]
            exact hex0_5)
      have hwalk := walk_calls_0_to_3_real
        (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
        hf hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne29 : DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) (dhPk spkB) ≠
          DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) (dhPk dhsB1Clean) := by
        rw [hwalk.hh.pk2.gamma_eq, hwalk.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
      have hne69 : DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) (dhPk dhsA) ≠
          DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) (dhPk dhsB1Clean) := by
        rw [hwalk.hh.pk4.gamma_eq, hwalk.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
      obtain ⟨hEx4, hDh4⟩ := extraAndDhDisjoint_rcpr_call4 hf hSpqr hghost
      have hNoRecvKg :=
        BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd.not_recvCollisionOnKeygen_of_shift_noOrd
        (dhKeys := rcprDhKeys4)
        hc hcompat hghost hpref0_4 hprefN_4 hr4 hts4
        (by rw [hrun4]; exact no_pqxdh_post_trClean4 cls₀)
        hsalts_ok4 hparse1 macLenOk_m1Clean
        (by
          intro u hu
          rw [List.mem_cons] at hu
          rcases hu with rfl | htr
          · exact hst.2.2.2.1
          · rw [whisperTrials_eq_r0_real hf, hrun4, hsalts_eq4] at htr
            exact (rcpr_shiftTermOk_whisperTrials4 hne29 hne69 u htr).1)
        (by
          intro u hu
          rw [List.mem_cons] at hu
          rcases hu with rfl | htr
          · exact hdk4.2.2.2.1
          · rw [whisperTrials_eq_r0_real hf, hrun4, hsalts_eq4] at htr
            exact (rcpr_shiftTermOk_whisperTrials4 hne29 hne69 u htr).2)
        (by
          rw [(visClean_4_terms_real hf).2]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hst.1
          · exact hst.2.1
          · exact hst.2.2.1
          · exact hst.2.2.2.1)
        (by
          rw [(visClean_4_terms_real hf).2]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hdk4.1
          · exact hdk4.2.1
          · exact hdk4.2.2.1
          · exact hdk4.2.2.2.1)
        (by
          rw [storedStates_eq_r0_real hf, hrun4, (summary_at_4 cls₀).2.1]
          exact hst.2.2.2.2.2.2.2)
        (by
          rw [storedStates_eq_r0_real hf, hrun4, (summary_at_4 cls₀).2.1]
          exact hdk4.2.2.2.2.2.2)
        (by
          rw [(visClean_4_terms_real hf).1]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hst.2.2.2.2.1
          · exact hst.2.2.2.2.2.1)
        (by
          rw [(visClean_4_terms_real hf).1]
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hdk4.2.2.2.2.1
          · exact hdk4.2.2.2.2.2.1)
        (not_recvCollisionOn_real hf hSpqr hghost)
        hEx4 hDh4
      have hNoReselKg := not_reselectCollisionOnKeygen_of_shift_rk_inj
        (visN := (visClean r0 cls₀ 4).map
          (shiftVisEntry (baseLen rcprSetup.withOpk) (extraDelta rcprSetup.withOpk)))
        (saltsN := (honestSaltsOf r0 (ssClean cls₀ 4)).map
          (shiftTerm (baseLen rcprSetup.withOpk) (extraDelta rcprSetup.withOpk)))
        hc hcompat hghost hr4 hts4 hst.2.2.2.1.1 hst.2.2.2.1.2.2.1 hparse1 macLenOk_m1Clean
        (fun rk hrk hgam => by
          rw [hrun4] at hrk
          change DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) rk =
              DY.Libsignal.Composed.Refinement.gamma interp' S0 (gClean r0 cls₀) (dhPk dhsB1Clean)
            at hgam
          rcases storedRatchetKeys_trClean4_real hf hrk with rfl | rfl
          · exact absurd hgam hne29
          · exact absurd hgam hne69)
      rw [← hsalts4] at hNoRecvKg hNoReselKg
      exact not_nextEventCollidesKeygen_whisper_of_accepts rfl rcprEv4_input_head
        (rcprEv4_input_head ▸ parsePreKeyWire_rcprEv4) hexKg4 hNoRead4 hRepKg hAccKg hNoRecvKg
        hNoReselKg
    -- Leaks 0 and 1 (`.env (.leak "alice" ...)`)
    refine noCollisionFromKg_env ?_
    refine noCollisionFromKg_env ?_
    -- Call 5: rejected `bob recv ""` (`exit = some (1, [])`)
    refine noCollisionFromKg_recv_rejected rfl (fun _ h => by cases h) ?_
    exact noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Nodes
