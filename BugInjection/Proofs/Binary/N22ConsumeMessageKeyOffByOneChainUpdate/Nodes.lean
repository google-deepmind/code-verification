/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Files
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N22ConsumeMessageKeyOffByOneChainUpdateCli` witness `traceKg` under
`natural-22-consume-message-key-off-by-one-chain-update`. The companion direct-ELF implementation
half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files
  (n22KgFilesA n22KgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesClean38Common
  (checkHonestRecv38Kg not_nextEventCollidesKeygen_honestRecv38)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (SameSetupAsHB buildDagAndAnchor38Fast_eq)
open Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
  (n22LeakKey1_eq_fast n22LeakSpqr_eq_fast n22PrefixEvents n22StopCoins_eq_fast n22StopEv
   n22SuffixEvents n22Trace_eq not_explains_n22_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (KeygenCompatLegacy checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy
   checkNoCollision38Kg cleanPrefix38EventsKg_of_check keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (extraLeavesDisjointBool extraSetupLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts (ptBytes_lt32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_env noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_recv_rejected
   noCollisionFromKg_run specHalfKeygen_of_noFull_and_noCol)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }
private def dummyEnvEvent : EnvEvent := .leak "" []

private def n22Ev0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def n22Ev1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def n22Ev2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def n22Leak0Kg : EnvEvent := match traceKg with | _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent
private def n22Leak1Kg : EnvEvent := match traceKg with | _ :: _ :: _ :: _ :: .env e :: _ => e | _ => dummyEnvEvent
private def n22Ev3Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run n22Ev0Kg, .run n22Ev1Kg, .run n22Ev2Kg,
      .env n22Leak0Kg, .env n22Leak1Kg, .run n22Ev3Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_n22 : SameSetupAsHB setup := setup_eq_hb.symm ▸ sameSetupAsHB_hb

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N22ConsumeMessageKeyOffByOneChainUpdateCli.keygenSetup` and
`traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem n22_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n22KgFilesA) (filesOf n22KgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_events_compat_forced :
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
        ([DY.Libsignal.HwEvents.CliEvent.run
            { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
              input := Symbolic.BugInjection.hexBytes.go
                Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit
                Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunChars,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC0Coins,
              exit := some (0, []) },
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
              input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Pt,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Coins,
              exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out) },
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
              input := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC1Out,
              coins := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Coins,
              exit := some (0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.ssC2Out) }] ++
         [DY.Libsignal.HwEvents.CliEvent.env (.leak "bob"
            Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22LeakKey1Fast),
          DY.Libsignal.HwEvents.CliEvent.env (.leak "bob"
            Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22LeakSpqrFast),
          DY.Libsignal.HwEvents.CliEvent.run
            { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
              input := [],
              coins := Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22StopCoinsFast,
              exit := some (1, []) }])) = true := by
  rfl_kernel

private theorem n22_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg
    Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof.n22Trace = true
  rw [n22Trace_eq]; unfold n22PrefixEvents n22SuffixEvents evInit evSend evRecv n22StopEv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out,
    n22LeakKey1_eq_fast, n22LeakSpqr_eq_fast, n22StopCoins_eq_fast]
  have h := n22_events_compat_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq, forceListBV8_eq] at h; exact h

set_option maxRecDepth 400000 in
private theorem n22_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup n22Ev0Kg n22Ev1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_recv_check : checkHonestRecv38Kg n22Ev2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_col_hs :
    noCandCollisionHsBool
      ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++ [])
      (Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
       Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val)
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_col_extra :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++ [])
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

set_option maxRecDepth 400000 in
private theorem n22_col_check : checkNoCollision38Kg [] keygenSetup = true := by
  unfold checkNoCollision38Kg
  rw [buildDagAndAnchor38Fast_eq, Bool.and_eq_true,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq]
  refine ⟨n22_col_hs, ?_⟩
  have h := n22_col_extra; rw [forceListBV8_eq, forceListBV8_eq] at h; exact h

private theorem ev3_cmd :
    n22Ev3Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl

private theorem ev3_rejected : ∀ out, n22Ev3Kg.exit ≠ some (0, out) := by
  intro out h; change some (1, []) = some (0, out) at h; cases h

/-- `N22ConsumeMessageKeyOffByOneChainUpdateCli.traceKg` admits no valid symbolic explanation or
collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record
state permitted by `KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · intro interp r hfit gN ssN visN hexp
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩; dsimp only at hks hdirA hdirB hexp; subst hks
    have hcompat := (congr (congrArg (KeygenCompatLegacy keygenSetup setup) hdirA) hdirB).mpr
      (keygenCompatLegacy_of_check n22_compat)
    refine not_explainsKeygen_of_legacy hc hreal hcompat n22_events_compat ?_ gN ssN visN hexp
    intro _ _ _ _ _ _ hpinned _ hexp0; exact not_explains_n22_real hpinned hexp0
  · intro interp r hfit
    obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks', kb⟩; dsimp only at hwf hks hdirA hdirB; subst hks
    have hcompat := (congr (congrArg (KeygenCompatLegacy keygenSetup setup) hdirA) hdirB).mpr
      (keygenCompatLegacy_of_check n22_compat)
    have hpre := cleanPrefix38EventsKg_of_check n22_pre_check
    have hnA : keygenSetup.nA = 0 := hcompat.2.2.2.2.1
    have hnB : keygenSetup.nB = 0 := by rw [hcompat.2.2.2.2.2.1, sameSetupAsHB_n22.hopk]; rfl
    rw [traceKg_eq]
    refine noCollisionFromKg_init hpre.2.1 ?_
    simp only [List.nil_append]
    refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
    · have hnoSR : checkNoExit0SendRecv [CliEventKg.run n22Ev0Kg] = true := by
        unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl
      have hpt : n22Ev1Kg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hex
    refine noCollisionFromKg_run (fun _ _ _ hex =>
      not_nextEventCollidesKeygen_honestRecv38 hc hreal hwf hcompat sameSetupAsHB_n22
        hpre n22_recv_check n22_col_check hex) ?_
    refine noCollisionFromKg_env (noCollisionFromKg_env ?_)
    exact noCollisionFromKg_recv_rejected ev3_cmd ev3_rejected noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Nodes
