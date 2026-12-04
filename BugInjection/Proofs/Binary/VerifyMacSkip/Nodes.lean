/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug05.Witness
public import BugInjection.Proofs.Binary.VerifyMacSkip.Files
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Top

/-!
Machine-free specification premises (`spec_half_real` and `spec_half_keygen`) for the
`VerifyMacSkipCli` carrier trace under `synthetic-verify-mac-skip`.
The companion directory-opaque `keygen` direct-ELF implementation half is `NodesPlaced.impl_half_elf`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Synthetic.Witnesses.VerifyMacSkipCli (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf
  (bundleFromPublicList evalFileListKg filesOf_eq_evalFileListKg runEventOfFastKg)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend cliEvents)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
  (cliEventsVMS cliEventsVMS_eq msg38_vms_eq_fast ones8)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files
  (vmsKgFilesA vmsKgFilesB vmsFastInp0 vmsFastInp1 vmsFastInp2 vmsFastOut1 vmsFastOut2)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (KeygenCompatLegacy checkCleanPrefix38EventsKg checkEventsCompat checkForgedMacRecv38Kg
   checkKeygenCompatLegacy checkNoCollision38Kg forgedMacExtraCs keygenCompatLegacy_of_check
   specHalfKeygen_of_preKey3Call_forgedMac)

@[expose] def vmsCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList vmsKgFilesB (.inl ()) none
  stdin := vmsFastInp0.stdin
  coins := (vmsFastInp0.files.lookup "coins").getD []

@[expose] def vmsCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := vmsFastInp1.stdin
  coins := (vmsFastInp1.files.lookup "coins").getD []

@[expose] def vmsCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := vmsFastInp2.stdin
  coins := (vmsFastInp2.files.lookup "coins").getD []

@[expose] def vmsEventsKg : List CliEventKg :=
  [ .run (runEventOfFastKg vmsCall0 (some (0, [])))
  , .run (runEventOfFastKg vmsCall1 (some (0, vmsFastOut1)))
  , .run (runEventOfFastKg vmsCall2 (some (0, vmsFastOut2))) ]

/-- `cliEventsVMS` admits no valid symbolic explanation under any real-primitive interpretation and
record state permitted by `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned setup)
      cliEventsVMS :=
  Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Top.spec_half_real

private theorem cert_compat :
    checkKeygenCompatLegacy keygenSetup setup (evalFileListKg vmsKgFilesA)
      (evalFileListKg vmsKgFilesB) = true := by
  rfl_kernel

private theorem cert_events :
    checkEventsCompat keygenSetup setup vmsEventsKg cliEventsVMS = true := by
  rw [cliEventsVMS_eq]
  unfold cliEvents evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, msg38_vms_eq_fast, rngMsg39_eq_ssC2Coins]
  rfl_kernel

private theorem cert_cleanPrefix :
    checkCleanPrefix38EventsKg keygenSetup setup
      (runEventOfFastKg vmsCall0 (some (0, [])))
      (runEventOfFastKg vmsCall1 (some (0, vmsFastOut1))) = true := by
  rfl_kernel

private theorem cert_forgedMac :
    checkForgedMacRecv38Kg (runEventOfFastKg vmsCall2 (some (0, vmsFastOut2))) ones8 = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

private theorem cert_noCol_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++
         [ { shapeTag := 0, ai := false, isPt := false, bytes := ones8 }
         , { shapeTag := 0, ai := false, isPt := false,
             bytes := Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sentWireInnerBytes_val ++ ones8 } ])
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

private theorem cert_noCol :
    checkNoCollision38Kg (forgedMacExtraCs ones8) keygenSetup = true := by
  unfold checkNoCollision38Kg forgedMacExtraCs
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.buildDagAndAnchor38Fast_eq,
      Bool.and_eq_true]
  refine ⟨Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.noCandCollisionHs38_vms, ?_⟩
  rw [Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sentWireInnerBytes_eq]
  have h := cert_noCol_extra
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

/-- Directory-opaque `keygen` specification premise for `vmsEventsKg`, lifted from
`spec_half_real` via `KeygenSpecBridge.specHalfKeygen_of_preKey3Call_forgedMac`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) elf)
      vmsEventsKg := by
  have hA : filesOf vmsKgFilesA = evalFileListKg vmsKgFilesA :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hB : filesOf vmsKgFilesB = evalFileListKg vmsKgFilesB :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hcompat : KeygenCompatLegacy keygenSetup setup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) := by
    rw [hA, hB]
    exact keygenCompatLegacy_of_check cert_compat
  exact specHalfKeygen_of_preKey3Call_forgedMac (macBytes := ones8)
    (evInitKg := runEventOfFastKg vmsCall0 (some (0, [])))
    (evSendKg := runEventOfFastKg vmsCall1 (some (0, vmsFastOut1)))
    (evRecvKg := runEventOfFastKg vmsCall2 (some (0, vmsFastOut2)))
    (evs0 := cliEventsVMS)
    hcompat
    Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sameSetupAsHB_vms
    cert_events
    cert_cleanPrefix
    cert_forgedMac
    cert_noCol
    spec_half_real

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Nodes
