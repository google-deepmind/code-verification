/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug07.Witness
public import BugInjection.Proofs.Binary.ImplicitRejectMac.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Defs
import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Top
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`ImplicitRejectMacCli` witness `traceKg` under `synthetic-implicit-reject-mac`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Files (irKgFilesA irKgFilesB)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit evSend)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins
   sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec (SameSetupAsHB)
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
  (cliEventsIR cliEventsIR_eq evRecvIR msg38_ir_eq_fast zeros8)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkForgedMacRecv38Kg checkKeygenCompatLegacy
   checkNoCollision38Kg forgedMacExtraCs keygenCompatLegacy_of_check
   specHalfKeygen_of_preKey3Call_forgedMac)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def irEv0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent

private def irEv1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent

private def irEv2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [CliEventKg.run irEv0Kg, .run irEv1Kg, .run irEv2Kg] := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem sameSetupAsHB_ir : SameSetupAsHB setup :=
  setup_eq_hb.symm ▸ sameSetupAsHB_hb

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `ImplicitRejectMacCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem ir_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf irKgFilesA) (filesOf irKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ir_events_compat :
    checkEventsCompat keygenSetup setup [CliEventKg.run irEv0Kg, .run irEv1Kg, .run irEv2Kg] trace =
      true := by
  rw [← cliEventsIR_eq]
  unfold cliEventsIR evInit evSend evRecvIR
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, msg38_ir_eq_fast, rngMsg39_eq_ssC2Coins]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ir_pre_check :
    checkCleanPrefix38EventsKg keygenSetup setup irEv0Kg irEv1Kg = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ir_recv_check :
    checkForgedMacRecv38Kg irEv2Kg zeros8 = true := by
  rfl_kernel

private theorem pqxdhSerNameBytes_eq :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes =
      [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "alice",
       Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.utf8HwBytes "bob"] := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.pqxdhSerNameBytes
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq,
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ofByteArray_toUTF8_eq]

set_option maxRecDepth 400000 in
private theorem ir_col_hs :
    Symbolic.BugInjection.Proofs.RealPrims.NoCollision.noCandCollisionHsBool
      ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++
       [ { shapeTag := 0, ai := false, isPt := false, bytes := zeros8 }
       , { shapeTag := 0, ai := false, isPt := false,
           bytes := Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sentWireInnerBytes_val ++ zeros8 } ])
      (Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
       Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val)
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ir_col_extra :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsA
      fun cA =>
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8 keygenSetup.coinsB
      fun cB =>
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraLeavesDisjointBool
        ((Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.coreSingleCands38Val ++
          Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.tailDagCands38Val) ++
         [ { shapeTag := 0, ai := false, isPt := false, bytes := zeros8 }
         , { shapeTag := 0, ai := false, isPt := false,
             bytes := Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sentWireInnerBytes_val ++ zeros8 } ])
        Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38Val
        (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift.extraLeavesDisjointBool
  rw [pqxdhSerNameBytes_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ir_col_check :
    checkNoCollision38Kg (forgedMacExtraCs zeros8) keygenSetup = true := by
  unfold checkNoCollision38Kg forgedMacExtraCs
  rw [Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.buildDagAndAnchor38Fast_eq,
      Bool.and_eq_true,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.allDagCands38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.anchorSfxs38_eq,
      Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof.sentWireInnerBytes_eq]
  refine ⟨ir_col_hs, ?_⟩
  have h := ir_col_extra
  rw [Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak.forceListBV8_eq] at h
  exact h

/-- `ImplicitRejectMacCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf irKgFilesA) (filesOf irKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf irKgFilesA) (filesOf irKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  exact specHalfKeygen_of_preKey3Call_forgedMac (macBytes := zeros8)
    (keygenCompatLegacy_of_check ir_compat)
    sameSetupAsHB_ir
    ir_events_compat
    ir_pre_check
    ir_recv_check
    ir_col_check
    Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Top.spec_half_real_pinned

end Symbolic.BugInjection.Disproofs.Impl.ImplicitRejectMac.Nodes
