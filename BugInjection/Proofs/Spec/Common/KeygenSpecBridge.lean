/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call

/-!
# Top-Level `KeygenSpecBridge` Entrypoint

Re-exports the directory-opaque `keygen` `SpecHalf` lifts and computable checkers:
- `specHalfKeygen_of_legacy_noValidRecv` (from `SendLift`) for all non-valid-recv traces;
- `specHalfKeygen_of_preKey3Call` and `specHalfKeygen_of_preKey3Call_forgedMac` (from `PreKey3Call`)
  for canonical 3-call PreKey traces;
- thin legacy-shape adapter wrappers converting legacy `cliCompShape`, `cliCompShapeSpqr`,
  `CliSetupMatchesReal`, or custom real-pinned `SpecHalf` proofs into
  `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0` in one line.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge

open Arm64.Process (ElfImage)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg KeygenSetup)
open Symbolic.BugInjection
  (CliSetupMatchesReal KeygenFitsPinned PQXDHSpqrSetup cliCompShape cliCompShapeKeygen
   cliCompShapeRealSpec cliCompShapeSpqr specHalf_realSpec_of_specHalf)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec (SameSetupAsHB)

export BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (ExtractedBobPub KeygenCompatLegacy checkEventsCompat checkKeygenCompatLegacy
   extractBobPub_of_partyPublicMatches keygenCompatLegacy_of_check)

export BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg checkNoExit0SendRecv
   not_collisionAfterExplainedPrefixKeygen_of_check specHalfKeygen_of_legacy_noValidRecv)

export BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38 pk0Val38 pk10Val38 pkEkVal38)

export BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (hbClean38 ssClean38 step0Clean38 step1Clean38 visClean38)

export BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (CleanPrefix38EventsKg checkCleanPrefix38EventsKg checkForgedMacRecv38Kg checkNoCollision38Kg
   cleanGhost38Kg cleanPrefix38EventsKg_of_check cleanPrefix38Kg_explains forgedMacExtraCs
   not_bobStartCollidesKeygen_clean38_of_encWire specHalfKeygen_of_preKey3Call
   specHalfKeygen_of_preKey3Call_forgedMac)

/-! ## Legacy-Shape `SpecHalf` Adapters -/

/-- Adapts a `cliCompShape.SpecHalf` (`ghostOk = True`) at `CliSetupMatchesRealPinned w` to
`cliCompShapeRealSpec.SpecHalf` (`ghostOk = RealSpqrMatch`). -/
theorem specHalfRealPinned_of_cliCompShape {w : PQXDHSpqrSetup} {evs0 : List CliEvent}
    (h : cliCompShape.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0 :=
  specHalf_realSpec_of_specHalf h

/-- Adapts a `cliCompShapeSpqr.SpecHalf` (equivalently `cliCompShapeRealSpec.SpecHalf`) at unpinned
`CliSetupMatchesReal w` to `CliSetupMatchesRealPinned w`. -/
theorem specHalfRealPinned_of_real {w : PQXDHSpqrSetup} {evs0 : List CliEvent}
    (h : cliCompShapeSpqr.SpecHalf (CliSetupMatchesReal w) evs0) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0 :=
  fun iw r hfit => h iw r hfit.1

/-- Adapts a `cliCompShape.SpecHalf` at unpinned `CliSetupMatchesReal w` to
`cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w)`. -/
theorem specHalfRealPinned_of_cliCompShape_real {w : PQXDHSpqrSetup} {evs0 : List CliEvent}
    (h : cliCompShape.SpecHalf (CliSetupMatchesReal w) evs0) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0 :=
  specHalfRealPinned_of_real (specHalf_realSpec_of_specHalf h)

/-- Generic fits-weakening adapter from any `fits0` implied by `CliSetupMatchesRealPinned w`. -/
theorem specHalfRealPinned_of_imp {w : PQXDHSpqrSetup} {evs0 : List CliEvent}
    {fits0 : cliCompShape.Interp → cliCompShape.Rec → Prop}
    (himp : ∀ iw r, CliSetupMatchesRealPinned w iw r → fits0 iw r)
    (h : cliCompShapeRealSpec.SpecHalf fits0 evs0) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0 :=
  fun iw r hfit => h iw r (himp iw r hfit)

/-- Generic fits-weakening + `cliCompShape` → `cliCompShapeRealSpec` adapter. -/
theorem specHalfRealPinned_of_cliCompShape_imp {w : PQXDHSpqrSetup} {evs0 : List CliEvent}
    {fits0 : cliCompShape.Interp → cliCompShape.Rec → Prop}
    (himp : ∀ iw r, CliSetupMatchesRealPinned w iw r → fits0 iw r)
    (h : cliCompShape.SpecHalf fits0 evs0) :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0 :=
  specHalfRealPinned_of_imp himp (specHalf_realSpec_of_specHalf h)

/-! ## One-Line Legacy-Shape Bridge Convenience Wrappers -/

/-- One-line non-valid-recv lift for legacy proofs stated with `cliCompShape` at
`CliSetupMatchesRealPinned w`. -/
theorem specHalfKeygen_of_legacy_noValidRecv_cliCompShape {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hcolFree : checkCollisionFreeTraceKg evsKg = true)
    (hlegacy : cliCompShape.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg :=
  specHalfKeygen_of_legacy_noValidRecv hcompat hevs hcolFree
    (specHalfRealPinned_of_cliCompShape hlegacy)

/-- One-line non-valid-recv lift for legacy proofs stated with `cliCompShapeSpqr` /
`cliCompShapeRealSpec` at unpinned `CliSetupMatchesReal w`. -/
theorem specHalfKeygen_of_legacy_noValidRecv_real {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hcolFree : checkCollisionFreeTraceKg evsKg = true)
    (hlegacy : cliCompShapeSpqr.SpecHalf (CliSetupMatchesReal w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg :=
  specHalfKeygen_of_legacy_noValidRecv hcompat hevs hcolFree
    (specHalfRealPinned_of_real hlegacy)

/-- One-line non-valid-recv lift for legacy proofs stated with `cliCompShape` at unpinned
`CliSetupMatchesReal w`. -/
theorem specHalfKeygen_of_legacy_noValidRecv_cliCompShape_real {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hcolFree : checkCollisionFreeTraceKg evsKg = true)
    (hlegacy : cliCompShape.SpecHalf (CliSetupMatchesReal w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf) evsKg :=
  specHalfKeygen_of_legacy_noValidRecv hcompat hevs hcolFree
    (specHalfRealPinned_of_cliCompShape_real hlegacy)

/-- One-line forged-MAC 3-call lift for legacy proofs stated with `cliCompShape` at
`CliSetupMatchesRealPinned w`. -/
theorem specHalfKeygen_of_preKey3Call_forgedMac_cliCompShape {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    {evInitKg evSendKg evRecvKg : RunEvent} {evs0 : List CliEvent} {macBytes : HwBytes}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hw : SameSetupAsHB w)
    (hevs : checkEventsCompat ks w [.run evInitKg, .run evSendKg, .run evRecvKg] evs0 = true)
    (hpre : checkCleanPrefix38EventsKg ks w evInitKg evSendKg = true)
    (hrecv : checkForgedMacRecv38Kg evRecvKg macBytes = true)
    (hcol : checkNoCollision38Kg (forgedMacExtraCs macBytes) ks = true)
    (hlegacy : cliCompShape.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf)
      [.run evInitKg, .run evSendKg, .run evRecvKg] :=
  specHalfKeygen_of_preKey3Call_forgedMac hcompat hw hevs hpre hrecv hcol
    (specHalfRealPinned_of_cliCompShape hlegacy)

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge
