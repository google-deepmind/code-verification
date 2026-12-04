/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug02.Witness
public import BugInjection.Proofs.Binary.UnackPrekeyOmitted.Files
import BugInjection.Framework.CliShapePlaced
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.Defs
import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`UnackPrekeyOmittedCli` witness `traceKg` under `synthetic-unack-prekey-omitted`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (
  KeygenFitsPinned cliCompShapeKeygen cliCompShapeRealSpec specHalf_realSpec_of_specHalf
)
open Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Files (uoKgFilesA uoKgFilesB)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Defs (evInit uoEvents uoEvents_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg specHalfKeygen_of_legacy_noValidRecv)

private theorem spec_half_legacy :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  specHalf_realSpec_of_specHalf fun iw r hfit =>
    Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Top.spec_half_real iw r hfit.1

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `UnackPrekeyOmittedCli.keygenSetup` and
`UnackPrekeyOmittedCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem uo_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf uoKgFilesA) (filesOf uoKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem uo_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [← uoEvents_eq]
  unfold uoEvents evInit
  rw [bunBytes_eq]
  rfl_kernel

set_option maxRecDepth 200000 in
private theorem uo_col_free :
    checkCollisionFreeTraceKg traceKg = true := by
  rfl_kernel

/-- `UnackPrekeyOmittedCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf uoKgFilesA) (filesOf uoKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf uoKgFilesA) (filesOf uoKgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_legacy_noValidRecv
    (keygenCompatLegacy_of_check uo_compat)
    uo_events_compat
    uo_col_free
    spec_half_legacy

end Symbolic.BugInjection.Disproofs.Impl.UnackPrekeyOmitted.Nodes
