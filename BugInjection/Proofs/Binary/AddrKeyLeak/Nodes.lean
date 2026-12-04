/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug01.Witness
public import BugInjection.Proofs.Binary.AddrKeyLeak.Files
import BugInjection.Framework.CliShapePlaced
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.Defs
import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`AddrKeyLeakCli` witness `traceKg` under `synthetic-addr-key-leak`. The companion direct-ELF
implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (
  KeygenFitsPinned cliCompShapeKeygen cliCompShapeRealSpec specHalf_realSpec_of_specHalf
)
open Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Files (akKgFilesA akKgFilesB)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs
  (akEvents akEvents_eq akTrace bunBytes_eq_fast evInit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg specHalfKeygen_of_legacy_noValidRecv)

private theorem spec_half_legacy :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  specHalf_realSpec_of_specHalf fun iw r hfit =>
    Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Top.spec_half_real iw r hfit.1

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `AddrKeyLeakCli.keygenSetup` and `AddrKeyLeakCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem ak_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf akKgFilesA) (filesOf akKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem ak_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg akTrace = true
  rw [← akEvents_eq]
  unfold akEvents evInit
  rw [bunBytes_eq_fast]
  rfl_kernel

set_option maxRecDepth 200000 in
private theorem ak_col_free :
    checkCollisionFreeTraceKg traceKg = true := by
  rfl_kernel

/-- `AddrKeyLeakCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf akKgFilesA) (filesOf akKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf akKgFilesA) (filesOf akKgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_legacy_noValidRecv
    (keygenCompatLegacy_of_check ak_compat)
    ak_events_compat
    ak_col_free
    spec_half_legacy

end Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.Nodes
