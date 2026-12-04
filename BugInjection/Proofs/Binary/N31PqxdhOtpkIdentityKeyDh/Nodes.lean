/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug31.Witness
public import BugInjection.Proofs.Binary.N31PqxdhOtpkIdentityKeyDh.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N31PqxdhOtpkIdentityKeyDhCli` witness `traceKg` under `natural-31-pqxdh-otpk-identity-key-dh`. The
companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N31PqxdhOtpkIdentityKeyDh.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N31PqxdhOtpkIdentityKeyDhCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N31PqxdhOtpkIdentityKeyDh.Files
  (n31KgFilesA n31KgFilesB)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (n31Trace n31Trace_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg specHalfKeygen_of_legacy_noValidRecv)

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N31PqxdhOtpkIdentityKeyDhCli.keygenSetup` and
`N31PqxdhOtpkIdentityKeyDhCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem n31_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n31KgFilesA) (filesOf n31KgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n31_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  change checkEventsCompat keygenSetup setup traceKg n31Trace = true
  rw [n31Trace_eq]
  rfl_kernel

set_option maxRecDepth 200000 in
private theorem n31_col_free :
    checkCollisionFreeTraceKg traceKg = true := by
  rfl_kernel

/-- `N31PqxdhOtpkIdentityKeyDhCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf n31KgFilesA) (filesOf n31KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n31KgFilesA) (filesOf n31KgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_legacy_noValidRecv
    (keygenCompatLegacy_of_check n31_compat)
    n31_events_compat
    n31_col_free
    Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.Top.spec_half_real

end Symbolic.BugInjection.Disproofs.Impl.N31PqxdhOtpkIdentityKeyDh.Nodes
