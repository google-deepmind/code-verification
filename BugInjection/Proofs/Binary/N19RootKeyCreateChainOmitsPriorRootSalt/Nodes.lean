/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug19.Witness
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real
import BugInjection.Proofs.Spec.Natural19RootKeyCreateChainOmitsPriorRootSalt.ImplTraceReal
import BugInjection.Proofs.Spec.Natural19RootKeyCreateChainOmitsPriorRootSalt.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N19RootKeyCreateChainOmitsPriorRootSaltCli` witness `traceKg` under
`natural-19-root-key-create-chain-omits-prior-root-salt`. The companion direct-ELF implementation
half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N19RootKeyCreateChainOmitsPriorRootSaltCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Files
  (n19KgFilesA n19KgFilesB)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real (c1PtFast)
open Symbolic.BugInjection.Proofs.Natural19RootKeyCreateChainOmitsPriorRootSalt.ImplTraceReal
  (n19C1Out n19Ev0_eq_evInit n19Ev1 n19Ev1_cmd n19Ev1_exit n19Ev1_input n19Ev1_party trace_eq_two)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg specHalfKeygen_of_legacy_noValidRecv)

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N19RootKeyCreateChainOmitsPriorRootSaltCli.keygenSetup` and
`N19RootKeyCreateChainOmitsPriorRootSaltCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem n19_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n19KgFilesA) (filesOf n19KgFilesB) = true := by
  rfl_kernel

private theorem n19Ev1_fast :
    n19Ev1 =
      { party := "alice"
        cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := c1PtFast
        coins := n19Ev1.coins
        exit := some (0, n19C1Out) } := by
  cases h : n19Ev1 with
  | mk p c inp cs ex =>
    have hp := n19Ev1_party; rw [h] at hp
    have hc := n19Ev1_cmd; rw [h] at hc
    have hi := n19Ev1_input; rw [h] at hi
    have he := n19Ev1_exit; rw [h] at he
    dsimp only at hp hc hi he
    subst hp; subst hc; subst hi; subst he; rfl

set_option maxRecDepth 400000 in
private theorem n19_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [trace_eq_two, n19Ev0_eq_evInit, n19Ev1_fast]
  unfold evInit
  rw [bunBytes_eq]
  rfl_kernel

set_option maxRecDepth 200000 in
private theorem n19_col_free :
    checkCollisionFreeTraceKg traceKg = true := by
  rfl_kernel

/-- `N19RootKeyCreateChainOmitsPriorRootSaltCli.traceKg` admits no valid symbolic explanation or
collision excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record
state permitted by
`KeygenFitsPinned keygenSetup (filesOf n19KgFilesA) (filesOf n19KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n19KgFilesA) (filesOf n19KgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_legacy_noValidRecv
    (keygenCompatLegacy_of_check n19_compat)
    n19_events_compat
    n19_col_free
    Symbolic.BugInjection.Proofs.Natural19RootKeyCreateChainOmitsPriorRootSalt.Top.spec_half_real

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Nodes
