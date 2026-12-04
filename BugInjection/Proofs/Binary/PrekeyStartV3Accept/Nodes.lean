/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug14.Witness
public import BugInjection.Proofs.Binary.PrekeyStartV3Accept.Files
import BugInjection.Framework.CliShapePlaced
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`PrekeyStartV3AcceptCli` witness `traceKg` under `synthetic-prekey-start-v3-accept`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Files (v3KgFilesA v3KgFilesB)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins sentWirePlant_eq_ssC1Out)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept (wireMut wireMut_eq_fast)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCollisionFreeTraceKg checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check
   specHalfKeygen_of_legacy_noValidRecv specHalfRealPinned_of_cliCompShape_imp)

private theorem spec_half_legacy :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  specHalfRealPinned_of_cliCompShape_imp
    (fun _ _ h => h)
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top.spec_half_real

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `PrekeyStartV3AcceptCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem v3_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf v3KgFilesA) (filesOf v3KgFilesB) = true := by
  rfl_kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem v3_trace_eq_cliEvents :
    [CliEvent.run evInit, .run evSend, .run (evRecv wireMut)] = trace := by
  unfold evInit evSend evRecv cliCoins0 wireMut
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev2
    Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

set_option maxRecDepth 400000 in
private theorem v3_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [← v3_trace_eq_cliEvents]
  unfold evInit evSend evRecv
  rw [bunBytes_eq, cliCoins0_eq_ssC0Coins, ptB_eq_ssC1Pt, cB_eq_ssC1Coins,
    sentWirePlant_eq_ssC1Out, wireMut_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl_kernel

set_option maxRecDepth 200000 in
private theorem v3_col_free :
    checkCollisionFreeTraceKg traceKg = true := by
  rfl_kernel

/-- `PrekeyStartV3AcceptCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf v3KgFilesA) (filesOf v3KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf v3KgFilesA) (filesOf v3KgFilesB) elf)
      traceKg :=
  specHalfKeygen_of_legacy_noValidRecv
    (keygenCompatLegacy_of_check v3_compat)
    v3_events_compat
    v3_col_free
    spec_half_legacy

end Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Nodes
