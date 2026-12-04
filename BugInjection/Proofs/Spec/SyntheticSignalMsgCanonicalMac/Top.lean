/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealSendNoCol -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealNoExplains -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.ImplTrace
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision

/-!
# Machine-Checked Real-Primitive Spec-Half Disproof for `synthetic-signal-msg-canonical-mac-cli`

Proves `cliSetupMatchesRealPinned_satisfiable`, `coinsFresh_signalMsgCanonicalMacCli`,
`spec_half_real`, and `not_signalSessionSecureReal_of_implHalf` for the synthetic mutant
`synthetic-signal-msg-canonical-mac` under `CliSetupMatchesRealPinned` and `RealSpqrMatch`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Top

open DY.Libsignal.Composed.Refinement (Explains OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix CoinsFresh RealSpqrMatch)
open Symbolic.BugInjection (
  cliCompShape cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_realSpec_witness
)
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision (
  not_collisionAfterExplainedPrefix_of_from not_collision_nil not_collision_step_irrelevant
  not_collision_step_run
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  CliSetupMatchesRealPinned m2Events m2Events_eq
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealSendNoCol (
  not_nextEventCollides_ev1_real not_nextEventCollides_ev3_real
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2 (
  not_nextEventCollides_ev2_real
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4 (
  not_nextEventCollides_ev4_real
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains (not_explains_real)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- Coin freshness of `SignalMsgCanonicalMacCli.trace` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_signalMsgCanonicalMacCli :
    ∀ iw r, CliSetupMatchesRealPinned SignalMsgCanonicalMacCli.setup iw r →
      CoinsFresh r SignalMsgCanonicalMacCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-- Satisfiability of `CliSetupMatchesRealPinned` on `SignalMsgCanonicalMacCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned SignalMsgCanonicalMacCli.setup iw r :=
  Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.ImplTrace.cliSetupMatchesRealPinned_satisfiable

/-- Machine-checked real-primitive spec half (`cliCompShapeSpqr.SpecHalf`) for
`SignalMsgCanonicalMacCli` at `CliSetupMatchesRealPinned`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned SignalMsgCanonicalMacCli.setup)
      SignalMsgCanonicalMacCli.trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hc := hfits.1.2.1
  have halign := hfits.2.2.2
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) (hSpqr : RealSpqrMatch S) hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis SignalMsgCanonicalMacCli.trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S SignalMsgCanonicalMacCli.trace at hdisj
  rw [← m2Events_eq] at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_real ⟨hfits.1, hfits.2.1, hfits.2.2.1⟩ hex
  · refine not_collisionAfterExplainedPrefix_of_from ?_ hcol
    unfold m2Events
    apply not_collision_step_irrelevant rfl
    dsimp only [List.nil_append]
    apply not_collision_step_run (fun _ _ _ hex =>
      not_nextEventCollides_ev1_real hc halign hwf hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run (fun _ _ _ hex =>
      not_nextEventCollides_ev2_real ⟨hfits.1, hfits.2.1, hfits.2.2.1⟩ hSpqr hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run (fun _ _ _ hex =>
      not_nextEventCollides_ev3_real hc halign hwf hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run (fun _ _ _ hex =>
      not_nextEventCollides_ev4_real ⟨hfits.1, hfits.2.1, hfits.2.2.1⟩ hSpqr hex)
    exact not_collision_nil

/-- Disproof of `SignalSessionSecureLegacy` from a direct-ELF real-primitive
implementation half on `bytes`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned SignalMsgCanonicalMacCli.setup) elf
        SignalMsgCanonicalMacCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi
    coinsFresh_signalMsgCanonicalMacCli

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Top
