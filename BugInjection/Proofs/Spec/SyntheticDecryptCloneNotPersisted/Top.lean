/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealCleanNoCol

/-!
# Machine-Checked Real-Primitive Spec-Half Disproof for `synthetic-decrypt-clone-not-persisted-cli`

Proves `cliSetupMatchesRealPinned_satisfiable_dcp`, `coinsFresh_decryptCloneNotPersistedCli_real`,
`spec_half_real`, `not_signalSessionSecureForReal_of_implHalf`, and
`not_signalSessionSecureReal_of_implHalf` under real SHA-256, X25519, AES-256-CBC, Kyber-1024,
and real SPQR V1 semantics (`RealSpqrMatch`) with zero `compTag4` fake HMAC inversion.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.Top

open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Explains)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh RealSpqrMatch CollisionAfterExplainedPrefix elfRel)
open Symbolic.BugInjection
  (cliCompShapeRealSpec cliCompShapeReal
   not_signalSessionSecureForReal_of_realSpec_witness
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_satisfiable)
open Symbolic.BugInjection.Synthetic.Witnesses
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_collisionAfterExplainedPrefix_of_from not_collision_step_irrelevant
   not_collision_step_run not_collision_nil)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
  (not_explains_m1_real not_nextEventCollides_ev1_m1_real
   not_nextEventCollides_ev2_m1_real not_nextEventCollides_ev3_m1_real)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem coinsFresh_decryptCloneNotPersistedCli_real :
    ∀ iw r, CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup iw r →
      CoinsFresh r DecryptCloneNotPersistedCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

theorem cliSetupMatchesRealPinned_satisfiable_dcp :
    ∃ iw r, CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup iw r :=
  cliSetupMatchesRealPinned_satisfiable DecryptCloneNotPersistedCli.setup (by decide +kernel)

/-- Machine-checked real-primitive spec half for `DecryptCloneNotPersistedCli` under
`CliSetupMatchesRealPinned` and `RealSpqrMatch`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup)
      DecryptCloneNotPersistedCli.trace := by
  intro (iw : cliCompShapeRealSpec.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  obtain ⟨ha, hb⟩ := hfits.2.2
  have hopk : r.withOpk = false := hfits.1.1.2.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) (hSpqr : RealSpqrMatch S) hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis DecryptCloneNotPersistedCli.trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S DecryptCloneNotPersistedCli.trace at hdisj
  rw [← m1Events_eq] at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_m1_real ha hb hopk hex
  · refine not_collisionAfterExplainedPrefix_of_from ?_ hcol
    unfold m1Events
    apply not_collision_step_irrelevant rfl
    dsimp only [List.nil_append]
    apply not_collision_step_run
      (fun g ss vis hex => not_nextEventCollides_ev1_m1_real hfits.1.2.1 hfits.1.2.2 hwf hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run
      (fun g ss vis hex => not_nextEventCollides_ev2_m1_real (W := iw.2) hfits hSpqr hex)
    dsimp only [List.cons_append, List.nil_append]
    apply not_collision_step_run
      (fun g ss vis hex => not_nextEventCollides_ev3_m1_real (W := iw.2) hfits hSpqr hex)
    exact not_collision_nil

/-- Disproof of `SignalSessionSecureForLegacy` from a real-primitive
implementation half on `bytes`. -/
theorem not_signalSessionSecureForReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup)
        elf DecryptCloneNotPersistedCli.trace) :
    ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ¬ DY.Libsignal.Composed.Security.SignalSessionSecureForLegacy (elfRel elf) :=
  not_signalSessionSecureForReal_of_realSpec_witness spec_half_real hi
    coinsFresh_decryptCloneNotPersistedCli_real

/-- Disproof of `SignalSessionSecureLegacy` from a real-primitive
implementation half on `bytes`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned DecryptCloneNotPersistedCli.setup)
        elf DecryptCloneNotPersistedCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi
    coinsFresh_decryptCloneNotPersistedCli_real

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.Top
