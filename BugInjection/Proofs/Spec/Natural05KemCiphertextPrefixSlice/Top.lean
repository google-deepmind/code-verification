/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
public import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.ImplTrace
import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Memo
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-05-kem-ciphertext-prefix-slice`

Proves `spec_half_real`, `coinsFresh_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for
`Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli` (`setup_seed = 23209`,
`rng_seed = 41`, Call-2 `kyber_ciphertext` extended with a trailing `0x42` byte to `1,570` bytes).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Top

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs CliHooks cliRunElf)
open DY.Libsignal.Composed.Refinement (Explains OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF)
open DY.Libsignal.Composed.Refinement.Cli
  (CoinsFresh CollisionAfterExplainedPrefix RealSpqrMatch)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeRealSpec not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli (setup trace)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (CliSetupMatchesRealPinnedN05 cliEventsN05_eq implHalf_n05_of_implHalf_real not_explains_n05)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.ImplTrace
  (impl_half_real_of_three_calls_validReal n05Inp0 n05Inp1 n05Inp2 n05Out0 n05Out1 n05Out2)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo
  (not_nextEventCollides_ev2_n05_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (not_nextEventCollides_ev1_23209_real)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_collisionAfterExplainedPrefix_of_from not_collision_nil not_collision_step_irrelevant
   not_collision_step_run)

export Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (CliSetupMatchesRealPinnedN05 cliSetupMatchesRealPinned_satisfiable
   coinsFresh_real coinsFresh_real_n05 implHalf_n05_of_implHalf_real)

private theorem realSpqrSemantics_of_match {S : OpaqueSymbolSemantics}
    (h : RealSpqrMatch S) :
    RealSpqrSemantics S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.trans ?_, h2.trans ?_, h3, h4, h5, h6, h7⟩
  · funext k p; rfl
  · funext k p idx
    rcases idx with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> rfl

/-- Real-primitive `SpecHalf` (`cliCompShapeRealSpec.SpecHalf`) disproof for
`natural-05-kem-ciphertext-prefix-slice` at `CliSetupMatchesRealPinnedN05 setup`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinnedN05 setup) trace := by
  intro (iw : ExternInterpretation × CliHooks) (r : ProtocolSetup) hf
  have hwf : ProtocolSetupWF r := hf.1.1.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) (hSpqr : RealSpqrMatch S) hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S trace at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_n05 hwf hex
  · rw [← cliEventsN05_eq] at hcol
    exact not_collisionAfterExplainedPrefix_of_from
      (not_collision_step_irrelevant rfl
        (not_collision_step_run
          (fun g ss vis hex => not_nextEventCollides_ev1_23209_real hf.1.1.2.1 hf.1.1.2.2 hwf hex)
          (not_collision_step_run
            (fun g ss vis hex =>
              not_nextEventCollides_ev2_n05_real (W := iw.2) hf
                (realSpqrSemantics_of_match hSpqr) hex)
            not_collision_nil)))
      hcol

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-05-kem-ciphertext-prefix-slice`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real
    (fun elf addrs hp hr => implHalf_n05_of_implHalf_real (hi elf addrs hp hr))
    coinsFresh_real_n05

/-- Direct 3-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-05-kem-ciphertext-prefix-slice`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1 files2,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n05Inp0 = some (n05Out0 files0) ∧
        cliRunElf elf addrs (n05Inp1 files0) = some (n05Out1 files1) ∧
        cliRunElf elf addrs n05Inp2 = some (n05Out2 files2)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, files2, hv0, hr0, hr1, hr2⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_three_calls_validReal elf addrs files0 files1 files2 hv0 hr0 hr1 hr2

end Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Top
