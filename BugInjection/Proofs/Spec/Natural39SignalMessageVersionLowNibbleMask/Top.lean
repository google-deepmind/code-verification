/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.ImplTraceReal -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Natural39SignalMessageVersionLowNibbleMask.RealDisproof

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-39-signal-message-version-low-nibble-mask`

Proves `cliSetupMatchesRealPinned_satisfiable`, `coinsFresh_real`, `spec_half_real`,
`not_signalSessionSecureReal_of_implHalf`, and `not_signalSessionSecureReal_of_runs` for
`N39SignalMessageVersionLowNibbleMaskCli` (`setup_seed = 23209`, `rng_seed = 41`, `SignalMessage`
version byte checked with `& 0x0F` instead of `>> 4`, accepting a `0x04`-headed `Whisper` frame).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.ImplTraceReal
  (ValidRealCall1FilesN39 ValidRealCall2FilesN39 impl_half_real_of_four_calls_validReal n39Inp0
   n39Inp1 n39Inp2 n39Inp3 n39Out0 n39Out1 n39Out2 n39Out3)
open Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.RealDisproof
  (n39Events_eq spec_half_real_spec)

/-- Satisfiability of `CliSetupMatchesRealPinned setup` (`setup_seed = 23209`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- Coin freshness for `N39SignalMessageVersionLowNibbleMaskCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace := by
  intro _ r hf
  change CoinsFresh r
    Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Blobs.n39WitnessTrace
  rw [← n39Events_eq]
  exact coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-39-signal-message-version-low-nibble-mask` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  spec_half_real_spec

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-39-signal-message-version-low-nibble-mask`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 4-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-39-signal-message-version-low-nibble-mask`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1 files2 files3,
        ValidRealCall0Files files0 = true ∧
        ValidRealCall1FilesN39 files1 = true ∧
        ValidRealCall2FilesN39 files2 = true ∧
        cliRunElf elf addrs n39Inp0 = some (n39Out0 files0) ∧
        cliRunElf elf addrs (n39Inp1 files0) = some (n39Out1 files1) ∧
        cliRunElf elf addrs n39Inp2 = some (n39Out2 files2) ∧
        cliRunElf elf addrs (n39Inp3 files2) = some (n39Out3 files3)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, files2, files3, hv0, hv1, hv2, hr0, hr1, hr2, hr3⟩ :=
      hRuns elf addrs hp hr
    exact impl_half_real_of_four_calls_validReal elf addrs files0 files1 files2 files3
      hv0 hv1 hv2 hr0 hr1 hr2 hr3

end Symbolic.BugInjection.Proofs.Natural39SignalMessageVersionLowNibbleMask.Top
