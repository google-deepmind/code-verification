/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-20-skipped-message-key-find-without-remove`

Proves `cliSetupMatchesRealPinned_satisfiable`, `coinsFresh_real`, `spec_half_real`,
`not_signalSessionSecureReal_of_implHalf`, and `not_signalSessionSecureReal_of_runs` for
`N20SkippedMessageKeyFindWithoutRemoveCli` (`setup_seed = 23209`, `rng_seed = 43`, skipped
message-key lookup cloning `key_pb` without removing `(0, seed_0)` from `receiver_chains[0]`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace (FileList)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
  (not_collisionAfterExplainedPrefix_trace_real)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
  (impl_half_real_of_six_calls_elf n20Inp0 n20Inp1 n20Inp2 n20Inp3 n20Inp4 n20Inp5
   n20Out0 n20Out1 n20Out2 n20Out3 n20Out4 n20Out5 n20ValidStepFiles)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
  (not_explains_trace_real)

/-- Satisfiability of `CliSetupMatchesRealPinned setup` (`setup_seed = 23209`). -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.cliSetupMatchesRealPinned_satisfiable

/-- Coin freshness for `N20SkippedMessageKeyFindWithoutRemoveCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs.coinsFresh_real

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-20-skipped-message-key-find-without-remove` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  intro iw r hf
  refine ⟨hf.1.1.1, ?_⟩
  intro S hSpqr hOr
  rcases hOr with ⟨g, ss, vis, hExp⟩ | hCol
  · exact not_explains_trace_real hf S g ss vis hExp
  · exact not_collisionAfterExplainedPrefix_trace_real hf S hSpqr hCol

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-20-skipped-message-key-find-without-remove`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 6-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-20-skipped-message-key-find-without-remove`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ f0 f1 f2 f3 f4 f5 : FileList,
        n20ValidStepFiles f0 f1 f2 f3 f4 f5 = true ∧
        cliRunElf elf addrs n20Inp0 = some (n20Out0 f0) ∧
        cliRunElf elf addrs (n20Inp1 f0) = some (n20Out1 f1) ∧
        cliRunElf elf addrs (n20Inp2 f1) = some (n20Out2 f2) ∧
        cliRunElf elf addrs n20Inp3 = some (n20Out3 f3) ∧
        cliRunElf elf addrs (n20Inp4 f3) = some (n20Out4 f4) ∧
        cliRunElf elf addrs (n20Inp5 f4) = some (n20Out5 f5)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨f0, f1, f2, f3, f4, f5, hv, hr0, hr1, hr2, hr3, hr4, hr5⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_six_calls_elf elf addrs f0 f1 f2 f3 f4 f5 hv
      hr0 hr1 hr2 hr3 hr4 hr5

end Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Top
