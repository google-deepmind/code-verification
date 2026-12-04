/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug02.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural02PqxdhMissingDiscontinuityPrefix.ImplTraceReal
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-02-pqxdh-missing-discontinuity-prefix`

Proves `spec_half_real`, `coinsFresh_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for `N02PqxdhMissingDiscontinuityPrefixCli` (`setup_seed = 23209`,
`rng_seed = 41`, missing 32-byte `0xFF` discontinuity prefix in `pqxdh_initiate`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural02PqxdhMissingDiscontinuityPrefix.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N02PqxdhMissingDiscontinuityPrefixCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (candMatchesInnerMsg hbSetup spec_half_real_init_send_23209)
open Symbolic.BugInjection.Proofs.Natural02PqxdhMissingDiscontinuityPrefix.ImplTraceReal
  (fits_eq_hb impl_half_real_of_two_calls_validReal n02C1Out n02Ev0_eq_evInit n02Ev1_cmd
   n02Ev1_exit n02Ev1_input n02Ev1_party n02Inp0 n02Inp1 n02Out0 n02Out1 trace_eq_two)

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- Coin freshness for `N02PqxdhMissingDiscontinuityPrefixCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

private theorem n02C1Out_head_ne_whisper : n02C1Out.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n02C1Out_lt_2pow63 : n02C1Out.length < 2 ^ 63 := by
  decide +kernel

private theorem n02C1Out_parse_isSome : (parsePreKeyWire n02C1Out).isSome = true := by
  decide +kernel

private theorem n02_candMatches_alice_false :
    candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire n02C1Out).map (·.message)).getD []) = false := by
  decide +kernel

private theorem n02_candMatches_bob_false :
    candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire n02C1Out).map (·.message)).getD []) = false := by
  decide +kernel

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-02-pqxdh-missing-discontinuity-prefix` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  rw [fits_eq_hb]
  exact spec_half_real_init_send_23209 rfl trace_eq_two n02Ev0_eq_evInit
    n02Ev1_party n02Ev1_cmd n02Ev1_input n02Ev1_exit
    n02C1Out_head_ne_whisper n02C1Out_lt_2pow63 n02C1Out_parse_isSome
    n02_candMatches_alice_false n02_candMatches_bob_false

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-02-pqxdh-missing-discontinuity-prefix`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 2-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-02-pqxdh-missing-discontinuity-prefix`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n02Inp0 = some (n02Out0 files0) ∧
        cliRunElf elf addrs (n02Inp1 files0) = some (n02Out1 files1)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_two_calls_validReal elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Natural02PqxdhMissingDiscontinuityPrefix.Top
