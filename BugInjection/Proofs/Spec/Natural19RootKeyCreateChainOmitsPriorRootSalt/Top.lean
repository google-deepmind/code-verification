/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug19.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural19RootKeyCreateChainOmitsPriorRootSalt.ImplTraceReal
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-19-root-key-create-chain-omits-prior-root-salt`

Proves `spec_half_real`, `coinsFresh_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for `N19RootKeyCreateChainOmitsPriorRootSaltCli`
(`setup_seed = 23209`, `rng_seed = 41`, omitting `self.key` as HKDF salt in `RootKey::create_chain`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural19RootKeyCreateChainOmitsPriorRootSalt.Top

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N19RootKeyCreateChainOmitsPriorRootSaltCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (candMatchesInnerMsg hbSetup spec_half_real_init_send_23209)
open Symbolic.BugInjection.Proofs.Natural19RootKeyCreateChainOmitsPriorRootSalt.ImplTraceReal
  (fits_eq_hb impl_half_real_of_two_calls_validReal n19C1Out n19Ev0_eq_evInit n19Ev1_cmd
   n19Ev1_exit n19Ev1_input n19Ev1_party n19Inp0 n19Inp1 n19Out0 n19Out1 trace_eq_two)

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r := by
  rw [fits_eq_hb]
  exact Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    hbSetup (by decide +kernel)

/-- Coin freshness for `N19RootKeyCreateChainOmitsPriorRootSaltCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

private theorem n19C1Out_head_ne_whisper : n19C1Out.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n19C1Out_lt_2pow63 : n19C1Out.length < 2 ^ 63 := by
  decide +kernel

private theorem n19C1Out_parse_isSome : (parsePreKeyWire n19C1Out).isSome = true := by
  decide +kernel

private theorem n19_candMatches_alice_false :
    candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire n19C1Out).map (·.message)).getD []) = false := by
  decide +kernel

private theorem n19_candMatches_bob_false :
    candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire n19C1Out).map (·.message)).getD []) = false := by
  decide +kernel

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-19-root-key-create-chain-omits-prior-root-salt` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  rw [fits_eq_hb]
  exact spec_half_real_init_send_23209 rfl trace_eq_two n19Ev0_eq_evInit
    n19Ev1_party n19Ev1_cmd n19Ev1_input n19Ev1_exit
    n19C1Out_head_ne_whisper n19C1Out_lt_2pow63 n19C1Out_parse_isSome
    n19_candMatches_alice_false n19_candMatches_bob_false

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-19-root-key-create-chain-omits-prior-root-salt`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 2-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-19-root-key-create-chain-omits-prior-root-salt`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n19Inp0 = some (n19Out0 files0) ∧
        cliRunElf elf addrs (n19Inp1 files0) = some (n19Out1 files1)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_two_calls_validReal elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Natural19RootKeyCreateChainOmitsPriorRootSalt.Top
