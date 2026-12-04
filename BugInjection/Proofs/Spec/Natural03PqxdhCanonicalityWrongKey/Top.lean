/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug03.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural03PqxdhCanonicalityWrongKey.ImplTraceReal
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof Bridge for `N03PqxdhCanonicalityWrongKeyCli`

`N03PqxdhCanonicalityWrongKeyCli` shares the exact pinned setup (`setup_seed = 23209`,
`withOpk = false`) and 3-call CLI attack trace (`rng_seed = 41`, `+0x80` high-bit `base_key` on
Call 2 `recv`) of `Cheval26SmallSubgroupHighBitCli`. Transports `spec_half_real`, `coinsFresh_real`,
and `CliSetupMatchesRealPinned` satisfiability directly by definitional equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural03PqxdhCanonicalityWrongKey.Top

open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open Symbolic.BugInjection
  (CliSetupMatches cliCompShapeReal cliCompShapeRealSpec
   not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files)
open Symbolic.BugInjection.Proofs.Natural03PqxdhCanonicalityWrongKey.ImplTraceReal
  (n03Inp0 n03Inp1 n03Inp2 n03Out0 n03Out1 n03Out2 impl_half_real_of_three_calls_elf)

theorem setup_eq :
    N03PqxdhCanonicalityWrongKeyCli.setup =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

theorem trace_eq :
    N03PqxdhCanonicalityWrongKeyCli.trace =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace := rfl

theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup)
      N03PqxdhCanonicalityWrongKeyCli.trace := by
  rw [setup_eq, trace_eq]
  exact Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.spec_half_real

theorem coinsFresh_unpinned_n03PqxdhCanonicalityWrongKeyCli :
    ∀ iw r, CliSetupMatches N03PqxdhCanonicalityWrongKeyCli.setup iw r →
      CoinsFresh r N03PqxdhCanonicalityWrongKeyCli.trace := by
  rw [setup_eq, trace_eq]
  exact Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_unpinned_cheval26SmallSubgroupHighBitCli

theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup iw r →
      CoinsFresh r N03PqxdhCanonicalityWrongKeyCli.trace := by
  rw [setup_eq, trace_eq]
  exact Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.coinsFresh_cheval26SmallSubgroupHighBitCli_real

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup iw r := by
  rw [setup_eq]
  exact Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.cliSetupMatchesRealPinned_satisfiable

theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup) elf
        N03PqxdhCanonicalityWrongKeyCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real hi coinsFresh_real

theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1 files2,
        ValidCall0Files files0 = true ∧
        ValidCall1Files files1 = true ∧
        cliRunElf elf addrs n03Inp0 = some (n03Out0 files0) ∧
        cliRunElf elf addrs (n03Inp1 files0) = some (n03Out1 files1) ∧
        cliRunElf elf addrs n03Inp2 = some (n03Out2 files2)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, files2, hv0, hv1, hr0, hr1, hr2⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_three_calls_elf elf addrs files0 files1 files2 hv0 hv1 hr0 hr1 hr2

end Symbolic.BugInjection.Proofs.Natural03PqxdhCanonicalityWrongKey.Top
