/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Satisfiability and Non-Vacuity for Directory-Opaque `keygen` Witnesses

Provides:
1. Kernel-reducible `Decidable` instances for `ValidCliAddress`, `ValidAddressPair`,
   and `KeygenSetupWF` (complementing `instDecidableCoinsFreshKeygen` in `StatementKeygen.lean`);
2. `real_prims_admissible_keygen_witness : RealPrimsAdmissibleKg`, lifting the closed real-primitive
   admissibility witness from `RealPrimsWitness`;
3. `keygen_witness_nonvacuous`, the kernel-checked non-vacuity combinator invoked by generated
   `NonVacuity.lean` modules under `SignalSessionSecureKeygen`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection

open CryptoVerification.SignalSession (Address)
open DY.Libsignal.Composed.Refinement.Cli (ValidAddressPair ValidCliAddress)
open DY.Libsignal.Composed.Refinement.Keygen (
  CliEventKg CoinsFreshKeygen KeygenSetup KeygenSetupWF RealPrimsAdmissibleKg
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness (
  real_prims_admissible_witness
)

instance instDecidableValidCliAddress (a : Address) :
    Decidable (ValidCliAddress a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidableValidAddressPair (a b : Address) :
    Decidable (ValidAddressPair a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidableKeygenSetupWF (ks : KeygenSetup) :
    Decidable (KeygenSetupWF ks) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The closed real ELF primitives (`realCliHooksKg`) satisfy `ExternContractsHoldKeygen` and
`RealPrimsMatchKg` (`RealPrimsAdmissibleKg`). -/
theorem real_prims_admissible_keygen_witness : RealPrimsAdmissibleKg := by
  obtain ⟨interp, hExt, hMatch⟩ := real_prims_admissible_witness
  exact ⟨interp, hExt, hMatch⟩

/-- Kernel-checked non-vacuity combinator for `keygen`-bootstrapped BugInjection witnesses:
combines `KeygenSetupWF`, dual-list `CoinsFreshKeygen`, and `RealPrimsAdmissibleKg`. -/
theorem keygen_witness_nonvacuous
    (ks : KeygenSetup) (evs : List CliEventKg)
    (hwf : KeygenSetupWF ks) (hcf : CoinsFreshKeygen ks evs) :
    KeygenSetupWF ks ∧ CoinsFreshKeygen ks evs ∧ RealPrimsAdmissibleKg :=
  ⟨hwf, hcf, real_prims_admissible_keygen_witness⟩

end Symbolic.BugInjection
