/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElfRun

/-!
# Lemmas for Whole-Process ELF Runner `SampleNTT` Excuses (`CliElfRunLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`LibsignalBinary/Specifications/SignalSession/CliElfRun.lean` so the trusted specification module
contains definitions only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas

open Arm64 (State)
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliReachesSampleNttStuck CliReachesSampleNttStuckKeygen
  Inputs MlKemSampleNttStuckAt MlKemSampleNttStuckAtKeygen)

/-- Any 5-target `MlKemSampleNttStuckAt` witness lifts to the 6-target `MlKemSampleNttStuckAtKeygen`. -/
theorem mlKemSampleNttStuckAt_imp_keygen {elf : ElfImage} {u : State}
    (h : MlKemSampleNttStuckAt elf u) : MlKemSampleNttStuckAtKeygen elf u :=
  Or.inl h

/-- Any 5-target `CliReachesSampleNttStuck` witness lifts to the 6-target `CliReachesSampleNttStuckKeygen`. -/
theorem cliReachesSampleNttStuck_imp_keygen {elf : ElfImage} {i : Inputs}
    (h : CliReachesSampleNttStuck elf i) : CliReachesSampleNttStuckKeygen elf i := by
  rcases h with ⟨cpu, hval, hauxv, s0, u, hload, hsteps, hrun, hstuck⟩
  exact ⟨cpu, hval, hauxv, s0, u, hload, hsteps, hrun, Or.inl hstuck⟩

end Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
