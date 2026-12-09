/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantPlacement
public import LibsignalBinary.Proofs.Crypto.Spec

/-!
# Concrete `Synthetic/Bug05` Mutant ELF `.symtab` + `.strtab` Certificate (`VerifyMacSkipSymtab`)

Discharges `fastCheckSampleNttSymtab mutantCliElfBytes mutantCliBinFileSize mutantCliBinSymStart
mutantCliBinPl = true` via `exact_refl_true` in an isolated leaf module so `.symtab` reduction
does not share peak RSS with `elab_static_carve` in `VerifyMacSkipCarve`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSymtab

open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinFileSize mutantCliBinSymStart
)
open LibsignalBinary.Proofs.Crypto.Spec (fastCheckSampleNttSymtab)

set_option maxRecDepth 2000000 in
/-- Kernel-verified `.symtab` + `.strtab` witness for the 6 `SampleNTT` entry points in
`mutantCliElfBytes` (`0-sorry`). -/
theorem mutantCliBin_symtab_ok :
    fastCheckSampleNttSymtab mutantCliElfBytes mutantCliBinFileSize
      mutantCliBinSymStart mutantCliBinPl = true := by
  exact_refl_true

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSymtab
