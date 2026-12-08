/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Proofs.Crypto.Spec
public import GeneratedLean.LibsignalCliBinPlacement -- proof-setup: allow-public-import

/-!
# Concrete `cliElfBytes` `.symtab` + `.strtab` Certificate (`LibsignalBinary.Proofs.CliElfSymtab`)

Discharges `fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true` via
`exact_refl_true` in an isolated `CliElfLib` leaf module (`~8.5 GiB` peak RSS, `< 45s`, parallel
with `CliElfCarve`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.CliElfSymtab

open CryptoVerification.SignalSession (cliElfBytes)
open LibsignalBinary.Generated (libsignalCliBinPl)
open LibsignalBinary.Proofs.Crypto.Spec (fastCheckSampleNttSymtab)

set_option maxRecDepth 2000000 in
/-- Kernel-verified `.symtab` + `.strtab` witness for the 5 `SampleNTT` entry points in
`cliElfBytes` (`0-sorry`). -/
theorem libsignalCliBin_symtab_ok :
    fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 libsignalCliBinPl = true := by
  exact_refl_true

end LibsignalBinary.Proofs.CliElfSymtab
