/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Cli.Spec
import GeneratedLean.LibsignalCliBinPlacement
import LibsignalBinary.Proofs.CliElfCarve
import LibsignalBinary.Proofs.CliElfSymtab
import LibsignalBinary.Proofs.ExecveLink

/-!
# Concrete `cliElfBytes` Headline Instantiation (`LibsignalBinary.Proofs.CliElfProof`)

Combines the parallel `CliElfCarve` and `CliElfSymtab` certificates with layout-generic `ExecveLink`
to derive `cliElf_extended_correct_proof` (`CliExtendedBinaryCorrect cliElfBytes`) and
`libsignal_cli_pq_binary_correct_proof` (`CliPqxdhBinaryCorrect cliElfBytes`) with `0 sorry`.

Owned exclusively by `lean_lib CliElfLib` (never imported by `LibsignalBinary.lean`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.CliElfProof

open Arm64
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect cliElfBytes)
open LibsignalBinary.Generated (
  libsignalCliBinPl libsignalCliBinPhdrBytes libsignalCliBinPtTlsInitBytes
)
open LibsignalBinary.Proofs.Cli.Spec (CliExtendedBinaryCorrect)
open LibsignalBinary.Proofs.CliElfCarve (
  cliBinPl libsignalCliBinLoadedCtx libsignalCliBinWritableInit libsignalCliBinFullPlacement
  libsignalCliBin_parse_ok libsignalCliBin_carve_static libsignalCliBinTlsLayout
  libsignalCliBin_loaded_ok libsignalCliBin_writable_ok
)
open LibsignalBinary.Proofs.CliElfSymtab (libsignalCliBin_symtab_ok)
open LibsignalBinary.Proofs.Crypto.Spec (fastCheckSampleNttSymtab)
open LibsignalBinary.Proofs.ExecveLink (
  libsignalCli_extendedBinaryCorrect_of_carve libsignalCli_pqxdhBinaryCorrect_of_carve
)

private theorem fastCheckSampleNttSymtab_congr (elfBytes : List (BitVec 8))
    (fileSize symStart : Nat) (pl1 pl2 : AtomSep.ObjLink.LinkPlacement)
    (hsym : pl1.symAddr = pl2.symAddr) :
    fastCheckSampleNttSymtab elfBytes fileSize symStart pl1 =
      fastCheckSampleNttSymtab elfBytes fileSize symStart pl2 := by
  unfold fastCheckSampleNttSymtab
  simp only [hsym]

private theorem cliBin_symtab_ok :
    fastCheckSampleNttSymtab cliElfBytes 1523448 0x124590 cliBinPl = true :=
  (fastCheckSampleNttSymtab_congr cliElfBytes 1523448 0x124590 cliBinPl libsignalCliBinPl rfl).trans
    libsignalCliBin_symtab_ok

/-- Concrete extended functional correctness and progress of `cliElfBytes` (`0-sorry` wrapper over
`ExecveLink`, consumed by `Symbolic`'s `RefinementElf`). -/
theorem cliElf_extended_correct_proof :
    CliExtendedBinaryCorrect cliElfBytes :=
  libsignalCli_extendedBinaryCorrect_of_carve
    cliElfBytes
    cliBinPl
    0x200040#64
    0x241ad0#64
    0x342138#64
    9
    5
    1523448
    0x124590
    libsignalCliBinPhdrBytes
    libsignalCliBinPtTlsInitBytes
    libsignalCliBinLoadedCtx
    libsignalCliBinWritableInit
    libsignalCliBinFullPlacement
    libsignalCliBin_parse_ok
    (fun hp hl => libsignalCliBin_carve_static hp hl)
    libsignalCliBinTlsLayout
    libsignalCliBin_loaded_ok
    libsignalCliBin_writable_ok
    cliBin_symtab_ok

/-- Whole-process PQXDH + SPQR binary correctness of `cliElfBytes` (`0-sorry` wrapper over
`ExecveLink`). -/
theorem libsignal_cli_pq_binary_correct_proof :
    CliPqxdhBinaryCorrect cliElfBytes :=
  libsignalCli_pqxdhBinaryCorrect_of_carve
    cliElfBytes
    cliBinPl
    0x200040#64
    0x241ad0#64
    0x342138#64
    9
    5
    1523448
    0x124590
    libsignalCliBinPhdrBytes
    libsignalCliBinPtTlsInitBytes
    libsignalCliBinLoadedCtx
    libsignalCliBinWritableInit
    libsignalCliBinFullPlacement
    libsignalCliBin_parse_ok
    (fun hp hl => libsignalCliBin_carve_static hp hl)
    libsignalCliBinTlsLayout
    libsignalCliBin_loaded_ok
    libsignalCliBin_writable_ok
    cliBin_symtab_ok

end LibsignalBinary.Proofs.CliElfProof
