/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain4 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` `main` Public Umbrella Contracts (`Cli.MainExec`)

Re-exports the top-level `AbiSpec` and `AbiCallOk` contracts for `libsignal-cli` `main`
(`cliMainSpec`, `cliMainMalformedSpec`, `cli_exec_main_ok`, `cli_exec_main_malformed_ok`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExec

export LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes pubDirBytes CommitEntryValid commitDirChanges CommitDirValid)
export LibsignalBinary.Proofs.Cli.MainExecDefs (totalStoresEntries commitStoresEntries CommitStoresValid MainCalleeDeps)
export LibsignalBinary.Proofs.Cli.MainExecDefs (COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS COMMIT_PHYS COMMIT_SLOTS mainStackNeed)
export LibsignalBinary.Proofs.Cli.MainExecDefs (MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS mainValidPhys mainValidSlots)
export LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
export LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
export LibsignalBinary.Proofs.Cli.MainExecMain2a (MAX_SEND_PLAINTEXT)
export LibsignalBinary.Proofs.Cli.MainExecMain3 (validEffInput validWithinStdinCap validIsSend)
export LibsignalBinary.Proofs.Cli.MainExecMain4 (cliMainSym BoundedRunDom mainCalleeDeps_mono_ctx cliMainPost cliMainSpec)
export LibsignalBinary.Proofs.Cli.MainExecMain4 (cliMainSpec_frameX16 cliMainSpec_frameX30 cliMainMalformedSpec)
export LibsignalBinary.Proofs.Cli.MainExecMain4 (cliMainMalformedSpec_frameX16 cliMainMalformedSpec_frameX30)
export LibsignalBinary.Proofs.Cli.MainExecMain4 (cli_exec_main_atom_ok cli_exec_main_ok cli_exec_main_malformed_ok)

end LibsignalBinary.Proofs.Cli.MainExec
