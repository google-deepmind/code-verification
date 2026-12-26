/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.StdioExit.Defs
public import VerifiedLibraries.Musl.Proofs.StdioExit.ZigAtoms
public import VerifiedLibraries.Musl.Proofs.StdioExit.ZigStdioExit
public import VerifiedLibraries.Musl.Proofs.StdioExit.ZigAtexit
public import VerifiedLibraries.Musl.Proofs.StdioExit.GccAtoms
public import VerifiedLibraries.Musl.Proofs.StdioExit.GccAtexit
public import VerifiedLibraries.Musl.Proofs.StdioExit.GccStdioExit

/-!
# Musl Stdio-Exit, `atexit`, & `__do_fini` Templates (`VerifiedLibraries.Musl.Proofs.StdioExit.Top`)

Public umbrella re-exporting layout-generic ProofLib V5 contracts and proofs for both Zig 0.17.1
and GCC musl 1.2.5 process-teardown templates (`__ofl_lock`, `close_file`, `__stdio_exit` /
`__stdio_exit_needed`, `call`, `atexit`, `__cxa_atexit`, `__funcs_on_exit`, `exit`, and
`__do_fini`).
-/
