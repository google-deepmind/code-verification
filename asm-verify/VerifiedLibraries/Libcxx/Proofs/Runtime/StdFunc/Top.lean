/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Containers.StdFuncAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Basic
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Swap
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Nested
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StdFunc.Assign

/-!
# Umbrella for Verified LLVM 22 `libc++` `std::function` (`__value_func`) Runtime Templates

Re-exports the 48-byte `__value_func` representation predicates (`Containers.StdFuncAt`), canonical
byte-matched `CodeAtom` templates and `pullPlacement0` transport lemmas (`StdFunc.Atoms`), and
ProofLib V5 machine-code templates for SBO function-pointer clone/destroy/`D0`/call and universal
`destroy_deallocate` (`StdFunc.Basic`), `__value_func::swap` across all storage combinations
(`StdFunc.Swap`), nested-`std::function` `D2`/`D1` & `D0` destructors and `operator()`
(`StdFunc.Nested`), and 96-byte heap nested-`std::function` assignment `operator=`
(`StdFunc.Assign`).
-/
