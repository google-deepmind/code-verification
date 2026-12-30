/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Dsl.Core
public import ProofLib.Arm64.Concurrent.Dsl.Macro
public import ProofLib.Arm64.Concurrent.Dsl.Tactics

/-!
# Concurrent AArch64 Specification DSL (`ProofLib.Arm64.Concurrent.Dsl`)

Public umbrella module re-exporting the zero-TCB Iris-ARM64 concurrent specification DSL:
- [`Core.lean`](Dsl/Core.lean): `ExclMonMode`, `CalleeMode`, `TraceMode`, `StackMode`, `MtSemType`,
  `MtFnSpec`, `mtFnPre`, `mtFnCont`, `MtFnTriple`, `MtFnTripleWith`, and first-class persistent
  `FnSpecAtMt` with exact bi-directional equivalences and `wpStop`/`twpStop` bridges.
- [`Macro.lean`](Dsl/Macro.lean): `mt_c_spec` / `mt_rust_spec` commands and inline `mt_fn_spec%`
  term macro mirroring `Specs.Dsl` (`c_spec` / `rust_spec`) over `MtWpUnified.wpModeStop`.
- [`Tactics.lean`](Dsl/Tactics.lean): `MT-IPM` integration tactics `mt_spec_unfold`,
  `mt_spec_start`, `mt_call`, and `mt_spec_ret`.
-/
