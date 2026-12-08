/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.BinaryHarnessNative.WireRouting
public import Computational.Specifications.Game.BinaryHarnessNative.Driver
public import Computational.Specifications.Game.BinaryHarnessNative.Budgets

/-!
# Core Definitions of the Composed CLI Game (DSL-Free Barrel)

**Checked by Lean.** Re-export barrel for the three DSL-free submodules under
`Computational/Specifications/Game/BinaryHarnessNative/`:
1. `WireRouting`: tag-3 `PreKeySignalMessage` wire parser, random tapes, and injection filter;
2. `Driver`: composed oracle signatures, driver state, and `KeyInd` handler;
3. `Budgets`: adapter interfaces, query-bound predicates, and closed-form cost budgets.

See `Computational/docs/TRUSTED_BASE.md`.
-/
