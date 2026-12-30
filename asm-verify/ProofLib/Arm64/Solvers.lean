/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Solvers
public meta import ProofLib.Core.Solvers

/-!
# Deterministic Pure Solvers Umbrella (`ProofLib.Arm64.Solvers`)

- **Status**: **Deprecated compatibility barrel** — prefer importing `ProofLib.Core.Solvers`
  directly to avoid an unnecessary dependency on `prooflib-arm64`.
- **Layer / Role**: Untrusted deterministic solver umbrella (`ProofLib:Proof`, zero extra axioms,
  zero Mathlib/ISA/SepProp imports).
- **Purpose**: Re-exports `ProofLib.Core.Solvers` (both runtime and `meta` phases) inside the
  `prooflib-arm64` package for backwards compatibility with downstream `ProofLib.Arm64.Solvers`
  importers.
-/
