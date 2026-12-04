/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Trusted RAM time budget formula (`PqHeadlineTightRam`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineTightRam

/-- The v435 trusted RAM time budget (`ramTimeK = 2 ^ 16`, `ramQueryIOK = ramTime0 = 1024`). -/
@[expose] def ramTime16 (c q n : Nat) : Nat :=
  2 ^ 16 * c + 1024 * ((q + 1) * (n + 1)) + 1024

end Computational.Proofs.WordRAM.Compile.PqHeadlineTightRam
