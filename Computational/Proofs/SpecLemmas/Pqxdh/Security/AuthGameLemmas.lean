/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.Auth.Game

/-!
# Lemmas for PQXDH Authentication Game (`AuthGameLemmas`)

**Checked by Lean.** Companion lemma moved out of
`Computational/Specifications/Pqxdh/Security/Auth/Game.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.Pqxdh.Security.AuthGameLemmas

open SignalPqxdh (AuthAdversary Primitives Setup pqxdhAuthExpCore pqxdhAuthExpCoreWith
  pqxdhAuthImpl)

/-- `pqxdhAuthExpCore` equals `pqxdhAuthExpCoreWith` instantiated at `pqxdhAuthImpl`. -/
theorem pqxdhAuthExpCore_eq_with (useRo checkAuth : Bool) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) :
    pqxdhAuthExpCore useRo checkAuth S P A =
      pqxdhAuthExpCoreWith useRo checkAuth S P (pqxdhAuthImpl useRo checkAuth S P) A :=
  rfl

end Computational.Proofs.SpecLemmas.Pqxdh.Security.AuthGameLemmas
