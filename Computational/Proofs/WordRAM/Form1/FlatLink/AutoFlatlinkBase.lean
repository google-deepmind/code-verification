/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.Support

/-!
# Shared Base Helpers for `Form1.FlatLink` (`AutoFlatlinkBase`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides foundational support/congruence utilities shared across the `FlatLink` modules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase

open OracleComp OracleSpec

/-- Support-restricted `bind` congruence for `OracleComp` (exact `=`, since every branch of a
`queryBind` is in `support`). -/
theorem oracleComp_bind_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) (f₁ f₂ : α → OracleComp spec β)
    (h : ∀ x ∈ support oa, f₁ x = f₂ x) :
    (oa >>= f₁) = (oa >>= f₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact h a (by simp)
  | query_bind q mx ih =>
      rw [bind_assoc, bind_assoc]
      refine bind_congr fun u => ih u fun x hx => h x ?_
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, hx⟩

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
