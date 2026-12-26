/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DTable

/-!
# `negFacts` on `me2 ∈ [539, 1077)` (`CaseStudies.Ryu.Proofs.D2DTableNegB`)

- **Role**: `Role::Proof` (untrusted). One kernel-evaluated shard of the per-exponent `d2d` facts.
- **Key exports**: `d2DTableNegB_ok : checkRange negFacts 539 538 = true`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

private theorem checkRange_add (f : Nat → Bool) (lo n1 n2 : Nat)
    (h1 : checkRange f lo n1 = true) (h2 : checkRange f (lo + n1) n2 = true) :
    checkRange f lo (n1 + n2) = true := by
  induction n1 generalizing lo with
  | zero => simpa using h2
  | succ n1 ih =>
    have heq : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [heq, checkRange, withNat_eq]
    simp only [checkRange, withNat_eq, Bool.and_eq_true] at h1
    rw [h1.1, Bool.true_and]
    exact ih (lo + 1) h1.2 (by rwa [show lo + 1 + n1 = lo + (n1 + 1) by omega])

private theorem d2DTableNegB_ok_1 : checkRange negFacts 539 135 = true := by decide +kernel
private theorem d2DTableNegB_ok_2 : checkRange negFacts 674 135 = true := by decide +kernel
private theorem d2DTableNegB_ok_3 : checkRange negFacts 809 135 = true := by decide +kernel
private theorem d2DTableNegB_ok_4 : checkRange negFacts 944 133 = true := by decide +kernel

theorem d2DTableNegB_ok : checkRange negFacts 539 538 = true :=
  checkRange_add negFacts 539 270 268
    (checkRange_add negFacts 539 135 135 d2DTableNegB_ok_1 d2DTableNegB_ok_2)
    (checkRange_add negFacts 809 135 133 d2DTableNegB_ok_3 d2DTableNegB_ok_4)

end CaseStudies.Ryu
