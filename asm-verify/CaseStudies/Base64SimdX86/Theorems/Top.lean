/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec
import CaseStudies.Base64SimdX86.Proofs.Link

/-!
# End-to-End Theorems: `CaseStudies.Base64SimdX86` (`Role::Theorems`)

Trusted end-to-end theorem layer discharging [`Base64SimdX86Stmt`](../Spec/Top.lean) for
`CaseStudies/Base64SimdX86/Implementation/libbase64_x86_64.elf` with zero `sorry` and strictly
standard Lean axioms (`[Classical.choice, Quot.sound, propext]`).
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86

/-- Closed end-to-end verification theorem for `Implementation/libbase64_x86_64.elf`:
    `base64_encode` and `base64_decode` (`flags = 0`, runtime `CPUID`/`XGETBV` dispatch across
    AVX2, SSSE3, and scalar fallback) satisfy their System V AMD64 library API contracts over
    all `CpuProfile.Valid` x86-64 CPUs, starting from the ELF's zero-initialized `.bss`. -/
public theorem base64_simd_x86_verified : Base64SimdX86Stmt :=
  Proofs.Link.base64_simd_x86_verified_proof

end CaseStudies.Base64SimdX86
