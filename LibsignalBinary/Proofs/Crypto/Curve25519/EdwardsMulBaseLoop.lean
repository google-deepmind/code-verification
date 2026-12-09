/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Call-Site Offsets for `EdwardsBasepointTable::mul_base` (`EdwardsMulBaseLoop`)

Retains `mulBaseCallOffsets`, re-exported by `EdwardsMul` and imported by `EdwardsMulBase`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop

/-- Call-site byte offsets in `EdwardsBasepointTable::mul_base`. -/
@[expose] def mulBaseCallOffsets : List Nat :=
  [0x38, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4, 0x104, 0x14c, 0x1bc, 0x1cc, 0x1dc, 0x1ec, 0x1fc, 0x20c]

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop
