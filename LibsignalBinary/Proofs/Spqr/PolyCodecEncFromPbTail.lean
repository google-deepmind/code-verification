/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` Stack-Need Definition (`PolyCodecEncFromPbTail`)

Defines `polyEncoderFromPbStackNeed` for `LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPb` and
downstream pool-allocator callers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail

@[expose] def polyEncoderFromPbStackNeed (allocSN deallocSN : Nat) : Nat :=
  0x400 + Nat.max allocSN (32 + deallocSN)

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbTail
