/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure.Bytes

/-!
# ISA-Agnostic Buffer Constants & `listMove` (`CaseStudies.Ryu.Proofs.Shared.ListMove`)

Shared buffer-size constants (`ryuBufferBytes`, `ryuMaxF64Len`, `ryuMaxF32Len`) and overlapping
byte-move helper (`listMove`, `listMove_length`) with zero ISA dependencies.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-- Size in bytes of `ryu::Buffer` (`[MaybeUninit<u8>; 24]`). -/
abbrev ryuBufferBytes : Nat := 24

/-- Maximum formatted byte length of `ryu::Buffer::format::<f64>`. -/
abbrev ryuMaxF64Len : Nat := 24

/-- Maximum formatted byte length of `ryu::Buffer::format::<f32>`. -/
abbrev ryuMaxF32Len : Nat := 16

/-- Overlapping byte move within a single buffer `bs`: copies `len` bytes from `srcOff` to
    `dstOff` (preserving the pre-move source slice even when ranges overlap). -/
@[expose] def listMove (bs : List (BitVec 8)) (dstOff srcOff len : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bs dstOff (AtomSep.Pure.readSlice bs srcOff len)

theorem listMove_length {bs : List (BitVec 8)} {dstOff srcOff len : Nat}
    (hdst : dstOff + len ≤ bs.length) (hsrc : srcOff + len ≤ bs.length) :
    (listMove bs dstOff srcOff len).length = bs.length := by
  unfold listMove
  rw [AtomSep.Pure.writeSlice_length]
  rw [AtomSep.Pure.readSlice_length hsrc]
  exact hdst

end CaseStudies.Ryu
