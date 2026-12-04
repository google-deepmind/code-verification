/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a -- proof-setup: allow-public-import

/-!
# Pooled `encode_bytes` Cost Model & Bounds (`Spqr.PoolAlloc3b1`)

Part of [LibsignalBinary](../../../README.md).

Defines `polyEncodeBytesPoolPhys`, `polyEncodeBytesPoolSlots`, and `polyEncodeBytesPoolSN` and
proves their `msgLen ≤ 4096` bounds (`≤ 500,000` B, `≤ 64` slots). The machine proof itself is
shared with `Spqr.PolyEncodeBytes` via `Common.AllocIfaceDefs.AllocIface`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3b1

open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  tightPoolPhys tightPoolSlots6400 tightPoolPhys_mono_slotted tightPoolSlots6400_le_12928
)

/-- Pooled physical-byte requirement for `<PolyEncoder as Encoder>::encode_bytes`. -/
@[expose] def polyEncodeBytesPoolPhys (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then
    16 * tightPoolPhys msgLen
  else 0

/-- Pooled VMA-slot requirement for `<PolyEncoder as Encoder>::encode_bytes`. -/
@[expose] def polyEncodeBytesPoolSlots (msgLen : Nat) : Nat :=
  if msgLen % 2 = 0 ∧ 0 < msgLen ∧ msgLen ≤ 0x100000 then
    (16 * tightPoolSlots6400 msgLen + 6399) / 6400
  else 0

/-- Stack requirement (`0x230 + 4880 = 5440` B) for pooled `encode_bytes`. -/
@[expose] def polyEncodeBytesPoolSN : Nat := 0x230 + 4880

theorem polyEncodeBytesPoolPhys_le {msgLen : Nat} (h : msgLen ≤ 4096) :
    polyEncodeBytesPoolPhys msgLen ≤ 500000 := by
  unfold polyEncodeBytesPoolPhys
  split
  · have hm := tightPoolPhys_mono_slotted h (by decide : 4096 < MMAP_THRESHOLD)
    have h4096 : tightPoolPhys 4096 = 12352 := by decide
    omega
  · omega

theorem polyEncodeBytesPoolSlots_le (msgLen : Nat) :
    polyEncodeBytesPoolSlots msgLen ≤ 64 := by
  unfold polyEncodeBytesPoolSlots
  split
  · have hs := tightPoolSlots6400_le_12928 msgLen
    omega
  · omega

end LibsignalBinary.Proofs.Spqr.PoolAlloc3b1
