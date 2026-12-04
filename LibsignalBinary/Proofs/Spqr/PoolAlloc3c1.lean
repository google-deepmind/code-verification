/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a -- proof-setup: allow-public-import

/-!
# Pooled `<PolyDecoder as Decoder>::add_chunk` Cost Constants & Bounds (`Spqr.PoolAlloc3c1`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `deserHeap0_mono` from `Spqr.PoolAlloc3a` and defines pooled
`<PolyDecoder as Decoder>::add_chunk` cost constants (`polyAddChunkPoolPhys = 8520448 ≤ 9000000`,
`polyAddChunkPoolSlots = 33 ≤ 64`, `polyAddChunkPoolSN = 5168`) and tight per-bucket bounds.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3c1

export LibsignalBinary.Proofs.Spqr.PoolAlloc3a (deserHeap0_mono)

open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  tightPoolPhys tightPoolSlots6400 tightPoolPhys_le_of_le524288 tightPoolSlots6400_le_12928
)

/-- Per-bucket tight physical-byte cap (`tightPoolPhys 524288 = 532528`) for `add_chunk`. -/
@[expose] def polyAddChunkBucketPhys : Nat := 532528

/-- Per-bucket tight `1/6400`-slot cap (`12928`) for `add_chunk`. -/
@[expose] def polyAddChunkBucketSlots6400 : Nat := 12928

/-- Total pooled physical-byte budget (`16 * 532528 = 8520448`) for `<PolyDecoder as Decoder>::add_chunk`. -/
@[expose] def polyAddChunkPoolPhys : Nat := 8520448

/-- Total pooled VMA-slot budget (`33` slots; `6400 * 33 = 211200 ≥ 16 * 12928 = 206848`) for `add_chunk`. -/
@[expose] def polyAddChunkPoolSlots : Nat := 33

/-- Stack requirement (`5168` B) of pooled `<PolyDecoder as Decoder>::add_chunk`. -/
@[expose] def polyAddChunkPoolSN : Nat := 0x60 + (112 + 4960)

theorem polyAddChunkPoolPhys_le : polyAddChunkPoolPhys ≤ 9000000 := by decide

theorem polyAddChunkPoolSlots_le : polyAddChunkPoolSlots ≤ 64 := by decide

theorem fresh_pt_tight_cost_le :
    (4 * 4 : Nat) ≤ 2 ^ 30 ∧
      tightPoolPhys 16 ≤ polyAddChunkBucketPhys ∧
      tightPoolSlots6400 16 ≤ polyAddChunkBucketSlots6400 := by
  decide

theorem grow_pt_tight_cost_le {cap : Nat} (hcap : cap ≤ 65536) :
    let newReq := 4 * rawVecGrowOneCap cap
    newReq ≤ 2 ^ 30 ∧
      tightPoolPhys newReq ≤ polyAddChunkBucketPhys ∧
      tightPoolSlots6400 newReq ≤ polyAddChunkBucketSlots6400 := by
  have hle524 : 4 * rawVecGrowOneCap cap ≤ 524288 := by
    unfold rawVecGrowOneCap; simp only [Nat.max_def]; split <;> omega
  exact ⟨by omega, tightPoolPhys_le_of_le524288 hle524, tightPoolSlots6400_le_12928 _⟩

end LibsignalBinary.Proofs.Spqr.PoolAlloc3c1
