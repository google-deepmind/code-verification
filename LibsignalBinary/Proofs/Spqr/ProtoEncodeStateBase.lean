/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Budgets & Pure State Facts (`ProtoEncodeStateBase`)

Public allocator/stack budget definitions (`pqRatchetEncodePhysNeed`, `pqRatchetEncodeSlotsNeed`,
`pqRatchetEncodeStackNeed`) and pure `encodeState` helpers shared with `Spqr/BundleSpec`,
`Spqr/PoolAlloc5*`, `Cli/LinkExtSpqrPool*`, and the VDec proofs of `PqRatchetState::encode_to_vec`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase

open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalSpqrV1 (
  VersionNegotiationPB ChainPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeMessage encodeOptMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  reserveStepPhys mallocPhysCost_le_reserveStepPhys mallocSlotsCost_le_32
  encodeMessage_length
)

/-- Exact physical heap cost of `PqRatchetState::encode_to_vec(st)` (`0` when empty). -/
@[expose] def pqRatchetEncodePhysNeed (st : PqRatchetState) : Nat :=
  if (encodeState st).length = 0 then 0 else mallocPhysCost (encodeState st).length

/-- Exact VMA-slot cost of `PqRatchetState::encode_to_vec(st)` (`0` when empty). -/
@[expose] def pqRatchetEncodeSlotsNeed (st : PqRatchetState) : Nat :=
  if (encodeState st).length = 0 then 0 else mallocSlotsCost (encodeState st).length

/-- Stack budget of `PqRatchetState::encode_to_vec` (`144` B own frame + max(`176`, `allocStackNeed`)). -/
@[expose] def pqRatchetEncodeStackNeed (allocStackNeed : Nat) : Nat :=
  144 + Nat.max 176 allocStackNeed

theorem pqRatchetEncodePhysNeed_le_reserveStepPhys (st : PqRatchetState) :
    pqRatchetEncodePhysNeed st ≤ reserveStepPhys (encodeState st).length := by
  unfold pqRatchetEncodePhysNeed; split <;> [omega; exact mallocPhysCost_le_reserveStepPhys (Nat.le_refl _)]

theorem pqRatchetEncodeSlotsNeed_le_32 (st : PqRatchetState) :
    pqRatchetEncodeSlotsNeed st ≤ 32 := by
  unfold pqRatchetEncodeSlotsNeed; split <;> [omega; exact mallocSlotsCost_le_32 _]

theorem req_le_max_of_phys_avail {req physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost
    by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost; omega

theorem encodeMessage_len_ge_two {M : Type} (encodeRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    2 ≤ (encodeMessage encodeRaw tag m).length := by
  rw [encodeMessage_length encodeRaw tag m htag]
  have hb := varintLen_bounds (BitVec.ofNat 64 (encodeRaw m).length)
  omega

theorem encodeState_eq (st : PqRatchetState) :
    encodeState st =
      encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
      encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
      match st.inner with
      | none => []
      | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v := by
  unfold encodeState PqRatchetState.encode PqRatchetState.encodeRaw
  cases st.inner with
  | none => rfl
  | some i => cases i; rfl

theorem encodeState_len_zero (st : PqRatchetState) (h0 : (encodeState st).length = 0) :
    st.versionNegotiation = none ∧ st.chain = none ∧ st.inner = none ∧ encodeState st = [] := by
  have heq := encodeState_eq st
  have hnil : encodeState st = [] := List.eq_nil_of_length_eq_zero h0
  rw [heq, List.length_append, List.length_append] at h0
  have hvn : st.versionNegotiation = none := by
    cases h : st.versionNegotiation with
    | none => rfl
    | some vn =>
      rw [h] at h0; dsimp only [encodeOptMessage] at h0
      have := encodeMessage_len_ge_two VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
      omega
  have hch : st.chain = none := by
    cases h : st.chain with
    | none => rfl
    | some ch =>
      rw [h] at h0; dsimp only [encodeOptMessage] at h0
      have := encodeMessage_len_ge_two ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
      omega
  have hin : st.inner = none := by
    cases h : st.inner with
    | none => rfl
    | some i =>
      cases i with | v1 v =>
      rw [h] at h0; dsimp only at h0
      have := encodeMessage_len_ge_two V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
      omega
  exact ⟨hvn, hch, hin, hnil⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
