/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import

/-!
# Pure `DeserPoolPred` High-Water Foundations (`Protocol.PoolAlloc5b`)

Part of [LibsignalBinary](../../../README.md).

Pure `MallocngStateInv`-only monotonic high-water invariants (`DeserCapsOk`, `SlotTagWf`) and
`DeserPoolPred` for pooled `SessionRecord::deserialize` (`P055`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5b

open VerifiedLibraries.Mallocng (HeapStatePred Gib2IfacePred SlottedSizeClassChoice
  mallocngStateInv_group_props)
open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc SlotStatus MallocngStateInv
  MMAP_THRESHOLD MMAP_SC sizeClassUnits sizeClassStride sizeToClass sizeToClassFromQ
  sizeToClassFromQ_lt_48 sizeToClassFromQ_units_ge sizeToClassFromQ_prev_units_lt)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (filter_false_nil len_mul_le_sum)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply isFreeSlot)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isMedSc_iff medSlotWeight
  maxMedSlab isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64
  poolAllocPhys poolAllocSlots64 bytesValPoolSlots64)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (isUserSlot isNestedSlot groupUserSlots groupNestedSlots OldParentClosed)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (sumBelow sumBelow_mono sumBelow_congr sumBelow_bump)

/-! ## 1. Per-Class & Per-Tag High-Water Weights and `sumBelow` -/

/-- `1/6400`-VMA-slot allocation cost (`375 + 625 = 1000 = 100 * bytesValPoolSlots64 n` for `1..64`). -/
@[expose] def poolAllocSlots6400 (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 375 else if req ≤ 108 then 550
  else if req ≤ 126 then 625 else 25600

theorem poolAllocSlots6400_bytes64_pair {n req2 : Nat} (h1 : 1 ≤ n) (h64 : n ≤ 64)
    (h126 : req2 ≤ 126) :
    poolAllocSlots6400 n + poolAllocSlots6400 req2 ≤ 100 * bytesValPoolSlots64 n := by
  unfold poolAllocSlots6400 bytesValPoolSlots64; simp only [show n ≠ 0 by omega, h64, ↓reduceIte]
  repeat (first | split | omega)

theorem poolAllocSlots6400_le_100_mul_of_ge127 {req : Nat} (h : 127 ≤ req) :
    poolAllocSlots6400 req = 100 * poolAllocSlots64 req := by
  unfold poolAllocSlots6400 poolAllocSlots64
  simp [show req ≠ 0 by omega, show ¬ req ≤ 64 by omega, show ¬ req ≤ 108 by omega, show ¬ req ≤ 126 by omega]

@[expose] def isOtherRootSc (r : Nat) : Bool := decide (r < 48) && !isMedSc r

theorem slot_len_partition (sls : List SlotStatus) :
    (sls.filter isFreeSlot).length + (sls.filter isUserSlot).length +
      (sls.filter isNestedSlot).length = sls.length :=
  (LibsignalBinary.Proofs.Common.PoolPotentialCore.slot_len_partition sls).symm

@[expose] def medQuanta (r : Nat) : Nat :=
  if r = 15 then 1 else if r = 19 then 2 else if r = 23 then 4 else 0

@[expose] def tagParentSc (t : Nat) : Nat := if t ≤ 3 then 15 else if t ≤ 5 then 19 else 23

@[expose] def childTag (pg : GroupDesc) (ptag : Nat) : Nat :=
  if pg.sc = 23 then 6 else if pg.sc = 19 then (if 0 < pg.mapPages then 4 else 5)
  else (if 0 < pg.mapPages then 0 else if pg.slots.length = 4 then 2 else if ptag = 4 then 1 else 3)

theorem childTag_lt_7 (pg : GroupDesc) (ptag : Nat) : childTag pg ptag < 7 := by
  unfold childTag; repeat (first | split | omega)

theorem tagParentSc_childTag {pg : GroupDesc} (hm : isMedSc pg.sc = true) (ptag : Nat) :
    tagParentSc (childTag pg ptag) = pg.sc := by
  rcases (isMedSc_iff pg.sc).mp hm with h | h | h <;> rw [h] <;>
    (unfold childTag tagParentSc; repeat (first | split | omega))

/-- Minimum slot count of a non-med (`c ∉ {15, 19}`) nested group at `(c, pSc)` (`0` if impossible). -/
@[expose] def minCntTo (c pSc : Nat) : Nat :=
  if c = 15 ∨ c = 19 then 0
  else if pSc = 15 then [30, 15, 10, 7, 6, 5, 4, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0].getD c 0
  else if pSc = 19 then [0, 31, 20, 15, 12, 10, 8, 7, 6, 6, 5, 4, 0, 3, 0, 0, 0, 0, 0, 0].getD c 0
  else if pSc = 23 then [0, 0, 0, 31, 25, 21, 18, 15, 14, 12, 10, 8, 7, 6, 5, 0, 0, 3, 0, 0].getD c 0 else 0

@[expose] def leafPaidPhys (c t : Nat) : Nat :=
  let k := minCntTo c (tagParentSc t); if k = 0 then 0 else (594 * medQuanta (tagParentSc t) + k - 1) / k

@[expose] def leafPaidS6400 (c t : Nat) : Nat :=
  let k := minCntTo c (tagParentSc t); if k = 0 then 0 else (1854 * medQuanta (tagParentSc t) + k - 1) / k

@[expose] def otherSlotPhys (r : Nat) : Nat :=
  if r < 7 then 0 else if r = 7 then 133 else if r = 8 then 147 else if r = 9 then 171
  else if isOtherRootSc r then sizeClassStride r + 4112 else 0

@[expose] def otherSlotS6400 (r : Nat) : Nat :=
  if r < 7 then 0 else if r = 7 then 413 else if r = 8 then 458 else if r = 9 then 534
  else if isOtherRootSc r then 12800 else 0

@[expose] def maxOtherSlabPhys (r : Nat) : Nat :=
  if r < 7 then 0 else if r ≤ 9 then 4096
  else if isOtherRootSc r then min 1048576 (Arm64.Process.pageAlignUp (32 * sizeClassStride r + 16))
  else 0

@[expose] def maxOtherSlabS6400 (r : Nat) : Nat :=
  if decide (7 ≤ r) && isOtherRootSc r then 12800 else 0

@[expose] def rootPaidPhys (r : Nat) : Nat :=
  if r < 7 then 0 else if r = 7 then 135 else if r = 8 then 149 else if r = 9 then 173
  else if isMedSc r then 594 * medQuanta r else if r < 48 then sizeClassStride r + 4153 else 0

@[expose] def rootPaidS6400 (r : Nat) : Nat :=
  if r < 7 then 0 else if r = 7 then 418 else if r = 8 then 463 else if r = 9 then 540
  else if isMedSc r then 1854 * medQuanta r else if r < 48 then 12928 else 0

theorem sumBelow_add (f g : Nat → Nat) (n : Nat) :
    sumBelow (fun i => f i + g i) n = sumBelow f n + sumBelow g n := by
  induction n with | zero => rfl | succ k ih => unfold sumBelow; rw [ih]; omega

theorem sumBelow_mul (k : Nat) (f : Nat → Nat) (n : Nat) :
    k * sumBelow f n = sumBelow (fun i => k * f i) n := by
  induction n with | zero => rfl | succ m ih => unfold sumBelow; rw [Nat.mul_add, ih]

theorem maxOtherSlabPhys_sum48 : sumBelow maxOtherSlabPhys 48 = 14671872 := by decide
theorem maxOtherSlabS6400_sum48 : sumBelow maxOtherSlabS6400 48 = 486400 := by decide

/-! ## 2. Finite Size-Class & `mallocng` Table Verification Lemmas -/

private theorem sizeToClass_126_fin (r : Fin 127) :
    1 ≤ r.val → sizeToClass r.val ≤ 8 ∧ (r.val ≤ 64 → sizeToClass r.val ≤ 4) ∧
      (r.val ≤ 108 → sizeToClass r.val ≤ 6) ∧ (r.val ≤ 124 → sizeToClass r.val ≤ 7) := by
  revert r; decide

theorem slottedChoice_sc_bounds_126 {req sc : Nat}
    (h1 : 1 ≤ req) (h126 : req ≤ 126) (hch : SlottedSizeClassChoice req sc) :
    sc ≤ 9 ∧ (req ≤ 64 → sc ≤ 5) ∧ (req ≤ 108 → sc ≤ 7) ∧ (req ≤ 124 → sc ≤ 8) := by
  have ⟨h8, h4, h6, h7⟩ := sizeToClass_126_fin ⟨req, by omega⟩ h1
  dsimp only at h8 h4 h6 h7
  rcases hch with rfl | ⟨_, _, _, rfl⟩ <;>
    exact ⟨by omega, fun h => by have := h4 h; omega,
      fun h => by have := h6 h; omega, fun h => by have := h7 h; omega⟩

private theorem units_lt8_fin (s : Fin 8) : sizeClassUnits s.val ≤ 8 := by revert s; decide

private theorem stride_le_32_prev_units_fin (s : Fin 48) :
    8 ≤ s.val →
    sizeClassStride s.val ≤ 32 * sizeClassUnits (s.val - 1) ∧
    (s.val < 47 → sizeClassStride (s.val + 1) ≤ 32 * sizeClassUnits (s.val - 1)) := by
  revert s; decide

theorem slottedChoice_stride_le_of_ge127 {req sc : Nat}
    (h127 : 127 ≤ req) (hlt : req < MMAP_THRESHOLD) (hch : SlottedSizeClassChoice req sc) :
    8 ≤ sc ∧ sizeClassStride sc ≤ 2 * req + 6 := by
  let q := (req + 3) / 16
  have hq : 8 ≤ q ∧ q < 8191 ∧ 16 * q ≤ req + 3 := by unfold MMAP_THRESHOLD at hlt; omega
  have hs48 : sizeToClassFromQ q < 48 := sizeToClassFromQ_lt_48 hq.2.1
  have hu := sizeToClassFromQ_units_ge hq.2.1
  have hs8 : 8 ≤ sizeToClassFromQ q := Classical.byContradiction fun hlt8 => by
    have := units_lt8_fin ⟨sizeToClassFromQ q, by omega⟩; dsimp only at this; omega
  have hp := sizeToClassFromQ_prev_units_lt hq.2.1 (by omega)
  obtain ⟨hs_le, hs1_le⟩ := stride_le_32_prev_units_fin ⟨sizeToClassFromQ q, hs48⟩ (by dsimp; omega)
  dsimp only at hs_le hs1_le
  have hstc : sizeToClass req = sizeToClassFromQ q := rfl
  rcases hch with rfl | ⟨h32, _, _, rfl⟩
  · rw [hstc]; exact ⟨hs8, by omega⟩
  · rw [hstc] at h32 ⊢; have := hs1_le (by omega); exact ⟨by omega, by omega⟩

theorem leafPaid_bounds_fin (c : Fin 20) (t : Fin 7) :
    let k := minCntTo c.val (tagParentSc t.val); 0 < k →
    594 * medQuanta (tagParentSc t.val) ≤ k * leafPaidPhys c.val t.val ∧
    1854 * medQuanta (tagParentSc t.val) ≤ k * leafPaidS6400 c.val t.val ∧
    leafPaidPhys c.val t.val ≤ 792 ∧ leafPaidS6400 c.val t.val ≤ 2472 ∧
    (c.val ≤ 5 → leafPaidPhys c.val t.val ≤ 119 ∧ leafPaidS6400 c.val t.val ≤ 371) ∧
    (c.val ≤ 7 → leafPaidPhys c.val t.val ≤ 170 ∧ leafPaidS6400 c.val t.val ≤ 530) ∧
    (c.val ≤ 9 → leafPaidPhys c.val t.val ≤ 198 ∧ leafPaidS6400 c.val t.val ≤ 618) := by revert c t; decide

/-! ## 3. Group Selectors, `NewGroupWf`, & `SlotTagWf` -/

@[expose] def isNewLeafAt (gid0 : Nat) (tagOf : Nat → Nat) (c t : Nat) (g : GroupDesc) : Bool :=
  decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) && (g.sc == c) &&
    decide (c ≠ 15) && decide (c ≠ 19) && (tagOf g.groupId == t)
@[expose] def isNewLeafAny (gid0 : Nat) (tagOf : Nat → Nat) (t : Nat) (g : GroupDesc) : Bool :=
  decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) && decide (g.sc < 20) &&
    decide (g.sc ≠ 15) && decide (g.sc ≠ 19) && (tagOf g.groupId == t)
@[expose] def isNewNested15At (gid0 : Nat) (tagOf : Nat → Nat) (t : Nat) (g : GroupDesc) : Bool :=
  decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) && (g.sc == 15) && (tagOf g.groupId == t)
@[expose] def isNewNested19 (gid0 : Nat) (g : GroupDesc) : Bool :=
  decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) && (g.sc == 19)

@[expose] def newRootCountAt (gid0 r : Nat) (st : MallocngState) : Nat := (st.groups.filter (isNewRootAt gid0 r)).length
@[expose] def newRootUserAt (gid0 r : Nat) (st : MallocngState) : Nat := ((st.groups.filter (isNewRootAt gid0 r)).map groupUserSlots).sum
@[expose] def newLeafUserAt (gid0 : Nat) (tagOf : Nat → Nat) (c t : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (isNewLeafAt gid0 tagOf c t)).map groupUserSlots).sum
@[expose] def newLeafCountAt (gid0 : Nat) (tagOf : Nat → Nat) (c t : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (isNewLeafAt gid0 tagOf c t)).length
@[expose] def newNested15UserAt (gid0 : Nat) (tagOf : Nat → Nat) (t : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (isNewNested15At gid0 tagOf t)).map groupUserSlots).sum
@[expose] def newNested15CountAt (gid0 : Nat) (tagOf : Nat → Nat) (t : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (isNewNested15At gid0 tagOf t)).length
@[expose] def newNested19User (gid0 : Nat) (st : MallocngState) : Nat := ((st.groups.filter (isNewNested19 gid0)).map groupUserSlots).sum
@[expose] def newNested19Count (gid0 : Nat) (st : MallocngState) : Nat := (st.groups.filter (isNewNested19 gid0)).length
@[expose] def newOtherPhysSum (gid0 : Nat) (st : MallocngState) : Nat :=
  sumBelow (fun r => if isOtherRootSc r then newRootPhysAt gid0 r st else 0) 48
@[expose] def newOtherCountSum (gid0 : Nat) (st : MallocngState) : Nat :=
  sumBelow (fun r => if isOtherRootSc r then newRootCountAt gid0 r st else 0) 48
@[expose] def newMedPhysSum (gid0 : Nat) (st : MallocngState) : Nat :=
  newRootPhysAt gid0 15 st + newRootPhysAt gid0 19 st + newRootPhysAt gid0 23 st
@[expose] def newMedCountSum (gid0 : Nat) (st : MallocngState) : Nat :=
  newRootCountAt gid0 15 st + newRootCountAt gid0 19 st + newRootCountAt gid0 23 st
@[expose] def mmap63NewCount (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (gid0 ≤ g.groupId) && (g.sc == MMAP_SC))).length

/-- Structural well-formedness of every `< 48` group with `gid0 ≤ g.groupId`. -/
@[expose] def NewGroupWf (gid0 : Nat) (st : MallocngState) : Prop :=
  (∀ g ∈ st.groups, g.sc < 48 ∨ g.sc = MMAP_SC) ∧
  (∀ g ∈ st.groups, gid0 ≤ g.groupId → g.sc < 48 →
    1 ≤ g.slots.length ∧
    (∀ sl ∈ g.slots, isNestedSlot sl = true → isMedSc g.sc = true) ∧
    (g.mapPages = 0 →
      let pSc := sizeToClass (g.slots.length * sizeClassStride g.sc + 12)
      g.sc ≤ 19 ∧ g.sc ≠ 16 ∧ g.sc ≠ 18 ∧ isMedSc pSc = true ∧
      (g.sc = 15 → (g.slots.length = 2 ∧ pSc = 19) ∨ (g.slots.length = 4 ∧ pSc = 23)) ∧
      (g.sc = 19 → g.slots.length = 2 ∧ pSc = 23) ∧
      (g.sc ≠ 15 → g.sc ≠ 19 → 0 < minCntTo g.sc pSc ∧ minCntTo g.sc pSc ≤ g.slots.length)) ∧
    (0 < g.mapPages →
      7 ≤ g.sc ∧
      (isMedSc g.sc = true →
        g.physBytes = medSlotWeight g.sc * g.slots.length ∧
        g.physBytes ≤ maxMedSlab g.sc ∧ 4096 ≤ g.physBytes) ∧
      (isOtherRootSc g.sc = true →
        g.physBytes ≤ maxOtherSlabPhys g.sc ∧ 4096 ≤ g.physBytes ∧
        g.physBytes ≤ otherSlotPhys g.sc * g.slots.length ∧
        12800 ≤ otherSlotS6400 g.sc * g.slots.length ∧
        (g.sc = 7 → 31 ≤ g.slots.length) ∧
        (g.sc = 8 → 28 ≤ g.slots.length) ∧
        (g.sc = 9 → 24 ≤ g.slots.length))))

/-- Per-slot ancestor-tag agreement (`0..6`) for all `≥ gid0` nested groups. -/
@[expose] def SlotTagWf (gid0 : Nat) (tagOf : Nat → Nat) (st : MallocngState) : Prop :=
  (∀ g ∈ st.groups, gid0 ≤ g.groupId → g.mapPages = 0 →
    tagOf g.groupId < 7 ∧
    tagParentSc (tagOf g.groupId) = sizeToClass (g.slots.length * sizeClassStride g.sc + 12)) ∧
  (∀ pg ∈ st.groups, gid0 ≤ pg.groupId →
    ∀ cgid preq off, SlotStatus.nestedGroup cgid preq off ∈ pg.slots →
      tagOf cgid = childTag pg (tagOf pg.groupId))

/-! ## 4. Monotonic `DeserCapsOk`, `DeserPoolPred`, Entry, & `10 MiB` Free Floor -/

@[expose] def maxLeafCount (cuL : Nat → Nat → Nat) (c t : Nat) : Nat :=
  let k := minCntTo c (tagParentSc t); if k = 0 then 0 else 1 + cuL c t / k

@[expose] def leafCountSumAt (cuL : Nat → Nat → Nat) (t : Nat) : Nat :=
  sumBelow (fun c => maxLeafCount cuL c t) 20

@[expose] def maxN15At (cuL : Nat → Nat → Nat) (cu15 : Nat → Nat) (t : Nat) : Nat :=
  if t = 4 then 1 + (cu15 4 + leafCountSumAt cuL 1) / 2
  else if t = 5 then 1 + (cu15 5 + leafCountSumAt cuL 3) / 2
  else if t = 6 then 1 + (cu15 6 + leafCountSumAt cuL 2) / 4 else 0

@[expose] def maxN19 (cuL : Nat → Nat → Nat) (cu15 : Nat → Nat) (cu19 : Nat) : Nat :=
  1 + (cu19 + maxN15At cuL cu15 5 + leafCountSumAt cuL 5) / 2

@[expose] def maxMedRootSlots (ru : Nat → Nat) (cuL : Nat → Nat → Nat)
    (cu15 : Nat → Nat) (cu19 r : Nat) : Nat :=
  if r = 15 then ru 15 + leafCountSumAt cuL 0
  else if r = 19 then ru 19 + maxN15At cuL cu15 4 + leafCountSumAt cuL 4
  else if r = 23 then ru 23 + maxN15At cuL cu15 6 + maxN19 cuL cu15 cu19 + leafCountSumAt cuL 6 else 0

@[expose] def maxOtherRootCount (ru : Nat → Nat) (r : Nat) : Nat :=
  if r < 7 then 0 else if isOtherRootSc r then
    1 + (if r = 7 then ru 7 / 31 else if r = 8 then ru 8 / 28 else if r = 9 then ru 9 / 24 else ru r)
  else 0

@[expose] def maxNewGroups (ru : Nat → Nat) (cuL : Nat → Nat → Nat)
    (cu15 : Nat → Nat) (cu19 m63Paid : Nat) : Nat :=
  let r15 := maxMedRootSlots ru cuL cu15 cu19 15
  let r19 := maxMedRootSlots ru cuL cu15 cu19 19
  let r23 := maxMedRootSlots ru cuL cu15 cu19 23
  sumBelow (fun t => leafCountSumAt cuL t) 7 +
    (maxN15At cuL cu15 4 + maxN15At cuL cu15 5 + maxN15At cuL cu15 6 + maxN19 cuL cu15 cu19) +
    (28 + r15 / 8 + r19 / 4 + r23 / 2) +
    sumBelow (maxOtherRootCount ru) 48 + m63Paid

@[expose] def DeserCapsOk (gid0 : Nat) (tagOf : Nat → Nat)
    (ru : Nat → Nat) (cuL : Nat → Nat → Nat) (cu15 : Nat → Nat) (cu19 m63Paid : Nat)
    (st : MallocngState) : Prop :=
  mmap63NewCount gid0 st ≤ m63Paid ∧
  (∀ r < 48, newRootUserAt gid0 r st ≤ ru r) ∧
  (∀ c < 20, ∀ t < 7, newLeafUserAt gid0 tagOf c t st ≤ cuL c t ∧
    newLeafCountAt gid0 tagOf c t st ≤ maxLeafCount cuL c t) ∧
  (∀ t ∈ ([4, 5, 6] : List Nat), newNested15UserAt gid0 tagOf t st ≤ cu15 t ∧
    newNested15CountAt gid0 tagOf t st ≤ maxN15At cuL cu15 t) ∧
  newNested19User gid0 st ≤ cu19 ∧
  newNested19Count gid0 st ≤ maxN19 cuL cu15 cu19 ∧
  (∀ r < 48, isOtherRootSc r = true →
    newRootPhysAt gid0 r st ≤ otherSlotPhys r * ru r + maxOtherSlabPhys r ∧
    12800 * newRootCountAt gid0 r st ≤ otherSlotS6400 r * ru r + maxOtherSlabS6400 r ∧
    newRootCountAt gid0 r st ≤ maxOtherRootCount ru r) ∧
  (∀ r ∈ ([15, 19, 23] : List Nat),
    newRootPhysAt gid0 r st ≤
      medSlotWeight r * maxMedRootSlots ru cuL cu15 cu19 r + maxMedSlab r)

@[expose] def capsPaidPhys (ru : Nat → Nat) (cuL : Nat → Nat → Nat)
    (cu15 : Nat → Nat) (cu19 m63Paid : Nat) : Nat :=
  sumBelow (fun r => rootPaidPhys r * ru r) 48 +
    sumBelow (fun t => sumBelow (fun c => leafPaidPhys c t * cuL c t) 20) 7 +
    594 * (cu15 4 + cu15 5 + cu15 6) + 1188 * cu19 + 41 * m63Paid

@[expose] def capsPaidS6400 (ru : Nat → Nat) (cuL : Nat → Nat → Nat)
    (cu15 : Nat → Nat) (cu19 m63Paid : Nat) : Nat :=
  sumBelow (fun r => rootPaidS6400 r * ru r) 48 +
    sumBelow (fun t => sumBelow (fun c => leafPaidS6400 c t * cuL c t) 20) 7 +
    1854 * (cu15 4 + cu15 5 + cu15 6) + 3708 * cu19 + 128 * m63Paid

@[expose] def DeserPoolPredCore (gid0 ma0 m0 remPhys remSlots6400 : Nat) : HeapStatePred :=
  fun st _pa pe _sa se =>
    gid0 ≤ st.nextGroupId ∧ ma0 ≤ st.metaAreas.length ∧
    (st.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 ∧
    st.groups.length + freeMetaSupply st = m0 + 101 * (st.metaAreas.length - ma0) ∧
    OldParentClosed gid0 st ∧ NewGroupWf gid0 st ∧
    ∃ (tagOf : Nat → Nat) (ru : Nat → Nat) (cuL : Nat → Nat → Nat)
        (cu15 : Nat → Nat) (cu19 m63Paid : Nat),
      SlotTagWf gid0 tagOf st ∧
      DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st ∧
      101 * ((st.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 ∧
      DESER_WARMUP_PHYS + remPhys + capsPaidPhys ru cuL cu15 cu19 m63Paid ≤
        pe + newMedPhysSum gid0 st + newOtherPhysSum gid0 st + 4096 * (st.metaAreas.length - ma0) ∧
      100 * DESER_WARMUP_SLOTS64 + remSlots6400 + capsPaidS6400 ru cuL cu15 cu19 m63Paid ≤
        6400 * se + 12800 * newMedCountSum gid0 st + 12800 * newOtherCountSum gid0 st +
          12800 * (st.metaAreas.length - ma0)

@[expose] def DeserPoolPred (gid0 ma0 m0 remPhys remSlots6400 : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se ∧
    Gib2IfacePred st pa pe sa se

theorem deserPoolPredCore_shiftMono (gid0 ma0 m0 remPhys remSlots6400 : Nat) :
    (DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun _ _ ⟨h1, h2, h3, h4, h5, h6, t, r, cL, c15, c19, m, h7, h8, h9, hp, hs⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, t, r, cL, c15, c19, m, h7, h8, h9, by omega, by omega⟩

theorem deserPoolPred_shiftMono (gid0 ma0 m0 remPhys remSlots6400 : Nat) :
    (DeserPoolPred gid0 ma0 m0 remPhys remSlots6400).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun _ _ ⟨⟨h1, h2, h3, h4, h5, h6, t, r, cL, c15, c19, m, h7, h8, h9, hp, hs⟩, hg⟩ =>
    ⟨⟨h1, h2, h3, h4, h5, h6, t, r, cL, c15, c19, m, h7, h8, h9, by omega, by omega⟩,
      by unfold Gib2IfacePred at hg ⊢; omega⟩

theorem deserPoolPredCore_init {st : MallocngState} {pa sa pe1 se1 budgetPhys budgetSlots6400 : Nat}
    (hinv : MallocngStateInv st) :
    DeserPoolPredCore st.nextGroupId st.metaAreas.length (st.groups.length + freeMetaSupply st)
      budgetPhys budgetSlots6400 st pa
      (pe1 + DESER_WARMUP_PHYS + budgetPhys) sa (se1 + 512 + (budgetSlots6400 + 6399) / 6400) := by
  have hlt_all : ∀ g ∈ st.groups, g.groupId < st.nextGroupId := fun g hg => ((mallocngStateInv_group_props hinv).1 g hg).1
  let gid0 := st.nextGroupId
  have hnr : ∀ r, st.groups.filter (isNewRootAt gid0 r) = [] := fun r =>
    filter_false_nil _ _ fun g hg => by have := hlt_all g hg; unfold isNewRootAt; simp [show ¬ gid0 ≤ g.groupId by omega]
  have hng : ∀ p : GroupDesc → Bool, st.groups.filter (fun g => decide (gid0 ≤ g.groupId) && p g) = [] := fun p =>
    filter_false_nil _ _ fun g hg => by have := hlt_all g hg; simp [show ¬ gid0 ≤ g.groupId by omega]
  have hop : OldParentClosed gid0 st := fun g hg _ pid pidx hps => by
    obtain ⟨pg, hpg, hpg_id, _⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg pid pidx hps
    rw [← hpg_id]; exact hlt_all pg hpg
  have hz : ∀ n, sumBelow (fun _ => 0) n = 0 := fun n => by induction n <;> simp [sumBelow, *]
  refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _), by simp, hop,
    ⟨fun g hg => ((mallocngStateInv_group_props hinv).1 g hg).2.2.2.2.2.2.2.2.1,
      fun g hg hge => absurd hge (Nat.not_le.mpr (hlt_all g hg))⟩,
    (fun _ => 0), (fun _ => 0), (fun _ _ => 0), (fun _ => 0), 0, 0,
    ⟨fun g hg hge => absurd hge (Nat.not_le.mpr (hlt_all g hg)),
      fun g hg hge => absurd hge (Nat.not_le.mpr (hlt_all g hg))⟩, ?_, by rw [Nat.sub_self]; simp, ?_, ?_⟩
  · refine ⟨by unfold mmap63NewCount; rw [hng]; exact Nat.zero_le _,
      fun r _ => by unfold newRootUserAt; rw [hnr]; exact Nat.zero_le _,
      fun c _ t _ => by unfold newLeafUserAt newLeafCountAt isNewLeafAt; simp only [Bool.and_assoc]; rw [hng]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      fun t _ => by unfold newNested15UserAt newNested15CountAt isNewNested15At; simp only [Bool.and_assoc]; rw [hng]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩,
      by unfold newNested19User isNewNested19; simp only [Bool.and_assoc]; rw [hng]; exact Nat.zero_le _,
      by unfold newNested19Count isNewNested19; simp only [Bool.and_assoc]; rw [hng]; exact Nat.zero_le _,
      fun r _ _ => by unfold newRootPhysAt newRootCountAt; rw [hnr]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      fun r _ => by unfold newRootPhysAt; rw [hnr]; exact Nat.zero_le _⟩
  · have hcp0 : capsPaidPhys (fun _ => 0) (fun _ _ => 0) (fun _ => 0) 0 0 = 0 := by
      unfold capsPaidPhys; rw [(sumBelow_congr 48 (g := fun _ => 0) fun _ _ => Nat.mul_zero _).trans (hz 48),
        (sumBelow_congr 7 (g := fun _ => 0) fun _ _ => (sumBelow_congr 20 (g := fun _ => 0) fun _ _ => Nat.mul_zero _).trans (hz 20)).trans (hz 7)]; rfl
    have hmp : newMedPhysSum gid0 st = 0 := by unfold newMedPhysSum newRootPhysAt; simp [hnr]
    have hop0 : newOtherPhysSum gid0 st = 0 := (sumBelow_congr 48 (g := fun _ => 0) fun r _ => by unfold newRootPhysAt; rw [hnr]; simp).trans (hz 48)
    rw [hcp0, hmp, hop0, Nat.sub_self]; omega
  · have hcs0 : capsPaidS6400 (fun _ => 0) (fun _ _ => 0) (fun _ => 0) 0 0 = 0 := by
      unfold capsPaidS6400; rw [(sumBelow_congr 48 (g := fun _ => 0) fun _ _ => Nat.mul_zero _).trans (hz 48),
        (sumBelow_congr 7 (g := fun _ => 0) fun _ _ => (sumBelow_congr 20 (g := fun _ => 0) fun _ _ => Nat.mul_zero _).trans (hz 20)).trans (hz 7)]; rfl
    have hmc0 : newMedCountSum gid0 st = 0 := by unfold newMedCountSum newRootCountAt; simp [hnr]
    have hoc0 : newOtherCountSum gid0 st = 0 := (sumBelow_congr 48 (g := fun _ => 0) fun r _ => by unfold newRootCountAt; rw [hnr]; simp).trans (hz 48)
    have hws : DESER_WARMUP_SLOTS64 = 32768 := rfl
    rw [hcs0, hmc0, hoc0, Nat.sub_self, hws]; omega

theorem deserPoolPred_init {st : MallocngState} {pa sa pe1 se1 budgetPhys budgetSlots6400 : Nat}
    (hinv : MallocngStateInv st)
    (hgib : Gib2IfacePred st pa (pe1 + DESER_WARMUP_PHYS + budgetPhys) sa
      (se1 + 512 + (budgetSlots6400 + 6399) / 6400)) :
    DeserPoolPred st.nextGroupId st.metaAreas.length (st.groups.length + freeMetaSupply st)
      budgetPhys budgetSlots6400 st pa
      (pe1 + DESER_WARMUP_PHYS + budgetPhys) sa (se1 + 512 + (budgetSlots6400 + 6399) / 6400) :=
  ⟨deserPoolPredCore_init hinv, hgib⟩

theorem medCount_4096_le_phys {gid0 r : Nat} {st : MallocngState}
    (hwf : NewGroupWf gid0 st) (hm : isMedSc r = true) :
    4096 * newRootCountAt gid0 r st ≤ newRootPhysAt gid0 r st := by
  have hr48 : r < 48 := by rcases (isMedSc_iff r).mp hm with rfl | rfl | rfl <;> omega
  exact len_mul_le_sum 4096 fun g hgf => by
    obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf
    unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
    exact ((hwf.2 g hg_in hrt.1.2 (hrt.2 ▸ hr48)).2.2.2 hrt.1.1).2.1 (hrt.2 ▸ hm) |>.2.2

private theorem leafCountSum_zero_fin :
    leafCountSumAt (fun _ _ => 0) 0 = 9 ∧ leafCountSumAt (fun _ _ => 0) 1 = 9 ∧
    leafCountSumAt (fun _ _ => 0) 2 = 9 ∧ leafCountSumAt (fun _ _ => 0) 3 = 9 ∧
    leafCountSumAt (fun _ _ => 0) 4 = 12 ∧ leafCountSumAt (fun _ _ => 0) 5 = 12 ∧
    leafCountSumAt (fun _ _ => 0) 6 = 13 := by decide

private theorem otherRootConst_sum48 :
    sumBelow (fun r => if r < 7 then 0 else if isOtherRootSc r then 1 else 0) 48 = 38 := by decide

private theorem sumBelow_med3 (f : Nat → Nat) :
    sumBelow (fun r => if r = 15 then f 15 else if r = 19 then f 19 else if r = 23 then f 23 else 0) 48 =
      f 15 + f 19 + f 23 := by
  have h : ∀ n, sumBelow (fun r => if r = 15 then f 15 else if r = 19 then f 19 else if r = 23 then f 23 else 0) n =
      (if 15 < n then f 15 else 0) + (if 19 < n then f 19 else 0) + (if 23 < n then f 23 else 0) := by
    intro n; induction n with
    | zero => simp [sumBelow]
    | succ k ih =>
      unfold sumBelow; rw [ih]
      by_cases h15 : k = 15; · subst k; simp
      by_cases h19 : k = 19; · subst k; simp
      by_cases h23 : k = 23; · subst k; simp
      simp only [h15, h19, h23, ↓reduceIte,
        show (15 < k + 1) = (15 < k) from propext ⟨by omega, by omega⟩,
        show (19 < k + 1) = (19 < k) from propext ⟨by omega, by omega⟩,
        show (23 < k + 1) = (23 < k) from propext ⟨by omega, by omega⟩, Nat.add_zero]
  simpa using h 48

private def leafVarAt (cuL : Nat → Nat → Nat) (t : Nat) : Nat :=
  sumBelow (fun c => let k := minCntTo c (tagParentSc t); if k = 0 then 0 else cuL c t / k) 20

private theorem leafCountSum_split (cuL : Nat → Nat → Nat) (t : Nat) :
    leafCountSumAt cuL t = leafCountSumAt (fun _ _ => 0) t + leafVarAt cuL t := by
  unfold leafCountSumAt maxLeafCount leafVarAt; rw [← sumBelow_add]
  refine sumBelow_congr 20 fun c _ => by dsimp only; split <;> simp

private theorem leafVar_cost_le (cuL : Nat → Nat → Nat) (t : Nat) (ht : t < 7) :
    (594 * medQuanta (tagParentSc t)) * leafVarAt cuL t ≤ sumBelow (fun c => leafPaidPhys c t * cuL c t) 20 ∧
    (1854 * medQuanta (tagParentSc t)) * leafVarAt cuL t ≤ sumBelow (fun c => leafPaidS6400 c t * cuL c t) 20 := by
  have step : ∀ (coeff : Nat) (paid : Nat → Nat),
      (∀ c < 20, let k := minCntTo c (tagParentSc t); 0 < k → coeff ≤ k * paid c) →
      coeff * leafVarAt cuL t ≤ sumBelow (fun c => paid c * cuL c t) 20 := fun coeff paid hb => by
    unfold leafVarAt; rw [sumBelow_mul]; refine sumBelow_mono 20 fun c hc => ?_
    dsimp only; by_cases hk0 : minCntTo c (tagParentSc t) = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      have h1 := hb c hc (by omega)
      calc coeff * (cuL c t / minCntTo c (tagParentSc t))
          = (cuL c t / minCntTo c (tagParentSc t)) * coeff := Nat.mul_comm _ _
        _ ≤ (cuL c t / minCntTo c (tagParentSc t)) * (minCntTo c (tagParentSc t) * paid c) := Nat.mul_le_mul_left _ h1
        _ = paid c * (cuL c t / minCntTo c (tagParentSc t) * minCntTo c (tagParentSc t)) := by rw [← Nat.mul_assoc, Nat.mul_comm _ (paid c)]
        _ ≤ paid c * cuL c t := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  exact ⟨step _ (fun c => leafPaidPhys c t) fun c hc hk => (leafPaid_bounds_fin ⟨c, hc⟩ ⟨t, ht⟩ hk).1,
    step _ (fun c => leafPaidS6400 c t) fun c hc hk => (leafPaid_bounds_fin ⟨c, hc⟩ ⟨t, ht⟩ hk).2.1⟩

private def deserQv (ru : Nat → Nat) (cuL : Nat → Nat → Nat) (cu15 : Nat → Nat) (cu19 : Nat) : Nat :=
  ru 15 + 2 * ru 19 + 4 * ru 23 + cu15 4 + cu15 5 + cu15 6 + 2 * cu19 +
    leafVarAt cuL 0 + leafVarAt cuL 1 + leafVarAt cuL 2 + leafVarAt cuL 3 +
    2 * leafVarAt cuL 4 + 2 * leafVarAt cuL 5 + 4 * leafVarAt cuL 6

private def deserOvar (ru : Nat → Nat) : Nat :=
  sumBelow (fun r => if r < 7 then 0 else if isOtherRootSc r then
    (if r = 7 then ru 7 / 31 else if r = 8 then ru 8 / 28 else if r = 9 then ru 9 / 24 else ru r) else 0) 48

private theorem mng_qv_linear {u15 u19 u23 c4 c5 c6 c19 v0 v1 v2 v3 v4 v5 v6
    n4 n5 n6 n19 q15 q19 q23 ovar m63 : Nat}
    (h4 : 2 * n4 ≤ 11 + c4 + v1) (h5 : 2 * n5 ≤ 11 + c5 + v3)
    (h6 : 4 * n6 ≤ 13 + c6 + v2) (h19 : 4 * n19 ≤ 39 + 2 * c19 + c5 + v3 + 2 * v5)
    (hq15 : 8 * q15 ≤ u15 + 9 + v0) (hq19 : 4 * q19 ≤ u19 + n4 + 12 + v4)
    (hq23 : 2 * q23 ≤ u23 + n6 + n19 + 13 + v6) :
    (73 + (v0 + v1 + v2 + v3 + v4 + v5 + v6)) + (n4 + n5 + n6 + n19) +
      (28 + q15 + q19 + q23) + (38 + ovar) + m63 ≤
    182 + 2 * (u15 + 2 * u19 + 4 * u23 + c4 + c5 + c6 + 2 * c19 +
      v0 + v1 + v2 + v3 + 2 * v4 + 2 * v5 + 4 * v6) + ovar + m63 := by
  have hn_hi : 4 * (n6 + n19) ≤ 52 + (c5 + c6 + 2 * c19) + (v2 + v3) + 2 * v5 := by clear h4 h5 hq15 hq19 hq23; omega
  have hq19' : 8 * q19 ≤ 35 + 2 * u19 + c4 + v1 + 2 * v4 := by clear h5 h6 h19 hn_hi hq15 hq23; omega
  have hq23' : 8 * q23 ≤ 104 + 4 * u23 + (c5 + c6 + 2 * c19) + (v2 + v3) + 2 * v5 + 4 * v6 := by
    clear h4 h5 h6 h19 hq15 hq19 hq19'; generalize c5 + c6 + 2 * c19 = cc at *; generalize v2 + v3 = vv at *; omega
  have hn_lo : 8 * (n4 + n5) ≤ 88 + 4 * (c4 + (c5 + c6 + 2 * c19)) + 4 * (v0 + v1 + (v2 + v3)) := by
    clear h6 h19 hn_hi hq15 hq19 hq23 hq19' hq23'; omega
  have hq_all : 8 * (q15 + q19 + q23) ≤ 148 + (u15 + 2 * u19 + 4 * u23) +
      (c4 + (c5 + c6 + 2 * c19)) + (v0 + v1 + (v2 + v3)) + (2 * v4 + 2 * v5 + 4 * v6) := by
    have := Nat.add_le_add (Nat.add_le_add hq15 hq19') hq23'
    clear h4 h5 h6 h19 hn_hi hq15 hq19 hq23 hq19' hq23' hn_lo
    generalize c5 + c6 + 2 * c19 = cc at *; generalize v2 + v3 = vv at *; omega
  have hv_le : 8 * (v0 + v1 + v2 + v3 + v4 + v5 + v6) ≤ 8 * (v0 + v1 + (v2 + v3)) + 4 * (2 * v4 + 2 * v5 + 4 * v6) := by
    clear h4 h5 h6 h19 hn_hi hq15 hq19 hq23 hq19' hq23' hn_lo hq_all; omega
  clear h4 h5 h6 h19 hq15 hq19 hq23 hq19' hq23'
  have hre : u15 + 2 * u19 + 4 * u23 + c4 + c5 + c6 + 2 * c19 + v0 + v1 + v2 + v3 + 2 * v4 + 2 * v5 + 4 * v6 =
      (u15 + 2 * u19 + 4 * u23) + (c4 + (c5 + c6 + 2 * c19)) + (v0 + v1 + (v2 + v3)) + (2 * v4 + 2 * v5 + 4 * v6) := by
    clear hn_hi hn_lo hq_all hv_le; generalize u15 + 2 * u19 + 4 * u23 = uu; omega
  have hn_hi2 : 8 * (n6 + n19) ≤ 104 + 2 * (c4 + (c5 + c6 + 2 * c19)) + 2 * (v0 + v1 + (v2 + v3)) + 2 * (2 * v4 + 2 * v5 + 4 * v6) := by
    clear hn_lo hq_all hv_le hre; generalize c5 + c6 + 2 * c19 = cc at *; generalize v2 + v3 = vv at *; omega
  rw [hre, Nat.add_assoc (n4 + n5) n6 n19, Nat.add_assoc 28 q15 q19, Nat.add_assoc 28 (q15 + q19) q23]; clear hre hn_hi
  generalize u15 + 2 * u19 + 4 * u23 = U at *; generalize c4 + (c5 + c6 + 2 * c19) = C at *
  generalize v0 + v1 + (v2 + v3) = VL at *; generalize 2 * v4 + 2 * v5 + 4 * v6 = VH at *
  generalize v0 + v1 + v2 + v3 + v4 + v5 + v6 = VR at *
  generalize n4 + n5 = NL at *; generalize n6 + n19 = NH at *; generalize q15 + q19 + q23 = QS at *; omega

set_option maxHeartbeats 400000 in
theorem deserPoolPredCore_pe_se_floor {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : DeserPoolPredCore gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se) :
    9500000 + remPhys ≤ pe ∧ 6400 * 200 + remSlots6400 ≤ 6400 * se := by
  obtain ⟨_, _, _, _, _, hwf, tagOf, ru, cuL, cu15, cu19, m63, _, hcaps, hmc, hp, hs⟩ := h
  obtain ⟨_, _, _, _, _, _, hother, hmed⟩ := hcaps
  obtain ⟨z0, z1, z2, z3, z4, z5, z6⟩ := leafCountSum_zero_fin
  have s0 := (leafCountSum_split cuL 0).trans (by rw [z0]); have s1 := (leafCountSum_split cuL 1).trans (by rw [z1])
  have s2 := (leafCountSum_split cuL 2).trans (by rw [z2]); have s3 := (leafCountSum_split cuL 3).trans (by rw [z3])
  have s4 := (leafCountSum_split cuL 4).trans (by rw [z4]); have s5 := (leafCountSum_split cuL 5).trans (by rw [z5])
  have s6 := (leafCountSum_split cuL 6).trans (by rw [z6])
  have b0 := leafVar_cost_le cuL 0 (by omega); have b1 := leafVar_cost_le cuL 1 (by omega)
  have b2 := leafVar_cost_le cuL 2 (by omega); have b3 := leafVar_cost_le cuL 3 (by omega)
  have b4 := leafVar_cost_le cuL 4 (by omega); have b5 := leafVar_cost_le cuL 5 (by omega)
  have b6 := leafVar_cost_le cuL 6 (by omega)
  change (594 * 1) * _ ≤ _ ∧ (1854 * 1) * _ ≤ _ at b0 b1 b2 b3
  change (594 * 2) * _ ≤ _ ∧ (1854 * 2) * _ ≤ _ at b4 b5; change (594 * 4) * _ ≤ _ ∧ (1854 * 4) * _ ≤ _ at b6
  have hn15_4 : 2 * maxN15At cuL cu15 4 ≤ 11 + cu15 4 + leafVarAt cuL 1 := by
    unfold maxN15At; simp only [↓reduceIte]; rw [s1]; have := Nat.mul_div_le (cu15 4 + (9 + leafVarAt cuL 1)) 2; omega
  have hn15_5 : 2 * maxN15At cuL cu15 5 ≤ 11 + cu15 5 + leafVarAt cuL 3 := by
    unfold maxN15At; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [s3]; have := Nat.mul_div_le (cu15 5 + (9 + leafVarAt cuL 3)) 2; omega
  have hn15_6 : 4 * maxN15At cuL cu15 6 ≤ 13 + cu15 6 + leafVarAt cuL 2 := by
    unfold maxN15At; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [s2]; have := Nat.mul_div_le (cu15 6 + (9 + leafVarAt cuL 2)) 4; omega
  have hn19_6 : 4 * maxN19 cuL cu15 cu19 ≤ 39 + 2 * cu19 + cu15 5 + leafVarAt cuL 3 + 2 * leafVarAt cuL 5 := by
    unfold maxN19; rw [s5]; have := Nat.mul_div_le (cu19 + maxN15At cuL cu15 5 + (12 + leafVarAt cuL 5)) 2; omega
  have hr15 : maxMedRootSlots ru cuL cu15 cu19 15 = ru 15 + 9 + leafVarAt cuL 0 := by unfold maxMedRootSlots; simp only [↓reduceIte]; rw [s0, ← Nat.add_assoc]
  have hr19 : maxMedRootSlots ru cuL cu15 cu19 19 = ru 19 + maxN15At cuL cu15 4 + 12 + leafVarAt cuL 4 := by unfold maxMedRootSlots; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [s4, ← Nat.add_assoc]
  have hr23 : maxMedRootSlots ru cuL cu15 cu19 23 = ru 23 + maxN15At cuL cu15 6 + maxN19 cuL cu15 cu19 + 13 + leafVarAt cuL 6 := by unfold maxMedRootSlots; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [s6, ← Nat.add_assoc]
  have hQ_le : maxMedRootSlots ru cuL cu15 cu19 15 + 2 * maxMedRootSlots ru cuL cu15 cu19 19 + 4 * maxMedRootSlots ru cuL cu15 cu19 23 ≤ 148 + deserQv ru cuL cu15 cu19 := by
    unfold deserQv; rw [hr15, hr19, hr23]; clear s0 s1 s2 s3 s4 s5 s6 b0 b1 b2 b3 b4 b5 b6 hn15_5 hmc hp hs hother hmed hwf; omega
  have hm15 := hmed 15 (by simp); have hm19 := hmed 19 (by simp); have hm23 := hmed 23 (by simp)
  have hw_med : medSlotWeight 15 = 512 ∧ maxMedSlab 15 = 16384 ∧ medSlotWeight 19 = 1024 ∧ maxMedSlab 19 = 32768 ∧ medSlotWeight 23 = 2048 ∧ maxMedSlab 23 = 65536 := by decide
  rw [hw_med.1, hw_med.2.1] at hm15; rw [hw_med.2.2.1, hw_med.2.2.2.1] at hm19; rw [hw_med.2.2.2.2.1, hw_med.2.2.2.2.2] at hm23
  have hmp_le : newMedPhysSum gid0 st ≤ 114688 + 512 * (maxMedRootSlots ru cuL cu15 cu19 15 + 2 * maxMedRootSlots ru cuL cu15 cu19 19 + 4 * maxMedRootSlots ru cuL cu15 cu19 23) := by
    unfold newMedPhysSum; clear s0 s1 s2 s3 s4 s5 s6 b0 b1 b2 b3 b4 b5 b6 hn15_4 hn15_5 hn15_6 hn19_6 hr15 hr19 hr23 hQ_le hmc hp hs; omega
  have hc15 := medCount_4096_le_phys hwf (by decide : isMedSc 15 = true)
  have hc19 := medCount_4096_le_phys hwf (by decide : isMedSc 19 = true)
  have hc23 := medCount_4096_le_phys hwf (by decide : isMedSc 23 = true)
  have hmc_s6400 : 12800 * newMedCountSum gid0 st ≤ 358400 + 1600 * (maxMedRootSlots ru cuL cu15 cu19 15 + 2 * maxMedRootSlots ru cuL cu15 cu19 19 + 4 * maxMedRootSlots ru cuL cu15 cu19 23) := by
    unfold newMedCountSum; unfold newMedPhysSum at hmp_le; clear s0 s1 s2 s3 s4 s5 s6 b0 b1 b2 b3 b4 b5 b6 hn15_4 hn15_5 hn15_6 hn19_6 hr15 hr19 hr23 hQ_le hm15 hm19 hm23 hmc hp hs; omega
  have hO_split : sumBelow (maxOtherRootCount ru) 48 = 38 + deserOvar ru := by
    unfold deserOvar; rw [← otherRootConst_sum48, ← sumBelow_add]; refine sumBelow_congr 48 fun r _ => ?_
    unfold maxOtherRootCount; by_cases h7 : r < 7; · simp [h7]
    · simp only [h7, ↓reduceIte]; cases isOtherRootSc r <;> simp
  have hl7_sum : sumBelow (fun t => leafCountSumAt cuL t) 7 = 73 + (leafVarAt cuL 0 + leafVarAt cuL 1 + leafVarAt cuL 2 + leafVarAt cuL 3 + leafVarAt cuL 4 + leafVarAt cuL 5 + leafVarAt cuL 6) := by
    change 0 + leafCountSumAt cuL 0 + leafCountSumAt cuL 1 + leafCountSumAt cuL 2 + leafCountSumAt cuL 3 + leafCountSumAt cuL 4 + leafCountSumAt cuL 5 + leafCountSumAt cuL 6 = _
    rw [s0, s1, s2, s3, s4, s5, s6]; clear * -; omega
  have hmng_le : maxNewGroups ru cuL cu15 cu19 m63 ≤ 182 + 2 * deserQv ru cuL cu15 cu19 + deserOvar ru + m63 := by
    unfold maxNewGroups deserQv; dsimp only; rw [hl7_sum, hO_split]
    exact mng_qv_linear hn15_4 hn15_5 hn15_6 hn19_6 (hr15 ▸ Nat.mul_div_le _ 8) (hr19 ▸ Nat.mul_div_le _ 4) (hr23 ▸ Nat.mul_div_le _ 2)
  have hop_p : newOtherPhysSum gid0 st + 41 * deserOvar ru + 594 * (ru 15 + 2 * ru 19 + 4 * ru 23) ≤ sumBelow (fun r => rootPaidPhys r * ru r) 48 + sumBelow maxOtherSlabPhys 48 := by
    unfold newOtherPhysSum deserOvar
    have hm3 := sumBelow_med3 (fun r => if r = 15 then 594 * ru 15 else if r = 19 then 1188 * ru 19 else 2376 * ru 23)
    simp only [↓reduceIte, Nat.reduceEqDiff] at hm3
    rw [show 594 * (ru 15 + 2 * ru 19 + 4 * ru 23) = 594 * ru 15 + 1188 * ru 19 + 2376 * ru 23 by omega, ← hm3, sumBelow_mul 41 _ 48, ← sumBelow_add, ← sumBelow_add, ← sumBelow_add]
    refine sumBelow_mono 48 fun r hr => ?_
    by_cases h7 : r < 7
    · by_cases ho : isOtherRootSc r = true
      · have hrp0 := (hother r hr ho).1; unfold otherSlotPhys maxOtherSlabPhys at hrp0
        simp only [h7, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hrp0; unfold maxOtherSlabPhys
        simp [h7, ho, Nat.le_zero.mp hrp0, show r ≠ 15 by omega, show r ≠ 19 by omega, show r ≠ 23 by omega]
      · unfold maxOtherSlabPhys; simp [h7, Bool.eq_false_iff.mpr ho, show r ≠ 15 by omega, show r ≠ 19 by omega, show r ≠ 23 by omega]
    · by_cases hm : isMedSc r = true
      · have hno : isOtherRootSc r = false := by unfold isOtherRootSc; simp [hm]
        rcases (isMedSc_iff r).mp hm with rfl | rfl | rfl <;> (unfold rootPaidPhys maxOtherSlabPhys isMedSc medQuanta; simp [hno])
      · have ho : isOtherRootSc r = true := by unfold isOtherRootSc; simp [decide_eq_true hr, hm]
        have hrp := (hother r hr ho).1; unfold otherSlotPhys at hrp; unfold rootPaidPhys
        have hne : r ≠ 15 ∧ r ≠ 19 ∧ r ≠ 23 := ⟨fun e => by subst e; simp [isMedSc] at hm, fun e => by subst e; simp [isMedSc] at hm, fun e => by subst e; simp [isMedSc] at hm⟩
        clear * - h7 hr hm ho hrp hne
        rcases (by omega : r = 7 ∨ r = 8 ∨ r = 9 ∨ (r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9)) with rfl | rfl | rfl | ⟨n7, n8, n9⟩
        · simp [ho, maxOtherSlabPhys] at hrp ⊢; have := Nat.mul_div_le (ru 7) 31; omega
        · simp [ho, maxOtherSlabPhys] at hrp ⊢; have := Nat.mul_div_le (ru 8) 28; omega
        · simp [ho, maxOtherSlabPhys] at hrp ⊢; have := Nat.mul_div_le (ru 9) 24; omega
        · simp only [h7, n7, n8, n9, ho, hm, Bool.false_eq_true, hr, hne.1, hne.2.1, hne.2.2, ↓reduceIte, Nat.add_mul] at hrp ⊢; omega
  have hop_s : 12800 * newOtherCountSum gid0 st + 128 * deserOvar ru + 1854 * (ru 15 + 2 * ru 19 + 4 * ru 23) ≤ sumBelow (fun r => rootPaidS6400 r * ru r) 48 + sumBelow maxOtherSlabS6400 48 := by
    unfold newOtherCountSum deserOvar
    have hm3 := sumBelow_med3 (fun r => if r = 15 then 1854 * ru 15 else if r = 19 then 3708 * ru 19 else 7416 * ru 23)
    simp only [↓reduceIte, Nat.reduceEqDiff] at hm3
    rw [show 1854 * (ru 15 + 2 * ru 19 + 4 * ru 23) = 1854 * ru 15 + 3708 * ru 19 + 7416 * ru 23 by omega, ← hm3, sumBelow_mul 128 _ 48, sumBelow_mul 12800 _ 48, ← sumBelow_add, ← sumBelow_add, ← sumBelow_add]
    refine sumBelow_mono 48 fun r hr => ?_
    by_cases h7 : r < 7
    · by_cases ho : isOtherRootSc r = true
      · have hrc0 := (hother r hr ho).2.2; unfold maxOtherRootCount at hrc0; simp [h7] at hrc0; unfold maxOtherSlabS6400
        simp [h7, show ¬ 7 ≤ r by omega, ho, hrc0, show r ≠ 15 by omega, show r ≠ 19 by omega, show r ≠ 23 by omega]
      · unfold maxOtherSlabS6400; simp [h7, show ¬ 7 ≤ r by omega, Bool.eq_false_iff.mpr ho, show r ≠ 15 by omega, show r ≠ 19 by omega, show r ≠ 23 by omega]
    · by_cases hm : isMedSc r = true
      · have hno : isOtherRootSc r = false := by unfold isOtherRootSc; simp [hm]
        rcases (isMedSc_iff r).mp hm with rfl | rfl | rfl <;> (unfold rootPaidS6400 maxOtherSlabS6400 isMedSc medQuanta; simp [hno])
      · have ho : isOtherRootSc r = true := by unfold isOtherRootSc; simp [decide_eq_true hr, hm]
        have hrc := (hother r hr ho).2.1; unfold otherSlotS6400 at hrc; unfold rootPaidS6400
        have hne : r ≠ 15 ∧ r ≠ 19 ∧ r ≠ 23 := ⟨fun e => by subst e; simp [isMedSc] at hm, fun e => by subst e; simp [isMedSc] at hm, fun e => by subst e; simp [isMedSc] at hm⟩
        clear * - h7 hr hm ho hrc hne
        rcases (by omega : r = 7 ∨ r = 8 ∨ r = 9 ∨ (r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9)) with rfl | rfl | rfl | ⟨n7, n8, n9⟩
        · simp [ho, maxOtherSlabS6400] at hrc ⊢; have := Nat.mul_div_le (ru 7) 31; omega
        · simp [ho, maxOtherSlabS6400] at hrc ⊢; have := Nat.mul_div_le (ru 8) 28; omega
        · simp [ho, maxOtherSlabS6400] at hrc ⊢; have := Nat.mul_div_le (ru 9) 24; omega
        · simp only [h7, n7, n8, n9, ho, hm, Bool.false_eq_true, hr, hne.1, hne.2.1, hne.2.2, ↓reduceIte] at hrc ⊢; omega
  rw [maxOtherSlabPhys_sum48] at hop_p; rw [maxOtherSlabS6400_sum48] at hop_s
  have hcp_qv : 594 * deserQv ru cuL cu15 cu19 + newOtherPhysSum gid0 st + 41 * deserOvar ru + 41 * m63 ≤ capsPaidPhys ru cuL cu15 cu19 m63 + 14671872 := by
    unfold capsPaidPhys deserQv; change _ ≤ _ + (0 + _ + _ + _ + _ + _ + _ + _) + _ + _ + _ + _; dsimp only
    have p0 := b0.1; have p1 := b1.1; have p2 := b2.1; have p3 := b3.1; have p4 := b4.1; have p5 := b5.1; have p6 := b6.1
    clear * - p0 p1 p2 p3 p4 p5 p6 hop_p; omega
  have hcs_qv : 1854 * deserQv ru cuL cu15 cu19 + 12800 * newOtherCountSum gid0 st + 128 * deserOvar ru + 128 * m63 ≤ capsPaidS6400 ru cuL cu15 cu19 m63 + 486400 := by
    unfold capsPaidS6400 deserQv; change _ ≤ _ + (0 + _ + _ + _ + _ + _ + _ + _) + _ + _ + _ + _; dsimp only
    have p0 := b0.2; have p1 := b1.2; have p2 := b2.2; have p3 := b3.2; have p4 := b4.2; have p5 := b5.2; have p6 := b6.2
    clear * - p0 p1 p2 p3 p4 p5 p6 hop_s; omega
  have hwp : DESER_WARMUP_PHYS = 25165824 := rfl; have hws : DESER_WARMUP_SLOTS64 = 32768 := rfl
  rw [hwp] at hp; rw [hws] at hs
  clear * - hmc hp hs hQ_le hmp_le hmc_s6400 hmng_le hcp_qv hcs_qv
  generalize st.metaAreas.length - ma0 = dma at hmc hp hs
  generalize deserQv ru cuL cu15 cu19 = qv at hQ_le hmp_le hmc_s6400 hmng_le hcp_qv hcs_qv
  generalize maxMedRootSlots ru cuL cu15 cu19 15 + 2 * maxMedRootSlots ru cuL cu15 cu19 19 + 4 * maxMedRootSlots ru cuL cu15 cu19 23 = qtot at hQ_le hmp_le hmc_s6400
  generalize deserOvar ru = ovar at hmng_le hcp_qv hcs_qv
  generalize capsPaidPhys ru cuL cu15 cu19 m63 = cpp at hp hcp_qv; generalize capsPaidS6400 ru cuL cu15 cu19 m63 = cps at hs hcs_qv
  have hdma_p : 4096 * dma ≤ 12288 + 82 * qv + 41 * ovar + 41 * m63 := by clear hp hs hcp_qv hcs_qv hQ_le hmp_le hmc_s6400; omega
  have hdma_s : 12800 * dma ≤ 38400 + 254 * qv + 128 * ovar + 128 * m63 := by clear hp hs hcp_qv hcs_qv hQ_le hmp_le hmc_s6400 hdma_p; omega
  clear hmc hmng_le; exact ⟨by omega, by omega⟩

theorem deserPoolPred_pe_se_floor {gid0 ma0 m0 remPhys remSlots6400 : Nat}
    {st : MallocngState} {pa pe sa se : Nat}
    (h : DeserPoolPred gid0 ma0 m0 remPhys remSlots6400 st pa pe sa se) :
    9500000 + remPhys ≤ pe ∧ 6400 * 200 + remSlots6400 ≤ 6400 * se :=
  deserPoolPredCore_pe_se_floor h.1

end LibsignalBinary.Proofs.Protocol.PoolAlloc5b
