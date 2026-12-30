/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Mallocng.Generated.PosixMemalignDecomp

/-!
# Base Contracts, Arithmetic Helpers, & V4 `posix_memalign` Lifters (`AlignedAllocBase`)

Defines the non-OOM AAPCS64 contracts (`alignedAllocNonOomSpec`, `posixMemalignUninitNonOomSpec`,
`posixMemalignNonOomSpec`, plus heap-stepping and open-state variants), pure arithmetic/layout
helpers for `aligned_alloc`, and ProofLib V4 `posix_memalignAtom` lifters from any
`alignedAllocNonOomSpec` contract.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.Generated.PosixMemalignDecomp

/-! ## 1. Power-of-Two Alignment Predicate & AAPCS64 Contracts for `aligned_alloc` & `posix_memalign` -/

/-- Valid power-of-two alignment supported on the slotted `aligned_alloc` / `posix_memalign`
    path (`a ∈ {1, 2, 4, 8, 16, 32, ..., 65536}`). -/
@[expose] def IsPow2Align (a : Nat) : Prop :=
  1 ≤ a ∧ a ≤ 65536 ∧ ∃ k : Nat, a = 2 ^ k

/-- Effective underlying `malloc` request size `req + max align 16 - 16` used by
    `aligned_alloc(align, req)`. -/
@[expose] def alignedAllocEffReq (align req : Nat) : Nat :=
  req + Nat.max align 16 - 16

@[simp] theorem alignedAllocEffReq_of_le16 {align req : Nat} (h : align ≤ 16) :
    alignedAllocEffReq align req = req := by
  unfold alignedAllocEffReq Nat.max; omega

theorem alignedAllocEffReq_of_ge16 {align req : Nat} (h : 16 ≤ align) :
    alignedAllocEffReq align req = req + align - 16 := by
  unfold alignedAllocEffReq Nat.max; omega

theorem alignedAllocEffReq_ge {align req : Nat} : req ≤ alignedAllocEffReq align req := by
  unfold alignedAllocEffReq Nat.max; omega

theorem IsPow2Align.of_pow2 {k : Nat} (hk : k ≤ 16) : IsPow2Align (2 ^ k) := by
  refine ⟨Nat.one_le_two_pow, ?_, k, rfl⟩
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk) (by decide)

theorem IsPow2Align.of_le16 {a : Nat}
    (ha : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 ∨ a = 16) : IsPow2Align a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact IsPow2Align.of_pow2 (k := 0) (by decide)
  · exact IsPow2Align.of_pow2 (k := 1) (by decide)
  · exact IsPow2Align.of_pow2 (k := 2) (by decide)
  · exact IsPow2Align.of_pow2 (k := 3) (by decide)
  · exact IsPow2Align.of_pow2 (k := 4) (by decide)

theorem IsPow2Align.of_eq8_or_eq16 {a : Nat} (ha : a = 8 ∨ a = 16) :
    IsPow2Align a ∧ 8 ≤ a := by
  rcases ha with rfl | rfl
  · exact ⟨IsPow2Align.of_pow2 (k := 3) (by decide), by decide⟩
  · exact ⟨IsPow2Align.of_pow2 (k := 4) (by decide), by decide⟩

theorem IsPow2Align.exists_exp_le16 {a : Nat} (h : IsPow2Align a) :
    ∃ k : Nat, k ≤ 16 ∧ a = 2 ^ k := by
  obtain ⟨_, hle, k, rfl⟩ := h
  refine ⟨k, ?_, rfl⟩
  exact Classical.byContradiction fun hgt => by
    have h17 : 17 ≤ k := by omega
    have hpow : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) h17
    omega

theorem IsPow2Align.and_sub_one {a : Nat} (h : IsPow2Align a) : a &&& (a - 1) = 0 := by
  obtain ⟨k, _, rfl⟩ := h.exists_exp_le16
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem IsPow2Align.of_and_sub_one {a : Nat} (h1 : 1 ≤ a) (hle : a ≤ 65536)
    (hand : a &&& (a - 1) = 0) : IsPow2Align a := by
  refine ⟨h1, hle, ?_⟩
  suffices ∀ n : Nat, 1 ≤ n → n &&& (n - 1) = 0 → ∃ k : Nat, n = 2 ^ k from this a h1 hand
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hland
    by_cases hne1 : n = 1
    · exact ⟨0, hne1⟩
    · by_cases heven : n % 2 = 0
      · have hm_pos : 1 ≤ n / 2 := by omega
        have hm_lt : n / 2 < n := by omega
        have hsub_div : (n - 1) / 2 = n / 2 - 1 := by omega
        have hland_div : (n / 2) &&& (n / 2 - 1) = 0 := by
          have h := congrArg (· / 2) hland
          rw [Nat.and_div_two_pow (n := 1)] at h
          simp only [Nat.pow_one, Nat.zero_div, hsub_div] at h
          exact h
        obtain ⟨k, hk⟩ := ih (n / 2) hm_lt hm_pos hland_div
        exact ⟨k + 1, by rw [Nat.pow_succ, ← hk]; omega⟩
      · exfalso
        have hm_pos : 1 ≤ n / 2 := by omega
        have hsub_div : (n - 1) / 2 = n / 2 := by omega
        have h := congrArg (· / 2) hland
        rw [Nat.and_div_two_pow (n := 1)] at h
        simp only [Nat.pow_one, Nat.zero_div, hsub_div, Nat.and_self] at h
        omega

/-- Granularity-parameterized pure state-transition relation for slotted `aligned_alloc(align, req)`
    (`req' = alignedAllocEffReq align req < MMAP_THRESHOLD`). -/
@[expose] def AlignedSlottedOpenIdStepAt (vg : VaGranularity) (fastSmall : Bool)
    (align req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (allocId physRem slotsRem : Nat) : Prop :=
  let req' := alignedAllocEffReq align req
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧ st.nextAllocId ≤ allocId ∧ st''.nextAllocId = allocId + 1 ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    allocId = st'.nextAllocId ∧ sc < 48 ∧ SlottedSizeClassChoice req' sc ∧
    Pure.AllocSlotPostOk sc req' st' gPos ∧
    AllocSlotExtraPost fastSmall sc req' st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < Pure.sizeClassUnits sc ∧ (align ≤ 16 → off < 256) ∧ SlottedBumpUsageGuard st req' sc) ∧
    16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

/-- Open-state (ID-erased) pure state-transition relation for slotted `aligned_alloc(align, req)`. -/
@[expose] def AlignedSlottedOpenStepAt (vg : VaGranularity) (fastSmall : Bool)
    (align req physBudget slotsBudget : Nat)
    (st st'' : Pure.MallocngState) (physRem slotsRem : Nat) : Prop :=
  let req' := alignedAllocEffReq align req
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    sc < 48 ∧ SlottedSizeClassChoice req' sc ∧ Pure.AllocSlotPostOk sc req' st' gPos ∧
    AllocSlotExtraPost fastSmall sc req' st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < Pure.sizeClassUnits sc ∧ (align ≤ 16 → off < 256) ∧ SlottedBumpUsageGuard st req' sc) ∧
    16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc := { g with availMask := Pure.popLowestBit32 g.availMask
                                        slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

theorem AlignedSlottedOpenIdStepAt.to_step {vg : VaGranularity} {fastSmall : Bool}
    {align req physBudget slotsBudget allocId physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (h : AlignedSlottedOpenIdStepAt vg fastSmall align req physBudget slotsBudget st st'' allocId physRem slotsRem) :
    AlignedSlottedOpenStepAt vg fastSmall align req physBudget slotsBudget st st'' physRem slotsRem := by
  obtain ⟨h1, h2, h3, h4, _, _, sc, gPos, st', hgPos, off, _, hsc, hch, hok, hex, hoff, hfit, hst⟩ := h
  exact ⟨h1, h2, h3, h4, sc, gPos, st', hgPos, off, hsc, hch, hok, hex, hoff, hfit, hst⟩

theorem AlignedSlottedOpenIdStepAt.to_slotted_of_le16 {vg : VaGranularity} {fastSmall : Bool}
    {align req physBudget slotsBudget allocId physRem slotsRem : Nat} {st st'' : Pure.MallocngState}
    (hale : align ≤ 16)
    (h : AlignedSlottedOpenIdStepAt vg fastSmall align req physBudget slotsBudget st st'' allocId physRem slotsRem) :
    SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem := by
  dsimp only [AlignedSlottedOpenIdStepAt] at h
  rw [alignedAllocEffReq_of_le16 hale] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, sc, gPos, st', hgPos, off, h7, hsc, hch, hok, hex, ⟨_, h256, hbump⟩, hfit, hst⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, sc, gPos, st', hgPos, off, h7, hsc, hch, hok, hex, ⟨h256 hale, hbump⟩, hfit, hst⟩

/-- Non-OOM AAPCS64 `aligned_alloc(align, req)` contract for arbitrary power-of-two `align ≤ 65536`
    on the slotted path (`req' = req + max align 16 - 16 ≤ maxReq`). -/
@[expose] def alignedAllocPow2NonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x0.toNat; let req := rb.x1.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ maxReq ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    let req' := alignedAllocEffReq align req
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')

#derive_abi_frames alignedAllocPow2NonOomSpec

/-- Heap-stepping generalized `aligned_alloc(align, req)` contract (`heapIn → heapOut`). -/
@[expose] def alignedAllocPow2StepSpec (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocPow2NonOomSpec heapIn block physAvail slotsAvail maxReq stackNeed).pre
  post := (alignedAllocPow2NonOomSpec heapOut block physAvail slotsAvail maxReq stackNeed).post

@[simp] theorem alignedAllocPow2StepSpec_self (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa maxReq sn : Nat) :
    alignedAllocPow2StepSpec heap heap block pa sa maxReq sn =
      alignedAllocPow2NonOomSpec heap block pa sa maxReq sn := rfl

#derive_abi_frames alignedAllocPow2StepSpec

/-- ID-exposing open-state `aligned_alloc(align, req)` contract for arbitrary power-of-two
    `align ≤ 65536` (`1 ≤ req`, `alignedAllocEffReq align req < MMAP_THRESHOLD`) at `vg`. -/
@[expose] def alignedAllocPow2OpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat
    let req' := alignedAllocEffReq align req
    (match fastSmall with
     | false =>
       ⌜IsPow2Align align ∧
         1 ≤ req ∧ req' < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req' ≤ physBudget ∧ Pure.mallocSlotsCost req' ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝
     | true =>
       ⌜IsPow2Align align ∧
         1 ≤ req ∧ req' < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req' sc → AllocSlotFastSmallPre sc req' st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        AlignedSlottedOpenIdStepAt vg fastSmall align req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocPow2OpenIdSpecAt

/-- Open-state `aligned_alloc(align, req)` contract for arbitrary power-of-two `align ≤ 65536` at `vg`. -/
@[expose] def alignedAllocPow2OpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocPow2OpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        AlignedSlottedOpenStepAt vg fastSmall align req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocPow2OpenSpecAt

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToUninit memptr 8`
    for arbitrary power-of-two `align` (`8 ≤ align ≤ 65536`), storing `ptr` at `memptr` and returning `0`. -/
@[expose] def posixMemalignUninitPow2NonOomSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2Align align ∧ 8 ≤ align ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req' ≤ maxReq ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
    ptsToUninit memptr 8 ∗ heap physAvail slotsAvail
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    let req' := alignedAllocEffReq align req
    ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ (ptr : BitVec 64),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')

#derive_abi_frames posixMemalignUninitPow2NonOomSpec

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToU64 memptr .full oldVal`
    for arbitrary power-of-two `align` (`8 ≤ align ≤ 65536`). -/
@[expose] def posixMemalignPow2NonOomSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    let req' := alignedAllocEffReq align req
    ⌜IsPow2Align align ∧ 8 ≤ align ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req' ≤ maxReq ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
    ptsToU64 memptr .full oldVal ∗ heap physAvail slotsAvail
  post := (posixMemalignUninitPow2NonOomSpec heap block physAvail slotsAvail maxReq stackNeed).post

#derive_abi_frames posixMemalignPow2NonOomSpec

/-- Non-OOM AAPCS64 `aligned_alloc(align, req)` contract for `align ∈ {1, 2, 4, 8, 16}`. -/
@[expose] def alignedAllocNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x0.toNat; let req := rb.x1.toNat
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧ 1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x0.toNat; let req := rb.x1.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames alignedAllocNonOomSpec

/-- Heap-stepping `aligned_alloc(align, req)` contract (`heapIn → heapOut`). -/
@[expose] def alignedAllocStepSpec (heapIn heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocNonOomSpec heapIn block physAvail slotsAvail maxReq stackNeed).pre
  post := (alignedAllocNonOomSpec heapOut block physAvail slotsAvail maxReq stackNeed).post

@[simp] theorem alignedAllocStepSpec_self (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa maxReq sn : Nat) :
    alignedAllocStepSpec heap heap block pa sa maxReq sn = alignedAllocNonOomSpec heap block pa sa maxReq sn := rfl

#derive_abi_frames alignedAllocStepSpec

/-- ID-exposing open-state `aligned_alloc(align, req)` contract (`1 ≤ req < MMAP_THRESHOLD`) at `vg`. -/
@[expose] def alignedAllocOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb0 =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat
    (match fastSmall with
     | false =>
       ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
         1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝
     | true =>
       ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
         1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
         (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
         4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocOpenIdSpecAt

/-- Open-state `aligned_alloc(align, req)` contract (`1 ≤ req < MMAP_THRESHOLD`) at `vg`. -/
@[expose] def alignedAllocOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false) : AbiSpec where
  stackNeed := stackNeed
  pre := (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre
  post := fun rb0 rb' =>
    let align := rb0.x0.toNat; let req := rb0.x1.toNat; let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        SlottedOpenStepAt vg fastSmall req physBudget slotsBudget st st'' physRem slotsRem⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames alignedAllocOpenSpecAt

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToUninit memptr 8`
    for `align ∈ {8, 16}`, storing `ptr` at `memptr` and returning `0`. -/
@[expose] def posixMemalignUninitNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit memptr 8 ∗ heap physAvail slotsAvail
  post := fun rb rb' =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜rb'.x0 = 0#64⌝ ∗
    ∃ₛ (ptr : BitVec 64),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames posixMemalignUninitNonOomSpec

/-- Non-OOM AAPCS64 `posix_memalign(memptr, align, req)` contract over `ptsToU64 memptr .full oldVal`. -/
@[expose] def posixMemalignNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0; let align := rb.x1.toNat; let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToU64 memptr .full oldVal ∗ heap physAvail slotsAvail
  post := (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq stackNeed).post

#derive_abi_frames posixMemalignNonOomSpec

/-! ## 2. Pure Arithmetic & `tpidr` Extraction Helpers -/

theorem mod_align_of_mod16 {n align : Nat} (h16 : n % 16 = 0)
    (ha : align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) : n % align = 0 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

theorem sp_sub32_al16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hle : 32 ≤ sp.toNat) :
    (sp - 32#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ sp.toNat; omega)), BitVec.toNat_ofNat]; omega

theorem stack32_split (sp' : BitVec 64) :
    ptsToUninit sp' 32 = (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16) :=
  ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)

theorem and_0xf_zero_aa {v : BitVec 64} (h : v.toNat % 16 = 0) : v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; change (v.toNat &&& (2 ^ 4 - 1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, h]

theorem neg_and_0xf_zero_aa {v : BitVec 64} (h : v.toNat % 16 = 0) : (0#64 - v) &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq; have hv_lt := v.isLt
  have hm : (0#64 - v).toNat % 16 = 0 := by
    by_cases hz : v.toNat = 0
    · have hv0 : v = 0#64 := BitVec.eq_of_toNat_eq hz; subst hv0; rfl
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - v.toNat < 2 ^ 64)]; omega
  change ((0#64 - v).toNat &&& (2 ^ 4 - 1)) = 0; rw [Nat.and_two_pow_sub_one_eq_mod, hm]

/-- Duplicate persistent `tpidrOwn .discarded tp` from `MallocngHeapPAt` via `ErrnoOwn`. -/
theorem aa_mallocngHeapPAt_dup_tpidr (vg : VaGranularity) (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapPAt vg P γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeapPAt vg P γ pl pa sa := by
  rw [MallocngHeapPAt_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun tp => by sep_frame

/-- Duplicate persistent `tpidrOwn .discarded tp` from `MallocngHeapAt` via `ErrnoOwn`. -/
theorem aa_mallocngHeapAt_dup_tpidr (vg : VaGranularity) (γ : GName)
    (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapAt vg γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeapAt vg γ pl pa sa := by
  rw [MallocngHeapAt_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun tp => by sep_frame

/-- Duplicate persistent `tpidrOwn .discarded tp` from `MallocngHeap` via `ErrnoOwn`. -/
theorem mallocngHeap_dup_tpidr (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeap γ pl pa sa ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ MallocngHeap γ pl pa sa := by
  rw [MallocngHeap_eq_errno_sep]
  refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun tp => by sep_frame

/-! ## 3. V4 Generic `posix_memalignAtom` Lifters -/

private def aaV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := ccId2_1
  pre := fun args =>
    match args with
    | [.int .w64 alignBv, .int .w64 reqBv] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧ 1 ≤ req ∧ req ≤ maxReq ∧
        Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 alignBv, .int .w64 reqBv], [.int .w64 ptr] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

private def pmUninitV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := ccId3_1
  pre := fun args =>
    match args with
    | [.int .w64 memptr, .int .w64 alignBv, .int .w64 reqBv] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
        1 ≤ req ∧ req ≤ maxReq ∧
        Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      ptsToUninit memptr 8 ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 memptr, .int .w64 alignBv, .int .w64 reqBv], [.int .w64 ret0] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      ⌜ret0 = 0#64⌝ ∗
      ∃ₛ (ptr : BitVec 64),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗
        heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

private theorem posixMemalign_l2_allocas : posixMemalign_l2.allocas = [] := rfl

private def posixMemalignMaskedPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == "___errno_location" then
        (pl.veneerAt posix_memalignAtom.id 0x44).getD (pl.symAddr "___errno_location")
      else pl.symAddr s
    veneerAt := fun aid off =>
      if aid == posix_memalignAtom.id && off == 0x44 then none
      else pl.veneerAt aid off }

private theorem posixMemalign_relocs_eq :
    posix_memalignAtom.relocs =
      [⟨0x24, .call26, .sym "aligned_alloc" false, 0⟩,
       ⟨0x44, .call26, .sym "___errno_location" false, 0⟩] := by
  decide

private theorem posixMemalign_code_mask (pl : LinkPlacement) :
    CodeAtomLoaded posix_memalignAtom pl ⊢
      CodeAtomLoaded posix_memalignAtom (posixMemalignMaskedPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hReal' : codeAtomRealizesSlice posix_memalignAtom (posixMemalignMaskedPl pl) slice = true := by
    rw [← hReal]
    refine codeAtomRealizesSlice_congr posix_memalignAtom posix_memalignAtom
      (posixMemalignMaskedPl pl) pl slice rfl rfl rfl rfl ?_
    refine codeAtomRealizesWords_congr posix_memalignAtom posix_memalignAtom
      (posixMemalignMaskedPl pl) pl (pl.atomAddr posix_memalignAtom.id)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun off _ _ h => by
        exfalso; unfold relaxableAdrpAddAt at h
        have hAll : ∀ r ∈ posix_memalignAtom.relocs, r.kind ≠ .adrpHi21 := by decide
        cases hR : relocSiteAt posix_memalignAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun off _ _ h => by
        exfalso; unfold relaxableGotPairAt at h
        have hAll : ∀ r ∈ posix_memalignAtom.relocs, r.kind ≠ .adrGotPage := by decide
        cases hR : relocSiteAt posix_memalignAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun off _ _ h => by
        exfalso; unfold relaxableTlsIePairAt at h
        have hAll : ∀ r ∈ posix_memalignAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        cases hR : relocSiteAt posix_memalignAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun pc off w0 wElf => by
        rw [relocSiteAt, posixMemalign_relocs_eq]
        by_cases h24 : off = 0x24
        · subst h24
          simp [singleRelocRealizesWord, posixMemalignMaskedPl, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
        · by_cases h44 : off = 0x44
          · subst h44
            simp [singleRelocRealizesWord, posixMemalignMaskedPl, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
          · simp [beq_false_of_ne (Ne.symm h24), beq_false_of_ne (Ne.symm h44)])
      _ _ _ _
  exact pure_sepConj_intro_left hReal' (Entails.refl _)

private theorem posixMemalign_veneers_mask (pl : LinkPlacement)
    (hVen24 : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    emp ⊢ AtomVeneersLoaded posix_memalignAtom (posixMemalignMaskedPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hMem _ => ?_
  rw [posixMemalign_relocs_eq] at hMem
  rcases List.mem_cons.mp hMem with rfl | hMem
  · dsimp only [posixMemalignMaskedPl]; simpa using hVen24
  · rcases List.mem_cons.mp hMem with rfl | hMem
    · simp [posixMemalignMaskedPl]
    · cases hMem

private theorem posix_memalign_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (alignedAllocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hVen24 : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (hCallAA : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "aligned_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 alignedAllocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr posix_memalignAtom.id) ctx envCtx
      posixMemalign_cc (32 + alignedAllocStack) .sysv
      (FrameChunksAbLayout posixMemalign_hints.frameSize posixMemalign_hints.chunks)
      posixMemalign_l2 := by
  let pl' := posixMemalignMaskedPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl' :=
    Entails.trans hCode (posixMemalign_code_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded posix_memalignAtom pl' :=
    Entails.trans (by sep_frame) (posixMemalign_veneers_mask pl hVen24)
  refine posixMemalign_lowerSoundWith onExit pl' ctx envCtx
    alignedAllocStack (fun _ => alignedAllocStack)
    hCode' hVen' (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [posixMemalign_hints, List.mem_singleton] at hMem
  subst hMem
  have hCcEq : calleeCc = cc2_1 := Option.some.inj (hCc.symm.trans rfl)
  subst hCcEq
  have hSigEq : sig = CallSig.c 2 1 alignedAllocStack .sysv := Option.some.inj (hSig.symm.trans rfl)
  subst hSigEq
  refine ⟨rfl, ?_⟩
  have hRes : pl'.resolveTarget (.sym "aligned_alloc" false) 0 = pl.symAddr "aligned_alloc" := by
    simp [pl', posixMemalignMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hRes]
  exact hCallAA spec hCall

private theorem posix_memalign_wp_l2 {onExit : ProcessOutcome → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hCallAA : envCtx.calls 0 1 (aaV4Spec heap block physAvail slotsAvail maxReq))
    (memptr alignBv reqBv : BitVec 64) :
    let args := [Val.int .w64 memptr, Val.int .w64 alignBv, Val.int .w64 reqBv]
    (pmUninitV4Spec heap block physAvail slotsAvail maxReq).pre args ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg posixMemalign_l2 ab
        (fun rets => |==> (allocaRes posixMemalign_l2.allocas ab ∗
          (pmUninitV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun rets => |==> (allocaRes posixMemalign_l2.allocas ab ∗
          (pmUninitV4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun out _ => onExit out) args := by
  intro args
  dsimp only [pmUninitV4Spec, args]
  refine pure_sepConj_elim_left fun ⟨ha, _hm_nz, _hm_va, hreq_lo, hreq_hi, hpcost, hscost⟩ => ?_
  -- Block 0 (`+0x00`: `cmp x1, #7; b.ls +0x50`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [show (BitVec.ule alignBv 7#64) = false by
    have : ¬(alignBv.toNat ≤ 7) := by omega
    simp [BitVec.ule, this]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`+0x08 .. +0x2c`: arg moves, `bl aligned_alloc`, `cbz x0, +0x44`)
  wp_erased_enter_l2
  wp_erased_pure
  have ha_aa : alignBv.toNat = 1 ∨ alignBv.toNat = 2 ∨ alignBv.toNat = 4 ∨
      alignBv.toNat = 8 ∨ alignBv.toNat = 16 := by
    rcases ha with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hOr0 : ∀ v : BitVec 64, (0#64 ||| v) = v := fun _ => BitVec.zero_or
  refine Entails.trans ?_ (wpOps_cons_call_1_erased (P := ptsToUninit memptr 8)
    (QPost := fun ptr =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
        ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗
      heap (physAvail - Pure.mallocPhysCost reqBv.toNat) (slotsAvail - Pure.mallocSlotsCost reqBv.toNat))
    hCallAA ?_ ?_ ?_)
  · simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaV4Spec]
    exact Entails.trans (by sep_frame)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨ha_aa, hreq_lo, hreq_hi, hpcost, hscost⟩ (Entails.refl _)))
  · intro ptr
    simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaV4Spec]
    exact Entails.refl _
  · intro rets hne
    simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaV4Spec]
    cases rets with
    | nil => exact Entails.refl _
    | cons r rs =>
      cases rs with
      | nil =>
        cases r with
        | int w v =>
          cases w
          · exact Entails.refl _
          · exact Entails.refl _
          · exact Entails.refl _
          · exact False.elim (hne v rfl)
        | v128 _ | bool _ => exact Entails.refl _
      | cons _ _ => simp only; exact Entails.refl _
  · intro ptr
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ => ?_)
    wp_erased_pure
    wp_erased_term
    rw [show (ptr == 0#64) = false from beq_false_of_ne hptr_nz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hOr0 ptr, hOr0 memptr]
    -- Block 2 (`+0x30 .. +0x40`: `mov w0, #0; str x1, [x19]; ret`)
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans
      (show _ ⊢ ptsToUninit memptr 8 ∗ (ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗
        heap (physAvail - Pure.mallocPhysCost reqBv.toNat) (slotsAvail - Pure.mallocSlotsCost reqBv.toNat)) by sep_frame)
      (wpOps_store_uninit_u64_erased (addr := memptr) (newV := ptr) rfl rfl ?_)
    wp_erased_term
    rw [posixMemalign_l2_allocas]
    simp only [allocaRes, allocaResAux]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
    refine pure_sepConj_intro_left trivial ?_
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ (by sep_frame)

/-- Lifts any `alignedAllocNonOomSpec` contract on `pl.symAddr "aligned_alloc"` across
    `posix_memalignAtom` (`stackNeed := alignedAllocStack + 32`) with `ptsToUninit memptr 8`. -/
theorem posix_memalign_uninit_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  let aaSpec := aaV4Spec heap block physAvail slotsAvail maxReq
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callConvs := posixMemalign_ccTable
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 1 ∧ sp = aaSpec
      callsInd := fun _ _ _ => False }
  have hCallAAFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "aligned_alloc")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 alignedAllocStack .sysv) aaSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc2_1 alignedAllocStack) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [aaSpec, aaV4Spec, readCallConvArgs, cc2_1, aapcs64CallConv, alignedAllocNonOomSpec]; exact Entails.refl _)
      (fun rb rb' => by dsimp only [aaSpec, aaV4Spec, readCallConvArgs, readCallConvRets, cc2_1, aapcs64CallConv, alignedAllocNonOomSpec]; exact Entails.refl _)
      haa
  have hLower := posix_memalign_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx alignedAllocStack hcode_pm hven_pm
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallAAFn)
  have hCallAAEnv : envCtx.calls 0 1 aaSpec := ⟨rfl, rfl, rfl⟩
  let _ := hHeapTpidr
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun rb rets =>
      (pmUninitV4Spec heap block physAvail slotsAvail maxReq).post
        [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] rets)
    (by dsimp only [posixMemalignUninitNonOomSpec]; omega)
    (fun rb rb' _ => by
      dsimp only [pmUninitV4Spec, readCallConvRets, posixMemalign_cc, Arm64Loc.x0, posixMemalignUninitNonOomSpec]
      exact Entails.refl _)
    hLower
    (fun rb ab _ => by
      rw [posixMemalign_l2_allocas]
      dsimp only [posixMemalignUninitNonOomSpec, readCallConvArgs, posixMemalign_cc,
        Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, allocaRes, allocaResAux]
      refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
      exact posix_memalign_wp_l2 hCallAAEnv rb.x0 rb.x1 rb.x2)

private theorem bupd_ptsToU64_uninit_sep (p v : BitVec 64) (R : SepProp) :
    (ptsToU64 p .full v ∗ R) ⊢ |==> (ptsToUninit p 8 ∗ R) :=
  Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full p (leBytes64 v))) (bupd_frame_r _ R)

/-- Lifts any `alignedAllocNonOomSpec` contract across `posix_memalignAtom` over `ptsToU64 memptr .full oldVal`. -/
theorem posix_memalign_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.bupd_left ?_ (posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm haa hHeapTpidr
    rb0 (alignedAllocStack + 32) hsp0 (Nat.le_refl _))
  dsimp only [posixMemalignNonOomSpec, posixMemalignUninitNonOomSpec]
  let R : SepProp := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (alignedAllocStack + 32) ∗
    ⌜(rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  exact Entails.trans (by dsimp only [R]; sep_frame)
    (Entails.trans (bupd_ptsToU64_uninit_sep rb0.x0 oldVal R) (bupd_mono (by dsimp only [R]; sep_frame)))

private def aaPow2V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := ccId2_1
  pre := fun args =>
    match args with
    | [.int .w64 alignBv, .int .w64 reqBv] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      let req' := alignedAllocEffReq align req
      ⌜IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ maxReq ∧
        Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 alignBv, .int .w64 reqBv], [.int .w64 ptr] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      let req' := alignedAllocEffReq align req
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')
    | _, _ => ⌜False⌝

private def pmUninitPow2V4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail maxReq : Nat) : V4CallSpec SepProp where
  cc := ccId3_1
  pre := fun args =>
    match args with
    | [.int .w64 memptr, .int .w64 alignBv, .int .w64 reqBv] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      let req' := alignedAllocEffReq align req
      ⌜IsPow2Align align ∧ 8 ≤ align ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
        1 ≤ req ∧ req' ≤ maxReq ∧
        Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
      ptsToUninit memptr 8 ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 memptr, .int .w64 alignBv, .int .w64 reqBv], [.int .w64 ret0] =>
      let align := alignBv.toNat; let req := reqBv.toNat
      let req' := alignedAllocEffReq align req
      ⌜ret0 = 0#64⌝ ∗
      ∃ₛ (ptr : BitVec 64),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗
        heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')
    | _, _ => ⌜False⌝

private theorem posix_memalign_pow2_wp_l2 {onExit : ProcessOutcome → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq : Nat}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hCallAA : envCtx.calls 0 1 (aaPow2V4Spec heap block physAvail slotsAvail maxReq))
    (memptr alignBv reqBv : BitVec 64) :
    let args := [Val.int .w64 memptr, Val.int .w64 alignBv, Val.int .w64 reqBv]
    (pmUninitPow2V4Spec heap block physAvail slotsAvail maxReq).pre args ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg posixMemalign_l2 ab
        (fun rets => |==> (allocaRes posixMemalign_l2.allocas ab ∗
          (pmUninitPow2V4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun rets => |==> (allocaRes posixMemalign_l2.allocas ab ∗
          (pmUninitPow2V4Spec heap block physAvail slotsAvail maxReq).post args rets))
        (fun out _ => onExit out) args := by
  intro args
  dsimp only [pmUninitPow2V4Spec, args]
  refine pure_sepConj_elim_left fun ⟨ha, ha8, _hm_nz, _hm_va, hreq_lo, hreq_hi, hpcost, hscost⟩ => ?_
  let req' := alignedAllocEffReq alignBv.toNat reqBv.toNat
  -- Block 0 (`+0x00`: `cmp x1, #7; b.ls +0x50`)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [show (BitVec.ule alignBv 7#64) = false by
    have : ¬(alignBv.toNat ≤ 7) := by omega
    simp [BitVec.ule, this]]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`+0x08 .. +0x2c`: arg moves, `bl aligned_alloc`, `cbz x0, +0x44`)
  wp_erased_enter_l2
  wp_erased_pure
  have hOr0 : ∀ v : BitVec 64, (0#64 ||| v) = v := fun _ => BitVec.zero_or
  refine Entails.trans ?_ (wpOps_cons_call_1_erased (P := ptsToUninit memptr 8)
    (QPost := fun ptr =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
        ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗
      heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req'))
    hCallAA ?_ ?_ ?_)
  · simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaPow2V4Spec]
    exact Entails.trans (by sep_frame)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨ha, hreq_lo, hreq_hi, hpcost, hscost⟩ (Entails.refl _)))
  · intro ptr
    simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaPow2V4Spec]
    exact Entails.refl _
  · intro rets hne
    simp only [envGetList, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD,
      BitVec.zero_or, aaPow2V4Spec]
    cases rets with
    | nil => exact Entails.refl _
    | cons r rs =>
      cases rs with
      | nil =>
        cases r with
        | int w v =>
          cases w
          · exact Entails.refl _
          · exact Entails.refl _
          · exact Entails.refl _
          · exact False.elim (hne v rfl)
        | v128 _ | bool _ => exact Entails.refl _
      | cons _ _ => simp only; exact Entails.refl _
  · intro ptr
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ => ?_)
    wp_erased_pure
    wp_erased_term
    rw [show (ptr == 0#64) = false from beq_false_of_ne hptr_nz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hOr0 ptr, hOr0 memptr]
    -- Block 2 (`+0x30 .. +0x40`: `mov w0, #0; str x1, [x19]; ret`)
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans
      (show _ ⊢ ptsToUninit memptr 8 ∗ (ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗
        heap (physAvail - Pure.mallocPhysCost req') (slotsAvail - Pure.mallocSlotsCost req')) by sep_frame)
      (wpOps_store_uninit_u64_erased (addr := memptr) (newV := ptr) rfl rfl ?_)
    wp_erased_term
    rw [posixMemalign_l2_allocas]
    simp only [allocaRes, allocaResAux]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
    refine pure_sepConj_intro_left trivial ?_
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩ (by sep_frame)

/-- Lifts any `alignedAllocPow2NonOomSpec` contract on `pl.symAddr "aligned_alloc"` across
    `posix_memalignAtom` (`stackNeed := alignedAllocStack + 32`) with `ptsToUninit memptr 8`. -/
theorem posix_memalign_uninit_pow2_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitPow2NonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  let aaSpec := aaPow2V4Spec heap block physAvail slotsAvail maxReq
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callConvs := posixMemalign_ccTable
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 1 ∧ sp = aaSpec
      callsInd := fun _ _ _ => False }
  have hCallAAFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "aligned_alloc")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 alignedAllocStack .sysv) aaSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc2_1 alignedAllocStack) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [aaSpec, aaPow2V4Spec, readCallConvArgs, cc2_1, aapcs64CallConv, alignedAllocPow2NonOomSpec]; exact Entails.refl _)
      (fun rb rb' => by dsimp only [aaSpec, aaPow2V4Spec, readCallConvArgs, readCallConvRets, cc2_1, aapcs64CallConv, alignedAllocPow2NonOomSpec]; exact Entails.refl _)
      haa
  have hLower := posix_memalign_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx alignedAllocStack hcode_pm hven_pm
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallAAFn)
  have hCallAAEnv : envCtx.calls 0 1 aaSpec := ⟨rfl, rfl, rfl⟩
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun rb rets =>
      (pmUninitPow2V4Spec heap block physAvail slotsAvail maxReq).post
        [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] rets)
    (by dsimp only [posixMemalignUninitPow2NonOomSpec]; omega)
    (fun rb rb' _ => by
      dsimp only [pmUninitPow2V4Spec, readCallConvRets, posixMemalign_cc, Arm64Loc.x0, posixMemalignUninitPow2NonOomSpec]
      exact Entails.refl _)
    hLower
    (fun rb ab _ => by
      rw [posixMemalign_l2_allocas]
      dsimp only [posixMemalignUninitPow2NonOomSpec, readCallConvArgs, posixMemalign_cc,
        Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, allocaRes, allocaResAux]
      refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
      exact posix_memalign_pow2_wp_l2 hCallAAEnv rb.x0 rb.x1 rb.x2)

/-- Lifts any `alignedAllocPow2NonOomSpec` contract across `posix_memalignAtom` over
    `ptsToU64 memptr .full oldVal`. -/
theorem posix_memalign_pow2_of_aligned_alloc_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignPow2NonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.bupd_left ?_ (posix_memalign_uninit_pow2_of_aligned_alloc_atom_ok hcode_pm hven_pm haa
    rb0 (alignedAllocStack + 32) hsp0 (Nat.le_refl _))
  dsimp only [posixMemalignPow2NonOomSpec, posixMemalignUninitPow2NonOomSpec]
  let req' := alignedAllocEffReq rb0.x1.toNat rb0.x2.toNat
  let R : SepProp := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (alignedAllocStack + 32) ∗
    ⌜IsPow2Align rb0.x1.toNat ∧ 8 ≤ rb0.x1.toNat ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ req' ≤ maxReq ∧
      Pure.mallocPhysCost req' ≤ physAvail ∧ Pure.mallocSlotsCost req' ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  exact Entails.trans (by dsimp only [R]; sep_frame)
    (Entails.trans (bupd_ptsToU64_uninit_sep rb0.x0 oldVal R) (bupd_mono (by dsimp only [R]; sep_frame)))

/-- Specializes any `alignedAllocPow2NonOomSpec` contract to `align ∈ {1, 2, 4, 8, 16}`. -/
theorem aligned_alloc_le16_of_pow2 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq stackNeed : Nat}
    (h : AbiCallOk onExit entry ctx
      (alignedAllocPow2NonOomSpec heap block physAvail slotsAvail maxReq stackNeed)) :
    AbiCallOk onExit entry ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hreq1, hreq_hi, hpc, hsc⟩ => ?_
  have hale : rb0.x0.toNat ≤ 16 := by rcases ha with h | h | h | h | h <;> omega
  have heff : alignedAllocEffReq rb0.x0.toNat rb0.x1.toNat = rb0.x1.toNat :=
    alignedAllocEffReq_of_le16 hale
  refine Reaches.conseq ?_ ?_ (h rb0 stackNeed hsp0 (Nat.le_refl _))
  · dsimp only [alignedAllocPow2NonOomSpec]
    rw [heff]
    have hpow := IsPow2Align.of_le16 ha
    sep_frame
  · intro pc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocPow2NonOomSpec]
    rw [heff]
    exact Entails.rfl

/-- Specializes any `posixMemalignUninitPow2NonOomSpec` contract to `align ∈ {8, 16}`. -/
theorem posix_memalign_uninit_le16_of_pow2 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq stackNeed : Nat}
    (h : AbiCallOk onExit entry ctx
      (posixMemalignUninitPow2NonOomSpec heap block physAvail slotsAvail maxReq stackNeed)) :
    AbiCallOk onExit entry ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [posixMemalignUninitNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hnz, hva, hreq1, hreq_hi, hpc, hsc⟩ => ?_
  have hale : rb0.x1.toNat ≤ 16 := by rcases ha with h | h <;> omega
  have heff : alignedAllocEffReq rb0.x1.toNat rb0.x2.toNat = rb0.x2.toNat :=
    alignedAllocEffReq_of_le16 hale
  have ⟨hpow, ha8⟩ := IsPow2Align.of_eq8_or_eq16 ha
  refine Reaches.conseq ?_ ?_ (h rb0 stackNeed hsp0 (Nat.le_refl _))
  · dsimp only [posixMemalignUninitPow2NonOomSpec]
    rw [heff]
    have hp : IsPow2Align rb0.x1.toNat ∧ 8 ≤ rb0.x1.toNat ∧ rb0.x0 ≠ 0#64 ∧
        rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
        Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail :=
      ⟨hpow, ha8, hnz, hva, hreq1, hreq_hi, hpc, hsc⟩
    sep_frame
  · intro pc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [posixMemalignUninitPow2NonOomSpec]
    rw [heff]
    exact Entails.rfl

/-- Specializes any `posixMemalignPow2NonOomSpec` contract to `align ∈ {8, 16}`. -/
theorem posix_memalign_le16_of_pow2 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {oldVal : BitVec 64} {physAvail slotsAvail maxReq stackNeed : Nat}
    (h : AbiCallOk onExit entry ctx
      (posixMemalignPow2NonOomSpec heap block oldVal physAvail slotsAvail maxReq stackNeed)) :
    AbiCallOk onExit entry ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [posixMemalignNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
      Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hnz, hva, hreq1, hreq_hi, hpc, hsc⟩ => ?_
  have hale : rb0.x1.toNat ≤ 16 := by rcases ha with h | h <;> omega
  have heff : alignedAllocEffReq rb0.x1.toNat rb0.x2.toNat = rb0.x2.toNat :=
    alignedAllocEffReq_of_le16 hale
  have ⟨hpow, ha8⟩ := IsPow2Align.of_eq8_or_eq16 ha
  refine Reaches.conseq ?_ ?_ (h rb0 stackNeed hsp0 (Nat.le_refl _))
  · dsimp only [posixMemalignPow2NonOomSpec]
    rw [heff]
    have hp : IsPow2Align rb0.x1.toNat ∧ 8 ≤ rb0.x1.toNat ∧ rb0.x0 ≠ 0#64 ∧
        rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ maxReq ∧
        Pure.mallocPhysCost rb0.x2.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x2.toNat ≤ slotsAvail :=
      ⟨hpow, ha8, hnz, hva, hreq1, hreq_hi, hpc, hsc⟩
    sep_frame
  · intro pc
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [posixMemalignPow2NonOomSpec, posixMemalignUninitPow2NonOomSpec,
      posixMemalignUninitNonOomSpec]
    rw [heff]
    exact Entails.rfl

end VerifiedLibraries.Mallocng

end
