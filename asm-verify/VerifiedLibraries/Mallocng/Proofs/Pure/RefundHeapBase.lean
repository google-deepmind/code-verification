/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolBudget

/-!
# Pure Config-Parameterized Full-Refund `mallocng` Base (`VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapBase`)

Defines the pure configuration, refund helpers, live-cost projections, and state invariant
backing config-parameterized `.gib2` full-refund `mallocng` heap predicates:
1. Unified refund helpers (`refundFreePhys`, `refundFreeSlots`, `refundReallocSlotsCost`,
   `freePhysRefund_le_refundFreePhys`).
2. `RefundHeapConfig` (`.maxGroups`, `.metaAreasCap`) and concrete generic presets
   (`compactRefundConfig`, `largeBatchRefundConfig`).
3. Per-class root physical bound `maxRootPhysForSc`, live physical/slot cost projections
   (`slottedLivePhysCost`, `mmap63LivePhysCost`, `mmap63LiveSlotsCost`), the pure state invariant
   `RefundStateInv`, and monotonicity / empty-state witnesses (`RefundStateInv_shiftMono`,
   `RefundStateInv_empty`).

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Unified Refund Helpers & `RefundHeapConfig` -/

/-- Physical-memory refund credited to `physAvail` on freeing a block of any size `req`:
    full `mallocPhysCost req` for both slotted (`req < MMAP_THRESHOLD`) and `mmap63`
    (`MMAP_THRESHOLD ≤ req`) blocks. -/
@[expose] def refundFreePhys (req : Nat) : Nat :=
  mallocPhysCost req

/-- `.gib2` VMA-slot refund credited to `slotsAvail` on freeing a block of any size `req`:
    full `mallocSlotsCost req` (`32` for slotted, `12` for `mmap63`). -/
@[expose] def refundFreeSlots (req : Nat) : Nat :=
  mallocSlotsCost req

@[simp] theorem refundFreePhys_eq (req : Nat) :
    refundFreePhys req = mallocPhysCost req := rfl

@[simp] theorem refundFreeSlots_eq (req : Nat) :
    refundFreeSlots req = mallocSlotsCost req := rfl

@[simp] theorem refundFreePhys_of_lt {req : Nat} (_h : req < MMAP_THRESHOLD) :
    refundFreePhys req = mallocPhysCost req := rfl

@[simp] theorem refundFreeSlots_of_lt {req : Nat} (_h : req < MMAP_THRESHOLD) :
    refundFreeSlots req = mallocSlotsCost req := rfl

theorem freePhysRefund_le_refundFreePhys (req : Nat) :
    freePhysRefund req ≤ refundFreePhys req :=
  freePhysRefund_le_mallocPhysCost_self req

/-- Slot cost charged on the postcondition of refund-preserving `realloc`:
    for all `(oldReq, newReq)`, `realloc` charges `mallocSlotsCost newReq` and refunds
    `mallocSlotsCost oldReq`, giving exact `0` net slot drain across any allocation size. -/
@[expose] def refundReallocSlotsCost (_oldReq newReq : Nat) : Nat :=
  mallocSlotsCost newReq

@[simp] theorem refundReallocSlotsCost_eq (oldReq newReq : Nat) :
    refundReallocSlotsCost oldReq newReq = mallocSlotsCost newReq := rfl

/-- Configuration for a `.gib2` slotted-refund `mallocng` heap predicate.
    Bundles foreground caps, startup minimums, per-root physical cap, and the arithmetic
    headroom obligations discharged once per concrete config. -/
structure RefundHeapConfig where
  /-- Maximum foreground `physAvail` (`slottedLivePhysCost + mmap63LivePhysCost + pa ≤ physCap`). -/
  physCap : Nat
  /-- Maximum foreground `slotsAvail` (`32 * slottedUserAllocCount + mmap63LiveSlotsCost + sa ≤ slotsCap`). -/
  slotsCap : Nat
  /-- Minimum total process physical memory (`heapPhysUsed + pa + pe`). -/
  physInitMin : Nat
  /-- Minimum total `.gib2` VMA slots (`heapSlotsUsed + sa + se`). -/
  slotsInitMin : Nat
  /-- Upper bound on `physBytes` of any single slotted (`sc < 48`) root `mmap` group. -/
  maxSlottedRootPhys : Nat := 4198400
  /-- `maxSlottedRootPhys` covers musl's `1 MiB` slotted root `mmap` cap. -/
  hroot_ge_1m : 1048576 ≤ maxSlottedRootPhys := by decide
  /-- Foreground `physCap` fits inside one `.gib2` VMA slot (`2 GiB`). -/
  hphys_le_gib2 : physCap ≤ GIB2_SLOT_BYTES := by decide
  /-- Physical headroom `pe` covers both one new root `mmap` (`4096 + maxSlottedRootPhys`) and
      one slotted `free` refund (`1,081,344` B). -/
  hphys_headroom :
    4096 * ((32 + 7 * (slotsCap / 32) + slotsCap / 12 + 1) / 101 + 1) +
      33554432 + physCap + Nat.max (4096 + maxSlottedRootPhys) 1081344 ≤ physInitMin := by decide
  /-- `.gib2` VMA-slot headroom `se` covers one slotted `free` refund (`32` slots). -/
  hslots_headroom :
    2 * ((32 + 7 * (slotsCap / 32) + slotsCap / 12 + 1) / 101 + 1) +
      2 * (32 + slotsCap / 32 + slotsCap / 12) + slotsCap + 32 ≤ slotsInitMin := by decide

/-- Maximum total live `st.groups.length` entailed by `cfg.slotsCap`. -/
@[expose] def RefundHeapConfig.maxGroups (cfg : RefundHeapConfig) : Nat :=
  32 + 7 * (cfg.slotsCap / 32) + cfg.slotsCap / 12

/-- Maximum `st.metaAreas.length` tracked by `RefundStateInv cfg`. -/
@[expose] def RefundHeapConfig.metaAreasCap (cfg : RefundHeapConfig) : Nat :=
  (cfg.maxGroups + 1) / 101 + 1

/-- Compact `.gib2` full-refund config (`760 MB` foreground cap, `2,100` foreground slots
    inside `1.34 GB` / `130,000` `.gib2` slots). -/
@[expose] def compactRefundConfig : RefundHeapConfig where
  physCap := 760000000
  slotsCap := 2100
  physInitMin := 1340000000
  slotsInitMin := 130000
  maxSlottedRootPhys := 4198400

/-- Large-batch `.gib2` full-refund config (`760 MB` foreground cap, `24,000` foreground slots
    covering `~1,000` `mmap63` calls × 12 slots plus scratch inside `1.34 GB` / `130,000`
    `.gib2` slots). -/
@[expose] def largeBatchRefundConfig : RefundHeapConfig where
  physCap := 760000000
  slotsCap := 24000
  physInitMin := 1340000000
  slotsInitMin := 130000
  maxSlottedRootPhys := 4198400

/-! ## 2. Live Cost Projections, `RefundStateInv`, & Shift Monotonicity -/

/-- Exact per-class upper bound on `g.physBytes` for any slotted (`sc < 48`) root `mmap` group
    produced by musl `alloc_slot`: at most `min(1 MiB, pageAlignUp (32 * stride + 16))`. -/
@[expose] def maxRootPhysForSc (sc : Nat) : Nat :=
  Nat.min 1048576 (Arm64.Process.pageAlignUp (32 * sizeClassStride sc + 16))

/-- Sum of `mallocPhysCost req` over all live slotted (`g.sc < 48`) `.userAlloc` slots. -/
@[expose] def slottedLivePhysCost (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48))).map
    (fun g => ((groupUserAllocReqs g).map mallocPhysCost).sum)).sum

/-- Sum of `mallocPhysCost req` over all live `mmap63` (`g.sc = MMAP_SC`) `.userAlloc` slots. -/
@[expose] def mmap63LivePhysCost (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
    (fun g => ((groupUserAllocReqs g).map mallocPhysCost).sum)).sum

/-- Sum of `mallocSlotsCost req` over all live `mmap63` (`g.sc = MMAP_SC`) `.userAlloc` slots. -/
@[expose] def mmap63LiveSlotsCost (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map
    (fun g => ((groupUserAllocReqs g).map mallocSlotsCost).sum)).sum

/-- Pure config-parameterized `.gib2` heap state invariant conserving
    `(slottedLivePhysCost + mmap63LivePhysCost + physAvail)` and
    `(32 * slottedUserAllocCount + mmap63LiveSlotsCost + slotsAvail)` so `free` and `realloc`
    refund the full `(mallocPhysCost req, mallocSlotsCost req)` back to `(physAvail, slotsAvail)`
    for every block size (including `aligned_alloc` `sc = MMAP_SC` slots shifted below
    `MMAP_THRESHOLD`). -/
@[expose] def RefundStateInv (cfg : RefundHeapConfig) (st : MallocngState)
    (physAvail physExtra slotsAvail slotsExtra : Nat) : Prop :=
  PoolStructInv st ∧
  st.metaAreas.length ≤ cfg.metaAreasCap ∧
  (∀ g ∈ st.groups, g.sc < 48 →
    g.physBytes ≤ maxRootPhysForSc g.sc ∧
    (24 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, g.physBytes ≤ mallocPhysCost r0)) ∧
  (∀ g ∈ st.groups, g.sc = MMAP_SC →
    ∀ r0 ∈ groupUserAllocReqs g, 1 ≤ r0) ∧
  slottedLivePhysCost st + mmap63LivePhysCost st + physAvail ≤ cfg.physCap ∧
  32 * slottedUserAllocCount st + mmap63LiveSlotsCost st + slotsAvail ≤ cfg.slotsCap ∧
  cfg.physInitMin ≤ heapPhysUsed st + physAvail + physExtra ∧
  cfg.slotsInitMin ≤ heapSlotsUsed st + slotsAvail + slotsExtra

/-- Shifting foreground budget `(phys1, slots1)` downward into background headroom preserves
    `RefundStateInv cfg`. -/
theorem RefundStateInv_shiftMono (cfg : RefundHeapConfig)
    {st : MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1)
    (h : RefundStateInv cfg st phys1 physExtra slots1 slotsExtra) :
    RefundStateInv cfg st phys2 (phys1 - phys2 + physExtra)
      slots2 (slots1 - slots2 + slotsExtra) := by
  rcases h with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
  refine ⟨hpool, hma, hphys48, hmmap_ge, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Initial empty-heap witness for `RefundStateInv cfg`. -/
theorem RefundStateInv_empty (cfg : RefundHeapConfig) (brk0 : BitVec 64)
    {pa0 pe0 sa0 se0 : Nat}
    (hpa_cap : pa0 ≤ cfg.physCap) (hsa_cap : sa0 ≤ cfg.slotsCap)
    (hphys_lo : cfg.physInitMin ≤ pa0 + pe0) (hslots_lo : cfg.slotsInitMin ≤ sa0 + se0) :
    RefundStateInv cfg (.empty brk0) pa0 pe0 sa0 se0 := by
  have hem := heapUsed_empty brk0
  refine ⟨PoolStructInv_empty brk0, by simp [MallocngState.empty],
    by simp [MallocngState.empty], by simp [MallocngState.empty],
    by simp [slottedLivePhysCost, mmap63LivePhysCost, MallocngState.empty]; omega,
    by simp [slottedUserAllocCount, mmap63LiveSlotsCost, MallocngState.empty]; omega,
    by omega, by omega⟩

/-! ## 3. Elementary Pure Bounds on `maxRootPhysForSc` & `groupUserAllocReqs` -/

theorem maxRootPhysForSc_le_1m (sc : Nat) : maxRootPhysForSc sc ≤ 1048576 :=
  Nat.min_le_left _ _

private theorem maxRootPhysForSc_le23_fin (s : Fin 24) :
    maxRootPhysForSc s.val ≤ 131072 := by
  revert s; decide

theorem maxRootPhysForSc_le23 {sc : Nat} (h23 : sc ≤ 23) :
    maxRootPhysForSc sc ≤ 131072 :=
  maxRootPhysForSc_le23_fin ⟨sc, by omega⟩

theorem mallocPhysCost_ge_131072_of_lt {req : Nat} (hlt : req < MMAP_THRESHOLD) :
    131072 ≤ mallocPhysCost req := by
  unfold mallocPhysCost
  simp only [hlt, ↓reduceIte, Nat.min_def]
  split <;> omega

theorem mallocPhysCost_mono_slotted {r1 r2 : Nat}
    (hle : r1 ≤ r2) (h2 : r2 < MMAP_THRESHOLD) :
    mallocPhysCost r1 ≤ mallocPhysCost r2 := by
  have h1 : r1 < MMAP_THRESHOLD := by omega
  unfold mallocPhysCost
  simp only [h1, h2, ↓reduceIte, Nat.min_def]
  split <;> split <;> omega

theorem mem_groupUserAllocReqs_of_slot {g : GroupDesc} {aid req off : Nat}
    (h : SlotStatus.userAlloc aid req off ∈ g.slots) :
    req ∈ groupUserAllocReqs g :=
  List.mem_filterMap.mpr ⟨.userAlloc aid req off, h, rfl⟩

theorem groupUserAllocReqs_eq_filterMap (g : GroupDesc) :
    groupUserAllocReqs g =
      g.slots.filterMap (fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) := rfl

end VerifiedLibraries.Mallocng.Pure

end
