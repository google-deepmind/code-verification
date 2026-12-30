/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolBudget
import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotTrimPure

/-!
# Parametric Pure `mallocng` Slab-Pool Profiles & Temp-Realloc Budgets (`SlabPoolProfile`)

Extends `SlabPool` and `SlabPoolBudget` with:
1. Size-class band bounds (`SlottedChoice_band_bounds`, `sizeClassStride_band_le`) and exact
   per-class root-group slot-count ceilings (`exactMaxRootCnt`, `guardedRootMmap_cnt_le_exactMax`).
2. `SlabPoolProfile` parameterizing `.gib2` physical/VMA caps, per-kind cumulative budgets,
   temporary-slot slack, and optional disjoint 3-band burst slack, together with its arithmetic
   admissibility predicate `SlabPoolProfile.Valid` and two default valid profiles
   (`DEFAULT_SLAB_PROFILE`, `COMPACT_TEMP_SLAB_PROFILE`).
3. Profile-parametric `PurePoolBudget` bounds (`PermValidAt`, `StructValidAt`, `BudgetBoundsAt`)
   and pure `.temp` `realloc` budget transitions (`pureRecordTempRealloc`).

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Size-Class Band Bounds & Exact Per-Class Root Slot-Count Ceilings -/

/-- Exact disjoint `SlottedChoice` size-class bands (`S: 1..668 → 0..17`, `M1: 669..4076 → 18..27`,
    `M2: 4077..18700 → 28..36`, `L: 18701..131051 → 37..47`), ensuring in-place `realloc`
    preserves band membership. -/
theorem SlottedChoice_band_bounds {req sc : Nat}
    (hpos : 1 ≤ req) (hreq : req < MMAP_THRESHOLD) (hch : SlottedChoice req sc) :
    (req ≤ 668 → sc ≤ 17) ∧
    (669 ≤ req → req ≤ 4076 → 18 ≤ sc ∧ sc ≤ 27) ∧
    (4077 ≤ req → req ≤ 18700 → 28 ≤ sc ∧ sc ≤ 36) ∧
    (18701 ≤ req → 37 ≤ sc ∧ sc < 48) := by
  obtain ⟨hsc48, hstr_ge, _, _, hmin_le⟩ := SlottedChoice_bounds hpos hreq hch
  have hfin := (by decide : ∀ s : Fin 48,
    (minSlottedReq s.val ≤ 668 → s.val ≤ 17) ∧
    (673 ≤ sizeClassStride s.val → 18 ≤ s.val) ∧
    (minSlottedReq s.val ≤ 4076 → s.val ≤ 27) ∧
    (4081 ≤ sizeClassStride s.val → 28 ≤ s.val) ∧
    (minSlottedReq s.val ≤ 18700 → s.val ≤ 36) ∧
    (18705 ≤ sizeClassStride s.val → 37 ≤ s.val)) ⟨sc, hsc48⟩
  dsimp only [] at hfin
  exact ⟨fun h => hfin.1 (by omega),
    fun h1 h2 => ⟨hfin.2.1 (by omega), hfin.2.2.1 (by omega)⟩,
    fun h1 h2 => ⟨hfin.2.2.2.1 (by omega), hfin.2.2.2.2.1 (by omega)⟩,
    fun h1 => ⟨hfin.2.2.2.2.2 (by omega), hsc48⟩⟩

/-- Exact upper stride bounds per disjoint burst band (`sc ≤ 17 → stride ≤ 672`,
    `sc ≤ 27 → stride ≤ 4080`, `sc ≤ 36 → stride ≤ 18704`). -/
theorem sizeClassStride_band_le {sc : Nat} (hsc48 : sc < 48) :
    (sc ≤ 17 → sizeClassStride sc ≤ 672) ∧
    (sc ≤ 27 → sizeClassStride sc ≤ 4080) ∧
    (sc ≤ 36 → sizeClassStride sc ≤ 18704) :=
  (by decide : ∀ s : Fin 48,
    (s.val ≤ 17 → sizeClassStride s.val ≤ 672) ∧
    (s.val ≤ 27 → sizeClassStride s.val ≤ 4080) ∧
    (s.val ≤ 36 → sizeClassStride s.val ≤ 18704)) ⟨sc, hsc48⟩

/-- Exact maximum slot count (`newG.lastIdx + 1`) opened by `alloc_slot` in size class `sc < 48`:
    `32` for `sc < 28`, and the exact `medHalve2Pure`-capped `medCntTabBytes` ceiling for
    `28 ≤ sc < 48` (`[28, 24, 20, 32, 28, 24, 20, 32, 28, 24, 20, 32, 28, 24, 20, 16, 14, 12, 10, 8]`). -/
@[expose] def exactMaxRootCnt (sc : Nat) : Nat :=
  if sc < 28 then 32
  else if sc < 43 then (medCntTabBytes.getD (sc % 4) 0#8).toNat
  else if sc = 43 then 16
  else if sc = 44 then 14
  else if sc = 45 then 12
  else if sc = 46 then 10
  else if sc = 47 then 8
  else 32

theorem exactMaxRootCnt_le_32 (sc : Nat) : exactMaxRootCnt sc ≤ 32 := by
  by_cases h48 : sc < 48
  · exact (by decide : ∀ s : Fin 48, exactMaxRootCnt s.val ≤ 32) ⟨sc, h48⟩
  · unfold exactMaxRootCnt
    simp only [show ¬ sc < 28 by omega, show ¬ sc < 43 by omega,
      show sc ≠ 43 by omega, show sc ≠ 44 by omega, show sc ≠ 45 by omega,
      show sc ≠ 46 by omega, show sc ≠ 47 by omega, ↓reduceIte]
    exact Nat.le_refl 32

private def medIterCntProfile (sc k : Nat) : Nat :=
  let base := medHalve2Pure (sizeClassStride sc) 5
    (iterEvenHalve k (medCntTabBytes.getD (sc % 4) 0#8).toNat)
  if base == 1 && decide (sizeClassStride sc + 16 ≤ 2048) then 2 else base

private def guardedRootMedMaxOk (s : Fin 48) (k : Fin 6) (c : Fin 33) : Bool :=
  let cnt := medIterCntProfile s.val k.val
  !decide (9 ≤ s.val ∧ 2048 < cnt * sizeClassStride s.val + 16) ||
  !isGuardedCntOverride s.val cnt c.val ||
  decide (c.val ≤ exactMaxRootCnt s.val)

private theorem guardedRootMedMaxOk_all (s : Fin 48) (k : Fin 6) (c : Fin 33) :
    guardedRootMedMaxOk s k c = true := by
  revert s k c; decide

/-- Tight per-class slot-count ceiling for every guarded root-`mmap` choice (`sc < 48`). -/
theorem guardedRootMmap_cnt_le_exactMax {sc inUse cnt' : Nat}
    (hch : GuardedRootMmapChoice sc inUse cnt') :
    cnt' ≤ exactMaxRootCnt sc := by
  obtain ⟨_, _, hcnt32, _, _, _, _, _⟩ := guardedRootMmap_bounds hch
  rcases hch with ⟨hsc48, hgt2048, hov⟩
  by_cases hsc8 : sc ≤ 8
  · have hlt28 : sc < 28 := by omega
    unfold exactMaxRootCnt; simp [hlt28, hcnt32]
  · have h9 : 9 ≤ sc := by omega
    rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 h9] at hgt2048 hov
    obtain ⟨k, hk5, hk_eq⟩ :=
      medHalve1Pure_exists_iter inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat
    have hent : allocSlotCnt sc inUse = medIterCntProfile sc k := by
      unfold allocSlotCnt allocSlotBaseCnt medIterCntProfile; simp only [hsc8, ↓reduceIte, hk_eq]
    rw [hent] at hgt2048 hov
    have hok := guardedRootMedMaxOk_all ⟨sc, hsc48⟩ ⟨k, by omega⟩ ⟨cnt', by omega⟩
    unfold guardedRootMedMaxOk at hok; dsimp only [] at hok
    have hcond1 : decide (9 ≤ sc ∧ 2048 < medIterCntProfile sc k * sizeClassStride sc + 16) = true :=
      decide_eq_true ⟨h9, hgt2048⟩
    rw [hcond1, hov] at hok
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
    exact hok

/-! ## 2. Parametric Slab-Pool Profiles -/

/-- Parameterized `.gib2` slab-pool budget and capacity profile unifying high-temp
    (`MAX_TEMP_USED = 140`), compact-temp (`maxTempUsed = 2`, `4M` `.perm` slots), and
    3-band burst-slack configurations. -/
structure SlabPoolProfile where
  bounds           : SlabPoolBounds
  permCountMax     : Nat
  permStrideMax    : Nat
  permWeightMax    : Nat
  structCountMax   : Nat
  structWeightMax  : Nat
  maxTempUsed      : Nat
  mmapPhysCapMax   : Nat
  mmapCountMax     : Nat
  invMaxMetaAreas  : Nat
  maxGroups        : Nat
  finalPhysMin     : Nat
  preCodecMaxPhys  : Nat
  preCodecMaxSlots : Nat
  /-- Optional burst-scope small-temp (`sc ≤ 17`, `1..668` B) live block cap (`0` disables burst mode). -/
  smallTempMax     : Nat := 0
  /-- Optional burst-scope medium-1 (`18 ≤ sc ≤ 27`, `669..4,076` B) live block cap. -/
  med1TempMax      : Nat := 0
  /-- Optional burst-scope medium-2 (`28 ≤ sc ≤ 36`, `4,077..18,700` B) live block cap. -/
  med2TempMax      : Nat := 0

/-- Whether `cfg` enables disjoint 3-band burst temp accounting (`false` by `rfl` for non-burst profiles). -/
@[expose] def SlabPoolProfile.useBurst (cfg : SlabPoolProfile) : Bool :=
  decide (0 < cfg.smallTempMax ∨ 0 < cfg.med1TempMax ∨ 0 < cfg.med2TempMax)

/-- Per-class temporary + cold-start slot slack (`maxTempUsed + 32`). -/
@[expose] def SlabPoolProfile.tempSlack (cfg : SlabPoolProfile) : Nat :=
  cfg.maxTempUsed + 32

/-- Effective `sc ≤ 6` slot slack feeding `nestedParentCapAt` (`tempSlack` by `rfl` when `useBurst = false`). -/
@[expose] def SlabPoolProfile.smallSlack0_6 (cfg : SlabPoolProfile) : Nat :=
  if cfg.useBurst then cfg.maxTempUsed + cfg.smallTempMax + 32 else cfg.tempSlack

/-- Per-class temporary + burst + cold-start slot slack (`tempSlack` by `rfl` when `useBurst = false`). -/
@[expose] def SlabPoolProfile.tempSlackAt (cfg : SlabPoolProfile) (c : Nat) : Nat :=
  if cfg.useBurst then
    if c ≤ 17 then cfg.maxTempUsed + cfg.smallTempMax + 32
    else if c ≤ 27 then cfg.maxTempUsed + cfg.med1TempMax + 32
    else if c ≤ 36 then cfg.maxTempUsed + cfg.med2TempMax + exactMaxRootCnt c
    else cfg.maxTempUsed + exactMaxRootCnt c
  else cfg.tempSlack

/-- Arithmetic admissibility of a `SlabPoolProfile`, discharging all slab-accounting,
    `meta_area` supply, pre-call headroom, and final-rebudget bounds once for any profile. -/
@[expose] def SlabPoolProfile.Valid (cfg : SlabPoolProfile) : Prop :=
  let slack := cfg.tempSlack
  let paidCnt := cfg.permCountMax + cfg.structCountMax
  let paidWt := cfg.permWeightMax + cfg.structWeightMax
  let smallSlack := cfg.smallSlack0_6
  let med1Slack := cfg.maxTempUsed + cfg.med1TempMax + 32
  let nestedMax := 1173 + (paidCnt + 7 * smallSlack) / 18
  let hwCombMax :=
    if cfg.useBurst then
      (106 * paidWt + 2429517600 + 101336 * smallSlack) / 100 +
        7848 * smallSlack + 40736 * med1Slack
    else
      (106 * paidWt + 2429517600 + 101336 * slack) / 100 + 48584 * slack
  let slottedPhysTail :=
    if cfg.useBurst then
      1542400 * cfg.maxTempUsed + 186496 * cfg.med2TempMax + 25938048
    else
      1542400 * slack
  let slottedMapTail :=
    if cfg.useBurst then
      20 * cfg.maxTempUsed + 9 * cfg.med2TempMax + 444
    else
      20 * slack
  cfg.mmapPhysCapMax = 680000000 ∧
  cfg.mmapCountMax = 245 ∧
  hwCombMax + slottedPhysTail ≤ cfg.bounds.maxSlottedPhys ∧
  3021 + slottedMapTail + hwCombMax / 8192 ≤ cfg.bounds.maxSlottedMappedGroups ∧
  cfg.bounds.maxSlottedMappedGroups + nestedMax + cfg.mmapCountMax ≤ cfg.maxGroups ∧
  cfg.maxGroups / 101 + 1 ≤ cfg.invMaxMetaAreas ∧
  cfg.invMaxMetaAreas ≤ cfg.bounds.maxMetaAreas ∧
  cfg.invMaxMetaAreas + cfg.bounds.maxSlottedMappedGroups ≤ cfg.bounds.maxMetaPlusSlottedMapped ∧
  4096 * cfg.invMaxMetaAreas + cfg.bounds.maxSlottedPhys + cfg.mmapPhysCapMax + cfg.finalPhysMin ≤
    cfg.bounds.physInit ∧
  2 * cfg.invMaxMetaAreas + 2 * cfg.bounds.maxSlottedMappedGroups + 2 * cfg.mmapCountMax + 64 ≤
    cfg.bounds.slotsInit ∧
  4096 * cfg.bounds.maxMetaAreas + cfg.bounds.maxSlottedPhys + 280000000 +
    268500000 ≤ cfg.bounds.physInit ∧
  4096 * cfg.bounds.maxMetaAreas + cfg.bounds.maxSlottedPhys + 570000000 +
    209800000 ≤ cfg.bounds.physInit ∧
  2 * cfg.bounds.maxMetaPlusSlottedMapped + 2 * 240 + 64 ≤ cfg.bounds.slotsInit ∧
  (4096 * cfg.bounds.maxMetaAreas ≤ DEFAULT_SLAB_PHYS_BUDGET ∧ cfg.bounds.physInit ≤ GIB2_SLOT_BYTES) ∧
  42 ≤ cfg.structCountMax ∧
  22019382 ≤ cfg.structWeightMax ∧
  67108864 ≤ cfg.finalPhysMin ∧
  cfg.preCodecMaxPhys ≤ 260000000 ∧
  cfg.preCodecMaxSlots ≤ 1344

/-- Wide `.gib2` slab-pool bounds extending `DEFAULT_SLAB_BOUNDS` with `550,000,000` B slotted
    root physical cap (supporting `permWeightMax = 165,000,000` at `MAX_TEMP_USED = 140`). -/
@[expose] def WIDE_SLAB_BOUNDS : SlabPoolBounds :=
  { DEFAULT_SLAB_BOUNDS with maxSlottedPhys := 550000000 }

/-- Default `.gib2` slab-pool profile (`MAX_TEMP_USED = 140`, `tempSlack = 172`,
    `permWeightMax = 165,000,000`, `maxSlottedPhys = 550,000,000`). -/
@[expose] def DEFAULT_SLAB_PROFILE : SlabPoolProfile where
  bounds           := WIDE_SLAB_BOUNDS
  permCountMax     := 2097152
  permStrideMax    := 184549376
  permWeightMax    := 165000000
  structCountMax   := 1024
  structWeightMax  := 68000000
  maxTempUsed      := MAX_TEMP_USED
  mmapPhysCapMax   := 680000000
  mmapCountMax     := 245
  invMaxMetaAreas  := 2200
  maxGroups        := 180000
  finalPhysMin     := 67108864
  preCodecMaxPhys  := 260000000
  preCodecMaxSlots := 1344

theorem DEFAULT_SLAB_PROFILE_valid : DEFAULT_SLAB_PROFILE.Valid := by
  unfold SlabPoolProfile.Valid; decide

/-- Compact-temp `.gib2` slab-pool bounds (`≤ 3,500` `meta_area` pages, `≤ 535,000,000` B
    slotted root `physBytes`, `≤ 65,000` combined VMA units). -/
@[expose] def COMPACT_TEMP_SLAB_BOUNDS : SlabPoolBounds where
  physInit := DEFAULT_SLAB_PHYS_BUDGET - ALTSTACK_MAX_PHYS
  slotsInit := DEFAULT_SLAB_VA_SLOTS - ALTSTACK_VA_SLOTS
  maxMetaAreas := 3500
  maxSlottedPhys := 535000000
  maxSlottedMappedGroups := 62000
  maxMetaPlusSlottedMapped := 65000

/-- Compact-temp `.gib2` slab-pool profile (`maxTempUsed = 2`, `tempSlack = 34`, `4M` `.perm`
    slots, `permWeightMax = 385,875,968`). -/
@[expose] def COMPACT_TEMP_SLAB_PROFILE : SlabPoolProfile where
  bounds           := COMPACT_TEMP_SLAB_BOUNDS
  permCountMax     := 4194304
  permStrideMax    := 184549376
  permWeightMax    := 385875968
  structCountMax   := 168
  structWeightMax  := 37000000
  maxTempUsed      := 2
  mmapPhysCapMax   := 680000000
  mmapCountMax     := 245
  invMaxMetaAreas  := 2950
  maxGroups        := 296500
  finalPhysMin     := 67108864
  preCodecMaxPhys  := 110000000
  preCodecMaxSlots := 1280

theorem COMPACT_TEMP_SLAB_PROFILE_valid : COMPACT_TEMP_SLAB_PROFILE.Valid := by
  unfold SlabPoolProfile.Valid; decide

theorem SlabPoolProfile.Valid.preCodec_bounds {cfg : SlabPoolProfile} (h : cfg.Valid) :
    cfg.mmapPhysCapMax = 680000000 ∧
    cfg.mmapCountMax = 245 ∧
    (4096 * cfg.bounds.maxMetaAreas ≤ DEFAULT_SLAB_PHYS_BUDGET ∧ cfg.bounds.physInit ≤ GIB2_SLOT_BYTES) ∧
    42 ≤ cfg.structCountMax ∧
    22019382 ≤ cfg.structWeightMax ∧
    67108864 ≤ cfg.finalPhysMin ∧
    cfg.preCodecMaxPhys ≤ 260000000 ∧
    cfg.preCodecMaxSlots ≤ 1344 := by
  obtain ⟨h1, h2, _, _, _, _, _, _, _, _, _, _, _, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## 3. Profile-Parametric `PurePoolBudget` Bounds -/

namespace PurePoolBudget

@[expose] def PermValidAt (cfg : SlabPoolProfile) (b : PurePoolBudget) : Prop :=
  b.permSlottedCount ≤ cfg.permCountMax ∧
  b.permSlottedStride ≤ cfg.permStrideMax ∧
  b.permSlottedWeight ≤ cfg.permWeightMax

@[expose] def StructValidAt (cfg : SlabPoolProfile) (b : PurePoolBudget) : Prop :=
  b.structSlottedCount ≤ cfg.structCountMax ∧
  b.structSlottedWeight ≤ cfg.structWeightMax

/-- Whole-run cumulative and live `mmap` bounds parameterized by `cfg : SlabPoolProfile`. -/
@[expose] def BudgetBoundsAt (cfg : SlabPoolProfile) (b : PurePoolBudget) : Prop :=
  b.PermValidAt cfg ∧
  b.StructValidAt cfg ∧
  b.tempUsed ≤ cfg.maxTempUsed ∧
  b.mmapPhysCapSum ≤ cfg.mmapPhysCapMax ∧
  b.mmapCount ≤ cfg.mmapCountMax

/-- Wide permanent-allocation cumulative bounds matching `DEFAULT_SLAB_PROFILE`. -/
@[expose] def PermValidWide (b : PurePoolBudget) : Prop :=
  b.permSlottedCount ≤ 2097152 ∧
  b.permSlottedStride ≤ 184549376 ∧
  b.permSlottedWeight ≤ 165000000

theorem PermValid.toWide {b : PurePoolBudget} (h : b.PermValid) : b.PermValidWide :=
  ⟨h.1, h.2.1, Nat.le_trans h.2.2 (by decide)⟩

theorem BudgetBounds.toAt_default {b : PurePoolBudget} (h : b.BudgetBounds) :
    b.BudgetBoundsAt DEFAULT_SLAB_PROFILE :=
  ⟨h.1.toWide, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem BudgetBoundsAt_init (cfg : SlabPoolProfile) :
    PurePoolBudget.init.BudgetBoundsAt cfg := by
  unfold BudgetBoundsAt PermValidAt StructValidAt init
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem BudgetBoundsAt_recordPerm_wide {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hperm' : (b.recordPerm req).PermValidAt cfg)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordPerm req).BudgetBoundsAt cfg := by
  rcases hb with ⟨_, hstr, htmp, _, _⟩
  refine ⟨hperm', hstr, htmp, ?_, ?_⟩
  · have hlin := pureMmapPhysCap_le_linear req
    rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordPerm; dsimp only []; omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordPerm pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBoundsAt_recordPerm {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hperm' : (b.recordPerm req).PermValidAt cfg)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordPerm req).BudgetBoundsAt cfg :=
  BudgetBoundsAt_recordPerm_wide hcap_max hcnt_max hb hperm'
    (hbound.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) id)

theorem BudgetBoundsAt_recordStructAlloc_wide {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hstr' : (b.recordStructAlloc req).StructValidAt cfg)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc req).BudgetBoundsAt cfg := by
  rcases hb with ⟨hperm, _, htmp, _, _⟩
  refine ⟨hperm, hstr', htmp, ?_, ?_⟩
  · have hlin := pureMmapPhysCap_le_linear req
    rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordStructAlloc; dsimp only []; omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordStructAlloc pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBoundsAt_recordStructAlloc {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hstr' : (b.recordStructAlloc req).StructValidAt cfg)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc req).BudgetBoundsAt cfg :=
  BudgetBoundsAt_recordStructAlloc_wide hcap_max hcnt_max hb hstr'
    (hbound.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) id)

theorem BudgetBoundsAt_recordTempAlloc_wide {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (htmp' : b.tempUsed + 1 ≤ cfg.maxTempUsed)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordTempAlloc req).BudgetBoundsAt cfg := by
  rcases hb with ⟨hperm, hstr, _, _, _⟩
  refine ⟨hperm, hstr, htmp', ?_, ?_⟩
  · have hlin := pureMmapPhysCap_le_linear req
    rcases hbound with ⟨hr, hc, _⟩ | ⟨hr, hc, _⟩ <;>
    (try unfold SLAB_REGIME1_MAX_REQ at hr
     unfold recordTempAlloc; dsimp only []; omega)
  · rcases hbound with ⟨_, _, hmc⟩ | ⟨_, _, hmc⟩ <;>
    (unfold recordTempAlloc pureMmapCountCost; dsimp only []; split <;> omega)

theorem BudgetBoundsAt_recordTempAlloc {cfg : SlabPoolProfile} {b : PurePoolBudget} {req : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (htmp' : b.tempUsed + 1 ≤ cfg.maxTempUsed)
    (hbound :
      (req ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordTempAlloc req).BudgetBoundsAt cfg :=
  BudgetBoundsAt_recordTempAlloc_wide hcap_max hcnt_max hb htmp'
    (hbound.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) id)

theorem BudgetBoundsAt_recordFree {cfg : SlabPoolProfile} {b : PurePoolBudget}
    (k : PureBlockKind) (req : Nat) (hb : b.BudgetBoundsAt cfg) :
    (b.recordFree k req).BudgetBoundsAt cfg := by
  rcases hb with ⟨hperm, hstr, htmp, hcap, hcnt⟩
  refine ⟨hperm, hstr, ?_, ?_, ?_⟩
  · unfold recordFree; dsimp only []; split <;> omega
  · unfold recordFree; dsimp only []; omega
  · unfold recordFree; dsimp only []; omega

theorem BudgetBoundsAt_recordStructRealloc_wide {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {oldReq newReq : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hstr' : (b.recordStructRealloc oldReq newReq).StructValidAt cfg)
    (hbound :
      (newReq ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
      (newReq ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc newReq).BudgetBoundsAt cfg ∧
    (b.recordStructRealloc oldReq newReq).BudgetBoundsAt cfg := by
  have hmid : (b.recordStructAlloc newReq).BudgetBoundsAt cfg :=
    BudgetBoundsAt_recordStructAlloc_wide hcap_max hcnt_max hb hstr' hbound
  exact ⟨hmid, recordStructAlloc_recordFree_eq_recordStructRealloc b oldReq newReq ▸
    BudgetBoundsAt_recordFree .struct oldReq hmid⟩

theorem BudgetBoundsAt_recordStructRealloc {cfg : SlabPoolProfile} {b : PurePoolBudget}
    {oldReq newReq : Nat}
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax) (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (hb : b.BudgetBoundsAt cfg)
    (hstr' : (b.recordStructRealloc oldReq newReq).StructValidAt cfg)
    (hbound :
      (newReq ≤ SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
      (newReq ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) :
    (b.recordStructAlloc newReq).BudgetBoundsAt cfg ∧
    (b.recordStructRealloc oldReq newReq).BudgetBoundsAt cfg :=
  BudgetBoundsAt_recordStructRealloc_wide hcap_max hcnt_max hb hstr'
    (hbound.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩) id)

end PurePoolBudget

/-! ## 4. Pure `.temp` `realloc` Budget Transitions -/

/-- Pure budget update for `.temp`-kind growth `realloc` (`oldReq → newReq`): updates only
    live `sc = 63` `mmap` capacity and count while preserving `perm*`, `struct*`, and `tempUsed`. -/
@[expose] def pureRecordTempRealloc (b : PurePoolBudget) (oldReq newReq : Nat) : PurePoolBudget :=
  { b with
    mmapPhysCapSum := b.mmapPhysCapSum + pureMmapPhysCap newReq - pureMmapPhysCap oldReq
    mmapCount := b.mmapCount + pureMmapCountCost newReq - pureMmapCountCost oldReq }

@[simp] theorem PurePoolBudget.recordTempAlloc_recordFree_eq_pureRecordTempRealloc
    (b : PurePoolBudget) (oldReq newReq : Nat) :
    (b.recordTempAlloc newReq).recordFree .temp oldReq =
      pureRecordTempRealloc b oldReq newReq := by
  cases b
  simp [recordTempAlloc, recordFree, pureRecordTempRealloc]

theorem tempRealloc_budgetBoundsAt_of_reqOk
    {cfg : SlabPoolProfile} {b : PurePoolBudget} {oldReq newReq : Nat}
    (hb : b.BudgetBoundsAt cfg)
    (hbb : b.BudgetBoundsAt cfg → (b.recordTempAlloc newReq).BudgetBoundsAt cfg) :
    (pureRecordTempRealloc b oldReq newReq).BudgetBoundsAt cfg := by
  have hb' : (b.recordTempAlloc newReq).BudgetBoundsAt cfg := hbb hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1,
    by have := hb'.2.2.2.1; dsimp [pureRecordTempRealloc, PurePoolBudget.recordTempAlloc] at this ⊢; omega,
    by have := hb'.2.2.2.2; dsimp [pureRecordTempRealloc, PurePoolBudget.recordTempAlloc] at this ⊢; omega⟩

theorem tempRealloc_budgetBounds_of_reqOk
    {b : PurePoolBudget} {oldReq newReq : Nat}
    (hb : b.BudgetBounds)
    (hbb : b.BudgetBounds → (b.recordTempAlloc newReq).BudgetBounds) :
    (pureRecordTempRealloc b oldReq newReq).BudgetBounds := by
  have hb' : (b.recordTempAlloc newReq).BudgetBounds := hbb hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1,
    by have := hb'.2.2.2.1; dsimp [pureRecordTempRealloc, PurePoolBudget.recordTempAlloc] at this ⊢; omega,
    by have := hb'.2.2.2.2; dsimp [pureRecordTempRealloc, PurePoolBudget.recordTempAlloc] at this ⊢; omega⟩

theorem pureRecordTempRealloc_eq_struct_of_mmap
    (b : PurePoolBudget) {oldReq newReq : Nat}
    (hthr : MMAP_THRESHOLD ≤ newReq) :
    pureRecordTempRealloc b oldReq newReq = b.recordStructRealloc oldReq newReq := by
  have hsc : pureSlottedCountCost newReq = 0 := by
    unfold pureSlottedCountCost; split <;> omega
  have hsw : pureMaxSlottedWeight newReq = 0 := by
    unfold pureMaxSlottedWeight
    have hcond : newReq = 0 ∨ MMAP_THRESHOLD ≤ newReq := Or.inr hthr
    simp [hcond]
  simp [pureRecordTempRealloc, PurePoolBudget.recordStructRealloc, hsc, hsw]

end VerifiedLibraries.Mallocng.Pure

end
