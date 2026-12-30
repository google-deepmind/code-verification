/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.LivePoolTransitions
public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers

/-!
# Parametric Recycling Live-Occupancy Heap Base (`VerifiedLibraries.Mallocng.Proofs.LivePoolBase`)

Defines the static granularity profiles (`LivePoolProfile` and verified presets across `.gib64`,
`.gib2`, `.mib256`, and `.mib64`), the spatial heap predicates (`LivePoolStatePred`, `LivePoolCore`,
`LivePool`), `.bss` initialization (`LivePoolCore_init`, `LivePool_init`), and the recycling
`AbiSpec`s (`liveMallocSpec`, `liveCallocSpec`, `liveReallocNullSpec`, `liveReallocGrowSpec`,
`liveReallocFullSpec`, `liveFreeNullSpec`, `liveFreeBlockSpec`, `liveFreeSpec`,
`liveAlignedAllocSpec`, `livePosixMemalignUninitSpec`, `livePosixMemalignSpec`).

Unlike the monotonic `MallocngIface` (where `free` refunds `0` slots and `0` bytes for slotted
`< 131,052` B blocks), `LivePool` tracks remaining **live credit** `(availBytes, availBlocks)`:
- allocating `req` bytes consumes `(req, 1)` credit (`(availBytes - req, availBlocks - 1)`),
- freeing a non-null block `(ptr, req)` restores `(req, 1)` credit
  (`(availBytes + req, availBlocks + 1)`) for **both** slotted (`< 131,052` B) and individual-`mmap`
  (`≥ 131,052` B) allocations with zero arithmetic preconditions,
- growing `realloc(ptr, newReq)` (`oldReq ≤ newReq ≤ maxSingleReq`) consumes only `newReq - oldReq`
  bytes and `0` block credit (`(availBytes + oldReq - newReq, availBlocks)`).

Consequently, any finite or infinite loop that allocates and frees temporary buffers preserves
`(availBytes, availBlocks)` identically (`live_alloc_free_cycle_eq`) as long as peak simultaneous
live occupancy stays within `(maxLiveBytes, maxLiveBlocks)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `LivePoolProfile` & Verified Granularity Presets -/

/-- Granularity-specific upper limit on `maxMetaAreas` guaranteeing `metaShiftGuardAt vg st 25`
    for every state satisfying `st.metaAreas.length ≤ maxMetaAreas`. -/
@[expose] def LivePoolMetaShiftOk : VaGranularity → Nat → Prop
  | .gib64,  _            => True
  | .gib2,   _            => True
  | .gib1,   _            => True
  | .mib512, maxMetaAreas => maxMetaAreas + 25 ≤ 262107
  | .mib256, maxMetaAreas => maxMetaAreas + 25 ≤ 131037
  | .mib64,  maxMetaAreas => maxMetaAreas + 25 ≤ 32737

@[simp] theorem LivePoolMetaShiftOk_gib64 (n : Nat) : LivePoolMetaShiftOk .gib64 n = True := rfl
@[simp] theorem LivePoolMetaShiftOk_gib2 (n : Nat) : LivePoolMetaShiftOk .gib2 n = True := rfl
@[simp] theorem LivePoolMetaShiftOk_gib1 (n : Nat) : LivePoolMetaShiftOk .gib1 n = True := rfl
@[simp] theorem LivePoolMetaShiftOk_mib512 (n : Nat) :
    LivePoolMetaShiftOk .mib512 n = (n + 25 ≤ 262107) := rfl
@[simp] theorem LivePoolMetaShiftOk_mib256 (n : Nat) :
    LivePoolMetaShiftOk .mib256 n = (n + 25 ≤ 131037) := rfl
@[simp] theorem LivePoolMetaShiftOk_mib64 (n : Nat) :
    LivePoolMetaShiftOk .mib64 n = (n + 25 ≤ 32737) := rfl

/-- Complete static configuration for a 100%-live-recycled `mallocng` pool at granularity `vg`.
    Requiring `Pure.mmapAllocPageBytes cfg.maxSingleReq 4080 ≤ vg.maxVmaBytes` ensures uniform
    `2`-slot VMA accounting and unconditional `largeVaReserveGuardAt` across all six
    `VaGranularity` modes. -/
structure LivePoolProfile where
  vg             : VaGranularity
  cfg            : Pure.LivePoolBounds
  valid          : cfg.Valid
  slots_le_sup   : cfg.slotsInit ≤ vg.initSupply
  req_le_slot    : cfg.maxSingleReq ≤ maxMmapSlotReqAt vg
  req_pg_le_slot : vg ≠ .gib64 → Arm64.pageAlignUp (cfg.maxSingleReq + 20) ≤ maxMmapSlotReqAt vg
  req_vma_fit    : Pure.mmapAllocPageBytes cfg.maxSingleReq 4080 ≤ vg.maxVmaBytes
  meta_shift_ok  : LivePoolMetaShiftOk vg cfg.maxMetaAreas

namespace LivePoolProfile

private theorem mmapAllocPageBytes_mono {r1 r2 o1 o2 : Nat} (hr : r1 ≤ r2) (ho : o1 ≤ o2) :
    Pure.mmapAllocPageBytes r1 o1 ≤ Pure.mmapAllocPageBytes r2 o2 := by
  unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))

theorem req_le_max (p : LivePoolProfile) {req : Nat} (hreq : req ≤ p.cfg.maxSingleReq) :
    req ≤ Pure.MAX_MALLOC_REQ :=
  Nat.le_trans hreq p.valid.1

theorem req_le_mmapSlot (p : LivePoolProfile) {req : Nat} (hreq : req ≤ p.cfg.maxSingleReq) :
    req ≤ maxMmapSlotReqAt p.vg :=
  Nat.le_trans hreq p.req_le_slot

theorem mmapAllocPageBytes_le_vma (p : LivePoolProfile) {req offBytes : Nat}
    (hreq : req ≤ p.cfg.maxSingleReq) (hoff : offBytes ≤ 4080) :
    Pure.mmapAllocPageBytes req offBytes ≤ p.vg.maxVmaBytes :=
  Nat.le_trans (mmapAllocPageBytes_mono hreq hoff) p.req_vma_fit

theorem pageAlignUp_le_vma (p : LivePoolProfile) {req : Nat} (hreq : req ≤ p.cfg.maxSingleReq) :
    Arm64.pageAlignUp (req + 20) ≤ p.vg.maxVmaBytes := by
  have h1 : Arm64.pageAlignUp (req + 20) ≤ Pure.mmapAllocPageBytes req 4080 := by
    unfold Pure.mmapAllocPageBytes Arm64.pageAlignUp Arm64.Process.pageAlignUp PAGE_SIZE Arm64.Obj.pageSize
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  exact Nat.le_trans h1 (p.mmapAllocPageBytes_le_vma hreq (Nat.le_refl 4080))

theorem vmaTokenSlotCost_eq_two (p : LivePoolProfile) {sz : Nat} (hle : sz ≤ p.vg.maxVmaBytes) :
    vmaTokenSlotCost p.vg sz = 2 := by
  cases hv : p.vg with
  | gib64 | gib2 | gib1 | mib512 | mib256 => rfl
  | mib64 =>
    rw [hv] at hle
    have h64 : sz ≤ 67108864 := by simpa [VaGranularity.maxVmaBytes] using hle
    unfold vmaTokenSlotCost
    simp [h64]

theorem largeVaReserveGuard_of_le_vma (p : LivePoolProfile) {pgLen s : Nat}
    (hle : pgLen ≤ p.vg.maxVmaBytes) : largeVaReserveGuardAt p.vg pgLen s := by
  cases hv : p.vg with
  | gib64 | gib2 | gib1 | mib512 | mib256 => simp
  | mib64 => rw [hv] at hle; exact Or.inl hle

theorem metaShiftGuard_of_le (p : LivePoolProfile) {st : Pure.MallocngState}
    (hma : st.metaAreas.length ≤ p.cfg.maxMetaAreas) : metaShiftGuardAt p.vg st 25 := by
  have hok := p.meta_shift_ok
  cases hv : p.vg <;> rw [hv] at hok <;>
    simp only [LivePoolMetaShiftOk, metaShiftGuardAt_gib64, metaShiftGuardAt_gib2,
      metaShiftGuardAt_gib1, metaShiftGuardAt_mib512, metaShiftGuardAt_mib256,
      metaShiftGuardAt_mib64] at hok ⊢ <;> first | trivial | omega

/-- Small `.gib64` preset: `64` live blocks, `64 MiB` live bytes, `32 MiB` single alloc (`192 MiB` RAM, `2` VA slots reserved). -/
@[expose] def gib64Small : LivePoolProfile where
  vg := .gib64
  cfg := { physInit := 192 * 2 ^ 20, slotsInit := 3996, maxLiveBytes := 64 * 2 ^ 20,
           maxLiveBlocks := 64, maxSingleReq := 32 * 2 ^ 20, maxMetaAreas := 6 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun h => absurd rfl h
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- Medium `.gib64` preset: `512` live blocks, `4 GiB` live bytes, `2 GiB` single alloc (`7 GiB` RAM, `2` VA slots reserved). -/
@[expose] def gib64Medium : LivePoolProfile where
  vg := .gib64
  cfg := { physInit := 7 * 2 ^ 30, slotsInit := 3996, maxLiveBytes := 4 * 2 ^ 30,
           maxLiveBlocks := 512, maxSingleReq := 2 * 2 ^ 30, maxMetaAreas := 37 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun h => absurd rfl h
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- Large `.gib64` preset: `1,700` live blocks, `80 GiB` live bytes, `20 GiB` (`MAX_MALLOC_REQ`) single alloc (`104 GiB` RAM, `2` VA slots reserved). -/
@[expose] def gib64Large : LivePoolProfile where
  vg := .gib64
  cfg := { physInit := 104 * 2 ^ 30, slotsInit := 3996, maxLiveBytes := 80 * 2 ^ 30,
           maxLiveBlocks := 1700, maxSingleReq := Pure.MAX_MALLOC_REQ, maxMetaAreas := 120 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun h => absurd rfl h
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- Small `.gib2` preset: `256` live blocks, `256 MiB` live bytes, `128 MiB` single alloc (`768 MiB` RAM, `2` VA slots reserved). -/
@[expose] def gib2Small : LivePoolProfile where
  vg := .gib2
  cfg := { physInit := 768 * 2 ^ 20, slotsInit := 130798, maxLiveBytes := 256 * 2 ^ 20,
           maxLiveBlocks := 256, maxSingleReq := 128 * 2 ^ 20, maxMetaAreas := 20 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun _ => by decide
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- Medium `.gib2` preset: `4,096` live blocks, `8 GiB` live bytes, `2 GiB - 8 KiB` single alloc (`16 GiB` RAM, `2` VA slots reserved). -/
@[expose] def gib2Medium : LivePoolProfile where
  vg := .gib2
  cfg := { physInit := 16 * 2 ^ 30, slotsInit := 130798, maxLiveBytes := 8 * 2 ^ 30,
           maxLiveBlocks := 4096, maxSingleReq := 2 ^ 31 - 8192, maxMetaAreas := 286 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun _ => by decide
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- Large `.gib2` preset: `50,000` live blocks, `50 GiB` live bytes, `2 GiB - 8 KiB` single alloc (`106 GiB` RAM, `2` VA slots reserved). -/
@[expose] def gib2Large : LivePoolProfile where
  vg := .gib2
  cfg := { physInit := 106 * 2 ^ 30, slotsInit := 130798, maxLiveBytes := 50 * 2 ^ 30,
           maxLiveBlocks := 50000, maxSingleReq := 2 ^ 31 - 8192, maxMetaAreas := 3467 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun _ => by decide
  req_vma_fit := by decide
  meta_shift_ok := trivial

/-- High-block-count `.mib256` preset: `450,000` live blocks, `512 MiB` live bytes, `256 MiB` single alloc (`56 GiB` RAM, `2` VA slots reserved). -/
@[expose] def mib256ManyBlocks : LivePoolProfile where
  vg := .mib256
  cfg := { physInit := 56 * 2 ^ 30, slotsInit := 1046398, maxLiveBytes := 512 * 2 ^ 20,
           maxLiveBlocks := 450000, maxSingleReq := 256 * 2 ^ 20, maxMetaAreas := 31190 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun _ => by decide
  req_vma_fit := by decide
  meta_shift_ok := by unfold LivePoolMetaShiftOk; decide

/-- High-block-count `.mib64` preset: `450,000` live blocks, `512 MiB` live bytes, `64 MiB - 8 KiB` single alloc (`56 GiB` RAM, `2` VA slots reserved). -/
@[expose] def mib64ManyBlocks : LivePoolProfile where
  vg := .mib64
  cfg := { physInit := 56 * 2 ^ 30, slotsInit := 4189998, maxLiveBytes := 512 * 2 ^ 20,
           maxLiveBlocks := 450000, maxSingleReq := 2 ^ 26 - 8192, maxMetaAreas := 31190 }
  valid := by unfold Pure.LivePoolBounds.Valid; decide
  slots_le_sup := by decide
  req_le_slot := by decide
  req_pg_le_slot := fun _ => by decide
  req_vma_fit := by decide
  meta_shift_ok := by unfold LivePoolMetaShiftOk; decide

theorem gib64Small_slots_reserve2 :
    gib64Small.cfg.slotsInit + 2 ≤ gib64Small.vg.initSupply := by decide

theorem gib64Medium_slots_reserve2 :
    gib64Medium.cfg.slotsInit + 2 ≤ gib64Medium.vg.initSupply := by decide

theorem gib64Large_slots_reserve2 :
    gib64Large.cfg.slotsInit + 2 ≤ gib64Large.vg.initSupply := by decide

theorem gib2Small_slots_reserve2 :
    gib2Small.cfg.slotsInit + 2 ≤ gib2Small.vg.initSupply := by decide

theorem gib2Medium_slots_reserve2 :
    gib2Medium.cfg.slotsInit + 2 ≤ gib2Medium.vg.initSupply := by decide

theorem gib2Large_slots_reserve2 :
    gib2Large.cfg.slotsInit + 2 ≤ gib2Large.vg.initSupply := by decide

theorem mib256ManyBlocks_slots_reserve2 :
    mib256ManyBlocks.cfg.slotsInit + 2 ≤ mib256ManyBlocks.vg.initSupply := by decide

theorem mib64ManyBlocks_slots_reserve2 :
    mib64ManyBlocks.cfg.slotsInit + 2 ≤ mib64ManyBlocks.vg.initSupply := by decide

end LivePoolProfile

/-! ## 2. Spatial Predicates `LivePoolCore` & `LivePool` and `.bss` Initialization -/

/-- `HeapStatePred` adapter wrapping `Pure.LivePoolStateInv cfg liveBytes liveBlocks`. -/
@[expose] def LivePoolStatePred (cfg : Pure.LivePoolBounds) (liveBytes liveBlocks : Nat) :
    HeapStatePred :=
  fun st pa pe sa se => Pure.LivePoolStateInv cfg liveBytes liveBlocks st pa pe sa se

theorem LivePoolStatePred_shiftMono (cfg : Pure.LivePoolBounds) (lb lk : Nat) :
    (LivePoolStatePred cfg lb lk).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hpa hsa h => Pure.LivePoolStateInv.shiftMono cfg lb lk _ _ _ _ _ _ _ hpa hsa h

/-- `ErrnoOwn`-free 100%-live-recycled heap parameterized by remaining available credit
    `(availBytes, availBlocks)`. -/
@[expose] def LivePoolCore (p : LivePoolProfile) (γ : GName) (pl : LinkPlacement)
    (availBytes availBlocks : Nat) : SepProp :=
  ∃ₛ (lb lk : Nat),
    ⌜lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks⌝ ∗
    MallocngHeapCorePAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0

/-- Full 100%-live-recycled heap (`ErrnoOwn ∗ LivePoolCore`) parameterized by remaining
    available credit `(availBytes, availBlocks)`. -/
@[expose] def LivePool (p : LivePoolProfile) (γ : GName) (pl : LinkPlacement)
    (availBytes availBlocks : Nat) : SepProp :=
  ErrnoOwn ∗ LivePoolCore p γ pl availBytes availBlocks

@[simp] theorem LivePool_eq_errno_sep (p : LivePoolProfile) (γ : GName) (pl : LinkPlacement)
    (availBytes availBlocks : Nat) :
    LivePool p γ pl availBytes availBlocks = (ErrnoOwn ∗ LivePoolCore p γ pl availBytes availBlocks) := rfl

theorem LivePool_eq_exists_heap (p : LivePoolProfile) (γ : GName) (pl : LinkPlacement)
    (availBytes availBlocks : Nat) :
    LivePool p γ pl availBytes availBlocks =
      ∃ₛ (lb lk : Nat),
        ⌜lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks⌝ ∗
        MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0 := by
  unfold LivePool LivePoolCore
  rw [sepExists_sepConj_right]
  congr 1; funext lb
  rw [sepExists_sepConj_right]
  congr 1; funext lk
  rw [MallocngHeapPAt_eq_errno_sep]
  sep_perm

theorem LivePoolCore_mono {p : LivePoolProfile} {γ : GName} {pl : LinkPlacement}
    {b1 b2 k1 k2 : Nat} (hb : b2 ≤ b1) (hk : k2 ≤ k1) :
    LivePoolCore p γ pl b1 k1 ⊢ LivePoolCore p γ pl b2 k2 := by
  unfold LivePoolCore
  refine sepExists_elim fun lb => sepExists_elim fun lk =>
    pure_sepConj_elim_left fun ⟨hlb, hlk⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ lb)
  refine Entails.trans ?_ (sepExists_intro _ lk)
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem LivePool_mono {p : LivePoolProfile} {γ : GName} {pl : LinkPlacement}
    {b1 b2 k1 k2 : Nat} (hb : b2 ≤ b1) (hk : k2 ≤ k1) :
    LivePool p γ pl b1 k1 ⊢ LivePool p γ pl b2 k2 :=
  sepConj_mono_right ErrnoOwn (LivePoolCore_mono hb hk)

theorem LivePool_dup_tpidr (p : LivePoolProfile) (γ : GName) (pl : LinkPlacement)
    (availBytes availBlocks : Nat) :
    LivePool p γ pl availBytes availBlocks ⊢
      ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ LivePool p γ pl availBytes availBlocks := by
  unfold LivePool
  refine Entails.trans (sepConj_mono_left _ VerifiedLibraries.Mallocng.ShallowHelpers.errnoOwn_dup_tpidr) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

/-- Initializes `LivePoolCore p γ pl p.cfg.maxLiveBytes p.cfg.maxLiveBlocks` directly from
    `.bss` globals, initial `brk0`, `physMem physInit`, and `vaSlotsAt p.vg slotsInit`. -/
theorem LivePoolCore_init (p : LivePoolProfile) (pl : LinkPlacement) (brk0 : BitVec 64)
    (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName, LivePoolCore p γ pl p.cfg.maxLiveBytes p.cfg.maxLiveBlocks := by
  have hP0 : LivePoolStatePred p.cfg 0 0 (.empty brk0) physInit 0 slotsInit 0 :=
    Pure.LivePoolStateInv_init p.cfg hmin hbrk (by omega) (by omega)
  have hinit := MallocngHeapCorePAt_init p.vg pl brk0 physInit slotsInit hmin hbrk hphys_hi hP0
  have hsz_ctx : malloc_contextAtom.size = 928 := by decide
  have hsz_lock : malloc_lockAtom.size = 4 := by decide
  have hsz_rep : malloc_replacedAtom.size = 4 := by decide
  have hlock_eq : ptsTo (pl.atomAddr malloc_lockAtom.id) .full (List.replicate 4 0#8) =
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 := by
    unfold ptsToU32; rfl
  have hrep_eq : ptsTo (pl.atomAddr malloc_replacedAtom.id) .full (List.replicate 4 0#8) =
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 := by
    unfold ptsToU32; rfl
  refine Entails.trans (Q := ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ?_ ?_
  · unfold MallocngGlobalsInit BssDataAtomInit
    rw [hsz_ctx, hsz_lock, hsz_rep, hlock_eq, hrep_eq]
    sep_perm
  · refine Entails.trans hinit (bupd_mono (sepExists_mono fun γ => ?_))
    refine Entails.trans (MallocngHeapCorePAt_mono (LivePoolStatePred_shiftMono p.cfg 0 0)
      (Nat.zero_le physInit) (Nat.zero_le slotsInit)) ?_
    unfold LivePoolCore
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 0)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

theorem LivePool_init (p : LivePoolProfile) (pl : LinkPlacement) (brk0 : BitVec 64)
    (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat) (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : p.cfg.physInit ≤ physInit) (hphys_hi : physInit ≤ maxHeapPhysInit p.vg)
    (hslots_lo : p.cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗ MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt p.vg slotsInit) ⊢
      |==> ∃ₛ γ : GName, LivePool p γ pl p.cfg.maxLiveBytes p.cfg.maxLiveBlocks := by
  refine Entails.trans (sepConj_mono_right ErrnoOwn
    (LivePoolCore_init p pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo)) ?_
  refine Entails.trans (bupd_frame_l ErrnoOwn _) (bupd_mono ?_)
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun _ => Entails.rfl

private theorem mallocngBlock_heapCorePAt_vaLimit {vg : VaGranularity} {P : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {ptr : BitVec 64} {req pa sa : Nat} :
    (MallocngBlock γ ptr req ∗ MallocngHeapCorePAt vg P γ pl pa sa) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝ := by
  unfold MallocngBlock MallocngHeapCorePAt
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun info => ?_
  refine Entails.trans (Q := ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
      (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
        ∃ₛ (st : Pure.MallocngState) (pe se : Nat) (rids : List Nat),
          ⌜Pure.MallocngStateInv st ∧
            4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
              maxHeapPhysInit vg ∧
            P st pa pe sa se⌝ ∗
          ghostNatMapAuth γ st.allocTable)) ?_ ?_
  · refine Entails.trans (sepConj_mono_right _ (sepExists_mono fun st => sepExists_mono fun pe =>
      sepExists_mono fun se => sepExists_mono fun rids =>
        Entails.trans (Q := ⌜Pure.MallocngStateInv st ∧
            4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
              maxHeapPhysInit vg ∧
            P st pa pe sa se⌝ ∗ ghostNatMapAuth γ st.allocTable) (by sep_frame) Entails.rfl))
      (by sep_perm)
  refine pure_sepConj_elim_left fun ⟨hnz, _, h64, hptr, hreq⟩ => ?_
  simp only [sepExists_sepConj_right]
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun rids => ?_
  refine Entails.trans (Q := ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
        maxHeapPhysInit vg ∧
      P st pa pe sa se⌝ ∗
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hinv, _, _⟩ => ?_
  refine Entails.trans ghostNatMap_lookup (pure_elim fun htbl => ?_)
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun hz => hnz (BitVec.eq_of_toNat_eq hz)
  have hreq_lt : info.reqSize < 2 ^ 64 := by omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl, hptr_eq, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  generalize st.groups[gPos]'hgPos = g at hidx hsl hptr_eq hgw
  have hslot_wf := Pure.groupWf_slot hgw idx hidx
  rw [hsl] at hslot_wf
  have hfit : 16 * off + info.reqSize + 4 ≤ g.stride := hslot_wf.2.2.2.1
  have hlen : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hidx_le : idx + 1 ≤ g.lastIdx + 1 := by omega
  have hmul : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right g.stride hidx_le
  have hlim : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ Pure.PURE_USER_VA_LIMIT := by
    by_cases hmp : 0 < g.mapPages
    · have hm := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp; omega
    · have hm0 : g.mapPages = 0 := by omega
      have hm := hgw.2.2.2.2.2.2.2.2.2.2.2.2.1 hm0; omega
  have hsum_le : g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off + info.reqSize ≤ Pure.PURE_USER_VA_LIMIT := by
    have : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
    omega
  have hptr_nat : ptr.toNat = g.groupAddr.toNat + (16 + idx * g.stride) + 16 * off := by
    have h1 : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := hptr.symm.trans hptr_eq
    unfold Pure.GroupDesc.slotAddr at h1
    rw [h1]
    have hpuv : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    have h2 : (g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride)).toNat =
        g.groupAddr.toNat + (16 + idx * g.stride) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 16 + idx * g.stride < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h2, BitVec.toNat_ofNat]
    have : 16 * off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  have hva_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  exact pure_intro (by omega)

theorem mallocngBlock_livePoolCore_vaLimit {p : LivePoolProfile} {γ : GName} {pl : LinkPlacement}
    {ptr : BitVec 64} {req availBytes availBlocks : Nat} :
    (MallocngBlock γ ptr req ∗ LivePoolCore p γ pl availBytes availBlocks) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝ := by
  unfold LivePoolCore
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun lb => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun lk => ?_
  refine Entails.trans (Q := ⌜lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks⌝ ∗
      (MallocngBlock γ ptr req ∗ MallocngHeapCorePAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun _ => mallocngBlock_heapCorePAt_vaLimit

/-! ## 3. Recycling `AbiSpec`s & Exact Credit-Conservation Lemmas -/

/-- Exact net-zero credit conservation for an alloc+free cycle (`malloc`/`calloc` followed by `free`),
    enabling infinite temporary allocation loops with a constant loop invariant. -/
theorem live_alloc_free_cycle_eq {req availBytes availBlocks : Nat}
    (hb : req ≤ availBytes) (hk : 1 ≤ availBlocks) :
    availBytes - req + req = availBytes ∧ availBlocks - 1 + 1 = availBlocks := by
  omega

/-- Exact credit conservation for an alloc+grow+free cycle (`malloc(oldReq)` → `realloc(newReq)` → `free`). -/
theorem live_realloc_free_cycle_eq {oldReq newReq availBytes availBlocks : Nat}
    (hold : oldReq ≤ availBytes) (hgrow : oldReq ≤ newReq) (hnet : newReq - oldReq ≤ availBytes - oldReq)
    (hk : 1 ≤ availBlocks) :
    (availBytes - oldReq + oldReq - newReq) + newReq = availBytes ∧
    availBlocks - 1 + 1 = availBlocks := by
  omega

/-- Recycling `malloc(req)` / `__libc_malloc_impl(req)` contract over `(availBytes, availBlocks)`. -/
@[expose] def liveMallocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq availBytes availBlocks : Nat) (stackNeed : Nat := 4880) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧ req ≤ maxSingleReq ∧ req ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (availBytes - req) (availBlocks - 1)

#derive_abi_frames liveMallocSpec

/-- Recycling full-range zero-filled `calloc(nmemb, sz)` contract over `(availBytes, availBlocks)`. -/
@[expose] def liveCallocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq availBytes availBlocks : Nat) (stackNeed : Nat := 4928) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    ⌜1 ≤ total ∧ total ≤ maxSingleReq ∧ total ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (List.replicate total 0#8) ∗
    block ptr total ∗
    heap (availBytes - total) (availBlocks - 1)

#derive_abi_frames liveCallocSpec

/-- Recycling `realloc(NULL, req)` contract over `(availBytes, availBlocks)`. -/
@[expose] def liveReallocNullSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq availBytes availBlocks : Nat) (stackNeed : Nat := 4960) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x1.toNat
    ⌜rb.x0 = 0#64 ∧ 1 ≤ req ∧ req ≤ maxSingleReq ∧ req ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let req := rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (availBytes - req) (availBlocks - 1)

#derive_abi_frames liveReallocNullSpec

/-- Recycling `realloc(ptr, newReq)` growth contract (`oldReq ≤ newReq ≤ maxSingleReq`):
    requires zero extra block credit and only `newReq - oldReq ≤ availBytes` net byte credit. -/
@[expose] def liveReallocGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq availBytes availBlocks : Nat) (stackNeed : Nat := 4960) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ maxSingleReq ∧ newReq - oldReq ≤ availBytes⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (availBytes + oldReq - newReq) availBlocks

#derive_abi_frames liveReallocGrowSpec

/-- Specialized recycling `realloc(ptr, newReq)` contract for a fully initialized buffer (`bs.length = oldReq`). -/
@[expose] def liveReallocFullSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (availBytes availBlocks : Nat) (stackNeed : Nat := 4960) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ maxSingleReq ∧ newReq - bs.length ≤ availBytes⌝ ∗
    ptsTo ptr .full bs ∗
    block ptr bs.length ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (availBytes + bs.length - newReq) availBlocks

#derive_abi_frames liveReallocFullSpec

/-- Recycling `free(NULL)` contract preserving `(availBytes, availBlocks)`. -/
@[expose] def liveFreeNullSpec (heap : Nat → Nat → SepProp)
    (availBytes availBlocks : Nat) (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = 0#64⌝ ∗ heap availBytes availBlocks
  post := fun _ _ => heap availBytes availBlocks

#derive_abi_frames liveFreeNullSpec

/-- Recycling `free(ptr)` contract for a non-null block `(ptr, req)`: requires **zero**
    arithmetic preconditions and restores `(availBytes + req, availBlocks + 1)`! -/
@[expose] def liveFreeBlockSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req availBytes availBlocks : Nat) (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap availBytes availBlocks
  post := fun _ _ => heap (availBytes + req) (availBlocks + 1)

#derive_abi_frames liveFreeBlockSpec

/-- Unified recycling `free(p)` contract accepting either `p = 0#64` (`refundBytes = refundBlocks = 0`)
    or a live block `(p, req)` (`refundBytes = req, refundBlocks = 1`). -/
@[expose] def liveFreeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (refundBytes refundBlocks availBytes availBlocks : Nat) (stackNeed : Nat := 1680) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    heap availBytes availBlocks ∗
    ((⌜rb.x0 = 0#64 ∧ refundBytes = 0 ∧ refundBlocks = 0⌝) ∨ₛ
      (∃ₛ req, ⌜rb.x0 ≠ 0#64 ∧ refundBytes = req ∧ refundBlocks = 1⌝ ∗
        ptsToUninit rb.x0 req ∗ block rb.x0 req))
  post := fun _ _ => heap (availBytes + refundBytes) (availBlocks + refundBlocks)

#derive_abi_frames liveFreeSpec

/-- Recycling `aligned_alloc(align, sz)` contract (`align ∈ {1,2,4,8,16}`, `1 ≤ sz ≤ min maxSingleReq (MMAP_THRESHOLD - 1)`). -/
@[expose] def liveAlignedAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq availBytes availBlocks : Nat) (stackNeed : Nat := 4912) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x0.toNat
    let req := rb.x1.toNat
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      1 ≤ req ∧ req ≤ Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
      req ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let align := rb.x0.toNat
    let req := rb.x1.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (availBytes - req) (availBlocks - 1)

#derive_abi_frames liveAlignedAllocSpec

/-- Recycling `posix_memalign(memptr, align, sz)` contract for uninitialized `*memptr`
    (`align ∈ {8, 16}`, `1 ≤ sz ≤ min maxSingleReq (MMAP_THRESHOLD - 1)`). -/
@[expose] def livePosixMemalignUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq availBytes availBlocks : Nat) (stackNeed : Nat := 4944) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0
    let align := rb.x1.toNat
    let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
      req ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    ptsToUninit memptr 8 ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let memptr := rb.x0
    let align := rb.x1.toNat
    let req := rb.x2.toNat
    ∃ₛ ptr : BitVec 64,
      ⌜rb'.x0.truncate 32 = 0#32 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 memptr .full ptr ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (availBytes - req) (availBlocks - 1)

#derive_abi_frames livePosixMemalignUninitSpec

/-- Recycling `posix_memalign(memptr, align, sz)` contract overwriting initialized `*memptr = oldVal`. -/
@[expose] def livePosixMemalignSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxSingleReq : Nat) (oldVal : BitVec 64)
    (availBytes availBlocks : Nat) (stackNeed : Nat := 4944) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let memptr := rb.x0
    let align := rb.x1.toNat
    let req := rb.x2.toNat
    ⌜(align = 8 ∨ align = 16) ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ req ∧ req ≤ Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
      req ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
    ptsToU64 memptr .full oldVal ∗
    heap availBytes availBlocks
  post := fun rb rb' =>
    let memptr := rb.x0
    let align := rb.x1.toNat
    let req := rb.x2.toNat
    ∃ₛ ptr : BitVec 64,
      ⌜rb'.x0.truncate 32 = 0#32 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 memptr .full ptr ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (availBytes - req) (availBlocks - 1)

#derive_abi_frames livePosixMemalignSpec

end VerifiedLibraries.Mallocng
