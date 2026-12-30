/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolAlloc
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfile
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileInv

import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfileTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds
import VerifiedLibraries.Mallocng.Proofs.Malloc
import VerifiedLibraries.Mallocng.Proofs.MallocImplMmap
import VerifiedLibraries.Mallocng.Proofs.MallocImplMmapBase
import VerifiedLibraries.Mallocng.Proofs.Free
import VerifiedLibraries.Mallocng.Proofs.Realloc

/-!
# Profile-Parametric `SlabPoolAt`, `.temp` `realloc` Budgets, & `malloc`/`free` Contracts

Defines the `SlabPoolProfile`-parametric heap predicates (`SlabPoolStatePredAt`, `SlabPoolCoreAt`,
`SlabPoolAt`), the `.temp` growth-`realloc` budget update `recordTempRealloc` and request
admissibility predicates (`SlabReallocGrowTempReqOk*`, `SlabTempAllocReqOkWide2At`), and the
`SlabPoolAt` `malloc`/`free` contracts over `VaGranularity.gib2`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `SlabPoolStatePredAt`, `SlabPoolCoreAt`, & `SlabPoolAt` -/

/-- `SlabPoolProfile`-parametric `HeapStatePred` wrapping `Pure.SlabPoolStateInvAt`. -/
@[expose] def SlabPoolStatePredAt (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) : HeapStatePred :=
  fun st physAvail physExtra slotsAvail slotsExtra =>
    Pure.SlabPoolStateInvAt cfg b tempTable st
      physAvail physExtra slotsAvail slotsExtra

/-- @[inv_witness SlabPoolStatePredAt reachable]
    Initial `.bss` `MallocngState.empty` satisfies `SlabPoolStatePredAt cfg PurePoolBudget.init`. -/
theorem SlabPoolStatePredAt_init {cfg : Pure.SlabPoolProfile} (hcfg : cfg.Valid)
    {brk0 : BitVec 64} {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : cfg.bounds.physInit ≤ physAvail + physExtra)
    (hslots : cfg.bounds.slotsInit ≤ slotsAvail + slotsExtra) :
    SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none) (.empty brk0)
      physAvail physExtra slotsAvail slotsExtra :=
  Pure.SlabPoolStateInvAt_init hcfg hmin hlim hphys hslots

theorem SlabPoolStatePredAt_shiftMono (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) :
    (SlabPoolStatePredAt cfg b tempTable).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp hs h =>
    Pure.SlabPoolStateInvAt.shiftMono b tempTable _ _ _ _ _ _ _ hp hs h

/-- Core `SlabPoolProfile`-parametric `.gib2` slab pool (without `ErrnoOwn`). -/
@[expose] def SlabPoolCoreAt (cfg : Pure.SlabPoolProfile) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) : SepProp :=
  ∃ₛ tempTable : Nat → Option (List (BitVec 8)),
    ghostNatMapAuth γTemp tempTable ∗
    MallocngHeapCorePAt .gib2 (SlabPoolStatePredAt cfg b tempTable) γ pl 0 0

/-- Full `SlabPoolProfile`-parametric `.gib2` slab pool (`ErrnoOwn ∗ SlabPoolCoreAt`). -/
@[expose] def SlabPoolAt (cfg : Pure.SlabPoolProfile) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) : SepProp :=
  ErrnoOwn ∗ SlabPoolCoreAt cfg γ γTemp pl b

@[simp] theorem SlabPoolAt_eq_errno_sep (cfg : Pure.SlabPoolProfile) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPoolAt cfg γ γTemp pl b = (ErrnoOwn ∗ SlabPoolCoreAt cfg γ γTemp pl b) := rfl

theorem SlabPoolAt_eq_exists_heap (cfg : Pure.SlabPoolProfile) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPoolAt cfg γ γTemp pl b =
      ∃ₛ tempTable : Nat → Option (List (BitVec 8)),
        ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePredAt cfg b tempTable) γ pl 0 0 := by
  unfold SlabPoolAt SlabPoolCoreAt
  rw [sepExists_sepConj_right]
  refine sepExists_congr fun tempTable => ?_
  rw [MallocngHeapPAt_eq_errno_sep]
  sep_perm

/-- Embed `SlabPoolCore DEFAULT_SLAB_BOUNDS` into `SlabPoolCoreAt DEFAULT_SLAB_PROFILE`. -/
theorem slabPoolCoreAt_of_slabPoolCore (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPoolCore Pure.DEFAULT_SLAB_BOUNDS γ γTemp pl b ⊢
      SlabPoolCoreAt Pure.DEFAULT_SLAB_PROFILE γ γTemp pl b := by
  unfold SlabPoolCore SlabPoolCoreAt
  refine sepExists_mono fun tempTable => sepConj_mono .rfl ?_
  exact MallocngHeapCorePAt_imp fun _ _ _ _ h => h.toAt

/-- Embed `SlabPool DEFAULT_SLAB_BOUNDS` into `SlabPoolAt DEFAULT_SLAB_PROFILE`. -/
theorem slabPoolAt_of_slabPool (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPool Pure.DEFAULT_SLAB_BOUNDS γ γTemp pl b ⊢
      SlabPoolAt Pure.DEFAULT_SLAB_PROFILE γ γTemp pl b :=
  sepConj_mono .rfl (slabPoolCoreAt_of_slabPoolCore γ γTemp pl b)

/-- Initialize `SlabPoolCoreAt cfg` from zeroed `.bss` globals, `brkOwn`, `physMem`, and
    `.gib2` `vaSlotsAt`. -/
theorem slabPoolCoreAt_init {cfg : Pure.SlabPoolProfile} (hcfg : cfg.Valid)
    (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.bounds.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.bounds.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗
      physMem physInit ∗ vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ (γ γTemp : GName),
        SlabPoolCoreAt cfg γ γTemp pl Pure.PurePoolBudget.init := by
  have hP0 : SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none)
      (.empty brk0) physInit 0 slotsInit 0 :=
    SlabPoolStatePredAt_init hcfg hmin hbrk (by omega) (by omega)
  have hheap :
      (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗
        physMem physInit ∗ vaSlotsAt .gib2 slotsInit) ⊢
        |==> ∃ₛ γ : GName,
          MallocngHeapCorePAt .gib2 (SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none))
            γ pl physInit slotsInit := by
    unfold MallocngGlobalsInit BssDataAtomInit
    have hctx_sz : malloc_contextAtom.size = 928 := by decide
    have hlock_bs : List.replicate malloc_lockAtom.size 0#8 = leBytes32 0#32 := by decide
    have hrep_bs : List.replicate malloc_replacedAtom.size 0#8 = leBytes32 0#32 := by decide
    rw [hctx_sz, hlock_bs, hrep_bs]
    refine Entails.trans ?_
      (MallocngHeapCorePAt_init .gib2 pl brk0 physInit slotsInit hmin hbrk hphys_hi hP0)
    unfold ptsToU32
    sep_frame
  have hrebud : ∀ γ : GName,
      MallocngHeapCorePAt .gib2 (SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none))
        γ pl physInit slotsInit ⊢
      |==> ∃ₛ (γ' γTemp : GName),
        SlabPoolCoreAt cfg γ' γTemp pl Pure.PurePoolBudget.init := fun γ => by
    have h0 := MallocngHeapCorePAt_rebudget (vg := .gib2) (γ := γ) (pl := pl)
      (P := SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none))
      (Q := SlabPoolStatePredAt cfg Pure.PurePoolBudget.init (fun _ => none))
      (pa1 := physInit) (sa1 := slotsInit) (pa2 := 0) (sa2 := 0)
      (fun st pe se _ hP =>
        ⟨physInit + pe, slotsInit + se, by omega, by omega, hP.rebudget_zero⟩)
    refine Entails.trans h0 ?_
    refine Entails.trans (by rw [← emp_sepConj (MallocngHeapCorePAt ..)]; exact .rfl) ?_
    refine Entails.trans (sepConj_mono ghostNatMap_alloc_empty .rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ γ)
    refine sepExists_mono fun γTemp => ?_
    unfold SlabPoolCoreAt
    exact sepExists_intro
      (fun tempTable => ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapCorePAt .gib2 (SlabPoolStatePredAt cfg Pure.PurePoolBudget.init tempTable) γ pl 0 0)
      (fun _ => none)
  refine Entails.trans hheap ?_
  refine Entails.trans (bupd_mono (sepExists_elim fun γ => hrebud γ)) ?_
  rw [bupd_trans]; exact .rfl

/-- Initialize `SlabPoolAt cfg` (including `ErrnoOwn`). -/
theorem slabPoolAt_init {cfg : Pure.SlabPoolProfile} (hcfg : cfg.Valid)
    (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.bounds.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.bounds.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗ MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗
      physMem physInit ∗ vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ (γ γTemp : GName),
        SlabPoolAt cfg γ γTemp pl Pure.PurePoolBudget.init := by
  refine Entails.trans (sepConj_mono .rfl (slabPoolCoreAt_init hcfg pl brk0 physInit slotsInit
    hmin hbrk hphys_lo hphys_hi hslots_lo)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  simp only [sepExists_sepConj_right]
  refine sepExists_mono fun γ => sepExists_mono fun γTemp => ?_
  rw [SlabPoolAt_eq_errno_sep]
  exact .rfl

/-! ## 2. `recordTempRealloc`, Request-Admissibility Predicates, & Block Drop -/

/-- Updates `SlabPoolBudget` for a `.temp`-kind growth `realloc(ptr, newReq)`:
    zero `.perm`/`.struct` charge, `tempUsed` unchanged, and exact `mmap` delta. -/
@[expose] def recordTempRealloc (b : SlabPoolBudget) (oldReq newReq : Nat) : SlabPoolBudget :=
  Pure.pureRecordTempRealloc b oldReq newReq

@[simp] theorem recordTempAlloc_recordFree_eq_recordTempRealloc
    (b : SlabPoolBudget) (oldReq newReq : Nat) :
    (b.recordTempAlloc newReq).recordFree .temp oldReq = recordTempRealloc b oldReq newReq :=
  Pure.PurePoolBudget.recordTempAlloc_recordFree_eq_pureRecordTempRealloc b oldReq newReq

@[simp] theorem recordAlloc_temp_recordFree_eq_recordTempRealloc
    (b : SlabPoolBudget) (oldReq newReq : Nat) :
    (b.recordAlloc .temp newReq).recordFree .temp oldReq = recordTempRealloc b oldReq newReq :=
  Pure.PurePoolBudget.recordTempAlloc_recordFree_eq_pureRecordTempRealloc b oldReq newReq

@[simp] theorem recordTempRealloc_cancel_temp (b : SlabPoolBudget) (oldReq newReq : Nat) :
    recordTempRealloc (b.recordTempAlloc oldReq) oldReq newReq = b.recordTempAlloc newReq := by
  cases b
  simp only [recordTempRealloc, Pure.pureRecordTempRealloc, Pure.PurePoolBudget.recordTempAlloc]
  congr 1 <;> omega

@[simp] theorem recordTempRealloc_self (b : SlabPoolBudget) (req : Nat) :
    recordTempRealloc b req req = b := by
  cases b
  simp only [recordTempRealloc, Pure.pureRecordTempRealloc]
  congr 1 <;> omega

theorem recordTempRealloc_recordFree_temp {b : SlabPoolBudget} {oldReq newReq : Nat}
    (hcap : Pure.pureMmapPhysCap oldReq ≤ b.mmapPhysCapSum)
    (hcnt : Pure.pureMmapCountCost oldReq ≤ b.mmapCount) :
    (recordTempRealloc b oldReq newReq).recordFree .temp newReq = b.recordFree .temp oldReq := by
  cases b
  simp only [recordTempRealloc, Pure.pureRecordTempRealloc, Pure.PurePoolBudget.recordFree] at hcap hcnt ⊢
  congr 1 <;> omega

/-- Profile-parametric unified precondition across `.perm`, `.struct`, and `.temp`
    `SlabPoolAt cfg` allocations (Regime 1 `mmapCount ≤ 240`, Regime 2 `req ≤ 100 MiB`). -/
@[expose] def SlabAllocReqOkAt (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (k : SlabBlockKind) (req : Nat) : Prop :=
  1 ≤ req ∧
  (b.BudgetBoundsAt cfg → (b.recordAlloc k req).BudgetBoundsAt cfg) ∧
  ((req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
   (req ≤ 100 * 2 ^ 20 ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))

/-- Widened Regime-1 (`mmapCount ≤ 240`) allocation precondition at `DEFAULT_SLAB_PROFILE`. -/
@[expose] def SlabAllocReqOkWide (b : SlabPoolBudget) (k : SlabBlockKind) (req : Nat) : Prop :=
  SlabAllocReqOkAt Pure.DEFAULT_SLAB_PROFILE b k req

/-- Profile-parametric `.temp` allocation precondition with widened Regime 2
    (`req ≤ SLAB_REGIME2_MAX_REQ = 200 MiB`, `mmapPhysCapSum ≤ 570,000,000`, `mmapCount ≤ 240`). -/
@[expose] def SlabTempAllocReqOkWide2At (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (req : Nat) : Prop :=
  1 ≤ req ∧
  (b.BudgetBoundsAt cfg → (b.recordAlloc .temp req).BudgetBoundsAt cfg) ∧
  ((req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
   (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))

theorem SlabAllocReqOkAt.le_regime1 {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {k : SlabBlockKind} {req : Nat} (h : SlabAllocReqOkAt cfg b k req) :
    req ≤ Pure.SLAB_REGIME1_MAX_REQ := by
  rcases h.2.2 with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
  · exact hr
  · unfold Pure.SLAB_REGIME1_MAX_REQ; omega

theorem SlabTempAllocReqOkWide2At.le_regime1 {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {req : Nat} (h : SlabTempAllocReqOkWide2At cfg b req) :
    req ≤ Pure.SLAB_REGIME1_MAX_REQ := by
  rcases h.2.2 with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
  · exact hr
  · unfold Pure.SLAB_REGIME2_MAX_REQ at hr
    unfold Pure.SLAB_REGIME1_MAX_REQ; omega

/-- Pure precondition for `.temp`-kind growth `realloc(ptr, newReq)` on `SlabPool`. -/
@[expose] def SlabReallocGrowTempReqOk (b : SlabPoolBudget) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq : Nat) (p : BitVec 64) (newReq : Nat) : Prop :=
  p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
  SlabAllocReqOk b .temp newReq

/-- Widened Regime-1 (`mmapCount ≤ 240`) precondition for `.temp` growth `realloc` at
    `DEFAULT_SLAB_PROFILE`. -/
@[expose] def SlabReallocGrowTempReqOkWide (b : SlabPoolBudget) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq : Nat) (p : BitVec 64) (newReq : Nat) : Prop :=
  p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
  SlabAllocReqOkWide b .temp newReq

/-- Profile-parametric precondition for `.temp`-kind growth `realloc(ptr, newReq)` on
    `SlabPoolAt cfg` (Regime 1 `≤ 256 MiB` or widened Regime 2 `≤ SLAB_REGIME2_MAX_REQ = 200 MiB`,
    with `mmapCount ≤ 240`). -/
@[expose] def SlabReallocGrowTempReqOkWideAt (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (p : BitVec 64) (newReq : Nat) : Prop :=
  p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
  1 ≤ newReq ∧
  (b.BudgetBoundsAt cfg → (b.recordAlloc .temp newReq).BudgetBoundsAt cfg) ∧
  ((newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
   (newReq ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))

/-- Profile-parametric precondition for `.temp` growth `realloc` using `SlabAllocReqOkAt cfg`. -/
@[expose] def SlabReallocGrowTempReqOkAt (cfg : Pure.SlabPoolProfile) (b : SlabPoolBudget)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat) (p : BitVec 64) (newReq : Nat) : Prop :=
  p = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReq ∧
  SlabAllocReqOkAt cfg b .temp newReq

theorem SlabReallocGrowTempReqOkWideAt.le_regime1 {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {ptr p : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (h : SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq) :
    newReq ≤ Pure.SLAB_REGIME1_MAX_REQ := by
  rcases h.2.2.2.2.2.2.2 with ⟨hr, _, _⟩ | ⟨hr, _, _⟩
  · exact hr
  · unfold Pure.SLAB_REGIME2_MAX_REQ at hr
    unfold Pure.SLAB_REGIME1_MAX_REQ; omega

theorem SlabReallocGrowTempReqOkAt.toWideAt {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {ptr p : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (h : SlabReallocGrowTempReqOkAt cfg b ptr bs oldReq p newReq) :
    SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq := by
  rcases h with ⟨h1, h2, h3, h4, h5, ha1, ha2, hreg⟩
  refine ⟨h1, h2, h3, h4, h5, ha1, ha2, ?_⟩
  rcases hreg with h1' | ⟨hr, hp, hc⟩
  · exact Or.inl h1'
  · exact Or.inr ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hp, hc⟩

theorem SlabReallocGrowTempReqOkWide.toWideAt {b : SlabPoolBudget} {ptr p : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (h : SlabReallocGrowTempReqOkWide b ptr bs oldReq p newReq) :
    SlabReallocGrowTempReqOkWideAt Pure.DEFAULT_SLAB_PROFILE b ptr bs oldReq p newReq :=
  SlabReallocGrowTempReqOkAt.toWideAt h

/-- Sufficient Regime 1 numeric conditions for `SlabReallocGrowTempReqOkWideAt` (`mmapCount ≤ 240`). -/
theorem slabReallocGrowTempReqOkWideAt_of_regime1 {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {ptr p : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (hcap_max : 680000000 ≤ cfg.mmapPhysCapMax)
    (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (htemp : b.tempUsed + 1 ≤ cfg.maxTempUsed)
    (hreq : newReq ≤ Pure.SLAB_REGIME1_MAX_REQ)
    (hmmapP : b.mmapPhysCapSum ≤ 280000000)
    (hmmapC : b.mmapCount ≤ 240) :
    SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inl ⟨hreq, hmmapP, hmmapC⟩⟩
  have hmp := Pure.pureMmapPhysCap_le_linear newReq
  have hmc := Pure.pureMmapCountCost_le_one newReq
  have hmax : Pure.SLAB_REGIME1_MAX_REQ = 256 * 2 ^ 20 := rfl
  refine ⟨hbb.1, hbb.2.1, htemp, ?_, ?_⟩ <;>
    (dsimp only [Pure.PurePoolBudget.recordAlloc, Pure.PurePoolBudget.recordTempAlloc]; omega)

/-- Sufficient Regime 2 numeric conditions for `SlabReallocGrowTempReqOkWideAt`
    (`newReq ≤ SLAB_REGIME2_MAX_REQ`, `mmapPhysCapSum ≤ 570,000,000`, `mmapCount ≤ 240`,
    and `b.mmapPhysCapSum + Pure.pureMmapPhysCap newReq ≤ cfg.mmapPhysCapMax`). -/
theorem slabReallocGrowTempReqOkWideAt_of_regime2 {cfg : Pure.SlabPoolProfile} {b : SlabPoolBudget}
    {ptr p : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (hcnt_max : 245 ≤ cfg.mmapCountMax)
    (htemp : b.tempUsed + 1 ≤ cfg.maxTempUsed)
    (hreq : newReq ≤ Pure.SLAB_REGIME2_MAX_REQ)
    (hmmapP : b.mmapPhysCapSum ≤ 570000000)
    (hmmapSum : b.mmapPhysCapSum + Pure.pureMmapPhysCap newReq ≤ cfg.mmapPhysCapMax)
    (hmmapC : b.mmapCount ≤ 240) :
    SlabReallocGrowTempReqOkWideAt cfg b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inr ⟨hreq, hmmapP, hmmapC⟩⟩
  have hmc := Pure.pureMmapCountCost_le_one newReq
  refine ⟨hbb.1, hbb.2.1, htemp, ?_, ?_⟩
  · simpa [Pure.PurePoolBudget.recordAlloc, Pure.PurePoolBudget.recordTempAlloc] using hmmapSum
  · dsimp only [Pure.PurePoolBudget.recordAlloc, Pure.PurePoolBudget.recordTempAlloc]; omega

/-- Sufficient Regime 1 numeric conditions for `SlabReallocGrowTempReqOkWide` (`mmapCount ≤ 240`). -/
theorem slabReallocGrowTempReqOkWide_of {b : SlabPoolBudget} {ptr p : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (htemp : b.tempUsed + 1 ≤ Pure.MAX_TEMP_USED)
    (hreq : newReq ≤ Pure.SLAB_REGIME1_MAX_REQ)
    (hmmapP : b.mmapPhysCapSum ≤ 280000000)
    (hmmapC : b.mmapCount ≤ 240) :
    SlabReallocGrowTempReqOkWide b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inl ⟨hreq, hmmapP, hmmapC⟩⟩
  have hmp := Pure.pureMmapPhysCap_le_linear newReq
  have hmc := Pure.pureMmapCountCost_le_one newReq
  have hmax : Pure.SLAB_REGIME1_MAX_REQ = 256 * 2 ^ 20 := rfl
  refine ⟨hbb.1, hbb.2.1, htemp, ?_, ?_⟩ <;>
    (dsimp only [Pure.PurePoolBudget.recordAlloc, Pure.PurePoolBudget.recordTempAlloc,
      Pure.DEFAULT_SLAB_PROFILE]; omega)

/-- Sufficient Regime 2 numeric conditions for `SlabReallocGrowTempReqOkWide`. -/
theorem slabReallocGrowTempReqOkWide_of_regime2 {b : SlabPoolBudget} {ptr p : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (htemp : b.tempUsed + 1 ≤ Pure.MAX_TEMP_USED)
    (hreq : newReq ≤ 100 * 2 ^ 20)
    (hmmapP : b.mmapPhysCapSum ≤ 570000000)
    (hmmapC : b.mmapCount ≤ 240) :
    SlabReallocGrowTempReqOkWide b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inr ⟨hreq, hmmapP, hmmapC⟩⟩
  have hmp := Pure.pureMmapPhysCap_le_linear newReq
  have hmc := Pure.pureMmapCountCost_le_one newReq
  refine ⟨hbb.1, hbb.2.1, htemp, ?_, ?_⟩ <;>
    (dsimp only [Pure.PurePoolBudget.recordAlloc, Pure.PurePoolBudget.recordTempAlloc,
      Pure.DEFAULT_SLAB_PROFILE]; omega)

/-- Sufficient Regime 1 numeric conditions for `SlabReallocGrowTempReqOk` (`mmapCount ≤ 120`). -/
theorem slabReallocGrowTempReqOk_of {b : SlabPoolBudget} {ptr p : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (htemp : b.tempUsed + 1 ≤ Pure.MAX_TEMP_USED)
    (hreq : newReq ≤ Pure.SLAB_REGIME1_MAX_REQ)
    (hmmapP : b.mmapPhysCapSum ≤ 280000000)
    (hmmapC : b.mmapCount ≤ 120) :
    SlabReallocGrowTempReqOk b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inl ⟨hreq, hmmapP, hmmapC⟩⟩
  exact Pure.PurePoolBudget.BudgetBounds_recordTempAlloc hbb htemp (Or.inl ⟨hreq, hmmapP, hmmapC⟩)

/-- Sufficient Regime 2 numeric conditions for `SlabReallocGrowTempReqOk` (`req ≤ 100 MiB`). -/
theorem slabReallocGrowTempReqOk_of_regime2 {b : SlabPoolBudget} {ptr p : BitVec 64}
    {bs : List (BitVec 8)} {oldReq newReq : Nat}
    (hp : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (h1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (htemp : b.tempUsed + 1 ≤ Pure.MAX_TEMP_USED)
    (hreq : newReq ≤ 100 * 2 ^ 20)
    (hmmapP : b.mmapPhysCapSum ≤ 570000000)
    (hmmapC : b.mmapCount ≤ 240) :
    SlabReallocGrowTempReqOk b ptr bs oldReq p newReq := by
  refine ⟨hp, hnz, hbs, h1, hle, by omega, fun hbb => ?_, Or.inr ⟨hreq, hmmapP, hmmapC⟩⟩
  exact Pure.PurePoolBudget.BudgetBounds_recordTempAlloc hbb htemp (Or.inr ⟨hreq, hmmapP, hmmapC⟩)

/-- Drop the `.temp` ghost tag of a non-zero `SlabBlock γ γTemp .temp ptr req` into a
    `SlabPoolBlock γ ptr req`. -/
theorem slabBlock_temp_to_slabPoolBlock {γ γTemp : GName} {ptr : BitVec 64} {req : Nat}
    (hpos : 1 ≤ req) :
    SlabBlock γ γTemp .temp ptr req ⊢ SlabPoolBlock γ ptr req :=
  slabBlock_to_slabPoolBlock hpos

/-! ## 3. `SlabPoolAt` `malloc` & `free` Contracts -/

private theorem finish_slabPoolAt_malloc_post {cfg : Pure.SlabPoolProfile} {γ γTemp : GName}
    {pl : LinkPlacement} {b : SlabPoolBudget} {k : SlabBlockKind}
    {tempTable : Nat → Option (List (BitVec 8))}
    {st stOut : Pure.MallocngState} {retiredIds : List Nat}
    {ptr : BitVec 64} {req allocId pe se physRem slotsRem : Nat}
    (hP : Pure.SlabPoolStateInvAt cfg b tempTable st 0 pe 0 se)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (haid_ge : st.nextAllocId ≤ allocId)
    (hinvOut : Pure.MallocngStateInv stOut)
    (hcapOut : 4096 * stOut.metaAreas.length + (stOut.groups.map Pure.GroupDesc.physBytes).sum +
      physRem ≤ maxHeapPhysInit .gib2)
    (hPOut : Pure.SlabPoolStateInvAt cfg (b.recordAlloc k req)
      (Pure.tempTableAlloc tempTable k allocId) stOut 0 physRem 0 slotsRem) :
    ((ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt .gib2 γ pl stOut retiredIds physRem slotsRem) ∗
      ghostNatMapAuth γTemp tempTable) ⊢
      |==> (ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗
        SlabPoolAt cfg γ γTemp pl (b.recordAlloc k req)) := by
  have hpack_heap : ∀ t' : Nat → Option (List (BitVec 8)),
      Pure.SlabPoolStateInvAt cfg (b.recordAlloc k req) t' stOut 0 physRem 0 slotsRem →
      mmapOpenHeapSepAt .gib2 γ pl stOut retiredIds physRem slotsRem ⊢
        MallocngHeapPAt .gib2 (SlabPoolStatePredAt cfg (b.recordAlloc k req) t') γ pl 0 0 := by
    intro t' hinv'
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ stOut)
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    refine pure_sepConj_intro_left ⟨hinvOut, by omega, hinv'⟩ ?_
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    simp only [Nat.zero_add]
    sep_frame
  cases k with
  | perm =>
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabBlock_perm, SlabPoolAt_eq_exists_heap]
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono
      (pure_sepConj_intro_left hreq_hi (MallocngBlockWithId_to_block (allocId := allocId)))
      (sepExists_intro _ tempTable)))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (hpack_heap tempTable hPOut))))
    sep_frame
  | struct =>
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabBlock_struct, SlabPoolAt_eq_exists_heap]
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono
      (pure_sepConj_intro_left hreq_hi (MallocngBlockWithId_to_block (allocId := allocId)))
      (sepExists_intro _ tempTable)))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (hpack_heap tempTable hPOut))))
    sep_frame
  | temp =>
    have hfresh : tempTable allocId = none := hP.tempTable_none_of_ge_nextAllocId haid_ge
    have hins := ghostNatMap_insert (γ := γTemp) (m := tempTable) (k := allocId) [1#8] hfresh
    refine Entails.trans (sepConj_mono .rfl hins) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    rw [SlabBlock_temp, SlabPoolAt_eq_exists_heap]
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono
      (pure_sepConj_intro_left hreq_hi (sepExists_intro _ allocId))
      (sepExists_intro _ (Pure.tempTableAlloc tempTable .temp allocId))))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (hpack_heap _ hPOut))))
    simp only [Pure.tempTableAlloc_temp]
    sep_frame

private theorem libc_malloc_slabPoolAt_core_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (b : SlabPoolBudget) (reqOk : Nat → Prop)
    (hreq_imp : ∀ req, reqOk req →
      1 ≤ req ∧
      (b.BudgetBoundsAt cfg → (b.recordAlloc k req).BudgetBoundsAt cfg) ∧
      ((req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 240) ∨
       (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240))) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜reqOk req⌝ ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp k ptr req ∗
          SlabPoolAt cfg γ γTemp pl (b.recordAlloc k req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocCustomSpec]
  let req := rb0.x0.toNat
  refine Reaches.assert_pure (φ := reqOk req) (by sep_frame) fun hok => ?_
  obtain ⟨hreq1, hb_step, hreg⟩ := hreq_imp req hok
  rw [SlabPoolAt_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit .gib2 ∧
      SlabPoolStatePredAt cfg b tempTable st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hbOut := hb_step hP.budget_bounds
  obtain ⟨hreq_1g, hreq_hi, _, hm_p, hm_s, hrc_p, hrc_s⟩ := hP.pre_call_headroom.1 req hreg
  have hP_open := hP.of_budget_sum_le (pa2 := pe) (pe2 := 0) (sa2 := se) (se2 := 0)
    (by omega) (by omega)
  apply slab_reaches_abi_bupd_post
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (libc_malloc_impl_slotted_id_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx
        st retiredIds pe se 4880 false (by decide)) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 25 :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, mallocImplSlottedOpenIdSpecAt]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
      obtain ⟨hinvOut, hcapOut, _, _, haid_ge, hna_out, sc, gPos, stMid, hgPos, off,
        haid_mid, hsc48, hch, hok_s, hex_all, _, _, hstOut⟩ := hstep
      have hPOut := Pure.SlabPoolStateInvAt_alloc_slotted k hP_open hbOut hreq1 hlt hsc48
        hch hinvOut haid_ge hna_out haid_mid hgPos hok_s hex_all.1
        hex_all.2.2.2.2.2.2.2.2.2 hstOut
      refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ .rfl))
      exact finish_slabPoolAt_malloc_post hP hreq_hi haid_ge hinvOut hcapOut hPOut.rebudget_zero
  · have hge_thr : Pure.MMAP_THRESHOLD ≤ req := by omega
    have hreq_slot : req ≤ maxMmapSlotReqAtBudget .gib2 se := by
      rw [maxMmapSlotReqAtBudget_gib2]; omega
    have hopen := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
      (libc_malloc_impl_mmap_id_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx
        st retiredIds pe se 4880 false (by decide)) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAtBudget .gib2 se ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            pe ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 0 :=
        ⟨hge_thr, hreq_slot, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, mallocImplMmapOpenIdSpecAt]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
      have hpoolOut := (hstep.poolStructInv hP.pool_inv).2.1
      obtain ⟨hinvOut, hcapOut, _, _, _, hna_out, hsc63, _, hmp_eq, hpb_eq, ⟨off, hsl⟩,
        hgrps, _, _, hma_cases⟩ := hstep
      have hmp_pos : 0 < newG.mapPages := by
        rw [hmp_eq]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
      have hpa_ge : Arm64.Process.pageAlignUp (req + 20) + 4096 ≤ pe := by
        have hmc : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
          unfold Pure.mallocPhysCost Pure.MMAP_THRESHOLD
          simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
        omega
      have hsa_ge : 4 ≤ se := by
        have hms : Pure.mallocSlotsCost req = 12 := by
          unfold Pure.mallocSlotsCost Pure.MMAP_THRESHOLD
          simp only [show ¬ req < 131052 by unfold Pure.MMAP_THRESHOLD at hge_thr; omega, ↓reduceIte]
        omega
      have hma_p :
          (st'.metaAreas.length = st.metaAreas.length ∧
            physRem = pe - Arm64.Process.pageAlignUp (req + 20) ∧ slotsRem = se - 2) ∨
          (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
            st'.metaAreas.length = st.metaAreas.length + 1 ∧
            pe - Arm64.Process.pageAlignUp (req + 20) - 4096 ≤ physRem ∧ se - 4 ≤ slotsRem) := by
        rcases hma_cases with ⟨_, h1, _, h2, h3⟩ | ⟨_, h1, h2, h3, _, _, h4, _, h5, _⟩
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5⟩
      have hPOut := Pure.SlabPoolStateInvAt_alloc_mmap63 k hP_open hbOut hge_thr hpa_ge hsa_ge
        hinvOut hpoolOut hna_out hsc63 hmp_pos hpb_eq hsl hgrps hma_p
      refine Entails.trans ?_ (bupd_mono (pure_sepConj_intro_left ⟨hnz, hal, hva, h64⟩ .rfl))
      exact finish_slabPoolAt_malloc_post hP hreq_hi (Nat.le_refl _) hinvOut hcapOut
        hPOut.rebudget_zero

/-- Unified `__libc_malloc_impl(req)` contract for `SlabPoolAt cfg` across `.perm`, `.struct`,
    and `.temp`. -/
theorem libc_malloc_slabPoolAt_kind_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabAllocReqOkAt cfg b k req⌝ ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp k ptr req ∗
          SlabPoolAt cfg γ γTemp pl (b.recordAlloc k req))) :=
  libc_malloc_slabPoolAt_core_ok hpl deps hctx k b (SlabAllocReqOkAt cfg b k) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.imp id fun ⟨hr, hp, hc⟩ =>
      ⟨by unfold Pure.SLAB_REGIME2_MAX_REQ; omega, hp, hc⟩⟩

/-- Unified `malloc(req)` wrapper contract for `SlabPoolAt cfg`. -/
theorem malloc_slabPoolAt_kind_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabAllocReqOkAt cfg b k req⌝ ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp k ptr req ∗
          SlabPoolAt cfg γ γTemp pl (b.recordAlloc k req))) :=
  malloc_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (libc_malloc_slabPoolAt_kind_sym_ok hpl deps hctx k b)

/-- Widened-Regime-2 (`req ≤ SLAB_REGIME2_MAX_REQ = 200 MiB`) `.temp` `__libc_malloc_impl(req)`
    contract for `SlabPoolAt cfg`. -/
theorem libc_malloc_slabPoolAt_temp_sym_ok_wide2 {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabTempAllocReqOkWide2At cfg b req⌝ ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp .temp ptr req ∗
          SlabPoolAt cfg γ γTemp pl (b.recordAlloc .temp req))) :=
  libc_malloc_slabPoolAt_core_ok hpl deps hctx .temp b (SlabTempAllocReqOkWide2At cfg b) fun _ h => h

/-- Widened-Regime-2 `.temp` `malloc(req)` wrapper contract for `SlabPoolAt cfg`. -/
theorem malloc_slabPoolAt_temp_sym_ok_wide2 {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocCustomSpec 4880
        (fun req => ⌜SlabTempAllocReqOkWide2At cfg b req⌝ ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun req ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗
          SlabBlock γ γTemp .temp ptr req ∗
          SlabPoolAt cfg γ γTemp pl (b.recordAlloc .temp req))) :=
  malloc_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (libc_malloc_slabPoolAt_temp_sym_ok_wide2 hpl deps hctx b)

/-- Non-temp (`.perm` or `.struct`) `__libc_free(ptr)` contract for `SlabPoolAt cfg`. -/
theorem libc_free_slabPoolAt_nonTemp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {k : SlabBlockKind} (hk : k = .perm ∨ k = .struct)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree k req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (by sep_frame) fun ⟨hp_eq, hreq1, hreq_max⟩ => ?_
  refine Reaches.assert_pure (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      req ≤ Pure.MAX_MALLOC_REQ ∧ ptr.toNat + req ≤ 2 ^ 64)
    (Entails.trans (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono (slabBlock_nonnull_bounds γ γTemp k ptr req) .rfl))))))
      (by sep_cancel))
    fun ⟨hptr_nz, _, _, _⟩ => ?_
  rw [SlabPoolAt_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun tempTable => ?_
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (Entails.trans (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_cancel)
      need_locks_zero_of_libcCtx)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hfree_ok := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable)
    (libc_free_block_pq_sym_ok_at (vg := .gib2) (γ := γ)
      (P := SlabPoolStatePredAt cfg b tempTable)
      (Q := SlabPoolStatePredAt cfg (b.recordFree k req) tempTable)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hP hsl _ hpost => by
        dsimp only [SlabPoolStatePredAt, vmaTokenSlotCost]
        exact Pure.SlabPoolStateInvAt_free_nonTemp k hk hP hgPos hidx hsl
          hpost.inv (hpost.pool_inv hP.pool_inv) hpost.allocTable_eq hpost.meta_next.1
          hpost.phys_sum hpost.mapped_count_eq hpost.mmap_and_refund.2
          (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)))
    rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfree_ok)
  · dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    have hreq64 : req ≤ 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hreq_max; omega
    have hpre_p : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ 2 ^ 64 := ⟨hp_eq, hptr_nz, hreq64⟩
    refine Entails.trans (sepConj_mono .rfl (sepConj_mono .rfl (sepConj_mono .rfl
      (sepConj_mono .rfl (sepConj_mono .rfl
        (sepConj_mono (slabBlock_to_m_block γ γTemp k ptr req) .rfl)))))) ?_
    sep_frame
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    rw [SlabPoolAt_eq_exists_heap]
    refine Entails.trans ?_ (sepExists_intro _ tempTable)
    have hreb := MallocngHeapPAt_rebudget (vg := .gib2) (γ := γ) (pl := pl)
      (P := SlabPoolStatePredAt cfg (b.recordFree k req) tempTable)
      (Q := SlabPoolStatePredAt cfg (b.recordFree k req) tempTable)
      (pa1 := 0 + Pure.freePhysRefund req) (sa1 := 0) (pa2 := 0) (sa2 := 0)
      (fun st pe se _ hQ => ⟨0 + Pure.freePhysRefund req + pe, se, by omega, by omega, by
        dsimp only [SlabPoolStatePredAt] at hQ ⊢
        simpa using hQ.rebudget_zero⟩)
    refine Entails.trans (sepConj_mono hreb .rfl) ?_
    sep_frame

/-- Non-temp `free(ptr)` wrapper contract for `SlabPoolAt cfg`. -/
theorem free_slabPoolAt_nonTemp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {k : SlabBlockKind} (hk : k = .perm ∨ k = .struct)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree k req))) :=
  free_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (libc_free_slabPoolAt_nonTemp_sym_ok hpl deps hctx hk ptr req b)

/-- `.temp`-kind `__libc_free(ptr)` contract for `SlabPoolAt cfg`. -/
theorem libc_free_slabPoolAt_temp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp .temp ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree .temp req))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeCustomSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ)
    (by sep_frame) fun ⟨hp_eq, hreq1, hreq_max⟩ => ?_
  rw [SlabBlock_temp, SlabPoolAt_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
  refine Reaches.exists_left fun tempTable => Reaches.exists_left fun allocId0 => ?_
  refine Reaches.assert_pure (φ := tempTable allocId0 = some [1#8])
    (Entails.trans (by sep_cancel) ghostNatMap_lookup) fun htemp_hit => ?_
  unfold MallocngBlockWithId
  conv => lhs; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
  refine Reaches.exists_left fun info0 => ?_
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info0.ptr = ptr ∧ info0.reqSize = req)
    (by sep_frame) fun ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  let P_uniq : HeapStatePred := fun st pa pe sa se =>
    SlabPoolStatePredAt cfg b tempTable st pa pe sa se ∧
    ∀ (gPos idx aid r off : Nat) (hg : gPos < st.groups.length)
      (hi : idx < (st.groups[gPos]'hg).slots.length),
      (st.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
      ptr = (st.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
      aid = allocId0
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (Entails.trans (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_cancel)
      need_locks_zero_of_libcCtx)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel)
  have hpack_pre :
      (ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePredAt cfg b tempTable) γ pl 0 0) ⊢
      (MallocngBlock γ ptr req ∗ MallocngHeapPAt .gib2 P_uniq γ pl 0 0) := by
    unfold MallocngHeapPAt
    rw [sepExists_sepConj_right]; refine sepExists_elim fun st => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun pe => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun se => ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun retiredIds => ?_
    rw [sepConj_comm (ghostNatMapFrag _ _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
    have hlk : (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0)) ⊢
        ⌜st.allocTable allocId0 = some (Pure.encodeBlockInfo info0)⌝ :=
      ghostNatMap_lookup
    refine Entails.trans (sepAnd_intro (Entails.trans (by sep_cancel) hlk) .rfl) ?_
    rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun htbl0 => ?_
    have hreq64 : info0.reqSize < 2 ^ 64 := by
      rw [hinfo_req]; unfold Pure.MAX_MALLOC_REQ at hreq_max; omega
    obtain ⟨gPos0, idx0, hg0, hi0, off0, _, hsl0, hp0, _⟩ := Pure.lookupUserAlloc hinv hreq64 htbl0
    have hp0' : ptr = (st.groups[gPos0]'hg0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) := by
      rw [← hinfo_ptr]; exact hp0
    have huniq_ent : sepList (groupSepAt .gib2) st.groups ⊢
        ⌜∀ (gPos idx aid r off : Nat) (hg : gPos < st.groups.length)
          (hi : idx < (st.groups[gPos]'hg).slots.length),
          (st.groups[gPos]'hg).slots[idx]'hi = .userAlloc aid r off →
          ptr = (st.groups[gPos]'hg).slotAddr idx + BitVec.ofNat 64 (16 * off) →
          aid = allocId0⌝ :=
      slab_entails_pure_forall fun gPos => slab_entails_pure_forall fun idx =>
        slab_entails_pure_forall fun aid => slab_entails_pure_forall fun r =>
          slab_entails_pure_forall fun off => slab_entails_pure_forall fun hg =>
            slab_entails_pure_forall fun hi => slab_entails_pure_forall fun hsl =>
              slab_entails_pure_forall fun hp =>
                userAlloc_allocId_eq_of_groupsSep hg hi hsl hp hg0 hi0 hsl0 hp0'
    refine Entails.trans (sepAnd_intro (Entails.trans (by sep_cancel) huniq_ent) .rfl) ?_
    rw [pers_and_eq_sepConj]; refine pure_sepConj_elim_left fun huniq => ?_
    have hblk : ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ⊢
        MallocngBlock γ ptr req := by
      unfold MallocngBlock
      refine Entails.trans ?_ (sepExists_intro _ allocId0)
      refine Entails.trans ?_ (sepExists_intro _ info0)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ .rfl
    refine Entails.trans ?_ (sepConj_mono hblk (sepExists_intro _ st))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepExists_intro _ pe))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepExists_intro _ se))
    refine Entails.trans ?_ (sepConj_mono .rfl (sepExists_intro _ retiredIds))
    refine Entails.trans ?_ (sepConj_mono .rfl
      (pure_sepConj_intro_left ⟨hinv, hcap, hP, huniq⟩ .rfl))
    sep_frame
  have hfree_ok := AbiCallOk.frame
    (ghostNatMapAuth γTemp tempTable ∗ ghostNatMapFrag γTemp allocId0 .full [1#8])
    (libc_free_block_pq_sym_ok_at (vg := .gib2) (γ := γ)
      (P := P_uniq)
      (Q := SlabPoolStatePredAt cfg (b.recordFree .temp req) (Pure.tempTableRetire tempTable allocId0))
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
      (fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ ⟨hP, huniq⟩ hsl hp hpost => by
        have haid_eq : allocId = allocId0 := huniq gPos idx allocId req off hgPos hidx hsl hp
        subst haid_eq
        dsimp only [SlabPoolStatePredAt, vmaTokenSlotCost]
        exact Pure.SlabPoolStateInvAt_free_temp hP htemp_hit hgPos hidx hsl
          hpost.inv (hpost.pool_inv hP.pool_inv) hpost.allocTable_eq hpost.meta_next.1
          hpost.phys_sum hpost.mapped_count_eq hpost.mmap_and_refund.2
          (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)))
    rb0 1680 hsp0 (Nat.le_refl _)
  apply slab_reaches_abi_bupd_post
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfree_ok)
  · dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    have hreq64 : req ≤ 2 ^ 64 := by unfold Pure.MAX_MALLOC_REQ at hreq_max; omega
    have hpre_p : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ req ≤ 2 ^ 64 := ⟨hp_eq, hptr_nz, hreq64⟩
    refine Entails.trans
      (by sep_frame : _ ⊢
        (ghostNatMapFrag γ allocId0 .full (Pure.encodeBlockInfo info0) ∗
          MallocngHeapPAt .gib2 (SlabPoolStatePredAt cfg b tempTable) γ pl 0 0) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ ptsToUninit ptr req ∗
          ghostNatMapAuth γTemp tempTable ∗ ghostNatMapFrag γTemp allocId0 .full [1#8]))
      (Entails.trans (sepConj_mono hpack_pre .rfl) (by sep_frame))
  · intro _
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [AbiSpec.frame, freeBlockStepSpec, freeBlockBudgetSpec]
    have hupd := ghostNatMap_update (γ := γTemp) (m := tempTable) (k := allocId0) [1#8] []
    refine Entails.trans (sepConj_mono .rfl hupd) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    rw [SlabPoolAt_eq_exists_heap]
    refine Entails.trans ?_ (sepExists_intro _ (Pure.tempTableRetire tempTable allocId0))
    have hreb := MallocngHeapPAt_rebudget (vg := .gib2) (γ := γ) (pl := pl)
      (P := SlabPoolStatePredAt cfg (b.recordFree .temp req) (Pure.tempTableRetire tempTable allocId0))
      (Q := SlabPoolStatePredAt cfg (b.recordFree .temp req) (Pure.tempTableRetire tempTable allocId0))
      (pa1 := 0 + Pure.freePhysRefund req) (sa1 := 0) (pa2 := 0) (sa2 := 0)
      (fun st pe se _ hQ => ⟨0 + Pure.freePhysRefund req + pe, se, by omega, by omega, by
        dsimp only [SlabPoolStatePredAt] at hQ ⊢
        simpa using hQ.rebudget_zero⟩)
    refine Entails.trans (sepConj_mono hreb .rfl) ?_
    unfold Pure.tempTableRetire
    sep_cancel

/-- `.temp`-kind `free(ptr)` wrapper contract for `SlabPoolAt cfg`. -/
theorem free_slabPoolAt_temp_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp .temp ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree .temp req))) :=
  free_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (libc_free_slabPoolAt_temp_sym_ok hpl deps hctx ptr req b)

/-- Unified `__libc_free(ptr)` contract for `SlabPoolAt cfg` across all `SlabBlockKind`s. -/
theorem libc_free_slabPoolAt_kind_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree k req))) := by
  cases k with
  | perm => exact libc_free_slabPoolAt_nonTemp_sym_ok hpl deps hctx (Or.inl rfl) ptr req b
  | struct => exact libc_free_slabPoolAt_nonTemp_sym_ok hpl deps hctx (Or.inr rfl) ptr req b
  | temp => exact libc_free_slabPoolAt_temp_sym_ok hpl deps hctx ptr req b

/-- Unified `free(ptr)` wrapper contract for `SlabPoolAt cfg` across all `SlabBlockKind`s. -/
theorem free_slabPoolAt_kind_sym_ok {cfg : Pure.SlabPoolProfile}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) (b : SlabPoolBudget) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeCustomSpec 1680
        (fun p =>
          ⌜p = ptr ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
          ptsToUninit ptr req ∗ SlabBlock γ γTemp k ptr req ∗ SlabPoolAt cfg γ γTemp pl b)
        (fun _ => SlabPoolAt cfg γ γTemp pl (b.recordFree k req))) :=
  free_wrap_sym_ok hpl
    (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_cancel))
    (libc_free_slabPoolAt_kind_sym_ok hpl deps hctx k ptr req b)

end VerifiedLibraries.Mallocng

end
