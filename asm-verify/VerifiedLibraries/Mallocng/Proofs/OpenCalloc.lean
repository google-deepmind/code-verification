/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.CallocMmap
import ProofLib.Arm64.Sep.Tactics
meta import ProofLib.Arm64.ABI.FrameAuto

/-!
# Full-Range Open-State Zero-Aware `calloc` Contracts (`VerifiedLibraries.Mallocng.Proofs.OpenCalloc`)

Opt-in full-range open-state `calloc` (`1 ≤ nmemb * sz ≤ maxMmapSlotReqAtBudget vg slotsBudget`)
and zero-tracking allocator wrappers built directly on `VerifiedLibraries.Mallocng`'s ProofLib V5
`AllocSlot`, `Malloc`, `MallocImplMmap`, `Calloc`, and `CallocMmap` theorems:
- `callocFullOpenIdSpecAt`, `callocFullOpenSpecAt`,
- `calloc_open_id_fullrange_sym_ok_at`, `calloc_open_fullrange_sym_ok_at`,
- thin wrappers `alloc_slot_ge34_zero_atom_ok_at`, `libc_malloc_impl_mmap_zero_id_open_ok_at`,
  and `libc_malloc_impl_slotted_ge34_zero_id_open_ok_at`.

Lives in dedicated sub-namespace `VerifiedLibraries.Mallocng.OpenCalloc` (not `public import`ed by
`VerifiedLibraries.Mallocng`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.OpenCalloc

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust VerifiedLibraries.Mallocng

public section

/-! ## 1. Full-Range Open-State `calloc` Specifications -/

/-- ID-exposing open-state `AbiSpec` for `calloc(nmemb, sz)` across the full allocation range
    `1 ≤ total ≤ maxMmapSlotReqAtBudget vg slotsBudget`, combining slotted (`total < MMAP_THRESHOLD`)
    and `sc = 63` `mmap` (`MMAP_THRESHOLD ≤ total`) paths with guaranteed zeroed bytes. -/
@[expose] def callocFullOpenIdSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let total := rb.x0.toNat * rb.x1.toNat
    let base : SepProp :=
      ⌜1 ≤ total ∧
        total ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
        Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost total ≤ physBudget ∧
        Pure.mallocSlotsCost total ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg⌝ ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
    VaGranularity.casesOn (motive := fun _ => SepProp) vg
      base base base
      (⌜metaShiftGuardAt .mib512 st 25⌝ ∗ base)
      (⌜metaShiftGuardAt .mib256 st 25⌝ ∗ base)
      (⌜metaShiftGuardAt .mib64 st 25⌝ ∗ base)
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64 ∧
        ((total < Pure.MMAP_THRESHOLD ∧
            SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem) ∨
          (Pure.MMAP_THRESHOLD ≤ total ∧ allocId = st.nextAllocId ∧
            ∃ newG, Mmap63OpenStepAt vg false total physBudget slotsBudget st st'' newG physRem slotsRem))⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlockWithId γ allocId ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

/-- Open-state `AbiSpec` for `calloc(nmemb, sz)` across `1 ≤ total ≤ maxMmapSlotReqAtBudget vg slotsBudget`,
    erasing `allocId` into `MallocngBlock γ ptr total`. -/
@[expose] def callocFullOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := CALLOC_STACK_NEED) : AbiSpec where
  stackNeed := stackNeed
  pre := (callocFullOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed).pre
  post := fun rb rb' =>
    let total := rb.x0.toNat * rb.x1.toNat
    let ptr := rb'.x0
    ∃ₛ (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + total ≤ USER_VA_LIMIT ∧ ptr.toNat + total ≤ 2 ^ 64 ∧
        ((total < Pure.MMAP_THRESHOLD ∧
            ∃ allocId, SlottedOpenIdStepAt vg false total physBudget slotsBudget st st'' allocId physRem slotsRem) ∨
          (Pure.MMAP_THRESHOLD ≤ total ∧
            ∃ newG, Mmap63OpenStepAt vg false total physBudget slotsBudget st st'' newG physRem slotsRem))⌝ ∗
      ptsTo ptr .full (List.replicate total 0#8) ∗
      MallocngBlock γ ptr total ∗
      mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem

#derive_abi_frames callocFullOpenIdSpecAt
#derive_abi_frames callocFullOpenSpecAt

/-! ## 2. ProofLib V5 Full-Range Open `calloc` Theorems -/

private theorem extract_metaShiftGuardAt_25 (vg : VaGranularity) (st : Pure.MallocngState)
    (base : SepProp) :
    VaGranularity.casesOn (motive := fun _ => SepProp) vg
      base base base
      (⌜metaShiftGuardAt .mib512 st 25⌝ ∗ base)
      (⌜metaShiftGuardAt .mib256 st 25⌝ ∗ base)
      (⌜metaShiftGuardAt .mib64 st 25⌝ ∗ base) ⊢
    (⌜metaShiftGuardAt vg st 25⌝ ∗ base) := by
  cases vg with
  | gib64 => exact pure_sepConj_intro_left trivial Entails.rfl
  | gib2 => exact pure_sepConj_intro_left trivial Entails.rfl
  | gib1 => exact pure_sepConj_intro_left trivial Entails.rfl
  | mib512 => exact Entails.rfl
  | mib256 => exact Entails.rfl
  | mib64 => exact Entails.rfl

/-- Full-range ID-exposing open-state `AbiCallOk` for `calloc` (`1 ≤ total ≤ maxMmapSlotReqAtBudget vg slotsBudget`)
    dispatching between V5 `calloc_slotted_open_id_sym_ok_at` and `calloc_mmap63_open_id_sym_ok_at`. -/
theorem calloc_open_id_fullrange_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocFullOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [callocFullOpenIdSpecAt]
  let total := rb0.x0.toNat * rb0.x1.toNat
  let base : SepProp :=
    ⌜1 ≤ total ∧
      total ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg⌝ ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  have hpre_mg :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp CALLOC_STACK_NEED ∗
        VaGranularity.casesOn (motive := fun _ => SepProp) vg
          base base base
          (⌜metaShiftGuardAt .mib512 st 25⌝ ∗ base)
          (⌜metaShiftGuardAt .mib256 st 25⌝ ∗ base)
          (⌜metaShiftGuardAt .mib64 st 25⌝ ∗ base)) ⊢
      (⌜metaShiftGuardAt vg st 25⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp CALLOC_STACK_NEED ∗ base)) := by
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (extract_metaShiftGuardAt_25 vg st base)))) ?_
    sep_perm
  refine Reaches.mono_pre hpre_mg ?_
  refine Reaches.assert_pure (φ := metaShiftGuardAt vg st 25) (by sep_frame) fun hmguard25 => ?_
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧
      total ≤ maxMmapSlotReqAtBudget vg slotsBudget ∧
      Pure.MallocngStateInv st ∧
      Pure.mallocPhysCost total ≤ physBudget ∧
      Pure.mallocSlotsCost total ≤ slotsBudget ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg)
    (by dsimp only [base]; sep_frame) fun ⟨h1, hmax, hinv, hpc, hsc, hcap⟩ => ?_
  by_cases hlt : total < Pure.MMAP_THRESHOLD
  · have hok := calloc_slotted_open_id_sym_ok_at (γ := γ) hpl hplExt deps hctx hcode_calloc hcode_allzerop
      hmemset st retiredIds physBudget slotsBudget rb0 CALLOC_STACK_NEED hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
    · dsimp only [callocSlottedOpenIdSpecAt, base]
      refine Entails.trans
        (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp CALLOC_STACK_NEED ∗
            mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨h1, hlt, hinv, hpc, hsc, hcap, hmguard25⟩ Entails.rfl
    · intro pc'
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
        sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
      dsimp only [callocSlottedOpenIdSpecAt, callocOpenIdSpecAt]
      refine sepExists_mono fun allocId => sepExists_mono fun st'' =>
        sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
      exact pure_sepConj_intro_left ⟨hnz, hal, hva, h64, Or.inl ⟨hlt, hstep⟩⟩ Entails.rfl
  · have hge : Pure.MMAP_THRESHOLD ≤ total := Nat.le_of_not_lt hlt
    have hmguard0 : metaShiftGuardAt vg st 0 := metaShiftGuardAt_mono hmguard25 (by omega)
    have hok := calloc_mmap63_open_id_sym_ok_at (γ := γ) hpl hplExt deps hctx hcode_calloc hcode_allzerop
      st retiredIds physBudget slotsBudget rb0 CALLOC_STACK_NEED hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
    · dsimp only [callocMmap63OpenIdSpecAt, base]
      refine Entails.trans
        (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp CALLOC_STACK_NEED ∗
            mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
      exact pure_sepConj_intro_left ⟨hge, hmax, hinv, hpc, hsc, hcap, hmguard0⟩ Entails.rfl
    · intro pc'
      refine sepConj_mono Entails.rfl (sepExists_mono fun rb' =>
        sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
      dsimp only [callocMmap63OpenIdSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hstep⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ st.nextAllocId)
      refine Entails.trans ?_ (sepExists_intro _ st'')
      refine Entails.trans ?_ (sepExists_intro _ physRem)
      refine Entails.trans ?_ (sepExists_intro _ slotsRem)
      exact pure_sepConj_intro_left
        ⟨hnz, hal, hva, h64, Or.inr ⟨hge, rfl, newG, hstep⟩⟩ Entails.rfl

/-- Full-range open-state `AbiCallOk` for `calloc` erasing `allocId` into `MallocngBlock`. -/
theorem calloc_open_fullrange_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocFullOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget) := by
  refine AbiCallOk.conseq
    (spec := callocFullOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun rb0 rb' => ?_)
    (calloc_open_id_fullrange_sym_ok_at hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset
      st retiredIds physBudget slotsBudget)
  dsimp only [callocFullOpenIdSpecAt, callocFullOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
    sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hva, h64, hcase⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  have hcase' :
      (rb0.x0.toNat * rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧
        ∃ aid, SlottedOpenIdStepAt vg false (rb0.x0.toNat * rb0.x1.toNat) physBudget slotsBudget
          st st'' aid physRem slotsRem) ∨
      (Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat * rb0.x1.toNat ∧
        ∃ newG, Mmap63OpenStepAt vg false (rb0.x0.toNat * rb0.x1.toNat) physBudget slotsBudget
          st st'' newG physRem slotsRem) := by
    rcases hcase with ⟨hlt, hstep⟩ | ⟨hge, _, hstep⟩
    · exact Or.inl ⟨hlt, allocId, hstep⟩
    · exact Or.inr ⟨hge, hstep⟩
  refine pure_sepConj_intro_left ⟨hnz, hal, hva, h64, hcase'⟩ ?_
  exact sepConj_mono Entails.rfl (sepConj_mono MallocngBlockWithId_to_block Entails.rfl)

/-! ## 3. Thin V5 Compatibility Wrappers for Underlying Zero-Aware Layers -/

/-- Atom-level V5 zero-tracking `alloc_slot` wrapper for `sc ≥ 34` (specialized from
    `VerifiedLibraries.Mallocng.alloc_slot_atom_ok_at` with `fastSmall := false`). -/
theorem alloc_slot_ge34_zero_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false) :=
  alloc_slot_atom_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte sc req st physBudget
    slotsBudget false

/-- Open-state zero-tracking `sc = 63` `mmap` wrapper for `__libc_malloc_impl`
    (specialized from `VerifiedLibraries.Mallocng.libc_malloc_impl_mmap_zero_id_open_ok_at`
    with `fastOnly := false`). -/
theorem libc_malloc_impl_mmap_zero_id_open_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 224 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplMmapZeroOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed false) :=
  VerifiedLibraries.Mallocng.libc_malloc_impl_mmap_zero_id_open_ok_at hpl deps hctx st retiredIds
    physBudget slotsBudget stackNeed false hsp_need

/-- Open-state zero-tracking slotted wrapper for `__libc_malloc_impl` across `1 ≤ req < MMAP_THRESHOLD`
    (subsuming `34 ≤ sc < 48`; specialized from `VerifiedLibraries.Mallocng.libc_malloc_impl_slotted_zero_id_open_ok_at`
    with `fastSmall := false`). -/
theorem libc_malloc_impl_slotted_ge34_zero_id_open_ok_at {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed false) :=
  VerifiedLibraries.Mallocng.libc_malloc_impl_slotted_zero_id_open_ok_at hpl deps hctx st retiredIds
    physBudget slotsBudget stackNeed false hsp_need

end

end VerifiedLibraries.Mallocng.OpenCalloc
