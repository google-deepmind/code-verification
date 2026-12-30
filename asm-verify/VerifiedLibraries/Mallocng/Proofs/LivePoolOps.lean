/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.LivePoolBase
public import VerifiedLibraries.Mallocng.Proofs.Allzerop

import VerifiedLibraries.Mallocng.Proofs.Malloc
import VerifiedLibraries.Mallocng.Proofs.Free
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.Calloc
import VerifiedLibraries.Mallocng.Proofs.CallocMmap
import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
import VerifiedLibraries.Mallocng.Proofs.AlignedAlloc
import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase

/-!
# Recycling Machine-Code Allocator Proofs (`VerifiedLibraries.Mallocng.Proofs.LivePoolOps`)

Verifies closed recycling `AbiCallOk` contracts over `LivePool p γ pl availBytes availBlocks`
for every `p : LivePoolProfile` across all exported `mallocng` symbols:
- `__libc_malloc_impl` & `malloc` (`liveMallocSpec`)
- `__libc_free` & `free` (`liveFreeNullSpec`, `liveFreeBlockSpec`, `liveFreeSpec`)
- `__libc_realloc` & `realloc` (`liveReallocNullSpec`, `liveReallocGrowSpec`)
- `calloc` (`liveCallocSpec`, full-range zero-filled across both slotted and individual-`mmap` regimes)
- `aligned_alloc` (`liveAlignedAllocSpec`)
- `posix_memalign` (`livePosixMemalignUninitSpec`, `livePosixMemalignSpec`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Private Step Adapters Bridging Open `Mallocng` Steps to `Pure.LivePoolStateInv` -/

private theorem pageAlignUp_eq_process (n : Nat) :
    Arm64.pageAlignUp n = Arm64.Process.pageAlignUp n := rfl

private theorem livePool_slotted_step {p : LivePoolProfile} {lb lk req pa pe sa se physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hP : LivePoolStatePred p.cfg lb lk st pa pe sa se)
    (hlk_cap : lk + 1 ≤ p.cfg.maxLiveBlocks + 1)
    (h1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hstep : SlottedOpenStepAt p.vg false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    Pure.LivePoolStateInv p.cfg (lb + req) (lk + 1) st'' 0 physRem 0 slotsRem := by
  obtain ⟨hinvOut, _, _, _, sc, gPos, stMid, hgPos, off, hsc48, hch, hok, hextra, _, _, hstOut⟩ := hstep
  obtain ⟨hex_pool, _, _, _, _, _, hstd⟩ := hextra
  exact Pure.LivePoolStateInv_alloc_slotted hP p.valid hlk_cap h1 hlt hsc48 hch
    hinvOut hgPos hok hex_pool hstd.2.2.2 hstOut

private theorem livePool_mmap63_step {p : LivePoolProfile} {lb lk req pa pe sa se physRem slotsRem : Nat}
    {st st' : Pure.MallocngState} {newG : Pure.GroupDesc}
    (hP : LivePoolStatePred p.cfg lb lk st pa pe sa se)
    (hlk_cap : lk + 1 ≤ p.cfg.maxLiveBlocks + 1)
    (hge : Pure.MMAP_THRESHOLD ≤ req) (hvma_le : Arm64.pageAlignUp (req + 20) ≤ p.vg.maxVmaBytes)
    (hpa_ge : Pure.mallocPhysCost req ≤ pa + pe) (hsa_ge : Pure.mallocSlotsCost req ≤ sa + se)
    (hstep : Mmap63OpenStepAt p.vg false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    Pure.LivePoolStateInv p.cfg (lb + req) (lk + 1) st' 0 physRem 0 slotsRem := by
  have hpoolOut : Pure.PoolStructInv st' := (hstep.poolStructInv hP.pool_inv).2.1
  have hvc2 : vmaTokenSlotCost p.vg (Arm64.pageAlignUp (req + 20)) = 2 := p.vmaTokenSlotCost_eq_two hvma_le
  have hpa_pb : Arm64.pageAlignUp (req + 20) + 4096 ≤ pa + pe := by
    unfold Pure.mallocPhysCost at hpa_ge
    simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hpa_ge
    rw [pageAlignUp_eq_process]; omega
  have hsa4 : 4 ≤ sa + se := by
    unfold Pure.mallocSlotsCost at hsa_ge
    simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hsa_ge; omega
  have hmp_pos : 0 < newG.mapPages := by
    rw [hstep.2.2.2.2.2.2.2.2.1]
    unfold Arm64.pageAlignUp PAGE_SIZE
    omega
  obtain ⟨off, hsl⟩ := hstep.2.2.2.2.2.2.2.2.2.2.1
  have hma_cases :
      (st'.metaAreas.length = st.metaAreas.length ∧
        physRem = (pa + pe) - Arm64.pageAlignUp (req + 20) ∧ slotsRem = (sa + se) - 2) ∨
      (st.freeMetaRing = [] ∧ st.availMetaCount = 0 ∧
        st'.metaAreas.length = st.metaAreas.length + 1 ∧
        (pa + pe) - Arm64.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
        (sa + se) - 4 ≤ slotsRem) := by
    rcases hstep.slot_outcome with
      ⟨_, hma, _, hpr, hsr⟩ | ⟨_, hf0, ha0, hma, _, _, hpr, _, hsr, _⟩
    · rw [hvc2] at hsr; exact Or.inl ⟨hma, hpr, hsr⟩
    · rw [hvc2] at hsr; exact Or.inr ⟨hf0, ha0, hma, hpr, hsr⟩
  exact Pure.LivePoolStateInv_alloc_mmap63 hP p.valid hlk_cap hge hpa_pb hsa4
    hstep.1 hpoolOut hstep.2.2.2.2.2.2.1 hmp_pos hstep.2.2.2.2.2.2.2.2.2.1
    hsl hstep.2.2.2.2.2.2.2.2.2.2.2.1 hma_cases

private theorem livePool_free_step {p : LivePoolProfile}
    {lb lk req pa pe sa se gPos idx allocId off unmapPages : Nat}
    {st st2 : Pure.MallocngState}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hP : LivePoolStatePred p.cfg lb lk st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    req ≤ lb ∧ 1 ≤ lk ∧
    LivePoolStatePred p.cfg (lb - req) (lk - 1) st2
      (pa + Pure.freePhysRefund req) (pe + (unmapPages * 4096 - Pure.freePhysRefund req))
      sa (se + (if 0 < unmapPages then vmaTokenSlotCost p.vg (unmapPages * 4096) else 0)) := by
  have hsr : (if 0 < unmapPages then 2 else 0) ≤
      (if 0 < unmapPages then vmaTokenSlotCost p.vg (unmapPages * 4096) else 0) := by
    split
    · exact vmaTokenSlotCost_ge_two p.vg _
    · exact Nat.le_refl 0
  exact Pure.LivePoolStateInv_free hP hgPos hidx hsl hpost.inv (hpost.pool_inv hP.pool_inv)
    hpost.allocTable_eq hpost.meta_next.1 hpost.phys_sum hpost.mapped_count_eq
    hpost.mmap_and_refund.2 hsr (groupsSubPreserved_to_pure hpost.vac_counts_sub.2)

/-! ## 2. Machine-Code `AbiCallOk` Proofs Over `LivePool p γ pl` -/

/-- Closed recycling `__libc_malloc_impl(req)` over `LivePool p γ pl`. -/
theorem libc_malloc_impl_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (liveMallocSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4880) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveMallocSpec]
  refine Reaches.assert_pure (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ p.cfg.maxSingleReq ∧
      rb0.x0.toNat ≤ availBytes ∧ 1 ≤ availBlocks) (by sep_frame) fun ⟨h1, hmax, hb, hk⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  let req := rb0.x0.toNat
  let pa := Pure.mallocPhysCost req
  let sa := Pure.mallocSlotsCost req
  have hre : MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0 ⊢
      MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl pa sa :=
    MallocngHeapPAt_rebudget fun st pe se _ hP => by
      obtain ⟨_, hmp, hms, hrp, hrs⟩ := hP.pre_call_headroom p.valid (by omega) (by omega) req hmax
      exact ⟨pe - pa, sa + (se - sa) - sa, by omega, by omega,
        { hP with
          phys_conserved := by have := hP.phys_conserved; omega
          slots_conserved := by have := hP.slots_conserved; omega }⟩
  have hcall := libc_malloc_impl_req_pq_sym_ok_at (vg := p.vg) (γ := γ)
    (P := LivePoolStatePred p.cfg lb lk)
    (Q := LivePoolStatePred p.cfg (lb + req) (lk + 1))
    hpl deps hctx req pa sa
    (fun st st'' pe se physRem slotsRem h1' hlt _ _ _ _ hP hstep =>
      have h0 := livePool_slotted_step hP (by omega) h1' hlt hstep
      { h0 with
        phys_conserved := by have := h0.phys_conserved; have := hstep.2.2.1; omega
        slots_conserved := by have := h0.slots_conserved; have := hstep.2.2.2.1; omega })
    (fun st st' newG pe se physRem slotsRem hge _ _ _ _ _ hP hstep =>
      have h0 := livePool_mmap63_step hP (by omega) hge (p.pageAlignUp_le_vma hmax) (by omega) (by omega) hstep
      { h0 with
        phys_conserved := by have := h0.phys_conserved; omega
        slots_conserved := by have := h0.slots_conserved; omega })
    (fun _ _ _ _ _ _ _ _ _ => p.req_le_mmapSlot hmax)
    (fun st _ _ _ _ hP => p.metaShiftGuard_of_le hP.meta_areas_le)
    (fun _ _ _ _ _ _ _ _ _ _ => p.largeVaReserveGuard_of_le_vma (p.pageAlignUp_le_vma hmax))
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4880 hsp0 (Nat.le_refl 4880)))
  · dsimp only [mallocReqStepSpec, mallocStepSpec, mallocNonOomSpec]
    refine Entails.trans (Q := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4880 ∗
        ⌜rb0.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost req ≤ pa ∧ Pure.mallocSlotsCost req ≤ sa⌝ ∗
        MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0) ?_ ?_
    · refine Entails.trans (Q := ⌜rb0.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost req ≤ pa ∧ Pure.mallocSlotsCost req ≤ sa⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4880 ∗
            MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
        (pure_sepConj_intro_left ⟨rfl, h1, p.req_le_max hmax, Nat.le_refl _, Nat.le_refl _⟩ (by sep_frame))
        (by sep_perm)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hre)))
  · intro retPc
    dsimp only [mallocReqStepSpec, mallocStepSpec, mallocNonOomSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))))
    rw [LivePool_eq_exists_heap]
    refine Entails.trans (MallocngHeapPAt_mono (LivePoolStatePred_shiftMono p.cfg (lb + req) (lk + 1))
      (Nat.zero_le _) (Nat.zero_le _)) ?_
    refine Entails.trans ?_ (sepExists_intro _ (lb + req))
    refine Entails.trans ?_ (sepExists_intro _ (lk + 1))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Closed recycling `malloc(req)` over `LivePool p γ pl`. -/
theorem malloc_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (liveMallocSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4880) :=
  malloc_wrap_sym_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_malloc_impl_livePool_sym_ok hpl deps hctx availBytes availBlocks)

/-- Closed recycling `__libc_free(NULL)` over `LivePool p γ pl`. -/
theorem libc_free_null_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (liveFreeNullSpec (LivePool p γ pl) availBytes availBlocks 1680) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveFreeNullSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = 0#64) (by sep_frame) fun hx0 => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  have hcall := libc_free_null_p_sym_ok_at (vg := p.vg) (onExit := onExit)
    (P := LivePoolStatePred p.cfg lb lk) (γ := γ) hpl hcode_lf 0 0
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 1680 hsp0 (Nat.le_refl 1680)))
  · dsimp only [freeNullBudgetSpec]
    refine Entails.trans (Q := ⌜rb0.x0 = 0#64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
      (pure_sepConj_intro_left hx0 (by sep_frame)) (by sep_perm)
  · intro retPc
    dsimp only [freeNullBudgetSpec]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine Entails.trans ?_ (sepExists_intro _ lb)
    refine Entails.trans ?_ (sepExists_intro _ lk)
    exact pure_sepConj_intro_left ⟨hlb, hlk⟩ Entails.rfl

/-- Closed recycling `free(NULL)` over `LivePool p γ pl`. -/
theorem free_null_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeNullSpec (LivePool p γ pl) availBytes availBlocks 1680) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveFreeNullSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = 0#64) (by sep_frame) fun hx0 => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  have hcall := free_null_p_sym_ok_at (vg := p.vg) (onExit := onExit)
    (P := LivePoolStatePred p.cfg lb lk) (γ := γ) hpl hcode_wrap hcode_lf 0 0
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 1680 hsp0 (Nat.le_refl 1680)))
  · dsimp only [freeNullBudgetSpec]
    refine Entails.trans (Q := ⌜rb0.x0 = 0#64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
      (pure_sepConj_intro_left hx0 (by sep_frame)) (by sep_perm)
  · intro retPc
    dsimp only [freeNullBudgetSpec]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine Entails.trans ?_ (sepExists_intro _ lb)
    refine Entails.trans ?_ (sepExists_intro _ lk)
    exact pure_sepConj_intro_left ⟨hlb, hlk⟩ Entails.rfl

/-- Closed recycling `__libc_free(ptr)` for a non-null block `(ptr, req)` over `LivePool p γ pl`:
    requires **zero** arithmetic preconditions and restores `(availBytes + req, availBlocks + 1)`! -/
theorem libc_free_block_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (liveFreeBlockSpec (LivePool p γ pl) (MallocngBlock γ) ptr req availBytes availBlocks 1680) := by
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveFreeBlockSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame) fun ⟨hx0, hnz⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  let Q : HeapStatePred := fun st pa pe sa se =>
    req ≤ lb ∧ 1 ≤ lk ∧ LivePoolStatePred p.cfg (lb - req) (lk - 1) st pa pe sa se
  have hcall := libc_free_block_pq_sym_ok_at (vg := p.vg) (P := LivePoolStatePred p.cfg lb lk)
    (Q := Q) (γ := γ) hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
    fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hP hsl _ hpost =>
      livePool_free_step hgPos hidx hP hsl hpost
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 1680 hsp0 (Nat.le_refl 1680)))
  · dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    refine Entails.trans (Q := ⌜rb0.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
          MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
      (pure_sepConj_intro_left ⟨hx0, hnz⟩ (by sep_frame)) (by sep_perm)
  · intro retPc
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [LivePool_eq_exists_heap]
    unfold MallocngHeapPAt
    refine sepExists_elim fun st => sepExists_elim fun pe =>
      sepExists_elim fun se => sepExists_elim fun rids => ?_
    refine pure_sepConj_elim_left fun ⟨hinv, hcap, ⟨hreq_lb, hlk1, hQ⟩⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (lb - req))
    refine Entails.trans ?_ (sepExists_intro _ (lk - 1))
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ (0 + Pure.freePhysRefund req + pe))
    refine Entails.trans ?_ (sepExists_intro _ (0 + se))
    refine Entails.trans ?_ (sepExists_intro _ rids)
    exact pure_sepConj_intro_left ⟨hinv, by omega, hQ.rebudget_zero⟩
      (by simp only [Nat.zero_add]; sep_frame)

/-- Closed recycling `free(ptr)` for a non-null block `(ptr, req)` over `LivePool p γ pl`. -/
theorem free_block_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeBlockSpec (LivePool p γ pl) (MallocngBlock γ) ptr req availBytes availBlocks 1680) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveFreeBlockSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame) fun ⟨hx0, hnz⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  let Q : HeapStatePred := fun st pa pe sa se =>
    req ≤ lb ∧ 1 ≤ lk ∧ LivePoolStatePred p.cfg (lb - req) (lk - 1) st pa pe sa se
  have hcall := free_block_pq_sym_ok_at (vg := p.vg) (P := LivePoolStatePred p.cfg lb lk)
    (Q := Q) (γ := γ) hpl deps hcode_wrap hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr req 0 0
    fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hP hsl _ hpost =>
      livePool_free_step hgPos hidx hP hsl hpost
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 1680 hsp0 (Nat.le_refl 1680)))
  · dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    refine Entails.trans (Q := ⌜rb0.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
          MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
      (pure_sepConj_intro_left ⟨hx0, hnz⟩ (by sep_frame)) (by sep_perm)
  · intro retPc
    dsimp only [freeBlockStepSpec, freeBlockBudgetSpec]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [LivePool_eq_exists_heap]
    unfold MallocngHeapPAt
    refine sepExists_elim fun st => sepExists_elim fun pe =>
      sepExists_elim fun se => sepExists_elim fun rids => ?_
    refine pure_sepConj_elim_left fun ⟨hinv, hcap, ⟨hreq_lb, hlk1, hQ⟩⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (lb - req))
    refine Entails.trans ?_ (sepExists_intro _ (lk - 1))
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ (0 + Pure.freePhysRefund req + pe))
    refine Entails.trans ?_ (sepExists_intro _ (0 + se))
    refine Entails.trans ?_ (sepExists_intro _ rids)
    exact pure_sepConj_intro_left ⟨hinv, by omega, hQ.rebudget_zero⟩
      (by simp only [Nat.zero_add]; sep_frame)

private theorem liveFree_of_null_and_block {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {refundBytes refundBlocks availBytes availBlocks stackNeed : Nat}
    (hnull : AbiCallOk onExit addr ctx (liveFreeNullSpec heap availBytes availBlocks stackNeed))
    (hblk : ∀ ptr req, AbiCallOk onExit addr ctx
      (liveFreeBlockSpec heap block ptr req availBytes availBlocks stackNeed)) :
    AbiCallOk onExit addr ctx
      (liveFreeSpec heap block refundBytes refundBlocks availBytes availBlocks stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveFreeSpec]
  refine Reaches.mono_pre
    (show _ ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ heap availBytes availBlocks ∗
        ⌜rb0.x0 = 0#64 ∧ refundBytes = 0 ∧ refundBlocks = 0⌝) ∨ₛ
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ heap availBytes availBlocks ∗
        (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refundBytes = req ∧ refundBlocks = 1⌝ ∗
          ptsToUninit rb0.x0 req ∗ block rb0.x0 req)) by
      simp only [sepOr_sepConj_right]; sep_perm) ?_
  refine Reaches.or_left ?_ ?_
  · refine Reaches.assert_pure (φ := rb0.x0 = 0#64 ∧ refundBytes = 0 ∧ refundBlocks = 0)
      (by sep_frame) fun ⟨hx0, hrb, hrk⟩ => ?_
    subst hrb; subst hrk
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hnull rb0 stackNeed hsp0 (Nat.le_refl _)))
    · dsimp only [liveFreeNullSpec]
      refine Entails.trans (Q := ⌜rb0.x0 = 0#64⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ heap availBytes availBlocks))
        (pure_sepConj_intro_left hx0 (by sep_frame)) (by sep_perm)
    · intro retPc; dsimp only [liveFreeNullSpec]; simp only [Nat.add_zero]; exact Entails.rfl
  · conv => lhs; simp only [sepExists_sepConj_right]
    refine Reaches.exists_left fun req => ?_
    refine Reaches.assert_pure (φ := rb0.x0 ≠ 0#64 ∧ refundBytes = req ∧ refundBlocks = 1)
      (by sep_frame) fun ⟨hnz, hrb, hrk⟩ => ?_
    subst hrb; subst hrk
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hblk rb0.x0 refundBytes rb0 stackNeed hsp0 (Nat.le_refl _)))
    · dsimp only [liveFreeBlockSpec]
      refine Entails.trans (Q := ⌜rb0.x0 = rb0.x0 ∧ rb0.x0 ≠ 0#64⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
            ptsToUninit rb0.x0 refundBytes ∗ block rb0.x0 refundBytes ∗ heap availBytes availBlocks))
        (pure_sepConj_intro_left ⟨rfl, hnz⟩ (by sep_frame)) (by sep_perm)
    · intro retPc; dsimp only [liveFreeBlockSpec]; exact Entails.rfl

/-- Unified recycling `__libc_free(p)` over `LivePool p γ pl`. -/
theorem libc_free_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (refundBytes refundBlocks availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (liveFreeSpec (LivePool p γ pl) (MallocngBlock γ) refundBytes refundBlocks availBytes availBlocks 1680) :=
  liveFree_of_null_and_block
    (libc_free_null_livePool_sym_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
      availBytes availBlocks)
    (fun ptr req => libc_free_block_livePool_sym_ok hpl deps hctx ptr req availBytes availBlocks)

/-- Unified recycling `free(p)` over `LivePool p γ pl`. -/
theorem free_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (refundBytes refundBlocks availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (liveFreeSpec (LivePool p γ pl) (MallocngBlock γ) refundBytes refundBlocks availBytes availBlocks 1680) :=
  liveFree_of_null_and_block
    (free_null_livePool_sym_ok hpl
      (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
      (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
      availBytes availBlocks)
    (fun ptr req => free_block_livePool_sym_ok hpl deps hctx ptr req availBytes availBlocks)

private theorem realloc_wrap_live_ok {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  rw [show pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 by simp]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := reallocAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_realloc, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

private theorem mallocPhysCost_pos (r : Nat) : 0 < Pure.mallocPhysCost r := by
  unfold Pure.mallocPhysCost
  split
  · exact Nat.lt_min.mpr ⟨by omega, by omega⟩
  · omega

private theorem mmap_bounds_of_phys_le {p : LivePoolProfile} {req r : Nat}
    (hmax : req ≤ p.cfg.maxSingleReq) (hge_r : Pure.MMAP_THRESHOLD ≤ r)
    (hr_max : r ≤ Pure.MAX_MALLOC_REQ) (hple : Pure.mallocPhysCost r ≤ Pure.mallocPhysCost req) :
    Arm64.pageAlignUp (r + 20) ≤ p.vg.maxVmaBytes ∧ r ≤ maxMmapSlotReqAt p.vg := by
  have hpr : Pure.mallocPhysCost r = Arm64.pageAlignUp (r + 20) + 16384 := by
    unfold Pure.mallocPhysCost
    simp only [Nat.not_lt.mpr hge_r, ↓reduceIte]
    rw [pageAlignUp_eq_process]
  have hr_le_pg : r ≤ Arm64.pageAlignUp (r + 20) := by
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  by_cases hlt_req : req < Pure.MMAP_THRESHOLD
  · have hpa : Pure.mallocPhysCost req ≤ 1081344 := by
      unfold Pure.mallocPhysCost; simp only [hlt_req, ↓reduceIte]; exact Nat.min_le_left _ _
    have hpg : Arm64.pageAlignUp (r + 20) ≤ 1064960 := by omega
    have hvma : 1064960 ≤ p.vg.maxVmaBytes := by cases p.vg <;> decide
    have hslot : 1064960 ≤ maxMmapSlotReqAt p.vg := by cases p.vg <;> decide
    exact ⟨Nat.le_trans hpg hvma, by omega⟩
  · have hge_req : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt_req
    have hpa : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
      unfold Pure.mallocPhysCost
      simp only [Nat.not_lt.mpr hge_req, ↓reduceIte]
      rw [pageAlignUp_eq_process]
    have hpg_le_req : Arm64.pageAlignUp (r + 20) ≤ Arm64.pageAlignUp (req + 20) := by omega
    have hpg_le_max : Arm64.pageAlignUp (req + 20) ≤ Arm64.pageAlignUp (p.cfg.maxSingleReq + 20) := by
      unfold Arm64.pageAlignUp PAGE_SIZE
      exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
    refine ⟨Nat.le_trans hpg_le_req (p.pageAlignUp_le_vma hmax), ?_⟩
    cases hv : p.vg with
    | gib64 => exact hr_max
    | gib2 | gib1 | mib512 | mib256 | mib64 =>
      have hne : p.vg ≠ .gib64 := by rw [hv]; decide
      have hpg_slot := p.req_pg_le_slot hne
      rw [hv] at hpg_slot
      exact Nat.le_trans hr_le_pg (Nat.le_trans hpg_le_req (Nat.le_trans hpg_le_max hpg_slot))

/-- Closed recycling `__libc_realloc(NULL, req)` over `LivePool p γ pl`
    for all `1 ≤ req ≤ p.cfg.maxSingleReq`. -/
theorem libc_realloc_null_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (liveReallocNullSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4960) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  rw [hpl.sym_libc_realloc]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveReallocNullSpec]
  refine Reaches.assert_pure
    (φ := rb0.x0 = 0#64 ∧ 1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ p.cfg.maxSingleReq ∧
      rb0.x1.toNat ≤ availBytes ∧ 1 ≤ availBlocks)
    (by sep_frame) fun ⟨hx0, h1, hmax, hb, hk⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  let req := rb0.x1.toNat
  let pa := Pure.mallocPhysCost req
  let sa := Pure.mallocSlotsCost req
  have hpa_pos : 0 < pa := mallocPhysCost_pos req
  have hre : MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0 ⊢
      MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl pa sa :=
    MallocngHeapPAt_rebudget fun st pe se _ hP => by
      obtain ⟨_, hmp, hms, hrp, hrs⟩ := hP.pre_call_headroom p.valid (by omega) (by omega) req hmax
      exact ⟨pe - pa, se - sa, by omega, by omega,
        { hP with
          phys_conserved := by have := hP.phys_conserved; omega
          slots_conserved := by have := hP.slots_conserved; omega }⟩
  let heapAux : Nat → Nat → SepProp := fun x y =>
    if x = pa ∧ y = sa then MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl pa sa
    else emp
  let blockAux : BitVec 64 → Nat → SepProp := fun ptr r =>
    MallocngBlock γ ptr r ∗ MallocngHeapPAt p.vg (LivePoolStatePred p.cfg (lb + r) (lk + 1)) γ pl 0 0
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec heapAux blockAux pa sa 4880) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [mallocNonOomSpec, heapAux]
    simp only [and_self, ↓reduceIte]
    refine Reaches.assert_pure
      (φ := 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost rb.x0.toNat ≤ pa ∧ Pure.mallocSlotsCost rb.x0.toNat ≤ sa)
      (by sep_frame) fun ⟨hr1, hrmax, hrp, hrs⟩ => ?_
    let r := rb.x0.toNat
    have hsub_ne : pa - Pure.mallocPhysCost r ≠ pa := by
      have := mallocPhysCost_pos r; omega
    have hcall := libc_malloc_impl_req_pq_sym_ok_at (vg := p.vg) (γ := γ)
      (P := LivePoolStatePred p.cfg lb lk)
      (Q := LivePoolStatePred p.cfg (lb + r) (lk + 1))
      hpl deps hctx r pa sa
      (fun st st'' pe se physRem slotsRem h1' hlt _ _ _ _ hP hstep =>
        have h0 := livePool_slotted_step hP (by omega) h1' hlt hstep
        { h0 with
          phys_conserved := by have := h0.phys_conserved; have := hstep.2.2.1; omega
          slots_conserved := by have := h0.slots_conserved; have := hstep.2.2.2.1; omega })
      (fun st st' newG pe se physRem slotsRem hge _ _ _ _ _ hP hstep =>
        have hmb := mmap_bounds_of_phys_le hmax hge hrmax hrp
        have h0 := livePool_mmap63_step hP (by omega) hge hmb.1 (by omega) (by omega) hstep
        { h0 with
          phys_conserved := by have := h0.phys_conserved; omega
          slots_conserved := by have := h0.slots_conserved; omega })
      (fun hge _ _ _ _ _ _ _ _ => (mmap_bounds_of_phys_le hmax hge hrmax hrp).2)
      (fun st _ _ _ _ hP => p.metaShiftGuard_of_le hP.meta_areas_le)
      (fun hge _ _ _ _ _ _ _ _ _ => p.largeVaReserveGuard_of_le_vma (mmap_bounds_of_phys_le hmax hge hrmax hrp).1)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb 4880 hsp (Nat.le_refl 4880)))
    · dsimp only [mallocReqStepSpec, mallocStepSpec, mallocNonOomSpec]
      refine Entails.trans (Q := ⌜rb.x0.toNat = r ∧ 1 ≤ r ∧ r ≤ Pure.MAX_MALLOC_REQ ∧
            Pure.mallocPhysCost r ≤ pa ∧ Pure.mallocSlotsCost r ≤ sa⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗
              MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl pa sa))
        (pure_sepConj_intro_left ⟨rfl, hr1, hrmax, hrp, hrs⟩ (by sep_frame)) (by sep_perm)
    · intro retPc
      dsimp only [mallocReqStepSpec, mallocStepSpec, mallocNonOomSpec, blockAux, heapAux]
      simp only [show pa - Pure.mallocPhysCost rb.x0.toNat ≠ pa from hsub_ne, false_and, ↓reduceIte]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
      refine Entails.trans (sepConj_mono_right _ (MallocngHeapPAt_mono
        (LivePoolStatePred_shiftMono p.cfg (lb + r) (lk + 1)) (Nat.zero_le _) (Nat.zero_le _))) ?_
      sep_frame
  have hcall := libc_realloc_null_atom_ok heapAux blockAux pa sa hpl hcode_lr
    (by
      dsimp only [heapAux]; simp only [and_self, ↓reduceIte]
      exact aa_mallocngHeapPAt_dup_tpidr p.vg (LivePoolStatePred p.cfg lb lk) γ pl pa sa)
    h_malloc
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4960 hsp0 (Nat.le_refl 4960)))
  · dsimp only [reallocNullNonOomSpec, heapAux]
    simp only [and_self, ↓reduceIte]
    refine Entails.trans (Q := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ⌜rb0.x0 = 0#64 ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost req ≤ pa ∧ Pure.mallocSlotsCost req ≤ sa⌝ ∗
        MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0) ?_ ?_
    · refine Entails.trans (Q := ⌜rb0.x0 = 0#64 ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
            Pure.mallocPhysCost req ≤ pa ∧ Pure.mallocSlotsCost req ≤ sa⌝ ∗
            (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
              MallocngHeapPAt p.vg (LivePoolStatePred p.cfg lb lk) γ pl 0 0))
        (pure_sepConj_intro_left ⟨hx0, h1, p.req_le_max hmax, Nat.le_refl _, Nat.le_refl _⟩ (by sep_frame))
        (by sep_perm)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hre)))
  · intro retPc
    dsimp only [reallocNullNonOomSpec, blockAux, heapAux]
    have hsub0 : pa - Pure.mallocPhysCost rb0.x1.toNat ≠ pa := by
      have : Pure.mallocPhysCost rb0.x1.toNat = pa := rfl; omega
    simp only [hsub0, false_and, ↓reduceIte]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))
    refine Entails.trans (Q := MallocngBlock γ rb'.x0 req ∗
        MallocngHeapPAt p.vg (LivePoolStatePred p.cfg (lb + req) (lk + 1)) γ pl 0 0)
      (by sep_frame) ?_
    refine sepConj_mono_right _ ?_
    rw [LivePool_eq_exists_heap]
    refine Entails.trans ?_ (sepExists_intro _ (lb + req))
    refine Entails.trans ?_ (sepExists_intro _ (lk + 1))
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Closed recycling `realloc(NULL, req)` over `LivePool p γ pl`. -/
theorem realloc_null_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (liveReallocNullSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4960) :=
  realloc_wrap_live_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_null_livePool_sym_ok hpl deps hctx availBytes availBlocks)

/-- Closed recycling `__libc_realloc(ptr, newReq)` growth contract (`oldReq ≤ newReq ≤ p.cfg.maxSingleReq`,
    zero extra block credit, `newReq - oldReq ≤ availBytes`) over `LivePool p γ pl`. -/
theorem libc_realloc_grow_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (liveReallocGrowSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq
        ptr bs oldReq availBytes availBlocks 4960) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveReallocGrowSpec]
  refine Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb0.x1.toNat ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ p.cfg.maxSingleReq ∧ rb0.x1.toNat - oldReq ≤ availBytes)
    (by sep_frame) fun ⟨hx0, hnz, hbs_le, hold_le, h1, hmax, hnet⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  let newReq := rb0.x1.toNat
  let pa := Pure.reallocPhysCost newReq
  let sa := Pure.reallocSlotsCost newReq
  let P : HeapStatePred := LivePoolStatePred p.cfg lb lk
  let Q : HeapStatePred := LivePoolStatePred p.cfg (lb + newReq) (lk + 1)
  let R : HeapStatePred := LivePoolStatePred p.cfg (lb + newReq - oldReq) lk
  have hR_mono : R.ShiftMono := LivePoolStatePred_shiftMono p.cfg (lb + newReq - oldReq) lk
  have hre : MallocngHeapPAt p.vg P γ pl 0 0 ⊢ MallocngHeapPAt p.vg P γ pl pa sa :=
    MallocngHeapPAt_rebudget fun st pe se _ hP => by
      obtain ⟨_, _, _, hrp, hrs⟩ := hP.pre_call_headroom p.valid (by omega) (by omega) newReq hmax
      exact ⟨pe - pa, se - sa, by omega, by omega,
        { hP with
          phys_conserved := by have := hP.phys_conserved; omega
          slots_conserved := by have := hP.slots_conserved; omega }⟩
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt p.vg P γ pl) (MallocngHeapPAt p.vg Q γ pl)
        (MallocngBlock γ) newReq pa sa 4880) :=
    libc_malloc_impl_req_pq_sym_ok_at (vg := p.vg) (P := P) (Q := Q) (γ := γ)
      hpl deps hctx newReq pa sa
      (fun st st'' pe se physRem slotsRem h1' hlt _ _ _ _ hP hstep =>
        have h0 := livePool_slotted_step hP (by omega) h1' hlt hstep
        { h0 with
          phys_conserved := by have := h0.phys_conserved; have := hstep.2.2.1; omega
          slots_conserved := by have := h0.slots_conserved; have := hstep.2.2.2.1; omega })
      (fun st st' newG pe se physRem slotsRem hge _ _ _ _ _ hP hstep =>
        have h0 := livePool_mmap63_step hP (by omega) hge (p.pageAlignUp_le_vma hmax) (by omega) (by omega) hstep
        { h0 with
          phys_conserved := by have := h0.phys_conserved; omega
          slots_conserved := by have := h0.slots_conserved; omega })
      (fun _ _ _ _ _ _ _ _ _ => p.req_le_mmapSlot hmax)
      (fun st _ _ _ _ hP => p.metaShiftGuard_of_le hP.meta_areas_le)
      (fun _ _ _ _ _ _ _ _ _ _ => p.largeVaReserveGuard_of_le_vma (p.pageAlignUp_le_vma hmax))
  have h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt p.vg Q γ pl) (MallocngHeapPAt p.vg R γ pl)
        (MallocngBlock γ) ptr oldReq (pa - Pure.mallocPhysCost newReq) (sa - Pure.mallocSlotsCost newReq) 1680) :=
    libc_free_block_pq_sym_ok_at (vg := p.vg) (P := Q) (Q := R) (γ := γ)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx ptr oldReq
      (pa - Pure.mallocPhysCost newReq) (sa - Pure.mallocSlotsCost newReq)
      fun st st2 pe se gPos idx allocId off unmapPages hgPos hidx _ _ hQ hsl _ hpost => by
        obtain ⟨_, _, hfree⟩ := livePool_free_step hgPos hidx hQ hsl hpost
        have hlk_eq : lk + 1 - 1 = lk := by omega
        rw [hlk_eq] at hfree
        exact hfree
  have hPR_inplace : ReallocInplaceReqStepAt p.vg P R ptr oldReq newReq pa sa := by
    intro st pe se allocId _info gPos idx off hgPos hidx _ _ hP _ _ _ _ hsl hsc48 hle hfit h131 _ _
    obtain ⟨hold_lb, hinv'⟩ :=
      Pure.LivePoolStateInv_realloc_in_place hP hgPos hidx hsl hsc48 hle hfit (by unfold Pure.MMAP_THRESHOLD; omega)
    have hlb_eq : lb - oldReq + newReq = lb + newReq - oldReq := by omega
    rw [hlb_eq] at hinv'
    exact hinv'
  have hPR_mremap : ReallocMremapReqStepAt p.vg P R ptr oldReq newReq pa sa := by
    intro st pe se allocId _info gPos off hgPos hidx0 newBase newPages _ hcap hP _ _ _ _ hsl0 hsc63 hmp_le hnew_pg
      _ hnew_thr _ _ hpa_ge _ hnb_min hnb_pg hnb_va
    have hcap' : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
        Pure.MAX_HEAP_PHYS_INIT := by
      rw [maxHeapPhysInit_eq_max] at hcap; exact hcap
    have hgw0 := Pure.inv_group_wf hP.state_inv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
    have hoff255 : off ≤ 255 := by
      have hw := Pure.groupWf_slot hgw0 0 hidx0
      rw [hsl0] at hw; exact hw.2.2.1.1 hsc63
    have hnew_vma : newPages * 4096 ≤ p.vg.maxVmaBytes := by
      rw [hnew_pg]; exact p.mmapAllocPageBytes_le_vma hmax (by omega)
    have hold_vma : (st.groups[gPos]'hgPos).mapPages * 4096 ≤ p.vg.maxVmaBytes :=
      Nat.le_trans (Nat.mul_le_mul_right 4096 hmp_le) hnew_vma
    have hdelta0 : vmaTokenSlotCost p.vg (newPages * 4096) -
        vmaTokenSlotCost p.vg ((st.groups[gPos]'hgPos).mapPages * 4096) = 0 := by
      rw [p.vmaTokenSlotCost_eq_two hnew_vma, p.vmaTokenSlotCost_eq_two hold_vma]
    rw [hdelta0, Nat.sub_zero]
    obtain ⟨hold_lb, hinv'⟩ :=
      Pure.LivePoolStateInv_realloc_mremap hP hcap' hgPos hidx0 hsl0 hsc63 hmp_le hnew_pg
        hnew_thr hpa_ge hnb_min hnb_pg hnb_va
    have hlb_eq : lb - oldReq + newReq = lb + newReq - oldReq := by omega
    rw [hlb_eq] at hinv'
    exact hinv'
  have hcall := libc_realloc_grow_req_pqr_sym_ok_at (vg := p.vg) (P := P) (Q := Q) (R := R) (γ := γ)
    hpl deps hR_mono hcode_lr hsc_ro hdeb_ro hdeps_ctx ptr bs oldReq newReq pa sa
    h_malloc h_free hPR_inplace hPR_mremap
    (fun _ _ _ _ _ _ => p.largeVaReserveGuard_of_le_vma (p.mmapAllocPageBytes_le_vma hmax (Nat.le_refl 4080)))
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4960 hsp0 (Nat.le_refl 4960)))
  · dsimp only [reallocGrowReqStepSpecAt]
    have hvma_l : Pure.mmapAllocPageBytes newReq 4080 ≤ p.vg.maxLargeVmaBytes :=
      Nat.le_trans (p.mmapAllocPageBytes_le_vma hmax (Nat.le_refl 4080))
        (by cases p.vg <;> decide)
    refine Entails.trans (Q := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ⌜rb0.x0 = ptr ∧ rb0.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mmapAllocPageBytes newReq 4080 ≤ p.vg.maxLargeVmaBytes ∧
          Pure.reallocPhysCost newReq ≤ pa ∧ Pure.reallocSlotsCost newReq ≤ sa⌝ ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt p.vg P γ pl 0 0) ?_ ?_
    · refine Entails.trans (Q := ⌜rb0.x0 = ptr ∧ rb0.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mmapAllocPageBytes newReq 4080 ≤ p.vg.maxLargeVmaBytes ∧
          Pure.reallocPhysCost newReq ≤ pa ∧ Pure.reallocSlotsCost newReq ≤ sa⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
            ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt p.vg P γ pl 0 0))
        (pure_sepConj_intro_left ⟨hx0, rfl, hnz, hbs_le, hold_le, h1, p.req_le_max hmax,
          hvma_l, Nat.le_refl _, Nat.le_refl _⟩ (by sep_frame))
        (by sep_perm)
    · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ hre))))))
  · intro retPc
    dsimp only [reallocGrowReqStepSpecAt]
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ ?_)))))))
    rw [LivePool_eq_exists_heap]
    unfold MallocngHeapPAt
    refine sepExists_elim fun st => sepExists_elim fun pe =>
      sepExists_elim fun se => sepExists_elim fun rids => ?_
    refine pure_sepConj_elim_left fun ⟨hinv, hcap, hR⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ (lb + newReq - oldReq))
    refine Entails.trans ?_ (sepExists_intro _ lk)
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ ((pa - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + pe))
    refine Entails.trans ?_ (sepExists_intro _ ((sa - Pure.reallocSlotsCost newReq) + se))
    refine Entails.trans ?_ (sepExists_intro _ rids)
    exact pure_sepConj_intro_left ⟨hinv, by omega, hR.rebudget_zero⟩
      (by simp only [Nat.zero_add]; sep_frame)

/-- Closed recycling `realloc(ptr, newReq)` growth contract over `LivePool p γ pl`. -/
theorem realloc_grow_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (liveReallocGrowSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq
        ptr bs oldReq availBytes availBlocks 4960) :=
  realloc_wrap_live_ok hpl (Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame))
    (libc_realloc_grow_livePool_sym_ok hpl deps hctx ptr bs oldReq availBytes availBlocks)

/-- Closed recycling full-range zero-filled `calloc(nmemb, sz)` (`1 ≤ nmemb * sz ≤ p.cfg.maxSingleReq`)
    over `LivePool p γ pl` when linked with strong `malloc_allzeropAtom`. -/
theorem calloc_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (liveCallocSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4928) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveCallocSpec]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := 1 ≤ total ∧ total ≤ p.cfg.maxSingleReq ∧ total ≤ availBytes ∧ 1 ≤ availBlocks)
    (by sep_frame) fun ⟨h1, hmax, hb, hk⟩ => ?_
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + 0 + pe ≤ maxHeapPhysInit p.vg ∧
      LivePoolStatePred p.cfg lb lk st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨_, hmp_le, hms_le, hrp, hrs⟩ := hP.pre_call_headroom p.valid (by omega) (by omega) total hmax
  by_cases hlt : total < Pure.MMAP_THRESHOLD
  · have hcall := calloc_slotted_open_sym_ok_at (vg := p.vg) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop hmemset st retiredIds pe se
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4928 hsp0 (Nat.le_refl 4928)))
    · dsimp only [callocSlottedOpenSpecAt, callocSlottedOpenIdSpecAt, callocOpenSpecAt,
        mmapOpenHeapSepAt, allocMetaStateSepAt]
      refine Entails.trans (Q := ⌜1 ≤ total ∧ total < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ pe ∧ Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit p.vg ∧
          metaShiftGuardAt p.vg st 25⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            physMem pe ∗ vaSlotsAt p.vg se ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            sepList (groupSepAt p.vg) st.groups))
        (pure_sepConj_intro_left
          ⟨h1, hlt, hinv, by omega, by omega, by omega, p.metaShiftGuard_of_le hP.meta_areas_le⟩
          (by simp only [Nat.zero_add]; sep_frame))
        (by sep_perm)
    · intro retPc
      dsimp only [callocSlottedOpenSpecAt, callocSlottedOpenIdSpecAt, callocOpenSpecAt,
        mmapOpenHeapSepAt, allocMetaStateSepAt]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      have hQ : Pure.LivePoolStateInv p.cfg (lb + total) (lk + 1) st'' 0 physRem 0 slotsRem :=
        livePool_slotted_step hP (by omega) h1 hlt (by simpa only [Nat.zero_add] using hstep)
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩
        (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      rw [LivePool_eq_exists_heap]
      refine Entails.trans ?_ (sepExists_intro _ (lb + total))
      refine Entails.trans ?_ (sepExists_intro _ (lk + 1))
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st'')
      refine Entails.trans ?_ (sepExists_intro _ physRem)
      refine Entails.trans ?_ (sepExists_intro _ slotsRem)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      exact pure_sepConj_intro_left ⟨hstep.1, by have := hstep.2.1; omega, hQ⟩
        (by simp only [Nat.zero_add]; sep_frame)
  · have hge : Pure.MMAP_THRESHOLD ≤ total := Nat.le_of_not_lt hlt
    have hbudget_req : total ≤ maxMmapSlotReqAtBudget p.vg se := by
      have hslot := p.req_le_mmapSlot hmax
      cases hv : p.vg with
      | gib64 | gib2 | gib1 | mib512 | mib256 =>
        rw [hv] at hslot; simpa [maxMmapSlotReqAtBudget, maxMmapSlotReqAt] using hslot
      | mib64 =>
        have hvma := p.mmapAllocPageBytes_le_vma hmax (Nat.le_refl 4080)
        rw [hv] at hvma
        have htot_le : total + 4096 ≤ VaGranularity.mib64.maxVmaBytes := by
          have hge_m : total + 4096 ≤ Pure.mmapAllocPageBytes total 4080 := by
            unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
          omega
        simp only [maxMmapSlotReqAtBudget, VaGranularity.maxVmaBytes] at htot_le ⊢
        split
        · omega
        · split <;> omega
    have hmeta0 : metaShiftGuardAt p.vg st 0 := by
      have h25 := p.metaShiftGuard_of_le hP.meta_areas_le
      cases hv : p.vg <;> rw [hv] at h25 <;>
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] at h25 ⊢ <;>
        first | trivial | omega
    have hcall := calloc_mmap63_open_id_sym_ok_at (vg := p.vg) (γ := γ)
      hpl hplExt deps hctx hcode_calloc hcode_allzerop st retiredIds pe se
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4928 hsp0 (Nat.le_refl 4928)))
    · dsimp only [callocMmap63OpenIdSpecAt, mmapOpenHeapSepAt, allocMetaStateSepAt]
      refine Entails.trans (Q := ⌜Pure.MMAP_THRESHOLD ≤ total ∧ total ≤ maxMmapSlotReqAtBudget p.vg se ∧
          Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost total ≤ pe ∧ Pure.mallocSlotsCost total ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit p.vg ∧
          metaShiftGuardAt p.vg st 0⌝ ∗
          (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4928 ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            physMem pe ∗ vaSlotsAt p.vg se ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            sepList (groupSepAt p.vg) st.groups))
        (pure_sepConj_intro_left
          ⟨hge, hbudget_req, hinv, by omega, by omega, by omega, hmeta0⟩
          (by simp only [Nat.zero_add]; sep_frame))
        (by sep_perm)
    · intro retPc
      dsimp only [callocMmap63OpenIdSpecAt, mmapOpenHeapSepAt, allocMetaStateSepAt]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64, hstep⟩ => ?_
      have hQ : Pure.LivePoolStateInv p.cfg (lb + total) (lk + 1) st' 0 physRem 0 slotsRem :=
        livePool_mmap63_step hP (by omega) hge (p.pageAlignUp_le_vma hmax) (by omega) (by omega)
          (by simpa only [Nat.zero_add] using hstep)
      refine pure_sepConj_intro_left ⟨hnz, h16, hva, h64⟩
        (sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block ?_))
      rw [LivePool_eq_exists_heap]
      refine Entails.trans ?_ (sepExists_intro _ (lb + total))
      refine Entails.trans ?_ (sepExists_intro _ (lk + 1))
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      unfold MallocngHeapPAt
      refine Entails.trans ?_ (sepExists_intro _ st')
      refine Entails.trans ?_ (sepExists_intro _ physRem)
      refine Entails.trans ?_ (sepExists_intro _ slotsRem)
      refine Entails.trans ?_ (sepExists_intro _ retiredIds)
      exact pure_sepConj_intro_left ⟨hstep.1, by have := hstep.2.1; omega, hQ⟩
        (by simp only [Nat.zero_add]; sep_frame)

/-- Closed recycling `aligned_alloc(align, sz)` (`align ∈ {1,2,4,8,16}`, `1 ≤ sz ≤ min maxSingleReq (MMAP_THRESHOLD - 1)`)
    over `LivePool p γ pl`. -/
theorem aligned_alloc_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (liveAlignedAllocSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4912) := by
  rw [hplExt.sym_aligned_alloc]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [liveAlignedAllocSpec]
  let align := rb0.x0.toNat
  let req := rb0.x1.toNat
  refine Reaches.assert_pure
    (φ := (align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      1 ≤ req ∧ req ≤ Nat.min p.cfg.maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
      req ≤ availBytes ∧ 1 ≤ availBlocks)
    (by sep_frame) fun ⟨hal, h1, hle_min, hb, hk⟩ => ?_
  have hmax : req ≤ p.cfg.maxSingleReq := Nat.le_trans hle_min (Nat.min_le_left _ _)
  have hlt : req < Pure.MMAP_THRESHOLD := by
    have := Nat.le_trans hle_min (Nat.min_le_right _ _)
    unfold Pure.MMAP_THRESHOLD at this ⊢; omega
  rw [LivePool_eq_exists_heap]
  conv => lhs; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun lb => Reaches.exists_left fun lk => ?_
  refine Reaches.assert_pure (φ := lb + availBytes ≤ p.cfg.maxLiveBytes ∧ lk + availBlocks ≤ p.cfg.maxLiveBlocks)
    (by sep_frame) fun ⟨hlb, hlk⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + 0 + pe ≤ maxHeapPhysInit p.vg ∧
      LivePoolStatePred p.cfg lb lk st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  obtain ⟨_, hmp_le, hms_le, hrp, hrs⟩ := hP.pre_call_headroom p.valid (by omega) (by omega) req hmax
  have hcall := aligned_alloc_open_id_core_atom_ok_at (vg := p.vg) (γ := γ)
    hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hplExt.ven_aa_malloc st retiredIds pe se 4912 false (by decide)
    (fun _ => p.metaShiftGuard_of_le hP.meta_areas_le)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hcall rb0 4912 hsp0 (Nat.le_refl 4912)))
  · dsimp only [alignedAllocOpenIdSpecAt, mmapOpenHeapSepAt, allocMetaStateSepAt]
    refine Entails.trans (Q := ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
        1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit p.vg⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4912 ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem pe ∗ vaSlotsAt p.vg se ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          sepList (groupSepAt p.vg) st.groups))
      (pure_sepConj_intro_left ⟨hal, h1, hlt, hinv, by omega, by omega, by omega⟩
        (by simp only [Nat.zero_add]; sep_frame))
      (by sep_perm)
  · intro retPc
    dsimp only [alignedAllocOpenIdSpecAt, mmapOpenHeapSepAt, allocMetaStateSepAt]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, h16, hal', hva, h64, hstep_id⟩ => ?_
    have hstep := hstep_id.to_step
    have hQ : Pure.LivePoolStateInv p.cfg (lb + req) (lk + 1) st'' 0 physRem 0 slotsRem :=
      livePool_slotted_step hP (by omega) h1 hlt (by simpa only [Nat.zero_add] using hstep)
    refine pure_sepConj_intro_left ⟨hnz, h16, hal', hva, h64⟩
      (sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block ?_))
    rw [LivePool_eq_exists_heap]
    refine Entails.trans ?_ (sepExists_intro _ (lb + req))
    refine Entails.trans ?_ (sepExists_intro _ (lk + 1))
    refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    exact pure_sepConj_intro_left ⟨hstep.1, by have := hstep.2.1; omega, hQ⟩
      (by simp only [Nat.zero_add]; sep_frame)

/-- Closed recycling `posix_memalign(memptr, align, sz)` (uninit `*memptr`) over `LivePool p γ pl`. -/
theorem posix_memalign_uninit_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (livePosixMemalignUninitSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq availBytes availBlocks 4944) := by
  rw [hplExt.sym_posix_memalign]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [livePosixMemalignUninitSpec]
  let sz := rb0.x2.toNat
  refine Reaches.assert_pure
    (φ := (rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ sz ∧ sz ≤ Nat.min p.cfg.maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
      sz ≤ availBytes ∧ 1 ≤ availBlocks)
    (by sep_frame) fun ⟨hal, hnz_m, hva_m, h1, hle_min, hb, hk⟩ => ?_
  have hsz_lt : sz < Pure.MMAP_THRESHOLD := by
    have := Nat.le_trans hle_min (Nat.min_le_right _ _)
    unfold Pure.MMAP_THRESHOLD at this ⊢; omega
  let pa := Pure.mallocPhysCost sz
  let sa := Pure.mallocSlotsCost sz
  have hpa_pos : 0 < pa := mallocPhysCost_pos sz
  let heapAux : Nat → Nat → SepProp := fun x _ =>
    if x = pa then LivePool p γ pl availBytes availBlocks
    else LivePool p γ pl (availBytes - sz) (availBlocks - 1)
  have haa_live := aligned_alloc_livePool_sym_ok (p := p) (γ := γ) hpl hplExt deps hctx hcode_aa
    availBytes availBlocks
  have haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heapAux (MallocngBlock γ) pa sa sz 4912) := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [alignedAllocNonOomSpec]
    refine Reaches.assert_pure
      (φ := (rb.x0.toNat = 1 ∨ rb.x0.toNat = 2 ∨ rb.x0.toNat = 4 ∨ rb.x0.toNat = 8 ∨ rb.x0.toNat = 16) ∧
        1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ sz ∧
        Pure.mallocPhysCost rb.x1.toNat ≤ pa ∧ Pure.mallocSlotsCost rb.x1.toNat ≤ sa)
      (by sep_frame) fun ⟨hal', h1', hle_sz, _, _⟩ => ?_
    have hsub_ne : pa - Pure.mallocPhysCost rb.x1.toNat ≠ pa := by
      have := mallocPhysCost_pos rb.x1.toNat; omega
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (haa_live rb 4912 hsp (Nat.le_refl 4912)))
    · dsimp only [liveAlignedAllocSpec, heapAux]
      simp only [↓reduceIte]
      refine Entails.trans (Q := ⌜(rb.x0.toNat = 1 ∨ rb.x0.toNat = 2 ∨ rb.x0.toNat = 4 ∨ rb.x0.toNat = 8 ∨ rb.x0.toNat = 16) ∧
          1 ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ Nat.min p.cfg.maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
          rb.x1.toNat ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4912 ∗ LivePool p γ pl availBytes availBlocks))
        (pure_sepConj_intro_left ⟨hal', h1', Nat.le_trans hle_sz hle_min, by omega, hk⟩ (by sep_frame))
        (by sep_perm)
    · intro retPc
      dsimp only [liveAlignedAllocSpec, heapAux]
      simp only [hsub_ne, ↓reduceIte]
      refine sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (LivePool_mono (by omega) (Nat.le_refl _))))))))
  have hpm := posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hplExt.ven_pm_aa haa
    (hHeapTpidr := by
      dsimp only [heapAux]; simp only [↓reduceIte]
      exact Or.inl (LivePool_dup_tpidr p γ pl availBytes availBlocks))
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hpm rb0 4944 hsp0 (Nat.le_refl 4944)))
  · dsimp only [posixMemalignUninitNonOomSpec, heapAux]
    simp only [↓reduceIte]
    refine Entails.trans (Q := ⌜(rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧
        rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ sz ∧ sz ≤ sz ∧
        Pure.mallocPhysCost sz ≤ pa ∧ Pure.mallocSlotsCost sz ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4944 ∗ ptsToUninit rb0.x0 8 ∗
          LivePool p γ pl availBytes availBlocks))
      (pure_sepConj_intro_left ⟨hal, hnz_m, hva_m, h1, Nat.le_refl sz, Nat.le_refl pa, Nat.le_refl sa⟩
        (by sep_frame))
      (by sep_perm)
  · intro retPc
    dsimp only [posixMemalignUninitNonOomSpec, heapAux]
    have hsub_ne : pa - Pure.mallocPhysCost rb0.x2.toNat ≠ pa := by
      have := mallocPhysCost_pos rb0.x2.toNat; omega
    simp only [hsub_ne, ↓reduceIte]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine pure_sepConj_elim_left fun hx0 => sepExists_elim fun ptr =>
      pure_sepConj_elim_left fun ⟨h1', h2', h3', h4', h5'⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ ptr)
    exact pure_sepConj_intro_left ⟨by rw [hx0]; rfl, h1', h2', h3', h4', h5'⟩ (by sep_frame)

/-- Closed recycling `posix_memalign(memptr, align, sz)` (overwriting `*memptr = oldVal`) over `LivePool p γ pl`. -/
theorem posix_memalign_livePool_sym_ok {p : LivePoolProfile} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (deps : MallocngDepsIfaceAt p.vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (oldVal : BitVec 64) (availBytes availBlocks : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (livePosixMemalignSpec (LivePool p γ pl) (MallocngBlock γ) p.cfg.maxSingleReq oldVal availBytes availBlocks 4944) := by
  have hun := posix_memalign_uninit_livePool_sym_ok (p := p) (γ := γ) hpl hplExt deps hctx hcode_aa hcode_pm
    availBytes availBlocks
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.bupd_left ?_ (hun rb0 4944 hsp0 (Nat.le_refl 4944))
  dsimp only [livePosixMemalignSpec, livePosixMemalignUninitSpec]
  have h8 : ptsToU64 rb0.x0 .full oldVal ⊢ |==> ptsToUninit rb0.x0 8 := by
    unfold ptsToU64
    exact ptsTo_uninit_of_full rb0.x0 (leBytes64 oldVal)
  refine Entails.trans (Q := ptsToU64 rb0.x0 .full oldVal ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4944 ∗
        ⌜(rb0.x1.toNat = 8 ∨ rb0.x1.toNat = 16) ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
          1 ≤ rb0.x2.toNat ∧ rb0.x2.toNat ≤ Nat.min p.cfg.maxSingleReq (Pure.MMAP_THRESHOLD - 1) ∧
          rb0.x2.toNat ≤ availBytes ∧ 1 ≤ availBlocks⌝ ∗
        LivePool p γ pl availBytes availBlocks)) (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left _ h8)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

end VerifiedLibraries.Mallocng
