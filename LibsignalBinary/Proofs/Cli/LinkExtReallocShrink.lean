/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import ProofLib
-- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.SmallDeserPool0
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink2
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3

/-!
# Top-Level Shrinking `realloc` & `RdlReallocShrinkOk` (`Cli.LinkExtReallocShrink`)

Composes `LinkExtReallocShrink1`..`3` with `step_realloc_entry_to_158_p_at`,
`step_realloc_slack_158_to_1cc_at`, `step_realloc_sizeToClass_1d0_to_25c`, `_rdl_realloc`, and
`___rust_realloc` (`0` `sorry`) to discharge `RdlReallocShrinkOk` on
`mkMallocngIfaceGib2` and `cliMkMallocngGib2` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow stackBelow_split_bottom GName VaGranularity
  CodeAtomLoaded RODataAtomLoaded step_atom_tail_jump26_conseq pers_dup
  regsOwn emp ptsTo ptsToUninit sepConj_mono sepConj_mono_right sepConj_elim_right)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.SignalSession (Inputs Outcome)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt MuslAllocDepsCtx
  LibcPostInitCtx libcPostInitCtx_need_locks_zero
  mremapAtom syscall_retAtom errno_locationAtom)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface MallocngDepsIfaceAt
  HeapStatePred MallocngHeapPAt Gib2IfacePred MallocngBlock MallocngCodeRodataCtx MallocngLibcAuxvCtx
  mkMallocngIfaceGib2 ReallocFrame reallocAtom libc_reallocAtom libc_freeAtom nontrivial_freeAtom
  malloc_size_classesAtom debruijn32_5048Atom mallocNonOomSpec freeBlockBudgetSpec
  libc_free_block_pq_sym_ok_at inv_groups_wf maxHeapPhysInit maxHeapPhysInit_le_gib64
  step_realloc_entry_to_158_p_at step_realloc_slack_158_to_1cc_at
  step_realloc_sizeToClass_1d0_to_25c)
open VerifiedLibraries.RustStd (rdlReallocSym rustReallocSym
  rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom rdlReallocCtx
  rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  rdlReallocShrinkBudgetSpec RdlReallocShrinkOk
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliMuslAllocDepsGib2_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.SmallDeserPool0 (gib2IfacePred_slot_bound gib2IfacePred_free)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1 (
  mremapShrinkVmaSpecAt mremap_shrink_vma_at_sym_ok
  reallocShrinkSpec reallocShrinkRetPostAt step_realloc_shrink_fallback_260_at
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink2 (step_realloc_shrink_inplace_2cc_at)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3 (step_realloc_shrink_mremap_324_at)

private theorem stepPull_top_loc {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ A ∗ B ∗ R2 :=
  Entails.trans h1 (sepConj_mono_right A h2)

/-- Lifts any `AbiCallOk` contract on `__libc_realloc` across the 1-instruction `reallocAtom`
tail-jump wrapper (`0x0: b __libc_realloc`). -/
private theorem realloc_wrap_sym_ok_loc {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  have hpc0 : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := reallocAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_realloc, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

/-! ## 1. `__libc_realloc` & `realloc` Shrink Contracts (`stackNeed = 4960`) -/

/-- Granularity- and predicate-parameterized `__libc_realloc(oldPtr, bs.length)` shrink contract
(`0 < bs.length < oldReq`). -/
theorem libc_realloc_shrink_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_slot : ∀ st pe se, VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se → physAvail ≤ vg.slotBytes)
    (hP_inplace : ∀ st pe se allocId gPos idx off
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc < 48 →
      bs.length ≤ 131051 →
      16 * off + bs.length + 4 ≤ (st.groups[gPos]'hgPos).stride →
      P (VerifiedLibraries.Mallocng.Pure.inPlaceResizeState st gPos idx allocId bs.length off)
        physAvail pe slotsAvail se)
    (hP_mremap : ∀ st pe se allocId gPos off
      (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
      (newBase : BitVec 64) (newPages : Nat),
      VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC →
      newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off) →
      VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT →
      P (VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096))
        pe slotsAvail se) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) := by
  rw [hpl.sym_libc_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  change Reaches onExit (pl.atomAddr libc_reallocAtom.id) _
    (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail)
  dsimp only [reallocShrinkSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧
      ptr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldReq ∧
      bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail)
    (by sep_frame)
  rintro ⟨hx0, hx1_bv, hptr_nz, hnew_lo, hlt_shrink, hnew_hi, hphys_avail, hslots_avail⟩
  have hmax_lt64 : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hx1 : rb0.x1.toNat = bs.length := by
    rw [hx1_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
  rw [stackBelow_split_bottom (Nat.le_refl 4960)]
  apply Reaches.assert_pure (φ := 4960 ≤ rb0.sp.toNat) (by sep_frame); intro hsp_bound
  rw [← stackBelow_split_bottom (Nat.le_refl 4960)]
  refine Reaches.mono_pre (by sep_frame)
    (step_realloc_entry_to_158_p_at (vg := vg) (P := P) (newReq := bs.length)
      hpl hcode_lr hsc_ro hsp0 hsp_bound hx0 hx1 hptr_nz hnew_lo hnew_hi
      fun st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
        hinv hcap hP _htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
        hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4 => ?_)
  have hgw := inv_groups_wf hinv _ (List.getElem_mem hgPos)
  have hsf := VerifiedLibraries.Mallocng.Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfb := fun (rb' : MachineRegs)
      (hf' : ReallocFrame rb0 rb') (hx19' : rb'.x19 = ptr)
      (hx21' : rb'.x21 = BitVec.ofNat 64 bs.length) (hx23' : rb'.x23 = ptr + BitVec.ofNat 64 oldReq) =>
    step_realloc_shrink_fallback_260_at (P := P) (slotsExtra := slotsExtra) (retiredIds := retiredIds)
      hpl deps hcode_lr hdeps_ctx
      (h_malloc physAvail slotsAvail)
      (h_free ptr oldReq (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length))
      hsp0 hsp_bound hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
      hnew_lo hnew_hi hlt_shrink hphys_avail hslots_avail hf' hx19' hx21' hx23'
  refine Reaches.mono_pre
    (stepPull_top_loc (by sep_frame; exact Entails.rfl)
      (stepPull_top_loc (by sep_frame; exact Entails.rfl)
        (stepPull_top_loc (by sep_frame; exact Entails.rfl)
          (stepPull_top_loc (by sep_frame; exact Entails.rfl)
            (stepPull_top_loc (by sep_frame; exact Entails.rfl)
              (stepPull_top_loc (by sep_frame; exact Entails.rfl)
                (by sep_frame; exact Entails.rfl)))))))
    (step_realloc_slack_158_to_1cc_at (vg := vg) hcode_lr hinv hgPos hidx hsl hptr hnew_lo hnew_hi
      hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4
      (fun rb1d0 hfit_max hnew_thr hf1d0 hx3_1 hx4_1 hx5_1 hx6_1 hx19_1 _ hx21_1 _ hx23_1 _ => ?_)
      (fun rb324 _ hf324 hx0_3 hx1_3 hx2_3 hx6_3 hx7_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 => ?_))
  · refine step_realloc_sizeToClass_1d0_to_25c hpl hcode_lr hdeb_ro hsc_ro
      hnew_lo hnew_thr hsf.sc_cases hf1d0 hx6_1 hx21_1
      (fun rb2cc hsc48 hf2cc hx3_c hx4_c hx5_c hx19_c hx21_c _ _ _ => ?_)
      (fun rb260 hf260 hx19_f hx21_f hx23_f =>
        Reaches.mono_pre (by sep_frame) (hfb rb260 hf260 (hx19_f.trans hx19_1) hx21_f (hx23_f.trans hx23_1)))
    exact Reaches.mono_pre (by sep_frame)
      (step_realloc_shrink_inplace_2cc_at (vg := vg) (P := P) (slotsExtra := slotsExtra)
        (retiredIds := retiredIds) (info := info) hcode_lr hsp0 hsp_bound hinv hcap
        (hP_inplace st physExtra slotsExtra allocId gPos idx off hgPos hidx hinv hcap hP hsl hsc48
          hnew_thr (by have := hsf.fit_stride; omega))
        hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hlt_shrink hfit_max hnew_thr
        hf2cc (hx3_c.trans hx3_1) (hx4_c.trans hx4_1) (hx5_c.trans hx5_1) (hx19_c.trans hx19_1) hx21_c)
  · exact Reaches.mono_pre (by sep_frame)
      (step_realloc_shrink_mremap_324_at (vg := vg) (P := P) (slotsExtra := slotsExtra)
        (retiredIds := retiredIds) (info := info) hpl hcode_lr hmremap hsp0 hsp_bound hinv hcap
        hgPos hidx hsl hptr hlt_shrink hnew_hi hphys_avail hslots_avail
        (hP_slot st physExtra slotsExtra hinv hcap hP)
        (fun newBase newPages hidx0 hsl0 hsc63 hle_pg hnew_pg hmin hpg hva =>
          hP_mremap st physExtra slotsExtra allocId gPos off hgPos hidx0 newBase newPages
            hinv hcap hP hsl0 hsc63 hle_pg hnew_pg hmin hpg hva)
        hf324 hx0_3 hx1_3 hx2_3 hx6_3 hx7_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hfb)

/-- Symbol-level `realloc` shrink contract (`0 < bs.length < oldReq`, `stackNeed = 4960`). -/
theorem realloc_shrink_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (h_malloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) pa sa 4880))
    (h_free : ∀ p r pa sa, AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) p r pa sa 1680))
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hP_slot : ∀ st pe se, VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se → physAvail ≤ vg.slotBytes)
    (hP_inplace : ∀ st pe se allocId gPos idx off
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc < 48 →
      bs.length ≤ 131051 →
      16 * off + bs.length + 4 ≤ (st.groups[gPos]'hgPos).stride →
      P (VerifiedLibraries.Mallocng.Pure.inPlaceResizeState st gPos idx allocId bs.length off)
        physAvail pe slotsAvail se)
    (hP_mremap : ∀ st pe se allocId gPos off
      (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
      (newBase : BitVec 64) (newPages : Nat),
      VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      4096 * st.metaAreas.length +
        (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC →
      newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off) →
      VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT →
      P (VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096))
        pe slotsAvail se) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) :=
  realloc_wrap_sym_ok_loc hpl hcode_wrap
    (libc_realloc_shrink_sym_ok_at hpl deps hcode_lr hsc_ro hdeb_ro hdeps_ctx
      hmremap h_malloc h_free ptr bs oldReq physAvail slotsAvail hP_slot hP_inplace hP_mremap)

/-! ## 2. `_rdl_realloc`, `___rust_realloc`, & `RdlReallocShrinkOk` on `.gib2` -/

/-- `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` shrink contract delegating `align = 1` to `realloc`. -/
theorem rdl_realloc_shrink_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocShrinkSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail m.reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr rdlReallocSym) (rdlReallocCtx pl m)
      (rdlReallocShrinkBudgetSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hsym]
  have hm_ctx : rdlReallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hrealloc' := AbiCallOk.mono_ctx hm_ctx hrealloc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlReallocShrinkBudgetSpec]
  have hpure_front :
      (rdlReallocCtx pl m ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 m.reallocStackNeed) ∗
        (⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 oldReq ∧ rb.x2 = 1#64 ∧
          rb.x3 = BitVec.ofNat 64 bs.length ∧ ptr ≠ 0#64 ∧
          0 < bs.length ∧ bs.length < oldReq ∧
          bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail ∧
          VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        m.Block ptr oldReq ∗ m.Heap physAvail slotsAvail)) ⊢
      (⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 oldReq ∧ rb.x2 = 1#64 ∧
          rb.x3 = BitVec.ofNat 64 bs.length ∧ ptr ≠ 0#64 ∧
          0 < bs.length ∧ bs.length < oldReq ∧
          bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
          VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail ∧
          VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
        (rdlReallocCtx pl m ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 m.reallocStackNeed) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          m.Block ptr oldReq ∗ m.Heap physAvail slotsAvail)) := by sep_perm
  refine Reaches.mono_pre hpure_front ?_
  refine Reaches.pure_left
    fun ⟨hx0, _hx1, hx2, hx3, hne, hpos, hlt, hnewMax, hphys, hslots⟩ => ?_
  have hmax_lt64 : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  subst hx0
  sym_stack_alloc 64; sym_steps
  sym_branch hbr
  · exfalso; rw [hx2] at hbr; simp [BitVec.lt_def] at hbr
  · sym_steps
    sym_branch hbr2
    · exfalso; rw [hx2, hx3] at hbr2
      simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free
      have hx19_restore :
          word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 =
            rb.x19 := by simp [Carbon.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 =
            rb.x20 := by simp [Carbon.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore, hx3]
      sym_call hrealloc'

/-- Discharges `RdlReallocShrinkOk ctx (mkMallocngIfaceGib2 ...)` for any `.gib2` `mallocng`
interface whose `muslDeps.Ctx` provides `MuslAllocDepsCtx pl`. -/
theorem rdlReallocShrinkOk_mkMallocngIfaceGib2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (hplR : RuntimePlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hmusl_ctx : muslDeps.Ctx ⊢ MuslAllocDepsCtx pl)
    (hsym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    RdlReallocShrinkOk ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) := by
  let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
  let deps : MallocngDepsIfaceAt .gib2 onExit pl := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  have hm_raw : m.Ctx = MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := rfl
  have hcode_wrap : m.Ctx ⊢ CodeAtomLoaded reallocAtom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : m.Ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : m.Ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeb_ro : m.Ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : m.Ctx ⊢ deps.Ctx := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hmremap_atoms : m.Ctx ⊢
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)) := by
    refine Entails.trans hdeps_ctx ?_
    change muslDeps.Ctx ⊢ _
    exact Entails.trans hmusl_ctx (by unfold MuslAllocDepsCtx; sep_cancel)
  have hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") m.Ctx (mremapShrinkVmaSpecAt .gib2 fullBs) :=
    fun fullBs => AbiCallOk.mono_ctx hmremap_atoms
      (mremap_shrink_vma_at_sym_ok .gib2 fullBs hsym_mremap hsym_ret hsym_errno_alias
        hven_mremap_ret hven_syscall_ret_errno)
  have hcode_lf : m.Ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : m.Ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by
    rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : m.Ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans
      (show m.Ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
        rw [hm_raw]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      libcPostInitCtx_need_locks_zero
  have h_free_blk : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "__libc_free") m.Ctx
        (freeBlockBudgetSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) p r pa sa 1680) :=
    fun p r pa sa =>
      libc_free_block_pq_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
        hplM deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx p r pa sa
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost)
  have hshim_code : ctx ⊢ CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hctx_rdl : ctx ⊢ rdlReallocCtx pl m := by
    unfold rdlReallocCtx
    conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono hrdl_code hm
  intro oldPtr bs oldCap pa sa _hpos _hlt _hmax
  have hrealloc_m : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocShrinkSpec m.Heap m.Block oldPtr bs oldCap pa sa m.reallocStackNeed) :=
    realloc_shrink_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (γ := γ) hplM deps
      hcode_wrap hcode_lr hsc_ro hdeb_ro hdeps_ctx hmremap
      m.libc_malloc_impl_ok h_free_blk oldPtr bs oldCap pa sa
      (fun _ _ _ _ _ hP => gib2IfacePred_slot_bound hP)
      (fun st pe se allocId gPos idx off hgPos hidx hinv _ hP hsl hsc48 hthr hfit => by
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          VerifiedLibraries.Mallocng.Pure.inPlaceResize_inv (newReq := bs.length)
            hinv hgPos hidx hsl hsc48 (by change bs.length < 131052; omega) hfit
        dsimp only [Gib2IfacePred] at hP ⊢
        rw [hma_len', hphys_sum']; exact hP)
      (fun st pe se allocId gPos off hgPos hidx0 newBase newPages hinv hcap hP hsl hsc63 hle_pg
          hnew_pg hmin hpg hva => by
        have hcap0 : 4096 * st.metaAreas.length +
            ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
              (st.groups[gPos]'hgPos).mapPages * 4096) ≤
            VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT := by
          have := maxHeapPhysInit_le_gib64 .gib2; omega
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          VerifiedLibraries.Mallocng.Pure.mremapResize_inv (newReq := bs.length)
            hinv hgPos hidx0 hsl hsc63 hnew_pg hmin hpg hva hcap0
        dsimp only [Gib2IfacePred] at hma_len' hphys_sum' hP ⊢
        rw [hma_len']; omega)
  exact rust_alloc_shim_tail_jump26_sym_ok hplR.sym_rust_realloc hshim_code
    (by decide) (by decide) (by decide) hplR.ven_rust_realloc
    (AbiCallOk.mono_ctx hctx_rdl
      (rdl_realloc_shrink_sym_ok m oldPtr bs oldCap pa sa
        hplR.sym_rdl_realloc hplR.ven_rdl_realloc hrealloc_m))

/-- Raw `.gib2` specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2Raw`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2Raw {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) := by
  dsimp only [cliMkMallocngGib2Raw] at hm ⊢
  exact rdlReallocShrinkOk_mkMallocngIfaceGib2 hpl.full.mallocng hpl.full.runtime _
    _ _ _ _ 0#8 γ hrt hm
    (by rw [cliMuslAllocDepsGib2_ctx]; exact Entails.rfl)
    hpl.cliAll.sym_mremap hpl.cliAll.sym_ret hpl.cliAll.sym_errno_alias
    hpl.cliAll.ven_mremap_ret hpl.cliAll.ven_syscall_ret_errno

/-- Turnkey specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2 {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ) := by
  intro oldPtr bs oldCap pa sa hpos hlt hmax
  refine abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (rdlReallocShrinkOk_cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ hrt hm
      oldPtr bs oldCap pa sa hpos hlt hmax)
    (Nat.le_refl _)
    (fun _ => by dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
    (fun _ _ => by
      dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2, mallocngWithFrame]
      simp only [Carbon.sepExists_sepConj_left]
      exact Carbon.sepExists_mono fun _ => Carbon.sepExists_mono fun _ => by sep_perm)

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
