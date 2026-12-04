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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# `mallocng` Shrinking `realloc` Leaf, Epilogues, & Fallback (`Cli.LinkExtReallocShrink1`)

Provides the `SYS_mremap` shrink leaf contract (`mremap_shrink_vma_step`,
`mremap_shrink_vma_at_sym_ok`), the shrinking `reallocShrinkSpec` / `reallocShrinkRetPostAt`
surface, shared epilogues (`+0x28c`, `+0x294`), and out-of-place `malloc + memcpy + free` shrink
fallback (`+0x260 .. +0x2a4`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 8000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow GName VaGranularity CodeAtomLoaded codeAt codeAtomLoaded_word_noReloc
  step_atom_call26_frameX30 svc0InstrWord vmaTokenAt vaSlotsAt anonRange physMem brkOwn protNoneRange
  regsOwn ptsTo ptsToU32 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  ghostNatMapAuth ghostNatMapFrag bupd_mono bupd_frame_r sepExists_intro sepExists_elim
  sepOr_intro_left sepOr_intro_right sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left assert_pure_left)
open Carbon.ObjLink (CodeAtom LinkPlacement relocSiteAt)
open VerifiedLibraries.MuslRust (ErrnoOwn mremapAtom syscall_retAtom errno_locationAtom
  syscallRetSpec syscallRetSpec_frameX16 syscallRetSpec_frameX30 syscallErrThreshold
  syscall_ret_sym_full_ok)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngDepsIfaceAt HeapStatePred MallocngHeapPAt
  MallocngBlock ReallocFrame reallocStackFullSep libc_reallocAtom malloc_contextAtom
  malloc_lockAtom malloc_replacedAtom mallocNonOomSpec mallocNonOomSpec_frameX30
  freeBlockBudgetSpec freeBlockBudgetSpec_frameX30 memcpyVecPrefixSpec
  memcpyVecPrefixSpec_frameX30 memcpyVecPrefix_ok_at reassemble_heap_and_block_p_at
  reaches_bind_regs_realloc sp_sub80_aligned16
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotOuterPrefixSep activeSlotSuffixSep
  groupMetaOnlySep groupHdrOnlySep slotSep groupTailSepAt groupSepAt
  sepList maxHeapPhysInit)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (rdlReallocShrinkBudgetSpec)

attribute [local simp] syscallRetSpec_frameX16 syscallRetSpec_frameX30

/-! ## 1. `SYS_mremap` (`MREMAP_MAYMOVE`) Shrinking VMA Step & `mremapShrinkVmaSpecAt` -/

/-- Raw `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) shrinking step (`newAligned ≤ oldAligned`),
matching `ProofLib.step_sys_mremap_maymove_vma_at` with `ptsTo newBase .full (bs.take newAligned)`
and `physMem (oldAligned - newAligned)` refund on success, while preserving the original VMA on
`-ENOMEM` / `EFAULT_RET`. -/
theorem mremap_shrink_vma_step (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗
            physMem (oldAligned - newAligned) ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            vaSlotsAt g 2))) := by
  exact Carbon.Reaches.step_sys_mremap_maymove_shrink_vma_at g halign hnr hflags hpg hold_pos hnew_pos
    hshrink hnew_slot hold_lim hbs_le

theorem step_sys_mremap_shrink_vma_at_in_ctx (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hcont_ok : ∀ newBase : BitVec 64,
      MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % PAGE_SIZE = 0 →
      newBase.toNat + Arm64.pageAlignUp rb.x2.toNat ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := newBase } ∗
         ptsTo newBase .full (bs.take (Arm64.pageAlignUp rb.x2.toNat)) ∗
         ptsToUninit
           (newBase + BitVec.ofNat 64 (bs.take (Arm64.pageAlignUp rb.x2.toNat)).length)
           (Arm64.pageAlignUp rb.x2.toNat - (bs.take (Arm64.pageAlignUp rb.x2.toNat)).length) ∗
         anonRange newBase (Arm64.pageAlignUp rb.x2.toNat) ∗
         vmaTokenAt g newBase (Arm64.pageAlignUp rb.x2.toNat) ∗
         physMem (Arm64.pageAlignUp rb.x1.toNat - Arm64.pageAlignUp rb.x2.toNat) ∗
         vaSlotsAt g 2 ∗ R) post)
    (hcont_fail : ∀ errRet : BitVec 64,
      errRet = -ENOMEM ∨ errRet = EFAULT_RET →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := errRet } ∗
         ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
         anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
         vmaTokenAt g rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
         vaSlotsAt g 2 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
       ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
       anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
       vmaTokenAt g rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
       vaSlotsAt g 2 ∗ R) post := by
  let oldAligned := Arm64.pageAlignUp rb.x1.toNat
  let newAligned := Arm64.pageAlignUp rb.x2.toNat
  change Reaches onExit pc
    (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
     ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
     anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
     vaSlotsAt g 2 ∗ R) post
  rw [show (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
        anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
        vaSlotsAt g 2 ∗ R) =
      (ctx ∗ (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
        anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
        vaSlotsAt g 2) ∗ R) by sep_perm]
  refine Reaches.step_code_in_ctx hcode
    (mremap_shrink_vma_step g halign hnr hflags hpg hold_pos hnew_pos hshrink hnew_slot hold_lim hbs_le) ?_
  refine Reaches.or_in_ctx ?_ ?_
  · refine Reaches.exists_in_ctx fun newBase => ?_
    refine Reaches.pure_in_ctx fun ⟨hmin, hpg_new, hlim_new⟩ => ?_
    rw [show (ctx ∗ (regsOwn { rb with x0 := newBase } ∗
          ptsTo newBase .full (bs.take newAligned) ∗
          ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
            (newAligned - (bs.take newAligned).length) ∗
          anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗
          physMem (oldAligned - newAligned) ∗ vaSlotsAt g 2) ∗ R) =
        (ctx ∗ regsOwn { rb with x0 := newBase } ∗
          ptsTo newBase .full (bs.take newAligned) ∗
          ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
            (newAligned - (bs.take newAligned).length) ∗
          anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗
          physMem (oldAligned - newAligned) ∗ vaSlotsAt g 2 ∗ R) by sep_perm]
    exact hcont_ok newBase hmin hpg_new hlim_new
  · refine Reaches.exists_in_ctx fun errRet => ?_
    refine Reaches.pure_in_ctx fun herr => ?_
    rw [show (ctx ∗ (regsOwn { rb with x0 := errRet } ∗ ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
          anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
          vaSlotsAt g 2) ∗ R) =
        (ctx ∗ regsOwn { rb with x0 := errRet } ∗ ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
          anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
          vaSlotsAt g 2 ∗ R) by sep_perm]
    exact hcont_fail errRet herr

/-- Shrinking `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)` (`stackNeed := 144`) over
`vmaTokenAt vg`. -/
@[expose] def mremapShrinkVmaSpecAt (vg : VaGranularity) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      0 < rb.x1.toNat ∧
      0 < rb.x2.toNat ∧
      newPg ≤ oldPg ∧
      newPg ≤ vg.slotBytes ∧
      rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧
      rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗
    vmaTokenAt vg rb.x0 oldPg ∗
    vaSlotsAt vg 2 ∗
    ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧
        MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧
        rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full (bs.take newPg) ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 (bs.take newPg).length)
        (newPg - (bs.take newPg).length) ∗
      anonRange rb'.x0 newPg ∗
      vmaTokenAt vg rb'.x0 newPg ∗
      physMem (oldPg - newPg) ∗
      vaSlotsAt vg 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗
      vmaTokenAt vg rb.x0 oldPg ∗
      vaSlotsAt vg 2))

theorem mremapShrinkVmaSpecAt_frameX16 (vg : VaGranularity) (bs : List (BitVec 8)) :
    (mremapShrinkVmaSpecAt vg bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mremapShrinkVmaSpecAt_frameX30 (vg : VaGranularity) (bs : List (BitVec 8)) :
    (mremapShrinkVmaSpecAt vg bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem with_atom_svc_word_local {onExit : ProcessOutcome → Prop}
    {Q : SepProp} (atom : CodeAtom) {pl : LinkPlacement} (off : Nat)
    {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post := by
  have hw0 :=
    codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) hoff_align hoff_bound hnone halign_atom
  have hpure : (CodeAtomLoaded atom pl ∗ Q) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode :
      CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

private theorem reaches_frame_svc5_local {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P1 P2 P3 P4 P5 R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hframe : ctx ∗ regsOwn rb ∗ rest ⊢ (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5) ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := by
  refine Reaches.mono_pre (Entails.trans hframe ?_) h; sep_perm

private theorem mono_ret_post_local {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {cap : Nat} {Q Q' : MachineRegs → SepProp}
    (hq : ∀ rb', Q rb' ⊢ Q' rb')
    (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb')) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q' rb') := by
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) h
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hq rb')))

private theorem not_gt_off_max_of_slotBytes_local {vg : VaGranularity} {x : BitVec 64}
    (hslot : Arm64.pageAlignUp x.toNat ≤ vg.slotBytes)
    (hgt : 0x7ffffffffffffffe#64 < x) : False := by
  have hvg : vg.slotBytes ≤ 2 ^ 36 := by cases vg <;> decide
  have hx_le : x.toNat ≤ Arm64.pageAlignUp x.toNat := by
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hlt := BitVec.lt_def.mp hgt
  change 0x7ffffffffffffffe < x.toNat at hlt
  omega

private theorem ne_neg1_of_add_one_ne_zero_local {x : BitVec 64} (h : x + 1#64 ≠ 0#64) :
    x ≠ -1#64 :=
  fun hx => h (by subst hx; decide)

private theorem extract_pre_pure_local {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem mremap_shrink_vma_at_aux (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (bs : List (BitVec 8)) {calleeCtx : SepProp} [SepPersistent calleeCtx]
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) syscallRetSpec)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗ calleeCtx) (mremapShrinkVmaSpecAt vg bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre extract_pre_pure_local (Reaches.pure_left ?_)
  rintro ⟨hpg, hold_pos, hnew_pos, hshrink, hnew_slot, hold_lim, hbs_le, hflags32⟩
  change Reaches onExit (pl.atomAddr mremapAtom.id)
      ((CodeAtomLoaded mremapAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (ptsTo rb.x0 .full bs ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length) ∗
          anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
          vaSlotsAt vg 2 ∗ ErrnoOwn))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (mremapShrinkVmaSpecAt vg bs).post rb rb')
  dsimp only [mremapShrinkVmaSpecAt]
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond
    exact not_gt_off_max_of_slotBytes_local hnew_slot hcond
  sym_steps
  refine with_atom_svc_word_local mremapAtom 0x30 fun hcode halign => ?_
  refine reaches_frame_svc5_local (P1 := ptsTo rb.x0 .full bs)
    (P2 := ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (Arm64.pageAlignUp rb.x1.toNat - bs.length))
    (P3 := anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P4 := vmaTokenAt vg rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (P5 := vaSlotsAt vg 2) (by sep_frame; exact Entails.rfl) ?_
  apply step_sys_mremap_shrink_vma_at_in_ctx vg (bs := bs) hcode halign
  · rfl
  · dsimp only; decide
  · exact hpg
  · exact hold_pos
  · exact hnew_pos
  · exact hshrink
  · exact hnew_slot
  · exact hold_lim
  · exact hbs_le
  · intro newBase hmin hnew_pg hnew_lim; dsimp only; rw [BitVec.add_assoc]
    have ⟨hlt_err0, _, hne_neg1⟩ := VerifiedLibraries.MuslRust.Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := ne_neg1_of_add_one_ne_zero_local hne_neg1
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post_local (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)) ?_
    sym_ret
  · intro errRet herr; dsimp only; rw [BitVec.add_assoc]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine mono_ret_post_local (fun _ => sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)) ?_
    sym_ret

/-- Symbol-level `AbiCallOk` for `mremap` under `mremapShrinkVmaSpecAt vg bs`. -/
theorem mremap_shrink_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (bs : List (BitVec 8))
    (hsym : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "mremap")
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
      (mremapShrinkVmaSpecAt vg bs) := by
  rw [hsym]
  exact mremap_shrink_vma_at_aux vg onExit pl bs
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno))
    hven_ret

/-! ## 2. `reallocShrinkSpec`, Shared Epilogues (`+0x28c` / `+0x294`), & Fallback (`+0x260`) -/

/-- AAPCS64 contract for shrinking `realloc(oldPtr, bs.length)` (`0 < bs.length < oldReq`). -/
@[expose] def reallocShrinkSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      oldPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldReq ∧
      bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail ∧
      VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := (rdlReallocShrinkBudgetSpec heap block oldPtr bs oldReq physAvail slotsAvail stackNeed).post

@[local simp] theorem reallocShrinkSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oc pa sa sn : Nat) :
    (reallocShrinkSpec heap block oldPtr bs oc pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[local simp] theorem reallocShrinkSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oc pa sa sn : Nat) :
    (reallocShrinkSpec heap block oldPtr bs oc pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Return postcondition of `__libc_realloc` (`stackNeed := 4960`) for `reallocShrinkSpec`. -/
@[expose] def reallocShrinkRetPostAt (vg : VaGranularity) (P : HeapStatePred)
    (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp 4960 ∗
    (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) oldPtr bs oldReq
      physAvail slotsAvail 4960).post rb0 rb'

/-- Shared shrink epilogue `+0x294 .. +0x2a4` for any `(paOut, saOut)` meeting the budget floor. -/
theorem step_realloc_shrink_epilogue_294_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {oldPtr newPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail paOut saOut : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hptr_nz : newPtr ≠ 0#64) (hptr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa : physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ paOut)
    (hsa : slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ saOut) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl paOut saOut)
      (reallocShrinkRetPostAt vg P γ pl rb0 oldPtr bs oldReq physAvail slotsAvail) := by
  intro sp'
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_back : sp' + 80#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrb : rb = { rb with sp := sp', x20 := newPtr } := by
    rw [Carbon.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  rcases hf with ⟨_, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  let tailRes : SepProp :=
    ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗ MallocngHeapPAt vg P γ pl paOut saOut
  have hstep :
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
        (ctx ∗ regsOwn rb ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          StackBelow sp' 4880 ∗ tailRes)
        (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = newPtr⌝ ∗
          StackBelow rb0.sp 4960 ∗ tailRes) := by
    rw [hrb]; sym_steps 4; rw [hsp_back]; dsimp only [sp']; sym_stack_free; sym_ret
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl paOut saOut) =
      (ctx ∗ regsOwn rb ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        StackBelow sp' 4880 ∗ tailRes) := by
    unfold reallocStackFullSep; dsimp only [tailRes]; sep_perm
  rw [hpre_eq]; refine Reaches.mono_post (fun retPc => ?_) hstep
  dsimp only [reallocShrinkRetPostAt, reallocShrinkSpec, rdlReallocShrinkBudgetSpec, tailRes]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  have hex0 :
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = newPtr⌝ ∗ StackBelow rb0.sp 4960 ∗
        (ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
          MallocngHeapPAt vg P γ pl paOut saOut)) ⊢ ⌜rb'.x0 = newPtr⌝ := by sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hx0' => ?_)
  rw [hx0']
  refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ paOut)
  refine Entails.trans ?_ (sepExists_intro _ saOut)
  have hpure : newPtr ≠ 0#64 ∧ newPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ paOut ∧
      slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ saOut :=
    ⟨hptr_nz, hptr_64, hpa, hsa⟩
  sep_frame

/-- Epilogue `+0x28c .. +0x2a4` restoring `x23..x26` before `+0x294`. -/
theorem step_realloc_shrink_epilogue_28c_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {oldPtr newPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail paOut saOut : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hptr_nz : newPtr ≠ 0#64) (hptr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa : physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ paOut)
    (hsa : slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ saOut) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl paOut saOut)
      (reallocShrinkRetPostAt vg P γ pl rb0 oldPtr bs oldReq physAvail slotsAvail) := by
  intro sp'
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have _hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]; rfl
    omega
  have hregs : regsOwn rb = regsOwn { rb with sp := sp', x20 := newPtr } := by
    congr 1; rw [Carbon.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  unfold reallocStackFullSep
  rw [hregs]; sym_steps 2
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : ReallocFrame rb0 rb1 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb1]) (by rw [hrb1]; exact hf.x27_eq)
      (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
  refine Reaches.mono_pre ?_
    (step_realloc_shrink_epilogue_294_at hcode hsp0 hsp_bound hf1 (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      hptr_nz hptr_64 hpa hsa)
  unfold reallocStackFullSep; dsimp only [sp']; sep_frame

private theorem transR_loc {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

private theorem pullR_loc {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

private theorem bupd_left_loc {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

/-- Out-of-place fallback (`+0x260 .. +0x2a4`) for shrinking `newReq = bs.length < oldReq`:
`__libc_malloc_impl(bs.length)`, `memcpy(newPtr, ptr, bs.length)`, `__libc_free(ptr)`. -/
theorem step_realloc_shrink_fallback_260_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : VerifiedLibraries.Mallocng.Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length) 1680))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : VerifiedLibraries.Mallocng.Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length +
      (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 1 ≤ bs.length)
    (hnew_max : bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hlt_shrink : bs.length < oldReq)
    (hphys_avail : VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail)
    (hslots_avail : VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail)
    (hf : ReallocFrame rb0 rb) (hx19 : rb.x19 = ptr)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
        groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  have hreasm := reassemble_heap_and_block_p_at (vg := vg) (P := P) (γ := γ) (pl := pl)
    (slotsAvail := slotsAvail) (slotsExtra := slotsExtra) (retiredIds := retiredIds)
    hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
  dsimp only at hreasm
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      MallocngBlock γ ptr oldReq ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ hreasm))))) ?_
  have hmax_lt64 : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hold_lt64 : oldReq < 2 ^ 64 := by omega
  have ⟨hm_phys, hm_slots, hfb_phys, hfb_slots⟩ :=
    VerifiedLibraries.Mallocng.Pure.realloc_fallback_budget_bounds (oldReq := oldReq)
      hphys_avail hslots_avail
  have hregs0 : regsOwn rb =
      regsOwn { rb with x19 := ptr, x21 := BitVec.ofNat 64 bs.length, x23 := ptr + BitVec.ofNat 64 oldReq } := by
    congr 1; rw [Carbon.MachineRegs.eta_eq rb, hx19, hx21, hx23]
  rw [hregs0]; sym_step
  refine reaches_bind_regs_realloc fun rb_m0 hrb_m0 => ?_
  have hf_m0 : ReallocFrame rb0 rb_m0 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb_m0]; exact hf.sp_eq)
      (by rw [hrb_m0]; exact hf.x27_eq) (by rw [hrb_m0]; exact hf.x28_eq) (by rw [hrb_m0])
  have hsp_m0 : rb_m0.sp.toNat % 16 = 0 := by rw [hf_m0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_m0 : rb_m0.sp = sp' := hf_m0.sp_eq
  have hx0_m0 : rb_m0.x0.toNat = bs.length := by
    rw [hrb_m0]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
  have hok_m : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x264 (.sym "__libc_malloc_impl" false)) ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_mi2, LinkPlacement.targetBase]; exact h_malloc
  unfold reallocStackFullSep; rw [← hsp_eq_m0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_m0 ∗ StackBelow rb_m0.sp 4880 ∗
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880).pre rb_m0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq))
  · dsimp only [mallocNonOomSpec]; rw [hx0_m0, hsp_eq_m0]
    have hp_m : 1 ≤ bs.length ∧ bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
        VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length ≤ physAvail ∧
        VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length ≤ slotsAvail :=
      ⟨hnew_pos, hnew_max, hm_phys, hm_slots⟩
    sep_frame
  refine step_atom_call26_frameX30
    (mallocNonOomSpec_frameX30 (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880)
    hcode (r := ⟨0x264, .call26, .sym "__libc_malloc_impl" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_m0 (by dsimp [mallocNonOomSpec]; decide) hok_m fun rb_m1 hcs_m1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x264 + 4#64 = 0x268#64 from rfl]
  have hf_m1 : ReallocFrame rb0 rb_m1 := ReallocFrame.of_call hf_m0 hcs_m1
  dsimp only [mallocNonOomSpec]; rw [hx0_m0, hsp_eq_m0]
  apply Reaches.assert_pure
    (φ := rb_m1.x0 ≠ 0#64 ∧ rb_m1.x0.toNat % 16 = 0 ∧
      rb_m1.x0.toNat + bs.length ≤ USER_VA_LIMIT ∧ rb_m1.x0.toNat + bs.length ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hnp_nz, _hnp_al, _hnp_va, hnp_64⟩
  let newPtr := rb_m1.x0
  have hx19_m1 : rb_m1.x19 = ptr := by rw [hcs_m1.x19_eq, hrb_m0]
  have hx21_m1 : rb_m1.x21 = BitVec.ofNat 64 bs.length := by rw [hcs_m1.x21_eq, hrb_m0]
  have hx23_m1 : rb_m1.x23 = ptr + BitVec.ofNat 64 oldReq := by rw [hcs_m1.x23_eq, hrb_m0]
  sym_steps 2; sym_branch hcbz
  · exfalso; exact hnp_nz (by simpa using hcbz)
  have hsub_old : (ptr + BitVec.ofNat 64 oldReq) - ptr = BitVec.ofNat 64 oldReq := by bv_omega
  have hcsel_ls :
      (if decide (BitVec.ofNat 64 oldReq ≤ BitVec.ofNat 64 bs.length) = true
       then BitVec.ofNat 64 oldReq else BitVec.ofNat 64 bs.length) = BitVec.ofNat 64 bs.length := by
    have hnle : ¬(BitVec.ofNat 64 oldReq ≤ BitVec.ofNat 64 bs.length) := by
      rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]
      omega
    rw [decide_eq_false hnle]; rfl
  sym_steps 4; rw [hx19_m1, hx21_m1, hx23_m1, hsub_old, hcsel_ls]
  refine reaches_bind_regs_realloc fun rb_cp0 hrb_cp0 => ?_
  have hf_cp0 : ReallocFrame rb0 rb_cp0 :=
    ReallocFrame.of_simd_eq hf_m1 (by rw [hrb_cp0]; exact hf_m1.sp_eq)
      (by rw [hrb_cp0]; exact hf_m1.x27_eq) (by rw [hrb_cp0]; exact hf_m1.x28_eq) (by rw [hrb_cp0])
  have hsp_cp0 : rb_cp0.sp.toNat % 16 = 0 := by rw [hf_cp0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_cp0 : rb_cp0.sp = sp' := hf_cp0.sp_eq
  have hx0_cp0 : rb_cp0.x0 = newPtr := by rw [hrb_cp0]
  have hx1_cp0 : rb_cp0.x1 = ptr := by rw [hrb_cp0]
  have hx2_cp0 : rb_cp0.x2.toNat = bs.length := by
    rw [hrb_cp0]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
  have hok_cp : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x280 (.sym "memcpy" false)) ctx
      (memcpyVecPrefixSpec bs bs.length) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_memcpy, LinkPlacement.targetBase]
    exact AbiCallOk.mono_ctx hdeps_ctx (memcpyVecPrefix_ok_at deps bs bs.length)
  dsimp only [newPtr] at hx0_cp0 ⊢; rw [← hsp_eq_cp0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_cp0 ∗ StackBelow rb_cp0.sp 4880 ∗ (memcpyVecPrefixSpec bs bs.length).pre rb_cp0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ rb_m1.x0 bs.length ∗ MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt vg P γ pl (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
          (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length)))
  · dsimp only [memcpyVecPrefixSpec]
    rw [hx0_cp0, hx1_cp0, hx2_cp0, hsp_eq_cp0, Nat.sub_self, ptsToUninit_zero]
    have hp_cp : bs.length ≤ bs.length ∧ bs.length = bs.length ∧
        rb_m1.x0.toNat + bs.length ≤ 2 ^ 64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64 :=
      ⟨Nat.le_refl _, rfl, hnp_64, by omega⟩
    sep_frame
  refine step_atom_call26_frameX30 (memcpyVecPrefixSpec_frameX30 bs bs.length)
    hcode (r := ⟨0x280, .call26, .sym "memcpy" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_cp0 (by dsimp [memcpyVecPrefixSpec]; decide) hok_cp fun rb_cp1 hcs_cp1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x280 + 4#64 = 0x284#64 from rfl]
  have hf_cp1 : ReallocFrame rb0 rb_cp1 := ReallocFrame.of_call hf_cp0 hcs_cp1
  dsimp only [memcpyVecPrefixSpec]; rw [hx0_cp0, hx1_cp0, hsp_eq_cp0, Nat.sub_self, ptsToUninit_zero]
  have hdemote_old :
      (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ⊢
      |==> ptsToUninit ptr oldReq := by
    refine Entails.trans (bupd_left_loc (ptsTo_uninit_of_full ptr bs)) (bupd_mono ?_)
    rw [← ptsToUninit_add (by omega : bs.length + (oldReq - bs.length) ≤ 2 ^ 64),
      show bs.length + (oldReq - bs.length) = oldReq by omega]
    exact Entails.rfl
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb_cp1 ∗ StackBelow sp' 4880 ∗
      ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
      ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
      ptsTo rb_m1.x0 .full bs ∗ MallocngBlock γ rb_m1.x0 bs.length ∗
      ptsToUninit ptr oldReq ∗ MallocngBlock γ ptr oldReq ∗
      MallocngHeapPAt vg P γ pl (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length)) ?_ ?_
  · exact transR_loc
      (Entails.trans (bupd_left_loc hdemote_old) (bupd_mono (by sep_frame; exact Entails.rfl)))
      (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame))
  have hx19_cp1 : rb_cp1.x19 = ptr := by rw [hcs_cp1.x19_eq, hrb_cp0]
  have hx20_cp1 : rb_cp1.x20 = rb_m1.x0 := by rw [hcs_cp1.x20_eq, hrb_cp0]
  sym_step; rw [hx19_cp1]
  refine reaches_bind_regs_realloc fun rb_fr0 hrb_fr0 => ?_
  have hf_fr0 : ReallocFrame rb0 rb_fr0 :=
    ReallocFrame.of_simd_eq hf_cp1 (by rw [hrb_fr0]; exact hf_cp1.sp_eq)
      (by rw [hrb_fr0]; exact hf_cp1.x27_eq) (by rw [hrb_fr0]; exact hf_cp1.x28_eq) (by rw [hrb_fr0])
  have hsp_fr0 : rb_fr0.sp.toNat % 16 = 0 := by rw [hf_fr0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_fr0 : rb_fr0.sp = sp' := hf_fr0.sp_eq
  have hx0_fr0 : rb_fr0.x0 = ptr := by rw [hrb_fr0]
  have hok_fr : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x288 (.sym "__libc_free" false)) ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length) 1680) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_lf, LinkPlacement.targetBase]; exact h_free
  rw [← hsp_eq_fr0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_fr0 ∗ StackBelow rb_fr0.sp 4880 ∗
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
        (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length) 1680).pre rb_fr0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo rb_m1.x0 .full bs ∗ MallocngBlock γ rb_m1.x0 bs.length))
  · dsimp only [freeBlockBudgetSpec]; rw [hx0_fr0, hsp_eq_fr0]
    have hp_fr : ptr = ptr ∧ ptr ≠ 0#64 := ⟨rfl, hptr_nz⟩; sep_frame
  refine step_atom_call26_frameX30
    (freeBlockBudgetSpec_frameX30 (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
      (physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length)
      (slotsAvail - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost bs.length) 1680)
    hcode (r := ⟨0x288, .call26, .sym "__libc_free" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_fr0 (by dsimp [freeBlockBudgetSpec]; decide) hok_fr fun rb_fr1 hcs_fr1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x288 + 4#64 = 0x28c#64 from rfl]
  have hf_fr1 : ReallocFrame rb0 rb_fr1 := ReallocFrame.of_call hf_fr0 hcs_fr1
  have hx20_fr1 : rb_fr1.x20 = rb_m1.x0 := by rw [hcs_fr1.x20_eq, hrb_fr0, hx20_cp1]
  apply Reaches.mono_pre ?_
    (step_realloc_shrink_epilogue_28c_at
      (paOut := physAvail - VerifiedLibraries.Mallocng.Pure.mallocPhysCost bs.length +
        VerifiedLibraries.Mallocng.Pure.freePhysRefund oldReq)
      hcode hsp0 hsp_bound hf_fr1 hx20_fr1 hnp_nz hnp_64 (by omega) hfb_slots)
  dsimp only [freeBlockBudgetSpec, sp']; rw [hsp_eq_fr0]
  unfold reallocStackFullSep; sep_frame

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1
