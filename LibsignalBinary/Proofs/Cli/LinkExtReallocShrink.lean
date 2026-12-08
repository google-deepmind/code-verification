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
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.SmallDeserPool0

/-!
# Top-Level Shrinking `realloc` & `RdlReallocShrinkOk` (`Cli.LinkExtReallocShrink`)

Self-contained (`0` `sorry`) shrinking `realloc` proof for `libc_reallocAtom` (`SYS_mremap`
shrink leaf, shared epilogues `+0x28c`/`+0x294`, out-of-place `malloc+memcpy+free` fallback
`+0x260`, slotted in-place IB-slack update `+0x2cc`, `MMAP_SC` same-page & `mremap` `+0x324..+0x3e0`,
`_rdl_realloc`, and `___rust_realloc`) discharging `RdlReallocShrinkOk` on `mkMallocngIfaceGib2`
and `cliMkMallocngGib2` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow stackBelow_split_bottom GName VaGranularity
  CodeAtomLoaded RODataAtomLoaded codeAt codeAtomLoaded_word_noReloc
  conditionHolds_HI_subPState step_atom_pure_noReloc step_atom_call26_frameX30
  step_atom_tail_jump26_conseq svc0InstrWord pers_dup
  vmaTokenAt vaSlotsAt vaSlotsAt_add anonRange physMem physMem_add brkOwn protNoneRange
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add ptsToUninit_zero ghostNatMapAuth ghostNatMapFrag ghostNatMap_update
  bupd_mono bupd_frame_r bupd_sepConj sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right sepOr_intro_left sepOr_intro_right
  sepOr_sepConj_left sepOr_sepConj_right sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left assert_pure_left)
open AtomSep.ObjLink (CodeAtom LinkPlacement relocSiteAt)
open CryptoVerification.SignalSession (Inputs Outcome)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslAllocVmaDepsIfaceAt MuslAllocDepsCtx
  LibcPostInitCtx libcPostInitCtx_need_locks_zero
  mremapAtom syscall_retAtom errno_locationAtom
  syscallRetSpec syscallRetSpec_frameX16 syscallRetSpec_frameX30 syscallErrThreshold
  syscall_ret_sym_full_ok)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface MallocngDepsIfaceAt
  HeapStatePred MallocngHeapPAt Gib2IfacePred MallocngBlock MallocngCodeRodataCtx MallocngLibcAuxvCtx
  mkMallocngIfaceGib2 ReallocFrame reallocStackFullSep
  reallocAtom libc_reallocAtom libc_freeAtom nontrivial_freeAtom
  malloc_contextAtom malloc_lockAtom malloc_replacedAtom malloc_size_classesAtom debruijn32_5048Atom
  mallocNonOomSpec mallocNonOomSpec_frameX30 freeBlockBudgetSpec freeBlockBudgetSpec_frameX30
  memcpyVecPrefixSpec memcpyVecPrefixSpec_frameX30 memcpyVecPrefix_ok_at
  reassemble_heap_and_block_p_at reaches_bind_regs_realloc sp_sub80_aligned16
  libc_free_block_pq_sym_ok_at inv_groups_wf inv_metaAreas_wf
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotOuterPrefixSep activeSlotSuffixSep
  activeSlotSuffixSep_to_uninit activeSlotPrefixSep_expose_ibHdr
  groupMetaOnlySep groupHdrOnlySep slotSep groupTailSepAt groupSepAt groupSepAt_eq_parts
  groupSepAt_replace_slot mallocCtxSep_set_group sepList sepList_cons sepList_nil sepList_set
  maxHeapPhysInit maxHeapPhysInit_le_gib64
  bupd_left_mr bupd_both_mr mmapPrefixAt relocatable_mmapPrefixAt
  mmapOldSuffixAt relocatable_mmapOldSuffixAt
  evalPureInstr?_ccmp_realloc ccmp_realloc_not_ls mmapSame_collapse_uninit
  realloc_packMetaFlags_and_hi52 realloc_packMetaFlags_lo16_and_fc0
  realloc_and_page_mask add_sub_cancel_left64 truncate32_and bfi_packMetaFlags_pages
  ibHeaderBytes_split_b3 ibHdrByte_zero_tr8 ibHdrByte_and1f_w32 ibHdrByte_le4_tr8
  ibHdrByte_ge5_tr8 neg32_sxtw_add neg32_sxtw_mremap ibHeaderBytes0_split ibHdrByte0_and1f_w32
  ubfiz32_mremap_le4 mremapJoinG12At mremapJoinH10At mremapCommitRestAt
  sub5_add1_eq_sub4 sub_add1_add_sub6_eq_sub5
  step_realloc_entry_to_158_p_at step_realloc_slack_158_to_1cc_at
  step_realloc_sizeToClass_1d0_to_25c)
open VerifiedLibraries.Mallocng.Pure (MallocngState MallocngStateInv GroupDesc GroupWf BlockInfo
  encodeBlockInfo MAX_MALLOC_REQ MMAP_SC MMAP_THRESHOLD PURE_MMAP_MIN_ADDR PURE_USER_VA_LIMIT
  MAX_HEAP_PHYS_INIT META_AREA_NSLOTS
  mallocPhysCost mallocSlotsCost freePhysRefund reallocPhysCost reallocSlotsCost
  realloc_fallback_budget_bounds realloc_mremap_budget_bounds reallocSlotFacts_of_userAlloc
  inPlaceResizeState inPlaceResize_inv mremapResizeGroup mremapResizeState mremapResize_inv
  mmapAllocPageBytes mmapAllocPageBytes_mod_page mmapAllocPageBytes_ge mmapAllocPageBytes_slack_lt_page
  groupStride_mmap packMetaFlags ibHeaderBytes ibHdrByte ibHdrTag5 eraseAt)
open VerifiedLibraries.RustStd (rdlReallocSym rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom
  rdlReallocCtx rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  rdlReallocShrinkBudgetSpec RdlReallocShrinkOk
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement cliMuslAllocDepsGib2_ctx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.SmallDeserPool0 (gib2IfacePred_slot_bound gib2IfacePred_free)

attribute [local simp] syscallRetSpec_frameX16 syscallRetSpec_frameX30

/-! ## 1. Shared Local Helpers & `SYS_mremap` Shrinking VMA Leaf -/

private theorem transR {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R := Entails.trans h1 h2

private theorem pullR {A B P R1 R2 : SepProp} (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

private theorem stepPullTop {A B P R1 R2 : SepProp} (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ A ∗ B ∗ R2 :=
  Entails.trans h1 (sepConj_mono_right A h2)

private theorem bupd_left_loc {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h Entails.rfl) (bupd_frame_r Q R)

private theorem sub_tr32_eq {m n : Nat} (hm : m < 2 ^ 31) (hmn : n ≤ m) :
    BitVec.truncate 32 (BitVec.ofNat 64 m) - BitVec.truncate 32 (BitVec.ofNat 64 n) =
      BitVec.ofNat 32 (m - n) := by
  have ht : ∀ k, k < 2 ^ 31 → BitVec.truncate 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [show m = n + (m - n) by omega, ht _ (by omega), ht _ (by omega), BitVec.ofNat_add]; bv_omega

private theorem sub_tr32_zext64 {m n : Nat} (hm : m < 2 ^ 31) (hmn : n ≤ m) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 m) - BitVec.truncate 32 (BitVec.ofNat 64 n)) =
      BitVec.ofNat 64 (m - n) := by
  apply BitVec.eq_of_toNat_eq
  rw [sub_tr32_eq hm hmn, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

private theorem split5_join (e : BitVec 64) (v : BitVec 32) :
    (ptsTo (e - 5#64) .full [0#8] ∗ ptsTo (e - 4#64) .full (leBytes32 v)) =
    ptsTo (e - 5#64) .full ([0#8] ++ leBytes32 v) := by
  have hsub4 : e - 4#64 = (e - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
    dsimp only [List.length]; exact (sub5_add1_eq_sub4 e).symm
  rw [hsub4]; exact (ptsTo_append (by simp)).symm

private theorem page_align_4115 (a b : Nat) :
    (a + 4115 + 16 * b) / 4096 * 4096 = mmapAllocPageBytes a (16 * b) := by
  unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

private theorem pageAlignUp_mul_4096 (k : Nat) : Arm64.pageAlignUp (k * 4096) = k * 4096 := by
  unfold Arm64.pageAlignUp PAGE_SIZE; omega

private theorem nat_le_sum_of_mem {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [List.sum_cons]
    · have := ih hm; simp [List.sum_cons]; omega

private theorem take_append_of_le {α : Type} {xs ys : List α} {n : Nat} (hle : xs.length ≤ n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at hle
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at hle ⊢
      rw [ih (by omega), Nat.succ_sub_succ]

private theorem length_take_of_le {α : Type} {xs : List α} {n : Nat} (hle : n ≤ xs.length) :
    (xs.take n).length = n := by rw [List.length_take]; omega

/-- Shrinking `mremap(oldAddr, oldLen, newLen, MREMAP_MAYMOVE = 1)` (`stackNeed := 144`) over
`vmaTokenAt vg`. -/
@[expose] def mremapShrinkVmaSpecAt (vg : VaGranularity) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
      newPg ≤ oldPg ∧ newPg ≤ vg.slotBytes ∧ rb.x0.toNat + oldPg ≤ USER_VA_LIMIT ∧
      bs.length ≤ oldPg ∧ rb.x3.truncate 32 = 1#32⌝ ∗
    ptsTo rb.x0 .full bs ∗
    ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
    anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2 ∗ ErrnoOwn
  post := fun rb rb' =>
    let oldPg := Arm64.pageAlignUp rb.x1.toNat
    let newPg := Arm64.pageAlignUp rb.x2.toNat
    ErrnoOwn ∗
    ((⌜rb'.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb'.x0.toNat ∧
        rb'.x0.toNat % PAGE_SIZE = 0 ∧ rb'.x0.toNat + newPg ≤ USER_VA_LIMIT⌝ ∗
      ptsTo rb'.x0 .full (bs.take newPg) ∗
      ptsToUninit (rb'.x0 + BitVec.ofNat 64 (bs.take newPg).length)
        (newPg - (bs.take newPg).length) ∗
      anonRange rb'.x0 newPg ∗ vmaTokenAt vg rb'.x0 newPg ∗
      physMem (oldPg - newPg) ∗ vaSlotsAt vg 2) ∨ₛ
     (⌜rb'.x0 = -1#64⌝ ∗
      ptsTo rb.x0 .full bs ∗
      ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldPg - bs.length) ∗
      anonRange rb.x0 oldPg ∗ vmaTokenAt vg rb.x0 oldPg ∗ vaSlotsAt vg 2))

private #derive_abi_frames mremapShrinkVmaSpecAt

set_option maxRecDepth 8000 in
private theorem mremap_shrink_vma_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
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
  have hret := AbiCallOk.mono_ctx (sepConj_elim_right (CodeAtomLoaded mremapAtom pl) _)
    (syscall_ret_sym_full_ok (onExit := onExit) (pl := pl) hsym_ret hsym_errno hven_errno)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [mremapShrinkVmaSpecAt]
  sym_open_inv as ⟨hpg, hold_pos, hnew_pos, hshrink, hnew_slot, hold_lim, hbs_le, hflags32⟩
  let oldPg := Arm64.pageAlignUp rb.x1.toNat
  let newPg := Arm64.pageAlignUp rb.x2.toNat
  sym_stack_alloc 112; sym_steps 4; rw [hflags32]; sym_steps 3
  sym_branch hcond
  · exfalso; simp only [decide_eq_true_eq] at hcond
    have hvg : vg.slotBytes ≤ 2 ^ 36 := by cases vg <;> decide
    have hx_le : rb.x2.toNat ≤ Arm64.pageAlignUp rb.x2.toNat := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
    have hlt := BitVec.lt_def.mp hcond; change 0x7ffffffffffffffe < rb.x2.toNat at hlt; omega
  sym_steps; sym_bind_regs rSvc
  have hw0 := codeAtomLoaded_word_noReloc (atom := mremapAtom) (pl := pl)
    (off := 0x30) (by decide) (by decide) (by decide) (by decide)
  have hsvc_code : CodeAtomLoaded mremapAtom pl ⊢
      codeAt (pl.atomAddr mremapAtom.id + BitVec.ofNat 64 0x30) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← (by decide : Arm64.word32OfBytesLE mremapAtom.bytes 0x30 = svc0InstrWord)]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw0 (sepConj_elim_left _ _)))
    fun halign => ?_
  have hstep := AtomSep.Reaches.step_sys_mremap_maymove_shrink_vma_at (onExit := onExit) (bs := bs) vg halign
    (show rSvc.x8 = SYS_MREMAP from rfl) (by dsimp only [rSvc]; decide)
    hpg hold_pos hnew_pos hshrink hnew_slot hold_lim hbs_le
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.step_code_in_ctx hsvc_code hstep ?_)
  refine Reaches.or_in_ctx ?_ ?_
  · refine Reaches.exists_in_ctx fun newBase => Reaches.pure_in_ctx fun ⟨hmin, hnew_pg, hnew_lim⟩ => ?_
    dsimp only [rSvc]; rw [BitVec.add_assoc]
    have ⟨hlt_err0, _, hne_neg1⟩ := VerifiedLibraries.MuslRust.Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hnew_lim)
    have hlt_err : newBase < syscallErrThreshold := hlt_err0
    have hne_m1 : newBase ≠ -1#64 := fun hx => hne_neg1 (by subst hx; decide)
    refine Reaches.mono_pre (by sep_perm) ?_
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if newBase < syscallErrThreshold then newBase else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hlt_err, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right ErrnoOwn (sepOr_intro_left _ _)))))) ?_
    sym_ret
  · refine Reaches.exists_in_ctx fun errRet => Reaches.pure_in_ctx fun herr => ?_
    dsimp only [rSvc]; rw [BitVec.add_assoc]
    have hnot_lt : ¬ (errRet < syscallErrThreshold) := by rcases herr with rfl | rfl <;> decide
    refine Reaches.mono_pre (by sep_perm) ?_
    sym_call hret
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = if errRet < syscallErrThreshold then errRet else -1#64) (by sep_frame)
    intro hx0_ret; simp only [hnot_lt, ↓reduceIte] at hx0_ret; rw [hx0_ret]
    sym_steps; sym_stack_free
    refine Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right ErrnoOwn (sepOr_intro_right _ _)))))) ?_
    sym_ret

/-! ## 2. `reallocShrinkSpec`, Shared Epilogues (`+0x28c` / `+0x294`), & Open-Heap State -/

/-- AAPCS64 contract for shrinking `realloc(oldPtr, bs.length)` (`0 < bs.length < oldReq`). -/
@[expose] def reallocShrinkSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      oldPtr ≠ 0#64 ∧ 0 < bs.length ∧ bs.length < oldReq ∧
      bs.length ≤ MAX_MALLOC_REQ ∧ reallocPhysCost bs.length ≤ physAvail ∧
      reallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := (rdlReallocShrinkBudgetSpec heap block oldPtr bs oldReq physAvail slotsAvail stackNeed).post

private #derive_abi_frames reallocShrinkSpec

private def reallocShrinkRetPostAt (vg : VaGranularity) (P : HeapStatePred)
    (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs) (oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4960 ∗
    (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) oldPtr bs oldReq
      physAvail slotsAvail 4960).post rb0 rb'

private def reallocOpenState (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (rb0 : MachineRegs) (st : MallocngState) (gPos idx allocId oldReq off : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (info : BlockInfo) (retiredIds : List Nat)
    (physAvail slotsAvail physExtra slotsExtra : Nat) (hgPos : gPos < st.groups.length) : SepProp :=
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  reallocStackFullSep rb0 (rb0.sp - 0x50#64) ∗ ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsTo (ptr - 4#64) .full (ibHeaderBytes idx remSlack offset16) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗
    groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)

section ReallocShrinkImpl

variable {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
  {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}

private theorem step_realloc_shrink_epilogue_294_at
    {rb0 rb : MachineRegs} {oldPtr newPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail paOut saOut : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hptr_nz : newPtr ≠ 0#64) (hptr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa : physAvail - reallocPhysCost bs.length ≤ paOut)
    (hsa : slotsAvail - reallocSlotsCost bs.length ≤ saOut) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x294#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 (rb0.sp - 0x50#64) ∗
        ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl paOut saOut)
      (reallocShrinkRetPostAt vg P γ pl rb0 oldPtr bs oldReq physAvail slotsAvail) := by
  let sp' := rb0.sp - 0x50#64
  have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_back : sp' + 80#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrb : rb = { rb with sp := sp', x20 := newPtr } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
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
  refine Reaches.mono_pre (by unfold reallocStackFullSep; dsimp only [tailRes, sp']; sep_perm)
    (Reaches.mono_post (fun retPc => ?_) hstep)
  dsimp only [reallocShrinkRetPostAt, reallocShrinkSpec, rdlReallocShrinkBudgetSpec, tailRes]
  refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
  refine Entails.trans (assert_pure_left (φ := rb'.x0 = newPtr) (by sep_frame))
    (pure_sepConj_elim_left fun hx0' => ?_)
  rw [hx0']
  refine sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ paOut)
  refine Entails.trans ?_ (sepExists_intro _ saOut)
  have hpure : newPtr ≠ 0#64 ∧ newPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physAvail - reallocPhysCost bs.length ≤ paOut ∧ slotsAvail - reallocSlotsCost bs.length ≤ saOut :=
    ⟨hptr_nz, hptr_64, hpa, hsa⟩
  sep_frame

private theorem step_realloc_shrink_epilogue_28c_at
    {rb0 rb : MachineRegs} {oldPtr newPtr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq physAvail slotsAvail paOut saOut : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hf : ReallocFrame rb0 rb) (hx20 : rb.x20 = newPtr)
    (hptr_nz : newPtr ≠ 0#64) (hptr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa : physAvail - reallocPhysCost bs.length ≤ paOut)
    (hsa : slotsAvail - reallocSlotsCost bs.length ≤ saOut) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 (rb0.sp - 0x50#64) ∗
        ptsTo newPtr .full bs ∗ MallocngBlock γ newPtr bs.length ∗
        MallocngHeapPAt vg P γ pl paOut saOut)
      (reallocShrinkRetPostAt vg P γ pl rb0 oldPtr bs oldReq physAvail slotsAvail) := by
  let sp' := rb0.sp - 0x50#64
  have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have _hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]; rfl
    omega
  have hregs : regsOwn rb = regsOwn { rb with sp := sp', x20 := newPtr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx20]
  unfold reallocStackFullSep; rw [hregs]; sym_steps 2
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : ReallocFrame rb0 rb1 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb1]) (by rw [hrb1]; exact hf.x27_eq)
      (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
  refine Reaches.mono_pre (by unfold reallocStackFullSep; sep_frame)
    (step_realloc_shrink_epilogue_294_at hcode hsp0 hsp_bound hf1 (by rw [hrb1])
      (by rw [hrb1]; simp [AtomSep.Pure.readSlice, List.take_of_length_le])
      (by rw [hrb1]; simp [AtomSep.Pure.readSlice, List.take_of_length_le])
      (by rw [hrb1]; simp [AtomSep.Pure.readSlice, List.take_of_length_le])
      (by rw [hrb1]; simp [AtomSep.Pure.readSlice, List.take_of_length_le]) hptr_nz hptr_64 hpa hsa)

set_option maxRecDepth 8000 in
private theorem step_realloc_shrink_fallback_260_at
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {st : MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl) (hdeps_ctx : ctx ⊢ deps.Ctx)
    (h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) physAvail slotsAvail 4880))
    (h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP : P st physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0) (hptr_64 : ptr.toNat + oldReq ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = oldReq)
    (hnew_pos : 1 ≤ bs.length) (hnew_max : bs.length ≤ MAX_MALLOC_REQ) (hlt_shrink : bs.length < oldReq)
    (hphys_avail : reallocPhysCost bs.length ≤ physAvail) (hslots_avail : reallocSlotsCost bs.length ≤ slotsAvail)
    (hf : ReallocFrame rb0 rb) (hx19 : rb.x19 = ptr)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
      (ctx ∗ regsOwn rb ∗
        reallocOpenState vg γ pl rb0 st gPos idx allocId oldReq off ptr bs info
          retiredIds physAvail slotsAvail physExtra slotsExtra hgPos)
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  let sp' := rb0.sp - 0x50#64
  dsimp only [reallocOpenState]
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
  have hmax_lt64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  have hptr_pos : 0 < ptr.toNat := Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  have hold_lt64 : oldReq < 2 ^ 64 := by omega
  have ⟨hm_phys, hm_slots, hfb_phys, hfb_slots⟩ :=
    realloc_fallback_budget_bounds (oldReq := oldReq) hphys_avail hslots_avail
  have hregs0 : regsOwn rb =
      regsOwn { rb with x19 := ptr, x21 := BitVec.ofNat 64 bs.length, x23 := ptr + BitVec.ofNat 64 oldReq } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx21, hx23]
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
    have hp_m : 1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧
        mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail :=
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
      rw [BitVec.le_def]; simp [BitVec.toNat_ofNat]; omega
    rw [decide_eq_false hnle]; rfl
  sym_steps 4; rw [hx19_m1, hx21_m1, hx23_m1, hsub_old, hcsel_ls]
  refine reaches_bind_regs_realloc fun rb_cp0 hrb_cp0 => ?_
  have hf_cp0 : ReallocFrame rb0 rb_cp0 :=
    ReallocFrame.of_simd_eq hf_m1 (by rw [hrb_cp0]; exact hf_m1.sp_eq)
      (by rw [hrb_cp0]; exact hf_m1.x27_eq) (by rw [hrb_cp0]; exact hf_m1.x28_eq) (by rw [hrb_cp0])
  have hsp_cp0 : rb_cp0.sp.toNat % 16 = 0 := by rw [hf_cp0.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
  have hsp_eq_cp0 : rb_cp0.sp = sp' := hf_cp0.sp_eq
  have hx0_cp0 : rb_cp0.x0 = rb_m1.x0 := by rw [hrb_cp0]
  have hx1_cp0 : rb_cp0.x1 = ptr := by rw [hrb_cp0]
  have hx2_cp0 : rb_cp0.x2.toNat = bs.length := by
    rw [hrb_cp0]; dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64)]
  have hok_cp : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x280 (.sym "memcpy" false)) ctx
      (memcpyVecPrefixSpec bs bs.length) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_memcpy, LinkPlacement.targetBase]
    exact AbiCallOk.mono_ctx hdeps_ctx (memcpyVecPrefix_ok_at deps bs bs.length)
  rw [← hsp_eq_cp0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_cp0 ∗ StackBelow rb_cp0.sp 4880 ∗ (memcpyVecPrefixSpec bs bs.length).pre rb_cp0 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ rb_m1.x0 bs.length ∗ MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
          (slotsAvail - mallocSlotsCost bs.length)))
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
      MallocngHeapPAt vg P γ pl (physAvail - mallocPhysCost bs.length)
        (slotsAvail - mallocSlotsCost bs.length)) ?_ ?_
  · exact transR (Entails.trans (bupd_left_loc hdemote_old) (bupd_mono (by sep_frame; exact Entails.rfl)))
      (pullR (by sep_frame; exact Entails.rfl) (by sep_frame))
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
        (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680) := by
    simp [LinkPlacement.callTarget, hpl.ven_lr_lf, LinkPlacement.targetBase]; exact h_free
  rw [← hsp_eq_fr0]
  apply Reaches.mono_pre (P' :=
    ctx ∗ regsOwn rb_fr0 ∗ StackBelow rb_fr0.sp 4880 ∗
      (freeBlockBudgetSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr oldReq
        (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680).pre rb_fr0 ∗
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
      (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length) 1680)
    hcode (r := ⟨0x288, .call26, .sym "__libc_free" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
    hsp_fr0 (by dsimp [freeBlockBudgetSpec]; decide) hok_fr fun rb_fr1 hcs_fr1 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x288 + 4#64 = 0x28c#64 from rfl]
  have hf_fr1 : ReallocFrame rb0 rb_fr1 := ReallocFrame.of_call hf_fr0 hcs_fr1
  have hx20_fr1 : rb_fr1.x20 = rb_m1.x0 := by rw [hcs_fr1.x20_eq, hrb_fr0, hx20_cp1]
  refine Reaches.mono_pre (by dsimp only [freeBlockBudgetSpec, sp']; rw [hsp_eq_fr0]; unfold reallocStackFullSep; sep_frame)
    (step_realloc_shrink_epilogue_28c_at
      (paOut := physAvail - mallocPhysCost bs.length + freePhysRefund oldReq)
      hcode hsp0 hsp_bound hf_fr1 hx20_fr1 hnp_nz hnp_64 (by omega) hfb_slots)

/-! ## 3. Slotted In-Place Shrink (`+0x2cc .. +0x320 -> +0x294`) -/

private theorem step_realloc_shrink_inplace_2cc_at
    {rb0 rb : MachineRegs} {st : MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (inPlaceResizeState st gPos idx allocId bs.length off) physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlt_shrink : bs.length < oldReq)
    (_hfit_max : bs.length ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : bs.length ≤ 131051)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗
        reallocOpenState vg γ pl rb0 st gPos idx allocId oldReq off ptr bs info
          retiredIds physAvail slotsAvail physExtra slotsExtra hgPos)
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  dsimp only [reallocOpenState]
  let sp' := rb0.sp - 0x50#64
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  let newReq := bs.length
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let maxReq := (g.stride - 4) - 16 * off
  let newRemSlack := maxReq - newReq
  have hfit_old := hsf.fit_stride
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + newReq) := by dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 newReq
  have hva_lim_eq : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_mod4 : g.groupAddr.toNat % 4 = 0 := by have := hgw.2.2.2.2.1; omega
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have := hgw.2.2.2.2.1; have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right _ (by have := hsf.idx_le_act; have := hsf.act_le_last; omega)
  have hsucc_mul : (idx + 1) * g.stride = idx * g.stride + g.stride := by rw [Nat.add_mul, Nat.one_mul]
  have hva_lim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    rw [hslotEnd_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    change ptr = st.groups[gPos].groupAddr + BitVec.ofNat 64 (16 + idx * st.groups[gPos].stride + 16 * off)
    rw [hptr]; dsimp only [GroupDesc.slotAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld]; rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew]; rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    rw [← hadd, BitVec.add_sub_cancel]
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd (by dsimp only [remSlack]; omega) hpEndOld_add
  have huninit_merge : (ptsToUninit pEndNew (oldReq - newReq) ∗ ptsToUninit pEndOld remSlack) =
      ptsToUninit pEndNew newRemSlack := by
    have ha1 : pEndNew + BitVec.ofNat 64 (oldReq - newReq) = pEndOld := by
      dsimp only [pEndNew, pEndOld]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show newReq + (oldReq - newReq) = oldReq by omega]
    rw [← ha1, ← ptsToUninit_add (by dsimp only [remSlack]; omega),
      show (oldReq - newReq) + remSlack = newRemSlack by dsimp only [remSlack, newRemSlack, maxReq]; omega]
  let st' := inPlaceResizeState st gPos idx allocId newReq off
  let newInfo : BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off), reqSize := newReq,
    groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by dsimp only [g] at *; omega)
  have hghost_upd : (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ⊢
      |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) _ _
  let InvTail : SepProp :=
    reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  let RestInv : SepProp :=
    ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗ InvTail
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗
      ptsToUninit pEndNew newRemSlack ∗ RestInv) ?_ ?_
  · rw [ibHeaderBytes_split_b3]
    have hboth := Entails.trans (sepConj_mono hghost_upd hrem_collapse) (bupd_sepConj _ _)
    let FrameBupd : SepProp :=
      ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗
      ptsToUninit pEndNew (oldReq - newReq) ∗ InvTail
    refine Entails.trans (show _ ⊢
      (((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack) ∗ FrameBupd) by
      dsimp only [FrameBupd, InvTail, pEndNew, newReq]; sep_frame) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left FrameBupd hboth) (bupd_frame_r _ FrameBupd)) (bupd_mono ?_)
    dsimp only [FrameBupd, RestInv]
    refine Entails.trans (show _ ⊢
      (ptsToUninit pEndNew (oldReq - newReq) ∗ ptsToUninit pEndOld remSlack) ∗
      (ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗
        ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗ InvTail) by
      sep_frame) ?_
    rw [huninit_merge]; sep_frame
  · have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
      have := Nat.succ_mul idx g.stride
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hptr_64 : ptr.toNat + newReq ≤ 2 ^ 64 := by have := Nat.succ_mul idx g.stride; omega
    have hjoin_2fc : ∀ rb2 : MachineRegs, ReallocFrame rb0 rb2 →
        BitVec.truncate 8 rb2.x4 = ibHdrByte idx newRemSlack → rb2.x19 = ptr →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
          (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx remSlack) ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv)
          (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
      intro rb2 hf2 hw4 hx19_2
      have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
      have _hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
        have := rb0.sp.isLt
        have : sp'.toNat = rb0.sp.toNat - 80 := by
          dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
        omega
      dsimp only [RestInv, InvTail]; unfold reallocStackFullSep
      have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x19 := ptr } := by
        congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hf2.sp_eq, hx19_2]
      rw [hregs2]; sym_steps 5; rw [hw4]
      refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
      have hf3 : ReallocFrame rb0 rb3 :=
        ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
          (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
      let g' : GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
      have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
        simp [st', inPlaceResizeState, hgPos, g, g']
      have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + newReq) = pEndNew := by
        dsimp only [pEndNew, g] at hptr ⊢; rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hslot'_eq :
          (ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗ activeSlotSuffixSep pEndNew slotEnd newRemSlack) =
          slotSep g (.userAlloc allocId newReq off, idx) := by
        have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
        have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
        dsimp only at hexp; rw [← (show ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) from hptr)] at hexp
        unfold slotSep; dsimp only [offset16, slotEnd] at hib ⊢
        rw [hpEnd_eq, ← hnewRem_eq, hexp, hib]; sep_perm
      have hgroups_eq :
          (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (eraseAt st.groups gPos)) = sepList (groupSepAt vg) st'.groups := by
        rw [hst'_eq]; dsimp only
        have hrep := groupSepAt_replace_slot (vg := vg) g idx hidx (.userAlloc allocId newReq off)
        change _ = sepList (groupSepAt vg) (st.groups.set gPos g')
        rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']
        unfold eraseAt at hrep ⊢; rw [← hrep]; sep_perm
      have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
        rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
      refine Reaches.mono_pre ?_
        (step_realloc_shrink_epilogue_294_at (paOut := physAvail) (saOut := slotsAvail)
          hcode hsp0 hsp_bound hf3 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
          hptr_nz hptr_64 (Nat.sub_le _ _) (Nat.sub_le _ _))
      have hblk_intro : ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ⊢ MallocngBlock γ ptr newReq := by
        unfold MallocngBlock
        refine Entails.trans ?_ (sepExists_intro _ allocId)
        refine Entails.trans ?_ (sepExists_intro _ newInfo)
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hptr.symm, rfl⟩ Entails.rfl
      have hheap_intro :
          (ghostNatMapAuth γ st'.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            sepList (groupSepAt vg) st'.groups ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
          MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
        unfold MallocngHeapPAt
        refine Entails.trans ?_ (sepExists_intro _ st')
        refine Entails.trans ?_ (sepExists_intro _ physExtra)
        refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
        refine Entails.trans ?_ (sepExists_intro _ retiredIds)
        have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map GroupDesc.physBytes).sum +
            physAvail + physExtra ≤ maxHeapPhysInit vg := by rw [hma_len', hphys_sum']; exact hcap
        refine pure_sepConj_intro_left ⟨hinv', hcap', hP'⟩ ?_; rw [hst'_eq]; dsimp only; exact Entails.rfl
      unfold reallocStackFullSep; rw [hctx_eq]
      let EpilRest : SepProp :=
        ctx ∗ regsOwn rb3 ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            StackBelow sp' 4880) ∗ ptsTo ptr .full bs
      refine Entails.trans (by dsimp only [ptsToU8, EpilRest]; sep_perm : _ ⊢
        ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ∗
        ((ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗ activeSlotSuffixSep pEndNew slotEnd newRemSlack) ∗
         groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ sepList (slotSep g) (eraseAt g.slots.zipIdx idx) ∗
         groupTailSepAt vg g ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos)) ∗
        (EpilRest ∗ ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) ?_
      rw [hslot'_eq, hgroups_eq]
      refine Entails.trans (sepConj_mono_left _ hblk_intro) ?_
      refine Entails.trans (by sep_frame : _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗ sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt vg) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ∗
        (MallocngBlock γ ptr newReq ∗ EpilRest)) ?_
      refine Entails.trans (sepConj_mono_left _ hheap_intro) ?_; dsimp only [EpilRest, sp', newReq]; sep_frame
    have hdiff_32 : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) - BitVec.truncate 32 (BitVec.ofNat 64 newReq) =
        BitVec.ofNat 32 newRemSlack := sub_tr32_eq hmax_lt (by omega : newReq ≤ maxReq)
    have hsub_w21 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) - BitVec.truncate 32 (BitVec.ofNat 64 newReq)) =
        BitVec.ofNat 64 newRemSlack := sub_tr32_zext64 hmax_lt (by omega : newReq ≤ maxReq)
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x3 := BitVec.ofNat 64 maxReq, x4 := BitVec.ofNat 64 idx,
        x5 := slotEnd, x19 := ptr, x21 := BitVec.ofNat 64 newReq } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx3, hx4, hx5, hx19, hx21]
    rw [hregs0]; sym_step; rw [hsub_w21]
    sym_branch hbeq0
    · have hnr0 : newRemSlack = 0 := by
        have hb : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) = BitVec.truncate 32 (BitVec.ofNat 64 newReq) :=
          beq_iff_eq.mp (by simpa using hbeq0)
        have h0 : BitVec.ofNat 32 newRemSlack = 0#32 := by rw [← hdiff_32, hb, BitVec.sub_self]
        have := congrArg BitVec.toNat h0
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at this
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
          (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
      have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        rw [hnr0]; unfold activeSlotSuffixSep; simp
      rw [hsuf0]; exact hjoin_2fc rb2 hf2 (by rw [hrb2, hnr0]; exact ibHdrByte_zero_tr8 hidx_lt32) (by rw [hrb2])
    · have hnr_pos : 1 ≤ newRemSlack :=
        Classical.byContradiction fun h0 => by
          have heq : maxReq = newReq := by omega
          have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) ==
              BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by simp [heq]
          rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
      have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)]; omega
      have haddr_strb : slotEnd +
          BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
        change slotEnd + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
        rw [htr_nr, neg32_sxtw_add hnr_pos hnewRem_lt, hpEndNew_eq_sub]
      have _hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
        have : pEndNew.toNat = ptr.toNat + newReq := by
          dsimp only [pEndNew]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + newReq < 2 ^ 64)]
        omega
      by_cases hnr4 : newRemSlack ≤ 4
      · have hu_split : ptsToUninit pEndNew newRemSlack =
            (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
          conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
          rw [ptsToUninit_add (by omega)]
        rw [hu_split]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb]
        sym_branch hble4
        · sym_steps 5
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
          have hw4_eq : BitVec.truncate 8 rb2.x4 = ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; exact ibHdrByte_le4_tr8 hidx_lt32 hnr_pos hnr4
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [← hsuf_eq]; sep_frame
        · exfalso
          have hstrue : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = true := by
            change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = true
            rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr]; change (((newRemSlack : Nat) : Int) ≤ 4); omega
          rw [hstrue] at hble4; exact Bool.noConfusion hble4
      · have hnr5_ge : 5 ≤ newRemSlack := by omega
        have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by
          rw [Nat.mul_mod, show g.stride % 4 = 0 by have := hsf.stride_mod16; omega, Nat.mul_zero]
        have _hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
            show (4#64 : BitVec 64).toNat = 4 from rfl, hslotEnd_tn]; omega
        have _hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
        have _hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
        have hnot_sle4 : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = false := by
          change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = false
          rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr]
          change ¬(((newRemSlack : Nat) : Int) ≤ 4); omega
        by_cases hnr_eq5 : newRemSlack = 5
        · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_eq_sub, hnr_eq5]
          have haddr5 : slotEnd +
              BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) =
              slotEnd - 5#64 := haddr_strb.trans hp5
          have hu5 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            rw [hp5, hnr_eq5, show (5 : Nat) = 1 + 4 from rfl, ptsToUninit_add (by decide), sub5_add1_eq_sub4 slotEnd]
          rw [hu5]; sym_steps 2; rw [← haddr5]; sym_step; rw [haddr5]; sym_branch hble4; sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq : ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
              activeSlotSuffixSep pEndNew slotEnd 5 := by unfold activeSlotSuffixSep; simp
          have hw4_eq : BitVec.truncate 8 rb2.x4 = ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [htr_nr, hnr_eq5, ← hsuf_eq, ← split5_join]; sep_frame
        · have hu6 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
               ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            conv => lhs; rw [show newRemSlack = 1 + ((newRemSlack - 6) + (1 + 4)) by omega]
            rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
            have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = slotEnd - 5#64 := by
              rw [← hpEndNew_eq_sub]; exact sub_add1_add_sub6_eq_sub5 (by omega)
            change (ptsToUninit pEndNew 1 ∗ (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
              (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
               ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4))) = _
            rw [ha_s5, sub5_add1_eq_sub4 slotEnd]
          rw [hu6]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb]; sym_branch hble4; sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq :
              (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep
            simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega, beq_false_of_ne hnr_eq5]
          have hw4_eq : BitVec.truncate 8 rb2.x4 = ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [htr_nr, ← hsuf_eq, ← split5_join]; sep_frame

/-! ## 4. `MMAP_SC` (`sc = 63`) Same-Page & `mremap` Shrink (`+0x324 .. +0x3e0`) -/

private theorem step_realloc_mremap_slack_398_loc {R398 : SepProp} {Post : BitVec 64 → SepProp}
    {rb0 rb1 : MachineRegs} {newPtr pEndNew newEndAll : BitVec 64} {newRemSlack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl) (hf1 : ReallocFrame rb0 rb1)
    (hx20 : rb1.x20 = newPtr) (hx21 : rb1.x21 = BitVec.ofNat 64 newRemSlack) (hx26 : rb1.x26 = newEndAll)
    (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 4096)
    (hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew)
    (_hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64) (_hse_ge5 : 5 ≤ newEndAll.toNat)
    (_hse_al4 : (newEndAll - 4#64).toNat % 4 = 0)
    (_hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64)
    (_hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64)
    (hjoin_3b8 : ∀ rb2 : MachineRegs, ReallocFrame rb0 rb2 → rb2.x20 = newPtr →
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) = ibHdrByte 0 newRemSlack →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn rb2 ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ R398) Post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x398#64)
      (ctx ∗ regsOwn rb1 ∗ ptsToUninit pEndNew newRemSlack ∗ R398) Post := by
  have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have haddr_strb : newEndAll +
      BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
    change newEndAll + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
    rw [htr_nr, neg32_sxtw_mremap hnr_pos hnr_lt, hpEndNew_sub]
  have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)]; omega
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  have hregs1 : regsOwn rb1 = regsOwn {
      rb1 with x20 := newPtr, x21 := BitVec.ofNat 64 newRemSlack, x26 := newEndAll } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb1, hx20, hx21, hx26]
  rw [hregs1, hu_split]; sym_steps 3; rw [← haddr_strb]; sym_step; rw [haddr_strb]
  sym_branch hble4
  · have hnr4 : newRemSlack ≤ 4 := by
      have hsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = true := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr] at hsle
      change (((newRemSlack : Nat) : Int) ≤ 4) at hsle; omega
    refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
    have hf2 : ReallocFrame rb0 rb2 :=
      ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
        (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
    have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    have hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
        ibHdrByte 0 newRemSlack := by
      rw [hrb2, htr_nr]; simpa [BitVec.truncate, BitVec.zeroExtend] using ubfiz32_mremap_le4 hnr_pos hnr4
    refine Reaches.mono_pre (by rw [← hsuf_eq]; sep_frame) (hjoin_3b8 rb2 hf2 (by rw [hrb2]) hw24)
  · have hnr5_ge : 5 ≤ newRemSlack := by
      have hnsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = false := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr] at hnsle
      change ¬(((newRemSlack : Nat) : Int) ≤ 4) at hnsle; omega
    have hw24_ge5 : BitVec.truncate 8 (BitVec.zeroExtend 64 (0xa0#32 + 0#32)) = ibHdrByte 0 newRemSlack := by
      unfold ibHdrByte ibHdrTag5; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega]
    by_cases hnr_eq5 : newRemSlack = 5
    · have hp5 : pEndNew = newEndAll - 5#64 := by rw [← hpEndNew_sub, hnr_eq5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (newEndAll - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 newEndAll, hnr_eq5]
      rw [hu4, hp5]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq : ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew newEndAll 5 := by unfold activeSlotSuffixSep; simp
      refine Reaches.mono_pre (by rw [htr_nr, hnr_eq5, ← hsuf_eq, ← split5_join]; sep_frame)
        (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))
    · have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
           ptsToUninit (newEndAll - 5#64) 1 ∗ ptsToUninit (newEndAll - 4#64) 4) := by
        conv => lhs; rw [show newRemSlack - 1 = (newRemSlack - 6) + (1 + 4) by omega]
        rw [ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
        have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = newEndAll - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 (by omega)
        change (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
          (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
           ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4)) = _
        rw [ha_s5, sub5_add1_eq_sub4 newEndAll]
      rw [hu6]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
          activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
        unfold activeSlotSuffixSep
        simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega, beq_false_of_ne hnr_eq5]
      refine Reaches.mono_pre (by rw [htr_nr, ← hsuf_eq, ← split5_join]; sep_frame)
        (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))

private theorem step_realloc_shrink_mremap_join_3b8_at
    {rb0 rb2 : MachineRegs} {st : MallocngState}
    {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = mmapAllocPageBytes bs.length (16 * off))
    (haddr_min : PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (mremapResizeState st gPos newBase newPages allocId bs.length off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - reallocPhysCost bs.length ≤ physRem)
    (hb_slots : slotsAvail - reallocSlotsCost bs.length ≤ slotsRem)
    (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - bs.length)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4); let pEndNew := newPtr + BitVec.ofNat 64 bs.length
    let newRemSlack := ((newLen - 20) - 16 * off) - bs.length
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRestAt vg γ pl rb0 st gPos allocId bs.length off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  let sp' := rb0.sp - 0x50#64
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  obtain ⟨hlast0, _, _⟩ := (inv_groups_wf hinv g hg_mem).2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := hnew_pg ▸ mmapAllocPageBytes_ge bs.length (16 * off)
  have hnp_pos : 0 < newPages := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg; dsimp only [g]; omega
  have ⟨hinv', _, hma_len', hphys_sum'⟩ :=
    mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := mremapResizeGroup g newBase newPages allocId bs.length off
  let st' := mremapResizeState st gPos newBase newPages allocId bs.length off
  let newInfo : BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := bs.length,
    groupId := g.groupId, slotIdx := 0, offUnits := off, sc := MMAP_SC, mapPages := newPages }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold GroupDesc.slotAddr; dsimp only [g', mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold GroupDesc.stride; dsimp only [g', mremapResizeGroup, newLen]; rw [hsc63]; exact groupStride_mmap
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + bs.length) := by omega
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold GroupDesc.slotEndAddr; rw [hstr_new]; dsimp only [g', mremapResizeGroup, newEndAll]; congr 2; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hp3_bnd : (newPtr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ newPtr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
    omega
  unfold mremapCommitRestAt; dsimp only
  rw [show rb0.sp - 0x50#64 = sp' from rfl, Nat.sub_self, ptsToUninit_zero]
  unfold reallocStackFullSep
  have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x20 := newPtr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hf2.sp_eq, hx20_2]
  rw [hregs2]; sym_steps 7; rw [ibHdrByte0_and1f_w32 remSlack, hw24]
  refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
  have hf3 : ReallocFrame rb0 rb3 :=
    ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
      (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro hz; rw [hz] at hnewPtr_tn; simp [PURE_MMAP_MIN_ADDR] at hnewPtr_tn haddr_min; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by omega
  have hnewPtr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre ?_
    (step_realloc_shrink_epilogue_294_at (newPtr := newPtr) (paOut := physRem) (saOut := slotsRem)
      hcode hsp0 hsp_bound hf3 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
      hnewPtr_nz hnewPtr_64 hb_phys hb_slots)
  have hg'_sep :
      (ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen) ⊢ groupSepAt vg g' := by
    unfold mremapJoinG12At
    have hib := ibHeaderBytes0_split newPtr newRemSlack off
    have hexp := activeSlotPrefixSep_expose_ibHdr (g'.slotAddr 0) 0 newRemSlack 0 off
    dsimp only at hexp; rw [hnewPtr_eq, Nat.zero_add] at hexp
    have hpEnd_g' : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off + bs.length) = pEndNew := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hnewPtr_eq]
    have hsl' : slotSep g' (.userAlloc allocId bs.length off, 0) =
        (ptsToU8 (newPtr - 4#64) .full 0#8 ∗ ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 newRemSlack) ∗
         ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off)) ∗
         activeSlotOuterPrefixSep (newBase + 16#64) off ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack) := by
      unfold slotSep; dsimp only; rw [Nat.zero_mul, hpEnd_g', hslotEnd_eq, ← hnr_eq, hexp, hib]
      have hslot0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold GroupDesc.slotAddr; dsimp only [g', mremapResizeGroup]; simp
      rw [hslot0]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hend_eq : newBase + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g'.stride) = newEndAll := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; dsimp only [newEndAll]; rw [show 12 + (newLen - 16) = newLen - 4 by omega]
    have htail_len : newPages * 4096 - (13 + (g.lastIdx + 1) * g'.stride) = 3 := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; omega
    have hhdr_g' : (ptsToU64 newBase .full g.metaAddr ∗ ptsTo (newBase + 8#64) .full [activeByte] ∗
        ptsToUninit (newBase + 9#64) 3) ⊢ groupHdrOnlySep g' := by
      unfold groupHdrOnlySep; dsimp only [g', mremapResizeGroup]
      exact sepConj_mono_right (ptsToU64 newBase .full g.metaAddr)
        (sepConj_mono_left (ptsToUninit (newBase + 9#64) 3)
          (Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (newBase + 8#64) .full [ab]) activeByte)))
    rw [groupSepAt_eq_parts (vg := vg) g']; unfold groupMetaOnlySep groupTailSepAt
    have hg'_slots : g'.slots = [.userAlloc allocId bs.length off] := rfl
    have hg'_mp : g'.mapPages = newPages := rfl
    have hg'_last : g'.lastIdx = g.lastIdx := rfl
    have hg'_addr : g'.groupAddr = newBase := rfl
    rw [hg'_slots, List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil, hsl', hg'_mp, hg'_last, hg'_addr]
    simp only [hnp_pos, ↓reduceIte, hend_eq, htail_len]
    dsimp only [g', mremapResizeGroup, ptsToU8, newLen]
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hhdr_g')))))) (by sep_frame)
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by simp [st', mremapResizeState, hgPos, g, g']
  have hgroups_eq : (groupSepAt vg g' ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos)) =
      sepList (groupSepAt vg) st'.groups := by
    rw [hst'_eq]; dsimp only; rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; rfl
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
  have hblk_intro : ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo) ⊢ MallocngBlock γ newPtr bs.length := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ newInfo)
    have hp : newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        newInfo.ptr = newPtr ∧ newInfo.reqSize = bs.length := ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩
    sep_frame
  have hheap_intro : (groupSepAt vg g' ∗ (ghostNatMapAuth γ st'.allocTable ∗
        mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl physRem slotsRem := by
    unfold mremapJoinH10At; rw [hctx_eq]; unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ physExtra)
    refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit vg := by
      dsimp only [st', g] at hma_len' hphys_sum' ⊢; rw [hma_len']; omega
    refine pure_sepConj_intro_left ⟨hinv', hcap', hP'⟩ ?_; rw [← hgroups_eq, hst'_eq]; dsimp only; sep_frame
  refine Entails.trans ?_ (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb3)
    (sepConj_mono_right (reallocStackFullSep rb0 (rb0.sp - 80#64)) (sepConj_mono_right (ptsTo newPtr .full bs)
      (sepConj_mono hblk_intro (Entails.trans (sepConj_mono hg'_sep Entails.rfl) hheap_intro))))))
  unfold reallocStackFullSep; dsimp only [sp']; sep_frame

private theorem step_realloc_shrink_mremap_commit_35c_at
    {rb0 rb : MachineRegs} {st : MallocngState}
    {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)} {info : BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = mmapAllocPageBytes bs.length (16 * off))
    (haddr_min : PURE_MMAP_MIN_ADDR ≤ newBase.toNat) (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (mremapResizeState st gPos newBase newPages allocId bs.length off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - reallocPhysCost bs.length ≤ physRem)
    (hb_slots : slotsAvail - reallocSlotsCost bs.length ≤ slotsRem)
    (hf : ReallocFrame rb0 rb) (hx0 : rb.x0 = newBase) (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64) (hx25 : rb.x25 = BitVec.ofNat 64 (bs.length + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64; let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗ vmaTokenAt vg newBase newLen ∗ groupMetaOnlySep g ∗
        sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra))
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, hmp_old_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := hnew_pg ▸ mmapAllocPageBytes_ge bs.length (16 * off)
  have hnewLen_sl := hnew_pg ▸ mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg; dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg haddr_min haddr_pg haddr_va hcap0
  let g' := mremapResizeGroup g newBase newPages allocId bs.length off
  let st' := mremapResizeState st gPos newBase newPages allocId bs.length off
  let newInfo : BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := bs.length,
    groupId := g.groupId, slotIdx := 0, offUnits := off, sc := MMAP_SC, mapPages := newPages }
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - bs.length
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 bs.length
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have huninit_split :
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗
       ptsToUninit pEndNew newRemSlack ∗ ptsToUninit newEndAll 1 ∗ ptsToUninit (newEndAll + 1#64) 3) := by
    have ha1 : (newPtr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (bs.length - bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [Nat.sub_self]; exact BitVec.add_zero _
    conv => lhs; rw [show newLen - (16 + 16 * off + bs.length) = (bs.length - bs.length) + (newRemSlack + (1 + 3)) by omega]
    rw [ptsToUninit_add (by omega), ha1, ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  have hghost_upd : (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ⊢
      |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) _ _
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨_, hb_al, _, hb_va, _⟩ := (inv_metaAreas_wf hinv) ma hma_mem
  have hnslots : META_AREA_NSLOTS = 101 := rfl
  have hk_le : k < 101 := by omega
  have hmeta_tn : g.metaAddr.toNat = ma.base.toNat + 24 + 40 * k := by
    rw [hmeta_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]; omega
  have hmeta16_al8 : (g.metaAddr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hmeta32_bnd : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewEnd_tn : newEndAll.toNat = newBase.toNat + newLen - 4 := by
    dsimp only [newEndAll]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (newLen - 4) < 2 ^ 64)]; omega
  have hnewEnd_bnd1 : newEndAll.toNat + 1 ≤ 2 ^ 64 := by omega
  let RestCommit : SepProp :=
    mremapCommitRestAt vg γ pl rb0 st gPos allocId bs.length off newPages newBase activeByte bs
      retiredIds physRem physExtra slotsRem slotsExtra hgPos
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestCommit) ?_ ?_
  · unfold mmapPrefixAt groupMetaOnlySep
    rw [show (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) = newPtr from rfl,
      ibHeaderBytes0_split newPtr remSlack off, huninit_split]
    dsimp only [RestCommit]; unfold mremapCommitRestAt mremapJoinG12At mremapJoinH10At; dsimp only
    let R0 : SepProp :=
      ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗
      reallocStackFullSep rb0 sp' ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗
      mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen ∗
      mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra
    refine Entails.trans (show _ ⊢ (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (encodeBlockInfo info)) ∗ R0 by
      dsimp only [R0, sp', newLen, newPtr, newEndAll]; unfold mremapJoinG12At mremapJoinH10At; sep_frame) ?_
    refine Entails.trans (bupd_left_mr hghost_upd) (bupd_mono ?_)
    dsimp only [R0, sp', g, g', st', newInfo, newLen, newPtr, newEndAll]
    unfold mremapJoinG12At mremapJoinH10At; sep_frame
  · have hjoin_3b8 : ∀ rb2 : MachineRegs, ReallocFrame rb0 rb2 → rb2.x20 = newPtr →
        BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) = ibHdrByte 0 newRemSlack →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
          (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
            ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
            ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗
            activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ RestCommit)
          (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
      fun rb2 hf2 hx20_2 hw24 =>
        step_realloc_shrink_mremap_join_3b8_at hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
          hnew_pg haddr_min haddr_pg haddr_va hcap_new hP' hb_phys hb_slots hf2 hx20_2 hw24
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x0 := newBase, x20 := BitVec.ofNat 64 (16 * off), x21 := BitVec.ofNat 64 bs.length,
        x22 := g.metaAddr, x24 := 0#64, x25 := BitVec.ofNat 64 (bs.length + 4115 + 16 * off),
        x26 := BitVec.ofNat 64 newLen } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx20, hx21, hx22, hx24, hx25, hx26]
    rw [hregs0]; sym_step; sym_branch hcmn1
    · exfalso; apply haddr_ne_neg1; have h1 : newBase + 1#64 = 0#64 := by simpa using hcmn1
      clear * - h1; bv_omega
    · have hlsr25 : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) >>> 12 = BitVec.ofNat 64 newPages := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length + 4115 + 16 * off < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        have hdiv : (bs.length + 4115 + 16 * off) / 4096 = newPages := by
          have : newPages * 4096 = ((bs.length + 16 * off + 20 + 4095) / 4096) * 4096 := hnew_pg; omega
        rw [hdiv, Nat.mod_eq_of_lt (by omega : newPages < 2 ^ 64)]
      have hsub26 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega)),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hsub_max : BitVec.ofNat 64 (newLen - 20) - BitVec.ofNat 64 (16 * off) = BitVec.ofNat 64 newMaxReq := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega)),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; dsimp only [newMaxReq]; omega
      have hend_addr : newBase + BitVec.ofNat 64 (16 + (newLen - 20)) = newEndAll := by
        dsimp only [newEndAll]; congr 2; omega
      have hend_bnd1' : (newBase + BitVec.ofNat 64 (16 + (newLen - 20))).toNat + 1 ≤ 2 ^ 64 := by
        rw [hend_addr]; exact hnewEnd_bnd1
      have hdiff_32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) -
          BitVec.truncate 32 (BitVec.ofNat 64 bs.length) = BitVec.ofNat 32 newRemSlack := by
        have ht : ∀ k, BitVec.truncate 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := fun k => by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [show newMaxReq = bs.length + newRemSlack by omega, ht, ht, BitVec.ofNat_add, BitVec.add_comm]; exact BitVec.add_sub_cancel _ _
      have hsub_w21 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) - BitVec.truncate 32 (BitVec.ofNat 64 bs.length)) =
          BitVec.ofNat 64 newRemSlack := by
        apply BitVec.eq_of_toNat_eq
        rw [hdiff_32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hubfm25 :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true
           then (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)) >>> 12
           else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true
           then (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)).sshiftRight 12
           else (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)) >>> 12 &&&
             BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) = BitVec.ofNat 64 newPages := hlsr25
      have hbfi2 :
          (if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 newPages <<< 12
           else packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&&
             ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1) <<< 12) |||
             (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) <<< 12) =
          packMetaFlags g.lastIdx g.freeable g.sc newPages := by
        have hop : (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = false := by decide
        have hsh52 : Nat.shiftLeft 1 52 - 1 = 2 ^ 52 - 1 := by
          change (1 <<< 52) - 1 = 2 ^ 52 - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hop]; simp only [Bool.false_eq_true, ↓reduceIte, hsh52]
        have hm1 : ~~~(BitVec.ofNat 64 (2 ^ 52 - 1) <<< 12) = ~~~0xfffffffffffff000#64 := by
          have hrhs : (~~~0xfffffffffffff000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := rfl
          rw [hrhs]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi12 : i < 12
          · simp [hi12]
          · simp [hi12, show i - 12 < 64 by omega, show i - 12 < 52 by omega]
        have hm2 : (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (2 ^ 52 - 1)) =
            ((BitVec.ofNat 64 newPages).extractLsb' 0 52).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.zeroExtend,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi52 : i < 52 <;> simp [hi52]
        rw [hm1, hm2]; exact bfi_packMetaFlags_pages hnp_lt52
      have hx20_add : newBase + BitVec.ofNat 64 (16 + 16 * off) = newPtr := by
        dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      sym_steps 8; rw [hsub26, hubfm25, hsub_max, hbfi2, ← hend_addr]
      sym_steps 4; rw [hend_addr, hsub_w21, hx20_add]
      sym_branch hbeq0
      · have hnr0 : newRemSlack = 0 := by
          have heq32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) =
              BitVec.truncate 32 (BitVec.ofNat 64 bs.length) := by simpa using hbeq0
          have hb : BitVec.ofNat 32 newRemSlack = 0#32 := by rw [← hdiff_32, heq32, BitVec.sub_self]
          have := congrArg BitVec.toNat hb
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at this
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hf2 : ReallocFrame rb0 rb2 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
            (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
        have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
          rw [hnr0]; unfold activeSlotSuffixSep; simp
        rw [hsuf0]
        refine Reaches.mono_pre (by dsimp only [ptsToU8]; sep_frame) (hjoin_3b8 rb2 hf2 (by rw [hrb2]) ?_)
        rw [hrb2, hnr0]; unfold ibHdrByte ibHdrTag5; simp
      · have hnr_pos : 1 ≤ newRemSlack :=
          Classical.byContradiction fun h0 => by
            have heq : newMaxReq = bs.length := by omega
            have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) ==
                BitVec.truncate 32 (BitVec.ofNat 64 bs.length)) = true := by simp [heq]
            rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
        have hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
          have : pEndNew.toNat = newPtr.toNat + bs.length := by
            dsimp only [pEndNew]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : newPtr.toNat + bs.length < 2 ^ 64)]
          omega
        have hse_al4 : (newEndAll - 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hnewEnd_tn]; omega
        have hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]; omega
        have hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]; omega
        refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
        have hf1 : ReallocFrame rb0 rb1 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
            (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
        let R398 : SepProp :=
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full (packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
          ptsToU8 (newPtr - 3#64) .full (ibHdrByte 0 remSlack) ∗ ptsToU8 newEndAll .full 0#8 ∗ RestCommit
        refine Reaches.mono_pre (by dsimp only [R398, ptsToU8]; sep_frame)
          (step_realloc_mremap_slack_398_loc (R398 := R398) hcode hf1
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            hnr_pos hnr_lt hpEndNew_sub hpEndNew_bnd1 (by omega) hse_al4 hse_bnd4 hse_bnd5
            fun rb2 hf2 hx20_2 hw24 =>
              Reaches.mono_pre (by dsimp only [R398]; sep_frame) (hjoin_3b8 rb2 hf2 hx20_2 hw24))

private theorem step_realloc_shrink_mremap_324_at (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs} {st : MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hlt_shrink : bs.length < oldReq) (hnew_max : bs.length ≤ MAX_MALLOC_REQ)
    (hphys_avail : reallocPhysCost bs.length ≤ physAvail) (hslots_avail : reallocSlotsCost bs.length ≤ slotsAvail)
    (hpa_slot : physAvail ≤ vg.slotBytes)
    (hP_mremap : ∀ (newBase : BitVec 64) (newPages : Nat)
      (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length),
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = MMAP_SC → newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = mmapAllocPageBytes bs.length (16 * off) →
      PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT →
      P (mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096)) physExtra slotsAvail slotsExtra)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx1 : rb.x1 = packMetaFlags (st.groups[gPos]'hgPos).lastIdx (st.groups[gPos]'hgPos).freeable
      (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages)
    (hx2 : rb.x2 = 131051#64) (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx7 : rb.x7 = ((packMetaFlags (st.groups[gPos]'hgPos).lastIdx (st.groups[gPos]'hgPos).freeable
      (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 16).zeroExtend 64)
    (hx19 : rb.x19 = ptr) (hx20 : rb.x20 = (st.groups[gPos]'hgPos).slotAddr idx)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq) (hx24 : rb.x24 = 0#64)
    (hcont_260 : ∀ rb' : MachineRegs, ReallocFrame rb0 rb' →
      rb'.x19 = ptr → rb'.x21 = BitVec.ofNat 64 bs.length → rb'.x23 = ptr + BitVec.ofNat 64 oldReq →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
        (ctx ∗ regsOwn rb' ∗
          reallocOpenState vg γ pl rb0 st gPos idx allocId oldReq off ptr bs info
            retiredIds physAvail slotsAvail physExtra slotsExtra hgPos)
        (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail)) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x324#64)
      (ctx ∗ regsOwn rb ∗
        reallocOpenState vg γ pl rb0 st gPos idx allocId oldReq off ptr bs info
          retiredIds physAvail slotsAvail physExtra slotsExtra hgPos)
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  dsimp only [reallocOpenState] at hcont_260 ⊢
  let sp' := rb0.sp - 0x50#64; let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + oldReq); let offset16 := idx * (g.stride / 16) + off
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hregs0 : regsOwn rb = regsOwn {
      rb with
      x0 := g.groupAddr, x1 := packMetaFlags g.lastIdx g.freeable g.sc g.mapPages,
      x2 := 131051#64, x6 := BitVec.ofNat 64 g.sc,
      x7 := ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64,
      x19 := ptr, x20 := g.slotAddr idx, x21 := BitVec.ofNat 64 bs.length,
      x22 := g.metaAddr, x23 := ptr + BitVec.ofNat 64 oldReq, x24 := 0#64 } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx1, hx2, hx6, hx7, hx19, hx20, hx21, hx22, hx23, hx24]
  rw [hregs0]; sym_step
  refine step_atom_pure_noReloc (off := 0x328)
    (inst := .condCompareReg .W64 true (.gpr 21#5) (.gpr 2#5) 0#4 .HI)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (evalPureInstr?_ccmp_realloc _ _ _ _ _ _) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x328 + 4#64 = 0x32c#64 from rfl]
  dsimp only [MachineRegs.setPState]
  sym_branch hbls
  · refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
    have hf1 : ReallocFrame rb0 rb1 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
    exact hcont_260 rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  · have hva_val : PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hmax_req_val : MAX_MALLOC_REQ < 2 ^ 63 := by decide
    have ⟨hsc63, hnew_thr⟩ : g.sc = MMAP_SC ∧ MMAP_THRESHOLD ≤ bs.length := by
      dsimp only [MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr] at hbls
      change ConditionHolds .LS
        (if decide (0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = true
         then AtomSep.subPState (BitVec.ofNat 64 bs.length) 131051#64 else PState.ofBits4 0#4) = false at hbls
      rw [← conditionHolds_HI_subPState] at hbls
      exact ccmp_realloc_not_ls hsf.sc_cases hnew_max (Bool.eq_false_iff.mp hbls)
    obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
    have hidx_eq0 : idx = 0 := by have := hsf.slots_len; dsimp only [g] at *; omega
    subst hidx_eq0
    obtain ⟨_, hbase_min, hbase_pg, _, hbase_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    have hstr_old : g.stride = g.mapPages * 4096 - 16 := by
      unfold GroupDesc.stride; rw [hsc63]; exact groupStride_mmap
    let oldLen := g.mapPages * 4096
    let newLen := mmapAllocPageBytes bs.length (16 * off)
    let newPages := newLen / 4096
    have hnew_pg : newPages * 4096 = newLen :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mmapAllocPageBytes_mod_page bs.length (16 * off)))
    have hnewLen_ge := mmapAllocPageBytes_ge bs.length (16 * off)
    have hnewLen_sl := mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by omega
    have hshrink_len : newLen ≤ oldLen := by
      have hfit0 := hsf.fit_stride; rw [hstr_old] at hfit0
      dsimp only [newLen, oldLen]; unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hg_le_sum : oldLen ≤ (st.groups.map GroupDesc.physBytes).sum := by
      have hg_phys : g.physBytes = oldLen := rfl; rw [← hg_phys]; exact nat_le_sum_of_mem (List.mem_map_of_mem hg_mem)
    have ⟨_, _, _, hnew_le_cost, _, hslots_ge2⟩ :=
      realloc_mremap_budget_bounds (mapPages := newPages) (Nat.le_refl bs.length) hnew_max hnew_thr hsf.off_le255
        (by rw [hnew_pg]; omega) (by rw [hnew_pg]; omega)
    have hnew_le_slot : newLen ≤ vg.slotBytes := by omega
    have hw7_fc0 : BitVec.truncate 32
        (BitVec.zeroExtend 64 ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16) &&&
          17317308141504#64) = 0xfc0#32 := by
      rw [truncate32_and]
      change BitVec.truncate 32 (BitVec.zeroExtend 64
        ((packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16)) &&& 0xfc0#32 = 0xfc0#32
      rw [hsc63]; dsimp only [MMAP_SC]
      simpa [BitVec.truncate, BitVec.zeroExtend] using congrArg (BitVec.truncate 32)
        (realloc_packMetaFlags_lo16_and_fc0 (lastIdx := g.lastIdx) (mapPages := g.mapPages) (freeable := g.freeable))
    have hsub_off : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * off) := by rw [hptr, add_sub_cancel_left64]
    have hx25_eq : BitVec.ofNat 64 bs.length + 4115#64 + BitVec.ofNat 64 (16 * off) =
        BitVec.ofNat 64 (bs.length + 4115 + 16 * off) := by simp [← BitVec.ofNat_add]
    have hx26_eq : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) &&& 0xfffffffffffff000#64 =
        BitVec.ofNat 64 newLen := by
      have := hsf.off_le255
      rw [realloc_and_page_mask, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length + 4115 + 16 * off < 2 ^ 64), page_align_4115]
    sym_steps 2; rw [hw7_fc0]; sym_branch _hbne_9c
    sym_steps 7; rw [hsub_off, realloc_packMetaFlags_and_hi52 hmp_lt52, hx25_eq, hx26_eq]
    have hslot0_eq : g.slotAddr 0 = g.groupAddr + 16#64 := by unfold GroupDesc.slotAddr; simp
    have hoff16_eq : offset16 = off := by dsimp only [offset16]; simp
    have herase_slots : sepList (slotSep g) (eraseAt g.slots.zipIdx 0) = emp := by
      have hlen1 : g.slots.length = 1 := by rw [hsf.slots_len, hlast0]
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons x xs => cases xs with
        | nil => simp [eraseAt]
        | cons y ys => simp [hs] at hlen1
    have hendAll_eq : g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) = g.slotEndAddr 0 := by
      unfold GroupDesc.slotEndAddr; rw [hlast0]
    have htail_eq : groupTailSepAt vg g = (ptsTo (g.slotEndAddr 0) .full [0#8] ∗
         ptsToUninit (g.slotEndAddr 0 + 1#64) 3 ∗ anonRange g.groupAddr oldLen ∗ vmaTokenAt vg g.groupAddr oldLen) := by
      unfold groupTailSepAt; simp only [hmp_pos, ↓reduceIte, hendAll_eq]
      rw [show oldLen - (13 + (g.lastIdx + 1) * g.stride) = 3 by rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_old]; omega]
    have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr 0 := by
      have hfit0 := hsf.fit_stride; unfold GroupDesc.slotEndAddr; rw [hptr, hslot0_eq]
      dsimp only [remSlack, g] at *; simp only [Nat.zero_add, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hpref_assemble : ∀ activeByte,
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
          ptsToUninit (g.groupAddr + 9#64) 3 ∗ activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
          ptsTo (ptr - 4#64) .full (ibHeaderBytes 0 remSlack offset16) ∗ ptsTo ptr .full bs) =
        mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr := fun activeByte => by
      unfold mmapPrefixAt; rw [hslot0_eq, hoff16_eq, hptr, hslot0_eq]
    sym_branch hbne_3d4
    · rw [herase_slots, htail_eq]; simp only [groupHdrOnlySep, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro activeByte
      apply Reaches.assert_pure (φ := activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)) (by sep_frame)
      intro hact_byte
      let prefLen := 16 + 16 * off + bs.length; let sufLen := (oldReq - bs.length) + remSlack + 4
      have hlen_tot : prefLen + sufLen = oldLen := by
        have := hsf.fit_stride; dsimp only [prefLen, sufLen, remSlack]; rw [hstr_old]; omega
      have hva_u : PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
      have hold_64 : g.groupAddr.toNat + oldLen ≤ 2 ^ 64 := by
        have : USER_VA_LIMIT < 2 ^ 64 := by decide
        omega
      let bSuf := g.groupAddr + BitVec.ofNat 64 prefLen
      have hbSuf_eq : bSuf = ptr + BitVec.ofNat 64 bs.length := by
        dsimp only [bSuf, prefLen]; rw [hptr, hslot0_eq]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsuf_assemble :
          (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
            ptsTo (g.slotEndAddr 0) .full [0#8] ∗ ptsToUninit (g.slotEndAddr 0 + 1#64) 3) =
          mmapOldSuffixAt (oldReq - bs.length) remSlack bSuf := by
        unfold mmapOldSuffixAt
        have ha1 : bSuf + BitVec.ofNat 64 (oldReq - bs.length) = ptr + BitVec.ofNat 64 oldReq := by
          rw [hbSuf_eq, BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
        have ha2 : bSuf + BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) = g.slotEndAddr 0 := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha1, hpEnd_add]
        rw [← hbSuf_eq, ha1, ha2]
      sym_steps 2
      refine reaches_bind_regs_realloc fun rb_call hrb_call => ?_
      have hf_call : ReallocFrame rb0 rb_call :=
        ReallocFrame.of_simd_eq hf (by rw [hrb_call]; exact hf.sp_eq)
          (by rw [hrb_call]; exact hf.x27_eq) (by rw [hrb_call]; exact hf.x28_eq) (by rw [hrb_call])
      have hslots2_le : 2 ≤ slotsAvail := Nat.le_trans hslots_ge2 hslots_avail
      have hva_split : vaSlotsAt vg (slotsAvail + slotsExtra) =
          (vaSlotsAt vg 2 ∗ vaSlotsAt vg ((slotsAvail - 2) + slotsExtra)) := by
        rw [← vaSlotsAt_add, show 2 + ((slotsAvail - 2) + slotsExtra) = slotsAvail + slotsExtra by omega]
      apply Reaches.mono_pre
      · exact transR (sepConj_mono_left _ (Entails.of_eq (hpref_assemble activeByte)))
          (pullR (by sep_frame; exact Entails.rfl) (pullR (by sep_frame; exact Entails.rfl)
            (pullR (by sep_frame; exact Entails.rfl) (pullR (by sep_frame; exact Entails.rfl)
              (pullR (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))))))
      refine (relocatable_mmapPrefixAt g.metaAddr activeByte remSlack off bs).run
        g.groupAddr (by omega) fun bsPref hbsPref hrec_pref => ?_
      apply Reaches.mono_pre
      · exact transR (sepConj_mono_left _ (Entails.of_eq hsuf_assemble))
          (pullR (by sep_frame; exact Entails.rfl) (pullR (by sep_frame; exact Entails.rfl)
            (pullR (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))))
      have hbSuf_bnd : bSuf.toNat + sufLen ≤ 2 ^ 64 := by
        dsimp only [bSuf]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : prefLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + prefLen < 2 ^ 64)]; omega
      refine (relocatable_mmapOldSuffixAt (oldReq - bs.length) remSlack).run
        bSuf hbSuf_bnd fun bsSuf hbsSuf hrec_suf => ?_
      let fullBs := bsPref ++ bsSuf
      have hap_full : bsPref.length + bsSuf.length ≤ 2 ^ 64 := by omega
      have hfull_len : fullBs.length = oldLen := by dsimp only [fullBs]; rw [List.length_append, hbsPref, hbsSuf, hlen_tot]
      have hjoin_full : (ptsTo bSuf .full bsSuf ∗ ptsTo g.groupAddr .full bsPref) = ptsTo g.groupAddr .full fullBs := by
        dsimp only [fullBs, bSuf]; rw [ptsTo_append hap_full, hbsPref]; exact Entails.antisymm (by sep_frame) (by sep_frame)
      have hsp_call : rb_call.sp.toNat % 16 = 0 := by rw [hf_call.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
      have hsp_eq_call : rb_call.sp = rb0.sp - 0x50#64 := hf_call.sp_eq
      have hok_mr : AbiCallOk onExit (pl.callTarget libc_reallocAtom.id 0x3dc (.sym "__mremap" false)) ctx
          (mremapShrinkVmaSpecAt vg fullBs) := by
        simp [LinkPlacement.callTarget, hpl.ven_lr_mremap, LinkPlacement.targetBase, hpl.sym_mremap_alias]
        exact hmremap fullBs
      have hx0_call : rb_call.x0 = g.groupAddr := by rw [hrb_call]
      have hx1_call : rb_call.x1.toNat = oldLen := by
        rw [hrb_call, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64)]
      have hx2_call : rb_call.x2.toNat = newLen := by
        rw [hrb_call, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]
      have hx3_call : rb_call.x3.truncate 32 = 1#32 := by rw [hrb_call]; rfl
      have hold_pg_eq : Arm64.pageAlignUp rb_call.x1.toNat = oldLen := by rw [hx1_call]; exact pageAlignUp_mul_4096 g.mapPages
      have hnew_pg_eq : Arm64.pageAlignUp rb_call.x2.toNat = newLen := by rw [hx2_call, ← hnew_pg]; exact pageAlignUp_mul_4096 newPages
      unfold reallocStackFullSep; rw [hva_split]
      apply Reaches.mono_pre (P' :=
        ctx ∗ regsOwn rb_call ∗ StackBelow rb_call.sp 4880 ∗ (mremapShrinkVmaSpecAt vg fullBs).pre rb_call ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ghostNatMapFrag γ allocId .full (encodeBlockInfo info) ∗ ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗ sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            groupMetaOnlySep g ∗ sepList (groupSepAt vg) (eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg ((slotsAvail - 2) + slotsExtra)))
      · dsimp only [mremapShrinkVmaSpecAt]
        rw [hx0_call, hold_pg_eq, hnew_pg_eq, hfull_len, Nat.sub_self, ptsToUninit_zero, hsp_eq_call]
        have hp_mr : g.groupAddr.toNat % PAGE_SIZE = 0 ∧ 0 < rb_call.x1.toNat ∧ 0 < rb_call.x2.toNat ∧
            newLen ≤ oldLen ∧ newLen ≤ vg.slotBytes ∧ g.groupAddr.toNat + oldLen ≤ USER_VA_LIMIT ∧
            oldLen ≤ oldLen ∧ rb_call.x3.truncate 32 = 1#32 :=
          ⟨hbase_pg, by rw [hx1_call]; omega, by rw [hx2_call]; omega, hshrink_len, hnew_le_slot, hbase_va, Nat.le_refl _, hx3_call⟩
        rw [← hjoin_full]; sep_frame
      refine step_atom_call26_frameX30 (mremapShrinkVmaSpecAt_frameX30 vg fullBs) hcode
        (r := ⟨0x3dc, .call26, .sym "__mremap" false, 0⟩)
        (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
        hsp_call (by dsimp [mremapShrinkVmaSpecAt]; decide) hok_mr fun rb_mr hcs_mr => ?_
      rw [BitVec.add_assoc, show BitVec.ofNat 64 0x3dc + 4#64 = 0x3e0#64 from rfl]
      have hf_mr : ReallocFrame rb0 rb_mr := ReallocFrame.of_call hf_call hcs_mr
      sym_step
      refine reaches_bind_regs_realloc fun rb_35c hrb_35c => ?_
      have hf_35c : ReallocFrame rb0 rb_35c :=
        ReallocFrame.of_simd_eq hf_mr (by rw [hrb_35c]; exact hf_mr.sp_eq)
          (by rw [hrb_35c]; exact hf_mr.x27_eq) (by rw [hrb_35c]; exact hf_mr.x28_eq) (by rw [hrb_35c])
      dsimp only [mremapShrinkVmaSpecAt]; rw [hold_pg_eq, hnew_pg_eq, hfull_len, hsp_eq_call]
      simp only [sepOr_sepConj_left, sepOr_sepConj_right]
      refine Reaches.or_left ?_ ?_
      · apply Reaches.assert_pure
          (φ := rb_mr.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb_mr.x0.toNat ∧
            rb_mr.x0.toNat % PAGE_SIZE = 0 ∧ rb_mr.x0.toNat + newLen ≤ USER_VA_LIMIT) (by sep_frame)
        rintro ⟨hne_neg1, hnb_min, hnb_pg, hnb_va⟩
        let newBase := rb_mr.x0; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
        have hnb_64 : newBase.toNat + newLen ≤ 2 ^ 64 := by
          dsimp only [newBase]
          have : USER_VA_LIMIT < 2 ^ 64 := by decide
          exact Nat.le_trans hnb_va (Nat.le_of_lt this)
        have hpref_le_new : prefLen ≤ newLen := by dsimp only [prefLen]; omega
        have hnb_pref_bnd : newBase.toNat + prefLen ≤ 2 ^ 64 := by omega
        have hnewPtr_bs : newBase + BitVec.ofNat 64 prefLen = newPtr + BitVec.ofNat 64 bs.length := by
          dsimp only [newPtr, prefLen]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        have htake_len : (fullBs.take newLen).length = newLen := length_take_of_le (by rw [hfull_len]; exact hshrink_len)
        have hsuf_take_len : (bsSuf.take (newLen - prefLen)).length = newLen - prefLen := length_take_of_le (by rw [hbsSuf]; omega)
        have hsplit_nb : ptsTo newBase .full (fullBs.take newLen) =
            (ptsTo newBase .full bsPref ∗ ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (bsSuf.take (newLen - prefLen))) := by
          dsimp only [fullBs]
          rw [take_append_of_le (by rw [hbsPref]; exact hpref_le_new), ptsTo_append (by rw [hbsPref, hsuf_take_len]; omega), hbsPref, hnewPtr_bs]
        have hdemote_suf : ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (bsSuf.take (newLen - prefLen)) ⊢
            |==> ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - prefLen) := by
          simpa only [hsuf_take_len] using ptsTo_uninit_of_full (newPtr + BitVec.ofNat 64 bs.length) (bsSuf.take (newLen - prefLen))
        let dRefund := oldLen - newLen
        have hphys_join : (physMem dRefund ∗ physMem (physAvail + physExtra)) = physMem ((physAvail + dRefund) + physExtra) := by
          rw [← physMem_add, show dRefund + (physAvail + physExtra) = (physAvail + dRefund) + physExtra by omega]
        have hcap_mr : 4096 * st.metaAreas.length +
            ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 - g.mapPages * 4096) +
            (physAvail + dRefund) + physExtra ≤ maxHeapPhysInit vg := by
          dsimp only [dRefund, oldLen] at hg_le_sum hshrink_len ⊢; rw [hnew_pg]; omega
        refine Reaches.bupd_left ?_
          (step_realloc_shrink_mremap_commit_35c_at (vg := vg) (P := P) (ptr := ptr) (newBase := newBase)
            (newPages := newPages) (physRem := physAvail + dRefund) (slotsRem := slotsAvail)
            (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
            hcode hsp0 hsp_bound hinv hgPos hidx hsl hsc63 hact_byte hnew_pg
            hnb_min hnb_pg (by dsimp only [newBase]; rw [hnew_pg]; exact hnb_va) hne_neg1 hcap_mr
            (by
              have hP_mr := hP_mremap newBase newPages hidx hsl hsc63 (by dsimp only [g, oldLen] at hshrink_len ⊢; omega)
                hnew_pg hnb_min hnb_pg (by dsimp only [newBase]; rw [hnew_pg]; exact hnb_va)
              simpa only [g, dRefund, oldLen, hnew_pg] using hP_mr)
            (by omega) (Nat.sub_le _ _) hf_35c (by rw [hrb_35c])
            (by rw [hrb_35c, hcs_mr.x20_eq, hrb_call]) (by rw [hrb_35c, hcs_mr.x21_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x22_eq, hrb_call]) (by rw [hrb_35c, hcs_mr.x24_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x25_eq, hrb_call]) (by rw [hrb_35c, hcs_mr.x26_eq, hrb_call, hnew_pg]))
        have hboth := bupd_both_mr (hrec_pref newBase hnb_pref_bnd) hdemote_suf
        rw [htake_len, Nat.sub_self, ptsToUninit_zero]
        dsimp only [newBase, newPtr, prefLen, sp', g, remSlack, dRefund] at hsplit_nb hboth hphys_join ⊢
        rw [hsplit_nb, hnew_pg, hva_split, ← hphys_join]; unfold reallocStackFullSep
        exact transR (Entails.trans (bupd_left_mr hboth) (bupd_mono (by sep_frame; exact Entails.rfl)))
          (pullR (by sep_frame; exact Entails.rfl) (by sep_frame))
      · apply Reaches.assert_pure (φ := rb_mr.x0 = -1#64) (by sep_frame); intro hx0_neg1
        have hsplit_old : ptsTo g.groupAddr .full fullBs = (ptsTo g.groupAddr .full bsPref ∗ ptsTo bSuf .full bsSuf) := by
          dsimp only [fullBs, bSuf]; rw [ptsTo_append hap_full, hbsPref]
        have hrestore :
            (ptsTo g.groupAddr .full bsPref ∗ ptsTo bSuf .full bsSuf) ⊢
            |==> (ptsTo (ptr - 4#64) .full (ibHeaderBytes 0 remSlack offset16) ∗
                  activeSlotOuterPrefixSep (g.slotAddr 0) off ∗ ptsTo ptr .full bs ∗
                  ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                  activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
                  groupHdrOnlySep g ∗ ptsTo (g.slotEndAddr 0) .full [0#8] ∗ ptsToUninit (g.slotEndAddr 0 + 1#64) 3) := by
          refine Entails.trans (bupd_both_mr (hrec_pref g.groupAddr (by omega)) (hrec_suf bSuf hbSuf_bnd)) (bupd_mono ?_)
          rw [← hpref_assemble activeByte, ← hsuf_assemble]; unfold groupHdrOnlySep
          have hhdr_in : ptsTo (g.groupAddr + 8#64) .full [activeByte] ⊢
              ∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗ ptsTo (g.groupAddr + 8#64) .full [ab] :=
            Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
              (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
                ptsTo (g.groupAddr + 8#64) .full [ab]) activeByte)
          exact transR (Entails.trans (sepConj_mono_left _ hhdr_in) (by sep_frame; exact Entails.rfl)) (by sep_frame)
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rb_35c ∗
            reallocOpenState vg γ pl rb0 st gPos 0 allocId oldReq off ptr bs info
              retiredIds physAvail slotsAvail physExtra slotsExtra hgPos) ?_ ?_
        · dsimp only [reallocOpenState]
          rw [hx0_call, Nat.sub_self, ptsToUninit_zero, hsplit_old, herase_slots, htail_eq, hva_split]
          unfold reallocStackFullSep
          exact transR (Entails.trans (bupd_left_mr hrestore) (bupd_mono (by sep_frame; exact Entails.rfl)))
            (pullR (by sep_frame; exact Entails.rfl) (by sep_frame))
        · dsimp only [reallocOpenState]
          have hregs_f : regsOwn rb_35c = regsOwn { rb_35c with x0 := -1#64 } := by
            congr 1; rw [AtomSep.MachineRegs.eta_eq rb_35c, hrb_35c, hx0_neg1]
          rw [hregs_f]; sym_step; sym_branch _hcmn_eq
          refine reaches_bind_regs_realloc fun rb_fb hrb_fb => ?_
          have hf_fb : ReallocFrame rb0 rb_fb :=
            ReallocFrame.of_simd_eq hf_35c (by rw [hrb_fb]; exact hf_35c.sp_eq)
              (by rw [hrb_fb]; exact hf_35c.x27_eq) (by rw [hrb_fb]; exact hf_35c.x28_eq) (by rw [hrb_fb])
          exact hcont_260 rb_fb hf_fb (by rw [hrb_fb, hrb_35c, hcs_mr.x19_eq, hrb_call])
            (by rw [hrb_fb, hrb_35c, hcs_mr.x21_eq, hrb_call]) (by rw [hrb_fb, hrb_35c, hcs_mr.x23_eq, hrb_call])
    · have hold_eq_new : oldLen = newLen := by
        have hb : BitVec.ofNat 64 oldLen = BitVec.ofNat 64 newLen := by simpa using hbne_3d4
        have := congrArg BitVec.toNat hb
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)] at this
      rw [herase_slots, htail_eq]; simp only [groupHdrOnlySep, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro activeByte
      apply Reaches.assert_pure (φ := activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)) (by sep_frame)
      intro hact_byte
      refine reaches_bind_regs_realloc fun rb_same hrb_same => ?_
      have hf_same : ReallocFrame rb0 rb_same :=
        ReallocFrame.of_simd_eq hf (by rw [hrb_same]; exact hf.sp_eq)
          (by rw [hrb_same]; exact hf.x27_eq) (by rw [hrb_same]; exact hf.x28_eq) (by rw [hrb_same])
      have hg_ne_neg1 : g.groupAddr ≠ -1#64 := by
        intro hz; rw [hz] at hbase_va
        have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        omega
      have hcollapse_same := mmapSame_collapse_uninit (remSlack := remSlack) (off := off) (oldLen := oldLen)
        (Nat.le_of_lt hlt_shrink)
        (by have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old] at *; omega)
        (by have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old] at *; omega)
        (by have := hsf.fit_stride; dsimp only [remSlack, oldLen]; rw [hstr_old] at *; omega) hpEnd_add
      have hcap_same : 4096 * st.metaAreas.length +
          ((st.groups.map GroupDesc.physBytes).sum + g.mapPages * 4096 - g.mapPages * 4096) +
          physAvail + physExtra ≤ maxHeapPhysInit vg := by rw [Nat.add_sub_cancel]; exact hcap
      refine Reaches.bupd_left ?_
        (step_realloc_shrink_mremap_commit_35c_at (vg := vg) (P := P) (ptr := ptr) (newBase := g.groupAddr)
          (newPages := g.mapPages) (physRem := physAvail) (slotsRem := slotsAvail)
          (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
          hcode hsp0 hsp_bound hinv hgPos hidx hsl hsc63 hact_byte
          (by dsimp only [oldLen] at hold_eq_new; exact hold_eq_new)
          hbase_min hbase_pg hbase_va hg_ne_neg1 hcap_same
          (by
            have hP_same := hP_mremap g.groupAddr g.mapPages hidx hsl hsc63 (Nat.le_refl _)
              (by dsimp only [oldLen] at hold_eq_new; exact hold_eq_new) hbase_min hbase_pg hbase_va
            simpa only [g, Nat.sub_self, Nat.add_zero] using hP_same)
          (Nat.sub_le _ _) (Nat.sub_le _ _) hf_same
          (by rw [hrb_same]) (by rw [hrb_same]) (by rw [hrb_same]) (by rw [hrb_same])
          (by rw [hrb_same]) (by rw [hrb_same]) (by rw [hrb_same, ← hold_eq_new]))
      have hptr_exp : ptr = st.groups[gPos].groupAddr + 16#64 + BitVec.ofNat 64 (16 * off) := by
        dsimp only [g] at hptr hslot0_eq; rw [hptr, hslot0_eq]
      have hpref_same := hpref_assemble activeByte
      dsimp only [oldLen, sp', g, remSlack] at hcollapse_same hpref_same ⊢
      have hcollapse_same' := Entails.trans hcollapse_same (bupd_mono (Entails.of_eq (by rw [hptr_exp])))
      unfold reallocStackFullSep
      exact transR (Entails.trans (bupd_left_mr hcollapse_same')
        (bupd_mono (by rw [← hpref_same]; sep_frame; exact Entails.rfl)))
        (pullR (by sep_frame; exact Entails.rfl) (by sep_frame))

/-! ## 5. `__libc_realloc` / `realloc` / `_rdl_realloc` Shrink Composition -/

private theorem realloc_shrink_sym_ok_at (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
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
    (hP_slot : ∀ st pe se, MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se → physAvail ≤ vg.slotBytes)
    (hP_inplace : ∀ st pe se allocId gPos idx off
      (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc < 48 → bs.length ≤ 131051 →
      16 * off + bs.length + 4 ≤ (st.groups[gPos]'hgPos).stride →
      P (inPlaceResizeState st gPos idx allocId bs.length off) physAvail pe slotsAvail se)
    (hP_mremap : ∀ st pe se allocId gPos off
      (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
      (newBase : BitVec 64) (newPages : Nat),
      MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = MMAP_SC → newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = mmapAllocPageBytes bs.length (16 * off) →
      PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ PURE_USER_VA_LIMIT →
      P (mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096)) pe slotsAvail se) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
  have hlibc : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocShrinkSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr bs oldReq physAvail slotsAvail 4960) := by
    rw [hpl.sym_libc_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    change Reaches onExit (pl.atomAddr libc_reallocAtom.id) _
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail)
    dsimp only [reallocShrinkSpec]
    apply Reaches.assert_pure
      (φ := rb0.x0 = ptr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧ ptr ≠ 0#64 ∧
        0 < bs.length ∧ bs.length < oldReq ∧ bs.length ≤ MAX_MALLOC_REQ ∧
        reallocPhysCost bs.length ≤ physAvail ∧ reallocSlotsCost bs.length ≤ slotsAvail) (by sep_frame)
    rintro ⟨hx0, hx1_bv, hptr_nz, hnew_lo, hlt_shrink, hnew_hi, hphys_avail, hslots_avail⟩
    have hmax_lt64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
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
    have hsf := reallocSlotFacts_of_userAlloc hgw hidx hsl
    have hfb := fun (rb' : MachineRegs) (hf' : ReallocFrame rb0 rb') (hx19' : rb'.x19 = ptr)
        (hx21' : rb'.x21 = BitVec.ofNat 64 bs.length) (hx23' : rb'.x23 = ptr + BitVec.ofNat 64 oldReq) =>
      step_realloc_shrink_fallback_260_at (P := P) (slotsExtra := slotsExtra) (retiredIds := retiredIds)
        hpl deps hcode_lr hdeps_ctx (h_malloc physAvail slotsAvail)
        (h_free ptr oldReq (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length))
        hsp0 hsp_bound hinv hcap hP hgPos hidx hsl hptr hptr_nz hptr_al hptr_64 hinfo_ptr hinfo_req
        hnew_lo hnew_hi hlt_shrink hphys_avail hslots_avail hf' hx19' hx21' hx23'
    refine Reaches.mono_pre
      (stepPullTop (by sep_frame; exact Entails.rfl) (stepPullTop (by sep_frame; exact Entails.rfl)
        (stepPullTop (by sep_frame; exact Entails.rfl) (stepPullTop (by sep_frame; exact Entails.rfl)
          (stepPullTop (by sep_frame; exact Entails.rfl) (stepPullTop (by sep_frame; exact Entails.rfl)
            (by sep_frame; exact Entails.rfl)))))))
      (step_realloc_slack_158_to_1cc_at (vg := vg) hcode_lr hinv hgPos hidx hsl hptr hnew_lo hnew_hi
        hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4
        (fun rb1d0 hfit_max hnew_thr hf1d0 hx3_1 hx4_1 hx5_1 hx6_1 hx19_1 _ hx21_1 _ hx23_1 _ => ?_)
        (fun rb324 _ hf324 hx0_3 hx1_3 hx2_3 hx6_3 hx7_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 => ?_))
    · refine step_realloc_sizeToClass_1d0_to_25c hpl hcode_lr hdeb_ro hsc_ro
        hnew_lo hnew_thr hsf.sc_cases hf1d0 hx6_1 hx21_1
        (fun rb2cc hsc48 hf2cc hx3_c hx4_c hx5_c hx19_c hx21_c _ _ _ => ?_)
        (fun rb260 hf260 hx19_f hx21_f hx23_f =>
          Reaches.mono_pre (by dsimp only [reallocOpenState]; sep_frame)
            (hfb rb260 hf260 (hx19_f.trans hx19_1) hx21_f (hx23_f.trans hx23_1)))
      exact Reaches.mono_pre (by dsimp only [reallocOpenState]; sep_frame)
        (step_realloc_shrink_inplace_2cc_at (vg := vg) (P := P) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (info := info) hcode_lr hsp0 hsp_bound hinv hcap
          (hP_inplace st physExtra slotsExtra allocId gPos idx off hgPos hidx hinv hcap hP hsl hsc48
            hnew_thr (by have := hsf.fit_stride; omega))
          hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hlt_shrink hfit_max hnew_thr
          hf2cc (hx3_c.trans hx3_1) (hx4_c.trans hx4_1) (hx5_c.trans hx5_1) (hx19_c.trans hx19_1) hx21_c)
    · exact Reaches.mono_pre (by dsimp only [reallocOpenState]; sep_frame)
        (step_realloc_shrink_mremap_324_at (vg := vg) (P := P) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (info := info) hpl hcode_lr hmremap hsp0 hsp_bound hinv hcap
          hgPos hidx hsl hptr hlt_shrink hnew_hi hphys_avail hslots_avail
          (hP_slot st physExtra slotsExtra hinv hcap hP)
          (fun newBase newPages hidx0 hsl0 hsc63 hle_pg hnew_pg hmin hpg hva =>
            hP_mremap st physExtra slotsExtra allocId gPos off hgPos hidx0 newBase newPages
              hinv hcap hP hsl0 hsc63 hle_pg hnew_pg hmin hpg hva)
          hf324 hx0_3 hx1_3 hx2_3 hx6_3 hx7_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3 hfb)
  rw [hpl.sym_realloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hpc0 : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  refine Reaches.mono_pre (by sep_frame)
    (step_atom_tail_jump26_conseq (atom := reallocAtom) (pl := pl) (off := 0x0)
      (rb0 := rb0) (rb := rb0) (cap := 4960) (R := emp)
      hcode_wrap rfl rfl rfl rfl (by decide) (by decide) rfl {} hsp0 (Nat.le_refl _)
      (by simp [LinkPlacement.callTarget, hpl.ven_realloc, LinkPlacement.targetBase]; exact hlibc)
      fun _ _ => by sep_frame)

end ReallocShrinkImpl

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
  sym_open_inv as ⟨hx0, _hx1, hx2, hx3, hne, hpos, hlt, hnewMax, hphys, hslots⟩
  have hmax_lt64 : MAX_MALLOC_REQ < 2 ^ 64 := by decide
  subst hx0
  sym_stack_alloc 64; sym_steps; sym_branch hbr
  · exfalso; rw [hx2] at hbr; simp [BitVec.lt_def] at hbr
  · sym_steps; sym_branch hbr2
    · exfalso; rw [hx2, hx3] at hbr2; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_stack_free
      have hx19_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 = rb.x19 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 = rb.x20 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore, hx3]; sym_call hrealloc'

/-! ## 6. Public Entrypoints: `RdlReallocShrinkOk` on `.gib2` & `cliMkMallocngGib2` -/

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
  have hcode_wrap : m.Ctx ⊢ CodeAtomLoaded reallocAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : m.Ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hsc_ro : m.Ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeb_ro : m.Ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hdeps_ctx : m.Ctx ⊢ deps.Ctx := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hmremap_atoms : m.Ctx ⊢
      (CodeAtomLoaded mremapAtom pl ∗ (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)) :=
    Entails.trans hdeps_ctx (Entails.trans hmusl_ctx (by unfold MuslAllocDepsCtx; sep_cancel))
  have hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") m.Ctx (mremapShrinkVmaSpecAt .gib2 fullBs) :=
    fun fullBs => AbiCallOk.mono_ctx hmremap_atoms
      (mremap_shrink_vma_at_sym_ok .gib2 fullBs hsym_mremap hsym_ret hsym_errno_alias hven_mremap_ret hven_syscall_ret_errno)
  have hcode_lf : m.Ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_nf : m.Ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by rw [hm_raw]; unfold MallocngCodeRodataCtx; sep_frame
  have hnl0 : m.Ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (show m.Ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      rw [hm_raw]; unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame) libcPostInitCtx_need_locks_zero
  have h_free_blk : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr "__libc_free") m.Ctx
        (freeBlockBudgetSpec (MallocngHeapPAt .gib2 Gib2IfacePred γ pl) (MallocngBlock γ) p r pa sa 1680) :=
    fun p r pa sa => libc_free_block_pq_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (Q := Gib2IfacePred) (γ := γ)
      hplM deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx p r pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => gib2IfacePred_free hP hpost)
  have hshim_code : ctx ⊢ CodeAtomLoaded LibsignalBinary.Generated.Runtime.rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hctx_rdl : ctx ⊢ rdlReallocCtx pl m := by
    unfold rdlReallocCtx; conv => lhs; rw [pers_dup ctx]
    exact sepConj_mono hrdl_code hm
  intro oldPtr bs oldCap pa sa _hpos _hlt _hmax
  have hrealloc_m : AbiCallOk onExit (pl.symAddr "realloc") m.Ctx
      (reallocShrinkSpec m.Heap m.Block oldPtr bs oldCap pa sa m.reallocStackNeed) :=
    realloc_shrink_sym_ok_at (vg := .gib2) (P := Gib2IfacePred) (γ := γ) hplM deps
      hcode_wrap hcode_lr hsc_ro hdeb_ro hdeps_ctx hmremap m.libc_malloc_impl_ok h_free_blk
      oldPtr bs oldCap pa sa (fun _ _ _ _ _ hP => gib2IfacePred_slot_bound hP)
      (fun st pe se allocId gPos idx off hgPos hidx hinv _ hP hsl hsc48 hthr hfit => by
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          inPlaceResize_inv (newReq := bs.length) hinv hgPos hidx hsl hsc48 (by change bs.length < 131052; omega) hfit
        dsimp only [Gib2IfacePred] at hP ⊢; rw [hma_len', hphys_sum']; exact hP)
      (fun st pe se allocId gPos off hgPos hidx0 newBase newPages hinv hcap hP hsl hsc63 hle_pg hnew_pg hmin hpg hva => by
        have hcap0 : 4096 * st.metaAreas.length +
            ((st.groups.map GroupDesc.physBytes).sum + newPages * 4096 -
              (st.groups[gPos]'hgPos).mapPages * 4096) ≤ MAX_HEAP_PHYS_INIT := by
          have := maxHeapPhysInit_le_gib64 .gib2; omega
        have ⟨_, _, hma_len', hphys_sum'⟩ :=
          mremapResize_inv (newReq := bs.length) hinv hgPos hidx0 hsl hsc63 hnew_pg hmin hpg hva hcap0
        dsimp only [Gib2IfacePred] at hma_len' hphys_sum' hP ⊢; rw [hma_len']; omega)
  exact rust_alloc_shim_tail_jump26_sym_ok hplR.sym_rust_realloc hshim_code
    (by decide) (by decide) (by decide) hplR.ven_rust_realloc
    (AbiCallOk.mono_ctx hctx_rdl
      (rdl_realloc_shrink_sym_ok m oldPtr bs oldCap pa sa hplR.sym_rdl_realloc hplR.ven_rdl_realloc hrealloc_m))

/-- `onExit`-polymorphic raw `.gib2` specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ) := by
  dsimp only [cliMkMallocngGib2RawOnExit] at hm ⊢
  exact rdlReallocShrinkOk_mkMallocngIfaceGib2 hpl.full.mallocng hpl.full.runtime _ _ _ _ _ 0#8 γ hrt hm
    (by rw [cliMuslAllocDepsGib2_ctx]; exact Entails.rfl)
    hpl.cliAll.sym_mremap hpl.cliAll.sym_ret hpl.cliAll.sym_errno_alias
    hpl.cliAll.ven_mremap_ret hpl.cliAll.ven_syscall_ret_errno

/-- `onExit`-polymorphic specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2OnExit`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2OnExit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2OnExit onExit hpl sp0 i phdrAddr phnum γ) := by
  intro oldPtr bs oldCap pa sa hpos hlt hmax
  refine abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit hpl sp0 i phdrAddr phnum γ hrt hm oldPtr bs oldCap pa sa hpos hlt hmax)
    (Nat.le_refl _)
    (fun _ => by dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]; sep_perm)
    (fun _ _ => by
      dsimp only [rdlReallocShrinkBudgetSpec, cliMkMallocngGib2OnExit, mallocngWithFrame]
      simp only [AtomSep.sepExists_sepConj_left]
      exact AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ => by sep_perm)

/-- Raw `.gib2` specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2Raw`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2Raw {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) :=
  rdlReallocShrinkOk_cliMkMallocngGib2RawOnExit hpl sp0 i phdrAddr phnum γ hrt hm

/-- Turnkey specialization of `rdlReallocShrinkOk_mkMallocngIfaceGib2` to `cliMkMallocngGib2`. -/
theorem rdlReallocShrinkOk_cliMkMallocngGib2 {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ).Ctx) :
    RdlReallocShrinkOk ctx (cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ) :=
  rdlReallocShrinkOk_cliMkMallocngGib2OnExit hpl sp0 i phdrAddr phnum γ hrt hm

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
