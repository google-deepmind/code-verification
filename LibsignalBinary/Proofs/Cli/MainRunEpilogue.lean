/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# Shared Return & `memcpy` Assembly Epilogues for `libsignal_cli::run` (`Cli.MainRunEpilogue`)

Proves the `+0x1008`/`+0x0fec` error unwind epilogues and the `Ok((stores, out))` `memcpy` assembly
epilogues (`+0x0f8c`, `+0x0f84`, `+0x0f64`) of `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunEpilogue

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent CalleeSavedPreserved Entails Reaches ReachesAt MachineRegs
  regsOwn StackBelow
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  StoresState StoresOwn CliRunResultOwn
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  StoresDetached storesOwn_detach storesOwn_reattach
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  len_leBytes64 ptsToU64_pair_eq reaches_drop_ro
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_step RawHeapBuf rawHeapBuf_zero reaches_raw_ne_zero
  reaches_pack_err_sret run_drop_stores_2c7c_at run_dealloc_stores_2c74_at
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. `+0x1008` & `+0x0fec` Error Cleanup Epilogues (`ReachesAt`) -/

/-- `+0x1008..+0x2c84`: frees `remote.name` (`spF+0x220..0x230`) and drops `Stores` (`x19`). -/
theorem run_err_cleanup_1008_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr pPtr : BitVec 64) (pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1008#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have _ := hsp_bnd
  have hrb : rb = { rb with sp := spF, x19 := storesPtr } := by
    cases rb; dsimp only at hsp hx19; rw [hsp, hx19]
  rw [hrb]
  sym_steps to 0x100c
  sym_branch hcbzP
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP
    subst hp0; rw [rawHeapBuf_zero]
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_drop_stores_2c7c_at m rb0 rbB spF storesPtr st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
    refine reaches_raw_ne_zero m.Block pPtr hp_ne (by sep_frame; exact Entails.rfl) fun hp_ptr_ne => ?_
    sym_steps to 0x2c74
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_dealloc_stores_2c74_at m rb0 rbB spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl rfl hp_ptr_ne hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-- `+0x0fec..+0x2c84`: writes `-1` to `sretPtr` (`x20`), frees `me.name` (`x21=lCap, x28=lPtr`),
and continues at `run_err_cleanup_1008_at`. -/
theorem run_err_cleanup_0fec_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0fec#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToU64 (spF + 0x220#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x228#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v1004 := hpl_d.no_veneers cliRunAtom.id 0x1004
  have hrb : rb =
      { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx28; rw [hsp, hx19, hx20, hx21, hx28]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide), hrb]
  sym_steps to 0x0ff4
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcbzL
  · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL
    subst hl0; rw [rawHeapBuf_zero]
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_1008_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hl_ne : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
    refine reaches_raw_ne_zero m.Block lPtr hl_ne (by sep_frame; exact Entails.rfl) fun hl_ptr_ne => ?_
    sym_steps to 0x1004
    sym_call (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa sa hpl_d hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_1008_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl
        (runSimdSaved_step hcs hsimd))
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-! ## 2. `Ok((stores, out))` `memcpy` Assembly Epilogues (`+0x0f8c`, `+0x0f84`, `+0x0f64`) -/

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi64, hge, hsub]
  unfold leBytes128; rw [hlo, hhi]

set_option maxHeartbeats 400000 in
/-- `+0x0f8c..+0x2c84`: copies `StoresOwn` (`320` B) + `out` (`Vec<u8>`, `24` B at `spF+0x208`)
into `sretPtr` (`344` B) via `spF + 0x4d0..0x628` and jumps to `+0x2c84`. -/
theorem run_ok_memcpy_0f8c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr : BitVec 64)
    (st' : StoresState) (out : List (BitVec 8)) (remCap : Nat)
    (hpl_hrm : CliHrmPlacement pl)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0f8c#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (CodeAtomLoaded cliRunAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        RustVecU8Own m.Block (spF + 0x208#64) .full out ∗
        ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st')
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320) := by
  unfold ReachesAt
  have vf98 := hpl_hrm.no_veneers cliRunAtom.id 0x0f98
  have vfbc := hpl_hrm.no_veneers cliRunAtom.id 0x0fbc
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 344 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x4d0#64 : BitVec 64).toNat = 0x4d0 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx20; rw [hsp, hx19, hx20]
  rw [hrb]
  -- Detach `StoresOwn` (`320` B) and open `RustVecU8Own` (`24` B)
  sep_rw [storesOwn_detach pl m.Block storesPtr st']
  rw [AtomSep.sepExists_sepConj_left]
  apply Reaches.exists_left; intro bs320
  apply Reaches.assert_pure (φ := storesPtr.toNat + 320 ≤ 2 ^ 64 ∧ bs320.length = 320)
    (by sep_cancel); rintro ⟨_, hbs320⟩
  sep_rw [rustVecU8Own_open_slice m.Block (spF + 0x208#64) .full out]
  rw [AtomSep.sepExists_sepConj_left]
  apply Reaches.exists_left; intro outCap
  rw [AtomSep.sepExists_sepConj_left]
  apply Reaches.exists_left; intro outPtr
  apply Reaches.assert_pure
    (φ := (spF + 0x208#64).toNat + 24 ≤ 2 ^ 64 ∧ out.length ≤ outCap ∧ outCap < 2 ^ 63 ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat + outCap ≤ 2 ^ 64 ∧ outPtr.toNat + out.length ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨_, hout_le, hout_c63, hout_ne, hout_bnd, _⟩
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 320) (n := 24) (by decide),
      ptsToUninit_add (addr := (spF + 0x4d0#64) + 320#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- 1. `memcpy(spF + 0x4d0, storesPtr, 320)`
  sym_steps to 0x0f98
  have hpure_mc1 : bs320.length = (320#64 : BitVec 64).toNat ∧
      (spF + 0x4d0#64).toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      storesPtr.toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hbs320, by change (spF + 0x4d0#64).toNat + 320 ≤ 2 ^ 64; omega, hstores⟩
  sym_call (memcpy_uninit_sym_ok (onExit := onExit) .full bs320 hpl_hrm.sym_memcpy)
  have hcs1 := ‹CalleeSavedPreserved _ _›
  clear hcs
  sym_bind_regs rbM1
  have hsimd1 : RunSimdSaved rb0 rbM1 := runSimdSaved_step hcs1 hsimd
  refine reaches_forget_ptsTo storesPtr 320 (by sep_frame; exact Entails.rfl) hbs320 ?_
  -- 2. Move `out` header (`24` B) from `spF + 0x208..0x220` to `spF + 0x610..0x628`
  have hv16 := ptsToU64_pair_eq (spF + 0x208#64) (BitVec.ofNat 64 outCap) outPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv16
  sep_rw [Entails.of_eq hv16]
  sym_steps to 0x0fbc
  rw [leBytes128_append64]
  -- Merge `spF + 0x4d0..0x628` into `bs344` (`344` B) and forget `spF + 0x208..0x220`
  refine reaches_forget_ptsTo (spF + 0x208#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [leBytes64]) ?_
  refine reaches_forget_ptsTo (spF + 0x218#64) 8 (by sep_frame; exact Entails.rfl)
    (by simp [leBytes64]) ?_
  refine reaches_merge_uninit (spF + 0x208#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  let bsVec24 := leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr ++
    leBytes64 (BitVec.ofNat 64 out.length)
  let bs344 := bs320 ++ bsVec24
  have hbs344 : bs344.length = 344 := by simp [bs344, bsVec24, hbs320, leBytes64]
  have hjoin344 : (ptsTo (spF + 0x4d0#64) .full bs320 ∗
      ptsTo (spF + 0x610#64) .full (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr) ∗
      ptsToU64 (spF + 0x620#64) .full (BitVec.ofNat 64 out.length)) =
      ptsTo (spF + 0x4d0#64) .full bs344 := by
    dsimp only [ptsToU64, bs344, bsVec24]; symm
    rw [ptsTo_append (addr := spF + 0x4d0#64) (by simp [hbs320, leBytes64]), hbs320]
    rw [show (spF + 0x4d0#64) + BitVec.ofNat 64 320 = spF + 0x610#64 by bv_omega]
    rw [ptsTo_append (addr := spF + 0x610#64) (by simp [leBytes64])]
    rw [show (leBytes64 (BitVec.ofNat 64 outCap) ++ leBytes64 outPtr).length = 16 from rfl]
    rw [show (spF + 0x610#64) + BitVec.ofNat 64 16 = spF + 0x620#64 by bv_omega]
  refine Reaches.mono_pre (by
    dsimp only [ptsToU64] at hjoin344 ⊢
    sep_rw [Entails.of_eq hjoin344]
    exact Entails.rfl) ?_
  -- 3. `memcpy(sretPtr, spF + 0x4d0, 344)` and branch `b 0x2c84`
  have hpure_mc2 : bs344.length = (344#64 : BitVec 64).toNat ∧
      sretPtr.toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (spF + 0x4d0#64).toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hbs344, hsret, h4d0_bnd⟩
  sym_call (memcpy_uninit_sym_ok (onExit := onExit) .full bs344 hpl_hrm.sym_memcpy)
  have hcs2 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rbM2
  have hsimd2 : RunSimdSaved rb0 rbM2 := runSimdSaved_step hcs2 hsimd1
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 344 (by sep_frame; exact Entails.rfl) hbs344 ?_
  sym_steps to 0x2c84
  refine reaches_drop_ro (CodeAtomLoaded memcpyAtom pl) (by sep_frame; exact Entails.rfl) ?_
  -- Reattach `StoresOwn` + `RustVecU8Own` into `CliRunResultOwn` at `sretPtr`
  have hsret_split : ptsTo sretPtr .full bs344 =
      (ptsTo sretPtr .full bs320 ∗
        ptsToU64 (sretPtr + 320#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 ((sretPtr + 320#64) + 8#64) .full outPtr ∗
        ptsToU64 ((sretPtr + 320#64) + 16#64) .full (BitVec.ofNat 64 out.length)) := by
    dsimp only [ptsToU64, bs344, bsVec24]
    rw [ptsTo_append (addr := sretPtr) (by simp [hbs320, leBytes64])]
    rw [hbs320]
    rw [ptsTo_append (addr := sretPtr + 320#64) (by simp [leBytes64])]
    rw [ptsTo_append (addr := sretPtr + 320#64) (by simp [leBytes64])]
    simp only [List.length_append, len_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hsret320_hdr : (sretPtr + 320#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (320#64 : BitVec 64).toNat = 320 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hre_st := storesOwn_reattach pl m.Block (dst := sretPtr) (st := st') (bs320 := bs320)
    (by omega)
  have hre_vec := rustVecU8Own_close_slice m.Block (hdrPtr := sretPtr + 320#64) (bufPtr := outPtr)
    (cap := outCap) (dq := .full) (bs := out) hsret320_hdr hout_le hout_c63 hout_ne hout_bnd
  have hpack_res : (ptsTo sretPtr .full bs344 ∗ StoresDetached pl m.Block st' bs320 ∗
      ptsTo outPtr .full out ∗ VecU8Tail m.Block outCap outPtr .full out) ⊢
      CliRunResultOwn pl m.Block sretPtr (some (st', out)) := by
    rw [hsret_split]; unfold CliRunResultOwn
    refine pure_sepConj_intro_left hsret ?_
    sep_rw [hre_st]; sep_rw [hre_vec]; sep_cancel
  refine Reaches.mono_pre (by sep_rw [hpack_res]; exact Entails.rfl) ?_
  sym_bind_regs rbFin
  have hspFin : rbFin.sp = spF := rfl
  have hsimdFin : RunSimdSaved rb0 rbFin := hsimd2
  sym_pack_post [rbFin]

/-- `+0x0f84..+0x2c84`: frees `(ptr, cap)` then runs `run_ok_memcpy_0f8c_at`. -/
theorem run_ok_dealloc_0f84_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr ptr : BitVec 64) (cap : Nat)
    (st' : StoresState) (out : List (BitVec 8)) (pa sa remCap : Nat)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hfree : m.freeStackNeed ≤ remCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx0 : rb.x0 = ptr) (hne : ptr ≠ 0#64) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0f84#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit ptr cap ∗ m.Block ptr cap ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        RustVecU8Own m.Block (spF + 0x208#64) .full out ∗
        ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have vf88 := hpl_d.no_veneers cliRunAtom.id 0x0f88
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr, x0 := ptr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx0; rw [hsp, hx19, hx20, hx0]
  rw [hrb]
  sym_steps to 0x0f88
  sym_call (dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl_d hrt hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rbA
  refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_ok_memcpy_0f8c_at m rb0 rbA spF sretPtr storesPtr st' out remCap
      hpl_hrm hsp_al hsp_bnd hsret hstores
      rfl rfl rfl (runSimdSaved_step hcs hsimd))
    (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

private theorem run_ok_cleanup_0f78_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr pPtr : BitVec 64) (pCap : Nat)
    (st' : StoresState) (out : List (BitVec 8)) (pa sa remCap : Nat)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hfree : m.freeStackNeed ≤ remCap) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0f78#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        RustVecU8Own m.Block (spF + 0x208#64) .full out ∗
        RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x20 := sretPtr } := by
    cases rb; dsimp only at hsp hx19 hx20; rw [hsp, hx19, hx20]
  rw [hrb]
  sym_steps to 0x0f7c
  sym_branch hcbzP
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP
    subst hp0; rw [rawHeapBuf_zero]
    refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_ok_memcpy_0f8c_at m rb0 rbB spF sretPtr storesPtr st' out remCap
        hpl_hrm hsp_al hsp_bnd hsret hstores rfl rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
    refine reaches_raw_ne_zero m.Block pPtr hp_ne (by sep_frame; exact Entails.rfl) fun hp_ptr_ne => ?_
    sym_steps to 0x0f84
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_ok_dealloc_0f84_at m rb0 rbB spF sretPtr storesPtr pPtr pCap st' out pa sa remCap
        hpl_hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores hfree rfl rfl rfl rfl hp_ptr_ne hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-- `+0x0f64..+0x2c84`: frees `me.name` (`x21=lCap, x28=lPtr`) + `remote.name` (`spF+0x320..0x330`),
then runs `run_ok_memcpy_0f8c_at`. -/
theorem run_ok_cleanup_0f64_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (out : List (BitVec 8)) (pa sa remCap : Nat)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hfree : m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0f64#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗
        regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        RustVecU8Own m.Block (spF + 0x208#64) .full out ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit (spF + 0x208#64) 24 ∗
        ptsToUninit (spF + 0x4d0#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have vf74 := hpl_d.no_veneers cliRunAtom.id 0x0f74
  have hrb : rb =
      { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx28; rw [hsp, hx19, hx20, hx21, hx28]
  rw [hrb]; sym_branch hcbzL
  · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL
    subst hl0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
    sym_bind_regs rbA
    exact Reaches.mono_pre (by sep_perm)
      (run_ok_cleanup_0f78_at m rb0 rbA spF sretPtr storesPtr pPtr pCap st' out pa sa remCap
        hpl_hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores hfree hp63 rfl rfl rfl hsimd)
  · have hl_ne : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
    refine reaches_raw_ne_zero m.Block lPtr hl_ne (by sep_frame; exact Entails.rfl) fun hl_ptr_ne => ?_
    sym_steps to 0x0f74
    sym_call (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa sa hpl_d hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbA
    exact Reaches.mono_pre (by sep_perm)
      (run_ok_cleanup_0f78_at m rb0 rbA spF sretPtr storesPtr pPtr pCap st' out pa sa remCap
        hpl_hrm hpl_d hrt hm hsp_al hsp_bnd hsret hstores hfree hp63
        rfl rfl rfl (runSimdSaved_step hcs hsimd))

end LibsignalBinary.Proofs.Cli.MainRunEpilogue
