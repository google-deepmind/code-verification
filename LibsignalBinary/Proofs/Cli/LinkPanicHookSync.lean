/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Runtime.Atomics

/-!
# Panic Count, Output Capture, & Lock/Unlock Helpers (`Cli.LinkPanicHookSync`)

Verifies the thread-local panic-count, output-capture, and synchronization leaves called by
`std::panicking::panic_with_hook` and `std::panicking::default_hook` in
[LibsignalBinary](../../../README.md):
1. `std::io::stdio::try_set_output_capture(0)` (`OUTPUT_CAPTURE_USED == 0`),
2. `std::panicking::panic_count::increase(true)` (`GLOBAL_PANIC_COUNT: 0 -> 1`,
   `LOCAL_PANIC_COUNT: (0, 0) -> (1, 1)`, returning `2#64`),
3. `std::sys::backtrace::lock`, `oUTLINED_FUNCTION_20` (`MutexGuard::drop`), and
   `oUTLINED_FUNCTION_59` (`RwLockReadGuard::drop`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookSync

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails GotSlotFrozen Reaches
  SepPersistent SepProp StackBelow
  ptsTo ptsToU8 ptsToU32 ptsToU64 regsOwn tpidrOwn
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  aarch64_cas4_acqAtom aarch64_cas4_acq_sym_ok
  aarch64_swp4_relAtom aarch64_swp4_rel_sym_ok
)
open LibsignalBinary.Proofs.Runtime.Defs (
  aarch64Ldadd8Spec_frameX16 aarch64Ldadd8Spec_frameX30
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookPlacement PanicHookChunk0 PanicHookChunk1
  PanicHookChunk2 PanicHookChunk4 PanicHookChunk6
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.Atomics (ldadd8_relax_in_runtime_ctx)
open LibsignalBinary.Generated.PanicHook (
  aarch64_ldadd4_relAtom
  oUTLINED_FUNCTION_20Atom oUTLINED_FUNCTION_59Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_captureAtom
  rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom
  rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement isZeroSlowPathSym
  aarch64Ldadd4Spec_frameX16 aarch64Ldadd4Spec_frameX30 aarch64_ldadd4_rel_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (eq_with_x0 reaches_pure_4th)

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30
  aarch64Ldadd8Spec_frameX16 aarch64Ldadd8Spec_frameX30
  aarch64Ldadd4Spec_frameX16 aarch64Ldadd4Spec_frameX30

/-- Contract for `std::io::stdio::try_set_output_capture(0#64)` when `OUTPUT_CAPTURE_USED == 0#8`. -/
@[expose] def trySetOutputCaptureZeroSpec (pl : LinkPlacement) (dq : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = 0#64⌝ ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) dq 0#8
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = 0#64⌝ ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) dq 0#8

@[local simp] theorem trySetOutputCaptureZeroSpec_frameX16 (pl : LinkPlacement) (dq : Dfrac) :
    (trySetOutputCaptureZeroSpec pl dq).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem trySetOutputCaptureZeroSpec_frameX30 (pl : LinkPlacement) (dq : Dfrac) :
    (trySetOutputCaptureZeroSpec pl dq).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem try_set_output_capture_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_capture")
      ctx (trySetOutputCaptureZeroSpec pl dq) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_captureAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  rw [hplPh.sym_ph_13]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [trySetOutputCaptureZeroSpec, ptsToU8]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = 0#64⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 48 ∗
      ptsTo (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) dq [0#8]))
    (by sep_perm)
  apply Reaches.pure_left; intro hx0
  rw [eq_with_x0 _ 0#64 hx0]
  sym_stack_alloc 48
  sym_steps 15
  sym_stack_free
  sym_ret

/-- Contract for `std::panicking::panic_count::increase(true)` from clean initial counts `0`. -/
@[expose] def panicCountIncreaseSpec (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗
    ptsToU8 (tp + 0x48#64) .full 0#8
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 8 = 2#8⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 1#64 ∗
    ptsToU64 (tp + 0x40#64) .full 1#64 ∗
    ptsToU8 (tp + 0x48#64) .full 1#8

@[local simp] theorem panicCountIncreaseSpec_frameX16 (pl : LinkPlacement) (tp : BitVec 64)
    (dl : Dfrac) (lf : BitVec 8) :
    (panicCountIncreaseSpec pl tp dl lf).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem panicCountIncreaseSpec_frameX30 (pl : LinkPlacement) (tp : BitVec 64)
    (dl : Dfrac) (lf : BitVec 8) :
    (panicCountIncreaseSpec pl tp dl lf).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem panic_count_increase_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increase")
      ctx (panicCountIncreaseSpec pl tp dqLse lseFlag) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_gpc : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hsub_tp : (ctx ∗ tpidrOwn .discarded tp) ⊢ ctx := Carbon.sepConj_elim_left _ _
  have hcode' : (ctx ∗ tpidrOwn .discarded tp) ⊢
      CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom pl :=
    Entails.trans hsub_tp hcode
  have hgot_gpc' : (ctx ∗ tpidrOwn .discarded tp) ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hsub_tp hgot_gpc
  have hldadd8 := AbiCallOk.mono_ctx hsub_tp
    (ldadd8_relax_in_runtime_ctx (onExit := onExit) hplRt hctxRt dqLse lseFlag 0#64)
  have hven := hplPh.no_veneers rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom.id 0x1c
  have hgpc_align :
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT").toNat % 8 = 0 := by
    rw [hplPh.sym_global_panic_count]; exact hplPh.panic_count_align
  rw [hplPh.sym_ph_14]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [panicCountIncreaseSpec, ptsToU8, ptsToU64]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0.truncate 32 = 1#32 ∧ (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ tpidrOwn .discarded tp ∗
        ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
        ptsTo (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full (leBytes64 0#64) ∗
        ptsTo (tp + 0x40#64) .full (leBytes64 0#64) ∗
        ptsTo (tp + 0x48#64) .full [0#8])) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, htp_align, htp_bound⟩
  sym_stack_alloc 32
  sym_steps 7
  sym_call hldadd8
  rw [← Carbon.sepConj_assoc (P := ctx)]
  refine reaches_pure_4th fun ⟨hret_ld, _⟩ => ?_
  rw [eq_with_x0 _ 0#64 hret_ld]
  sym_steps 5
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
  rw [show pl.symAddr "_RNvNCNKNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL" =
      0x40#64 from hplEx.sym_tls_local_panic_count]
  have htp48 : (tp + 0x40#64) + 8#64 = tp + 0x48#64 := by rw [BitVec.add_assoc]; rfl
  sym_steps 12
  have hw19_8 : rb.x0.truncate 8 = 1#8 := by
    have ht := congrArg (BitVec.truncate 8) hx0
    have htr : (rb.x0.truncate 32).truncate 8 = rb.x0.truncate 8 := by
      ext i hi; simp
    rwa [htr] at ht
  sym_stack_free
  sym_ret

/-- Contract for `panic_count::is_zero_slow_path()` reading `[tp + 0x40]` (`LOCAL_PANIC_COUNT`). -/
@[expose] def isZeroSlowPathSpec (tp : BitVec 64) (dq : Dfrac) (cnt : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun _ =>
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + 0x40#64) dq cnt
  post := fun _ rb' =>
    ⌜rb'.x0 = (if cnt == 0#64 then 1#64 else 0#64)⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + 0x40#64) dq cnt

@[local simp] theorem isZeroSlowPathSpec_frameX16 (tp : BitVec 64) (dq : Dfrac) (cnt : BitVec 64) :
    (isZeroSlowPathSpec tp dq cnt).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem isZeroSlowPathSpec_frameX30 (tp : BitVec 64) (dq : Dfrac) (cnt : BitVec 64) :
    (isZeroSlowPathSpec tp dq cnt).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem is_zero_slow_path_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dq : Dfrac) (cnt : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dq cnt) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hsub_tp : ctx ∗ tpidrOwn .discarded tp ⊢ ctx := Carbon.sepConj_elim_left _ _
  have hcode' : ctx ∗ tpidrOwn .discarded tp ⊢ CodeAtomLoaded
      rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom pl :=
    Entails.trans hsub_tp hcode
  rw [show isZeroSlowPathSym =
    "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_path" from rfl,
    hplPh.sym_ph_23]
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [isZeroSlowPathSpec, ptsToU64]
  sym_stack_alloc 16
  sym_steps 7
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
  rw [show pl.symAddr "_RNvNCNKNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL" =
      0x40#64 from hplEx.sym_tls_local_panic_count]
  sym_steps
  sym_stack_free
  sym_ret

/-- Contract for `std::sys::backtrace::lock()` acquiring `LOCK` (`0 -> 1`) during an active panic. -/
@[expose] def backtraceLockSpec (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqGpc dqLpc : Dfrac) (lseFlag poisonByte : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    tpidrOwn .discarded tp ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") dqGpc 1#64 ∗
    ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full poisonByte
  post := fun _ rb' =>
    ⌜rb'.x0 = pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id ∧
      rb'.x1.truncate 32 = 1#32⌝ ∗
    tpidrOwn .discarded tp ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") dqGpc 1#64 ∗
    ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 1#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full poisonByte

@[local simp] theorem backtraceLockSpec_frameX16 (pl : LinkPlacement) (tp : BitVec 64)
    (dl dg dp : Dfrac) (lf pb : BitVec 8) :
    (backtraceLockSpec pl tp dl dg dp lf pb).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem backtraceLockSpec_frameX30 (pl : LinkPlacement) (tp : BitVec 64)
    (dl dg dp : Dfrac) (lf pb : BitVec 8) :
    (backtraceLockSpec pl tp dl dg dp lf pb).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem backtrace_lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64)
    (dqLse dqGpc dqLpc : Dfrac) (lseFlag poisonByte : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dqLpc 1#64)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock")
      ctx (backtraceLockSpec pl tp dqLse dqGpc dqLpc lseFlag poisonByte) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_gpc : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hsub_tp : (ctx ∗ tpidrOwn .discarded tp) ⊢ ctx := Carbon.sepConj_elim_left _ _
  have hcode' : (ctx ∗ tpidrOwn .discarded tp) ⊢
      CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom pl :=
    Entails.trans hsub_tp hcode
  have hgot_gpc' : (ctx ∗ tpidrOwn .discarded tp) ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hsub_tp hgot_gpc
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcas4 := AbiCallOk.mono_ctx hsub_tp (AbiCallOk.mono_ctx hcas4_code
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq))
  have his_zero' := AbiCallOk.mono_ctx hsub_tp his_zero
  have hven1 := hplPh.no_veneers rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom.id 0x20
  have hven2 := hplPh.no_veneers rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom.id 0x78
  have hlock_align := hplPh.bt_lock_align
  rw [hplPh.sym_ph_9]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [backtraceLockSpec]
  sym_stack_alloc 32
  sym_steps 8
  sym_call hcas4
  rw [← Carbon.sepConj_assoc (P := ctx)]
  refine reaches_pure_4th fun ⟨hret_cas, _⟩ => ?_
  rw [eq_with_x0 _ 0#64 hret_cas]
  sym_steps 7
  sym_call his_zero'
  rw [← Carbon.sepConj_assoc (P := ctx)]
  refine reaches_pure_4th fun hret_z => ?_
  rw [eq_with_x0 _ 0#64 hret_z]
  sym_steps 5
  sym_stack_free
  sym_ret

/-- Contract for `oUTLINED_FUNCTION_20` (`drop_glue<MutexGuard<Vec<u8>>>` with `w20 & 1 == 1`). -/
@[expose] def outlined20UnlockSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x19 = pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id ∧
      rb.x20.truncate 32 &&& 1#32 = 1#32⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 1#32
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32

@[local simp] theorem outlined20UnlockSpec_frameX16 (pl : LinkPlacement) (dl : Dfrac) (lf : BitVec 8) :
    (outlined20UnlockSpec pl dl lf).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem outlined20UnlockSpec_frameX30 (pl : LinkPlacement) (dl : Dfrac) (lf : BitVec 8) :
    (outlined20UnlockSpec pl dl lf).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem outlined_20_mutex_unlock_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_20Atom.id) ctx
      (outlined20UnlockSpec pl dqLse lseFlag) := by
  have hcode_out : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_20Atom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hcode_drop : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hswp4_code : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hswp4 := AbiCallOk.mono_ctx hswp4_code
    (aarch64_swp4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hplEx.sym_swp4_rel)
  have hven1 := hplPh.no_veneers oUTLINED_FUNCTION_20Atom.id 0x08
  have hven2 := hplPh.no_veneers
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom.id 0x30
  have hlock_align := hplPh.bt_lock_align
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [outlined20UnlockSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x19 = pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id ∧
      rb.x20.truncate 32 &&& 1#32 = 1#32⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 1#32))
    (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx19, hx20⟩
  sym_steps 2
  sym_jump
  sym_stack_alloc 32
  sym_steps 4
  have hbit0 : ((rb.x20.truncate 32 &&& 1#32).zeroExtend 64).getLsbD 0 = true := by
    rw [hx20]; decide
  sym_branch htbnz
  sym_steps 2
  rw [hx19]
  sym_call hswp4
  refine reaches_pure_4th fun ⟨hret_swp, _⟩ => ?_
  rw [eq_with_x0 _ 1#64 hret_swp]
  sym_steps 5
  sym_stack_free
  sym_ret

/-- Contract for `oUTLINED_FUNCTION_59` (`drop_glue<RwLockReadGuard<Hook>>` releasing read lock `1 -> 0`). -/
@[expose] def outlined59UnlockSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 1#32
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 0#32

@[local simp] theorem outlined59UnlockSpec_frameX16 (pl : LinkPlacement) (dl : Dfrac) (lf : BitVec 8) :
    (outlined59UnlockSpec pl dl lf).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem outlined59UnlockSpec_frameX30 (pl : LinkPlacement) (dl : Dfrac) (lf : BitVec 8) :
    (outlined59UnlockSpec pl dl lf).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem outlined_59_rwlock_unlock_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_59Atom.id) ctx
      (outlined59UnlockSpec pl dqLse lseFlag) := by
  have hcode_out : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_59Atom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hcode_drop : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_hook : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hldadd4_code : ctx ⊢ CodeAtomLoaded aarch64_ldadd4_relAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hldadd4 := AbiCallOk.mono_ctx hldadd4_code
    (aarch64_ldadd4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hplPh.sym_ph_4)
  have hven1 := hplPh.no_veneers oUTLINED_FUNCTION_59Atom.id 0x08
  have hven2 := hplPh.no_veneers
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom.id 0x18
  have hhook_align : (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK").toNat % 4 = 0 := by
    rw [hplPh.sym_ph_15]; have := hplPh.hook_align; omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [outlined59UnlockSpec]
  sym_steps 2
  sym_jump
  sym_stack_alloc 32
  sym_steps 6
  sym_call hldadd4
  refine reaches_pure_4th fun ⟨hret_ld, _⟩ => ?_
  rw [eq_with_x0 _ 1#64 hret_ld]
  sym_steps 8
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Cli.LinkPanicHookSync
