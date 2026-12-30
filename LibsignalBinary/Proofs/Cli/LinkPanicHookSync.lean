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
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64ErasedSteps
import GeneratedLean.VDec.CliV5PhBacktraceLockDecomp
import GeneratedLean.VDec.CliV5PhOutlined20Decomp
import GeneratedLean.VDec.CliV5PhOutlined59Decomp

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
open AtomSep (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails GotSlotFrozen Reaches
  SepPersistent SepProp StackBelow bupd_intro emp emp_sepConj
  ptsTo ptsToU8 ptsToU32 ptsToU64 pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn sepConj_mono_left sepConj_mono_right sepForall_intro sepImp_intro tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId CallConv SymId Val V4CallSpec wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc FrameChunksAbLayout aapcs64CallConv arm64V4Arch
  mkArm64CallConv readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V4.ErasedSteps (
  abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq evalPureOps fnSpecAt_of_abiCallOk_v4
  wpBlockTerm_step_erased wpOps_cons_load_erased wpOps_nil_erased wpOps_skipPure_direct
  wpTerm_tailCall_erased
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty
  fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr1 wpProgTerm_tailCall_ext_gpr0
)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter_noAllocas)
open GeneratedLean.VDec.CliV5PhBacktraceLockDecomp (
  cliPhBacktraceLock_cc cliPhBacktraceLock_ccTable cliPhBacktraceLock_hints
  cliPhBacktraceLock_l2 cliPhBacktraceLock_lowerSoundWith
)
open GeneratedLean.VDec.CliV5PhOutlined20Decomp (
  cliPhOutlined20_cc cliPhOutlined20_ccTable cliPhOutlined20_hints
  cliPhOutlined20_l2 cliPhOutlined20_lowerSoundWith
)
open GeneratedLean.VDec.CliV5PhOutlined59Decomp (
  cliPhOutlined59_cc cliPhOutlined59_ccTable cliPhOutlined59_hints
  cliPhOutlined59_l2 cliPhOutlined59_lowerSoundWith
)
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

#derive_abi_frames trySetOutputCaptureZeroSpec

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

#derive_abi_frames panicCountIncreaseSpec

theorem panic_count_increase_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increase")
      ctx (panicCountIncreaseSpec pl tp dqLse lseFlag) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_gpc : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hsub_tp : (ctx ∗ tpidrOwn .discarded tp) ⊢ ctx := AtomSep.sepConj_elim_left _ _
  have hcode' : (ctx ∗ tpidrOwn .discarded tp) ⊢
      CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom pl :=
    Entails.trans hsub_tp hcode
  have hgot_gpc' : (ctx ∗ tpidrOwn .discarded tp) ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hsub_tp hgot_gpc
  have hldadd8 := AbiCallOk.mono_ctx hsub_tp
    (ldadd8_relax_in_runtime_ctx (onExit := onExit) hplRt hctxRt dqLse lseFlag 0#64 hlse_cpu)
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
  rw [← AtomSep.sepConj_assoc (P := ctx)]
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

#derive_abi_frames isZeroSlowPathSpec

theorem is_zero_slow_path_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dq : Dfrac) (cnt : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dq cnt) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hsub_tp : ctx ∗ tpidrOwn .discarded tp ⊢ ctx := AtomSep.sepConj_elim_left _ _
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

#derive_abi_frames backtraceLockSpec

private theorem ctx_no_veneers {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers hno)

private def btSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id
  | 1 => pl.symAddr "__aarch64_cas4_acq"
  | 2 => pl.gotSlot (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)
  | 3 => pl.symAddr "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended"
  | 4 => pl.symAddr isZeroSlowPathSym
  | _ => pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock"

private def btStackOf : SymId → Nat
  | 1 => 0
  | 3 => 0
  | 4 => 16
  | _ => 48

theorem backtrace_lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64)
    (dqLse dqGpc dqLpc : Dfrac) (lseFlag poisonByte : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dqLpc 1#64)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock")
      ctx (backtraceLockSpec pl tp dqLse dqGpc dqLpc lseFlag poisonByte) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_gpc : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hcas4 := AbiCallOk.mono_ctx
    (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard hcas4_code hlse_cpu)
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  have hlock_align := hplPh.bt_lock_align
  let lockAddr := pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let gpcAddr := pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"
  let gpcGot := pl.gotSlot (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false)
  let ext0 := Arm64EnvCtx.empty (btSymAddr pl) cliPhBacktraceLock_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 btStackOf .sysv :=
    arm64ExtSound_empty (btSymAddr pl) cliPhBacktraceLock_ccTable btStackOf
  have hCc0 : cliPhBacktraceLock_ccTable.lookup 0 = some (aapcs64CallConv 0 2 0 0 false) := by decide +kernel
  have hCc1 : cliPhBacktraceLock_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hCc3 : cliPhBacktraceLock_ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide +kernel
  let casAbiSpec : AbiSpec :=
    { stackNeed := 0
      pre := fun rb =>
        ⌜rb.x0 = 0#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = lockAddr⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32
      post := fun _ rb' =>
        ⌜rb'.x0 = 0#64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 1#32 }
  have hcas4_spec : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx casAbiSpec := by
    intro rb cap hsp hcap
    refine Reaches.mono_pre (P' := ⌜rb.x0 = 0#64 ∧ rb.x1 = 1#64 ∧ rb.x2 = lockAddr⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32))
      (by dsimp only [casAbiSpec]; sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_
    refine Reaches.conseq ?_ (fun _ => ?_) (hcas4 rb cap hsp hcap)
    · dsimp only [VerifiedLibraries.RustStd.aarch64Cas4AcqSpec]; rw [hx2]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left hlock_align Entails.rfl
    · refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [VerifiedLibraries.RustStd.aarch64Cas4AcqSpec, casAbiSpec]
      rw [hx0, hx1, hx2]
      exact pure_sepConj_elim_left fun ⟨hret, _⟩ => pure_sepConj_intro_left hret Entails.rfl
  let casPre : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [0#64, 1#64, lockAddr]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32
  let casPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    ⌜rs.headD 0#64 = 0#64⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 1#32
  have hExt1 := arm64ExtSound_withCall_abiCallOk_gpr
    (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 1) (preFn := casPre) (postFn := casPost)
    hExt0 hCc1 (Nat.le_refl _)
    (fun rb => by
      dsimp only [casPre, casAbiSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
    (fun _ _ => Entails.rfl)
    hcas4_spec
  let izPre : List (BitVec 64) → SepProp := fun _ =>
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + 0x40#64) dqLpc 1#64
  let izPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs =>
    ⌜rs.headD 0#64 = 0#64⌝ ∗ tpidrOwn .discarded tp ∗ ptsToU64 (tp + 0x40#64) dqLpc 1#64
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr
    (sym := 4) (ccId := 3) (nArgs := 2) (nRets := 1) (preFn := izPre) (postFn := izPost)
    hExt1 hCc3 (Nat.le_refl _)
    (fun _ => Entails.rfl)
    (fun _ _ => by dsimp only [isZeroSlowPathSpec, izPost, aapcs64GprVals]; exact Entails.rfl)
    his_zero
  let ext := (ext0.withCall 1 1 (mkV4GprSpec 1 3 1 casPre casPost)).withCall 4 3 (mkV4GprSpec 3 2 1 izPre izPost)
  let P := MidProg.add MidProg.empty 5
    { fn := cliPhBacktraceLock_l2, cc := 0,
      abPred := FrameChunksAbLayout cliPhBacktraceLock_hints.frameSize cliPhBacktraceLock_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext btStackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliPhBacktraceLock_lowerSoundWith onExit pl ctx envCtx 16
      (fun d => btStackOf d.sym) hcode (ctx_no_veneers _ (hplPh.no_veneers _))
      (fun d hd => by
        simp only [cliPhBacktraceLock_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide +kernel)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliPhBacktraceLock_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 1 1 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 3 2 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 4 3 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliPhBacktraceLock_hints, List.mem_singleton] at hmem; subst hmem
        simp [hSym, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl)
      (fun desc hmem => by
        simp only [cliPhBacktraceLock_hints, List.mem_singleton] at hmem; subst hmem
        exact ⟨by simp [hSym, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr], hgot_gpc⟩)
    have hccEq : cliPhBacktraceLock_cc = aapcs64CallConv 0 2 0 0 false := by decide +kernel
    have hsnEq : cliPhBacktraceLock_hints.frameSize + 16 = 48 := by decide +kernel
    rw [hccEq, hsnEq] at hLow
    simpa [btStackOf, ext, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, btSymAddr,
      hplPh.sym_ph_9] using hLow
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 0) (nRets := 2)
    hLinked hCc0 (Nat.le_refl _)
    (fun _ => tpidrOwn .discarded tp ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 gpcAddr dqGpc 1#64 ∗
      ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗ ptsToU32 lockAddr .full 0#32 ∗ ptsToU8 (lockAddr + 4#64) .full poisonByte)
    (fun _ rs => ⌜rs.getD 0 0#64 = lockAddr ∧ (rs.getD 1 0#64).truncate 32 = 1#32⌝ ∗
      tpidrOwn .discarded tp ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 gpcAddr dqGpc 1#64 ∗
      ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗ ptsToU32 lockAddr .full 1#32 ∗ ptsToU8 (lockAddr + 4#64) .full poisonByte)
    (fun _ => Entails.rfl)
    (fun _ rb' => by dsimp only [backtraceLockSpec, aapcs64GprVals]; exact Entails.rfl) ?_
  intro xs hxs
  rcases List.length_eq_zero_iff.mp hxs with rfl
  have hgotPts : ctx ⊢ ptsToU64 gpcGot .discarded gpcAddr := hgot_gpc
  refine Entails.trans (sepConj_mono_left _ hgotPts) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := P) rfl rfl rfl fun ab _ => ?_
  prog_enter
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext) (sym := 1) (cc := 1)
    (nArgs := 3) (preFn := casPre) (postFn := casPost) (xs := [0#64, 1#64, lockAddr])
    rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map_cons, List.map_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        progArch, arm64V4Arch, ProofLib.V4.W.bits]
      rfl)
    rfl
    (F := ptsToU64 gpcGot .discarded gpcAddr ∗ tpidrOwn .discarded tp ∗ ptsToU64 gpcAddr dqGpc 1#64 ∗
      ptsToU64 (tp + 0x40#64) dqLpc 1#64 ∗ ptsToU8 (lockAddr + 4#64) .full poisonByte)
    ?_ (fun r0 => ?_)
  · dsimp only [casPre]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32) ∗ _) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)
  · dsimp only [casPost, List.headD]
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    prog_steps
    rename_i v1 hv1
    cases v1 with
    | int w x1v =>
      cases hv1
      refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext) (sym := 4) (cc := 3)
        (nArgs := 2) (preFn := izPre) (postFn := izPost) (xs := [0#64, x1v])
        rfl (Or.inl ⟨rfl, rfl, rfl⟩)
        (by simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map_cons, List.map_nil,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
        rfl
        (F := ptsToU64 gpcGot .discarded gpcAddr ∗ ptsToU8 lseAddr dqLse lseFlag ∗
          ptsToU64 gpcAddr dqGpc 1#64 ∗ ptsToU32 lockAddr .full 1#32 ∗ ptsToU8 (lockAddr + 4#64) .full poisonByte)
        (by dsimp only [izPre]; sep_perm) (fun r1 => ?_)
      dsimp only [izPost, List.headD]
      refine Entails.trans (Q := ⌜r1 = 0#64⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hr1 => ?_)
      subst hr1
      prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      refine pure_sepConj_intro_left ⟨by simp [progArch, arm64V4Arch, lockAddr]; rfl, rfl⟩ ?_
      sep_cancel
    | _ => cases hv1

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

#derive_abi_frames outlined20UnlockSpec

private def dropMutexGuardPanickingSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id ∧
      rb.x1 = 1#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 1#32
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32

private theorem drop_mutex_guard_panicking_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom.id)
      ctx (dropMutexGuardPanickingSpec pl dqLse lseFlag) := by
  have hcode_drop : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hswp4_code : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hswp4 := AbiCallOk.mono_ctx
    (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard hswp4_code hlse_cpu)
    (aarch64_swp4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hplEx.sym_swp4_rel)
  have hven2 := hplPh.no_veneers
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom.id 0x30
  have hlock_align := hplPh.bt_lock_align
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [dropMutexGuardPanickingSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id ∧ rb.x1 = 1#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 1#32))
    (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1⟩
  sym_stack_alloc 32
  sym_steps 4
  have hbit0 : rb.x1.getLsbD 0 = true := by rw [hx1]; decide
  sym_branch htbnz
  sym_steps 2
  rw [hx0]
  sym_call hswp4
  refine reaches_pure_4th fun ⟨hret_swp, _⟩ => ?_
  rw [eq_with_x0 _ 1#64 hret_swp]
  sym_steps 5
  sym_stack_free
  sym_ret

theorem outlined_20_mutex_unlock_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_20Atom.id) ctx
      (outlined20UnlockSpec pl dqLse lseFlag) := by
  have hcode_out : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_20Atom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hdrop := drop_mutex_guard_panicking_ok (onExit := onExit) dqLse lseFlag hplPh hplEx hctx hlse_cpu
  let lockAddr := pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let dropV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 2 0
      (fun xs => ⌜xs = [lockAddr, 1#64]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 1#32)
      (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32)
  let ext := (Arm64EnvCtx.empty
    (fun _ => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom.id)
    cliPhOutlined20_ccTable).withCall 0 1 dropV4
  have hLow := cliPhOutlined20_lowerSoundWith onExit pl ctx ext 32 (fun _ => 32)
    hcode_out (ctx_no_veneers _ (hplPh.no_veneers _)) (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hlu hsig hcall => by
      simp only [cliPhOutlined20_hints, List.mem_singleton] at hmem; subst hmem
      simp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, or_false] at hcall
      rcases hcall with ⟨_, _, hspec⟩; subst hspec
      have hcc1 : calleeCc = aapcs64CallConv 2 0 0 0 false := by
        have : cliPhOutlined20_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide +kernel
        rw [this] at hlu; exact (Option.some.inj hlu).symm
      subst hcc1
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 2 0 32 .sysv := by
        rw [ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64C 2 0 32 .sysv (by decide) (by decide)] at hsig
        exact (Option.some.inj hsig).symm
      subst hsigEq
      refine ⟨rfl, fnSpecAt_of_abiCallOk_gpr
        (abiSpec := dropMutexGuardPanickingSpec pl dqLse lseFlag)
        (ccId := 1) (nArgs := 2) (nRets := 0) (stackNeed := 32)
        (Nat.le_refl _)
        (fun rb => by
          dsimp only [dropMutexGuardPanickingSpec, aapcs64GprVals]
          exact pure_sepConj_elim_left fun h => by
            simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
        (fun _ _ => Entails.rfl)
        (by
          simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom] using hdrop)⟩)
  let outV4 : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ∃ₛ x19 x20 : BitVec 64, ⌜args = [.int .w64 x19, .int .w64 x20] ∧
          x19 = lockAddr ∧ x20.truncate 32 &&& 1#32 = 1#32⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 1#32
      post := fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 lockAddr .full 0#32 }
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := outV4)
    (by decide +kernel : cliPhOutlined20_hints.frameSize + 32 ≤ 32)
    (fun rb => by
      dsimp only [outlined20UnlockSpec, outV4, readCallConvArgs, cliPhOutlined20_cc,
        Arm64Loc.readMachineRegs, List.map]
      refine pure_sepConj_elim_left fun ⟨h19, h20⟩ => ?_
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb.x19)
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb.x20)
      exact pure_sepConj_intro_left ⟨rfl, h19, h20⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hLow ?_
  intro args ab _
  have hall : ProofLib.Arm64.V4.allocaRes cliPhOutlined20_l2.allocas ab = emp := rfl
  rw [hall, AtomSep.sepConj_emp]
  dsimp only [outV4]
  refine AtomSep.sepExists_elim fun x19 => AtomSep.sepExists_elim fun x20 => ?_
  refine pure_sepConj_elim_left fun ⟨hargs, h19, h20⟩ => ?_
  subst hargs; subst h19
  dsimp only [wpFnTerm]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased
  refine Entails.trans (Q := dropV4.pre _ ∗ emp) ?_
    (wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ dropV4 emp (Or.inl ⟨rfl, rfl, rfl⟩)
      (fun _ => by
        dsimp only [dropV4, mkV4GprSpec]
        rw [emp_sepConj]
        refine ProofLib.Arm64.V4.Bridges.matchGprList_elim2 (Q := fun _ => _) (fun _ _ =>
          ProofLib.Arm64.V4.Bridges.matchGprList_elim0 (Q := fun _ => _) ?_)
        rw [emp_sepConj]
        exact bupd_intro _))
  dsimp only [dropV4, mkV4GprSpec]
  refine Entails.trans (Q := _ ∗ emp) (by sep_perm) (sepConj_mono_left emp ?_)
  have hargsEq :
      ProofLib.V4.envGetList
        (evalPureOps ext.symAddr ab 0#64
          [(ProofLib.V4.CorePureOp.trunc ProofLib.V4.W.w64 ProofLib.V4.W.w32,
              [ProofLib.V4.L2.Fact.resolveAlias []
                    (ProofLib.V4.L2.Fact.resolveAlias [] (ProofLib.V4.L2.Fact.resolveAlias [] 0))].reverse),
            (ProofLib.V4.CorePureOp.const ProofLib.V4.W.w32 1#32, [].reverse),
            (ProofLib.V4.CorePureOp.bin ProofLib.V4.BinOp.and ProofLib.V4.W.w32, [0, 0 + 1].reverse),
            (ProofLib.V4.CorePureOp.zext ProofLib.V4.W.w32 ProofLib.V4.W.w64, [0].reverse),
            (ProofLib.V4.CorePureOp.const ProofLib.V4.W.w64 0#64, [].reverse),
            (ProofLib.V4.CorePureOp.bin ProofLib.V4.BinOp.or ProofLib.V4.W.w64, [1 + 1 + 1 + 1 + 1 + 1, 0].reverse)]
          [Val.int ProofLib.V4.W.w64 lockAddr, Val.int ProofLib.V4.W.w64 x20].reverse)
        [0 + 1 + 1, 0].reverse =
      [.int .w64 lockAddr, .int .w64 1#64] := by
    simp only [evalPureOps, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      ProofLib.V4.evalBinOp, ProofLib.V4.Val.asInt, ProofLib.V4.L2.Fact.resolveAlias,
      ProofLib.V4.L2.Fact.resolveAliasAux, List.length_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, ProofLib.V4.W.bits, BitVec.zero_or, h20]
    rfl
  rw [hargsEq]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- Contract for `oUTLINED_FUNCTION_59` (`drop_glue<RwLockReadGuard<Hook>>` releasing read lock `1 -> 0`). -/
@[expose] def outlined59UnlockSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 1#32
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 0#32

#derive_abi_frames outlined59UnlockSpec

private def dropRwLockReadGuardSpec (pl : LinkPlacement) (dqLse : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK"⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 1#32
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 0#32

private theorem drop_rwlock_read_guard_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom.id)
      ctx (dropRwLockReadGuardSpec pl dqLse lseFlag) := by
  have hcode_drop : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hldadd4_code : ctx ⊢ CodeAtomLoaded aarch64_ldadd4_relAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hldadd4 := AbiCallOk.mono_ctx
    (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard hldadd4_code hlse_cpu)
    (aarch64_ldadd4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hplPh.sym_ph_4)
  have hven2 := hplPh.no_veneers
    rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom.id 0x18
  have hhook_align : (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK").toNat % 4 = 0 := by
    rw [hplPh.sym_ph_15]; have := hplPh.hook_align; omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [dropRwLockReadGuardSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK"⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK") .full 1#32))
    (by sep_perm)
  apply Reaches.pure_left; intro hx0
  sym_stack_alloc 32
  sym_steps 6
  rw [hx0]
  sym_call hldadd4
  refine reaches_pure_4th fun ⟨hret_ld, _⟩ => ?_
  rw [eq_with_x0 _ 1#64 hret_ld]
  sym_steps 8
  sym_stack_free
  sym_ret

private def o59SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.gotSlot (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false)
  | 1 => pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom.id
  | _ => pl.atomAddr oUTLINED_FUNCTION_59Atom.id

theorem outlined_59_rwlock_unlock_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_59Atom.id) ctx
      (outlined59UnlockSpec pl dqLse lseFlag) := by
  have hcode_out : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_59Atom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk1; sep_cancel)
  have hgot_hook : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hdrop := drop_rwlock_read_guard_ok (onExit := onExit) dqLse lseFlag hplPh hctx hlse_cpu
  let hookAddr := pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK"
  let hookGot := pl.gotSlot (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false)
  let lseAddr := pl.symAddr "__aarch64_have_lse_atomics"
  let stackOf : SymId → Nat := fun _ => 32
  let ext0 := Arm64EnvCtx.empty (o59SymAddr pl) cliPhOutlined59_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty (o59SymAddr pl) cliPhOutlined59_ccTable stackOf
  have hCc0 : cliPhOutlined59_ccTable.lookup 0 = some (aapcs64CallConv 0 0 0 0 false) := by decide +kernel
  have hCc1 : cliPhOutlined59_ccTable.lookup 1 = some (aapcs64CallConv 1 0 0 0 false) := by decide +kernel
  let dropPre : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [hookAddr]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 hookAddr .full 1#32
  let dropPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 hookAddr .full 0#32
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr
    (sym := 1) (ccId := 1) (nArgs := 1) (nRets := 0) (preFn := dropPre) (postFn := dropPost)
    hExt0 hCc1 (Nat.le_refl _)
    (fun rb => by
      dsimp only [dropPre, dropRwLockReadGuardSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left (by simpa using h) Entails.rfl)
    (fun _ _ => Entails.rfl) hdrop
  let ext := ext0.withCall 1 1 (mkV4GprSpec 1 1 0 dropPre dropPost)
  let P := MidProg.add MidProg.empty 2
    { fn := cliPhOutlined59_l2, cc := 0,
      abPred := FrameChunksAbLayout cliPhOutlined59_hints.frameSize cliPhOutlined59_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliPhOutlined59_lowerSoundWith onExit pl ctx envCtx 32 (fun _ => 32)
      hcode_out (ctx_no_veneers _ (hplPh.no_veneers _)) (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliPhOutlined59_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, o59SymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
          rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom] using
          hCalls 1 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliPhOutlined59_hints, List.mem_singleton] at hmem; subst hmem
        exact ⟨by simp [hSym, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, o59SymAddr], hgot_hook⟩)
    have hccEq : cliPhOutlined59_cc = aapcs64CallConv 0 0 0 0 false := by decide +kernel
    have hsnEq : cliPhOutlined59_hints.frameSize + 32 = 32 := by decide +kernel
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, o59SymAddr] using hLow
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 0) (nRets := 0)
    hLinked hCc0 (Nat.le_refl _)
    (fun _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 hookAddr .full 1#32)
    (fun _ _ => ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 hookAddr .full 0#32)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs _
  have hgotPts : ctx ⊢ ptsToU64 hookGot .discarded hookAddr := hgot_hook
  refine Entails.trans (sepConj_mono_left _ hgotPts) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := P) rfl rfl rfl fun ab _ => ?_
  prog_enter
  prog_steps_block
  refine wpProgTerm_tailCall_ext_gpr0 (P := P) (ext := ext) (sym := 1) (cc := 1)
    (nArgs := 1) (preFn := dropPre) (postFn := dropPost) (xs := [hookAddr])
    rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (F := ptsToU64 hookGot .discarded hookAddr) ?_ ?_
  · dsimp only [dropPre]; refine Entails.trans (by sep_perm : _ ⊢ (ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 hookAddr .full 1#32) ∗ _) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl)
  · dsimp only [dropPost, ProofLib.Arm64.V4.Bridges.matchGprList]
    sep_cancel

end LibsignalBinary.Proofs.Cli.LinkPanicHookSync
