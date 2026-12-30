/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHook1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Core.V5.MidProg.Tactics
import GeneratedLean.VDec.CliV5RtPanicHandlerCl0Decomp
import GeneratedLean.VDec.CliV5RtRustBeginUnwindDecomp
import GeneratedLean.VDec.CliV5RtPanicFmtDecomp
import GeneratedLean.VDec.CliV5RtPanicConstAddDecomp
import GeneratedLean.VDec.CliV5RtPanicConstSubDecomp
import GeneratedLean.VDec.CliV5RtExpectFailedDecomp

/-!
# Top-Level `std::panicking::panic_with_hook` & `SIGABRT` Contracts (`Cli.LinkPanicHook`)

Verifies `std::panicking::default_hook`, `std::panicking::panic_with_hook`, and the location-aware
`SIGABRT` wrappers (`panic_const_add_loc_ok`, `panic_const_sub_loc_ok`, `option_expect_loc_le1024_ok`,
and `cliPanicLocContracts_of_ctx`) directly on `m.Heap` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkPanicHook

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (cliAbortStderrBanners)
open AtomSep (AbiSpec AbiCallOk BssDataAtomInit CalleeSavedPreserved CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs RWDataAtomInit RODataAtomLoaded Reaches SepPersistent SepProp StackBelow emp fsEntries ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_left sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sigActionsOwn sigMaskOwn sigPendingOwn stackBelow_shrink stderrStream stdoutStream tpidrOwn)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom dataAtomRealizesBytes dataAtomRealizesSlice dataAtomRealizesSlice_bounds relocSiteAt)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (RustStdPanicAbortCtx aarch64Cas4AcqSpec aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30 aarch64_cas4_acqAtom aarch64_cas4_acq_sym_ok lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom rustPanicSpec rust_panic_ok_of_ctx sigabrtAbortPre)
open VerifiedLibraries.RustStd.Pure (MIN_NON_ZERO_CAP_U8 rawVecGrowCap)
open LibsignalBinary.Proofs.Runtime.Defs (endShortBacktraceSym optionExpectFailedSym panicConstAddSym panicConstSubSym panicFmtSym panicWithHookSym rustBeginUnwindSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (CliPanicLocContracts OptionExpectCtx PANIC_HOOK_HEAP_PHYS PANIC_HOOK_HEAP_SLOTS PANIC_HOOK_STACK PanicConstLocationCtx PanicHookChunk0 PanicHookChunk4 PanicHookChunk6 PanicHookLoadedCtx PanicHookPlacement PanicHookWritableInit PanicLocationAt StaticStrAt optionExpectLocSpec panicBannerBytes panicConstLocSpec)
open LibsignalBinary.Generated.PanicHook (lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom rNvNtCsiKaSbYLw9fL_3std9panicking12default_hookAtom rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom)
open LibsignalBinary.Generated.Runtime (lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom str1_1_off271Atom)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement isZeroSlowPathSym tlsLocalPanicCountSym)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron getBacktraceStyleSpec getBacktraceStyleSpec_frameX16 getBacktraceStyleSpec_frameX30 get_backtrace_style_sym_ok reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (exec_abi_tail_jump intro_pure_in_tail_pre step_atom_call_blr)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (locDataRes panicLocationAt_unpack)
open LibsignalBinary.Proofs.Cli.LinkPanicHookHook (payloadAsStrSpec payload_as_str_static_sym_ok payload_as_str_string_sym_ok reaches_bupd_sub reaches_eq_sub)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (align8_add formatStringPayloadGetSpec formatStringPayloadGetSpec_frameX16 formatStringPayloadGetSpec_frameX30 format_string_payload_get_sym_ok reaches_pull_exists_raw reaches_pull_pure_after_regs rodata_slot_both staticStrPayloadGetSpec static_str_payload_get_atom_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (isZeroSlowPathSpec is_zero_slow_path_sym_ok outlined59UnlockSpec outlined59UnlockSpec_frameX16 outlined59UnlockSpec_frameX30 outlined_59_rwlock_unlock_ok panicCountIncreaseSpec panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30 panic_count_increase_sym_ok trySetOutputCaptureZeroSpec trySetOutputCaptureZeroSpec_frameX16 trySetOutputCaptureZeroSpec_frameX30 try_set_output_capture_zero_sym_ok)
open LibsignalBinary.Proofs.Cli.LinkPanicHook1 (UpperPreserved blr_regs_x01 bupd_of_l bupd_pair bv_add_add_c bv_add_sub_c defaultHookClosure0Spec defaultHookClosure0Spec_frameX16 defaultHookClosure0Spec_frameX30 default_hook_closure0_atom_ok hookLockGlobals ptsTo_uninit_len reaches_drop_3rd reaches_drop_4th reaches_drop_ctx_ro reaches_ent_sub reaches_with_pers reaches_with_ro_bytes reaches_with_ro_slot ro_bounds_from_ctx sp_sub_al8 sp_sub_al16 sp_sub_off_al8 sp_sub_off_bnd split_pair_u64)
open ProofLib.V4 (AllocaId CallConvId CallConvTable LeakModel Op SymId V4Block V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64EnvCtx Arm64Loc FrameChunksAbLayout aapcs64CallConv arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers arm64CallConvTableOf arm64V4Arch atomLiveVeneersLoaded_of_relocs checkArm64Atom checkAtomNoTpidr frameChunkAllocaOff frameChunkAllocaOffAux frameChunksAb isLiveAtomOffset)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_empty arm64WpProgOps_call_ext)
open ProofLib.Core.V5 (MidProg midAllocaRes midAllocaResAux progArch wpProgCall_enter wpProgCall_enter_noAllocas)
open GeneratedLean.VDec.CliV5RtPanicHandlerCl0Decomp (cliRtPanicHandlerCl0_cc cliRtPanicHandlerCl0_ccEntries cliRtPanicHandlerCl0_hints cliRtPanicHandlerCl0_l1)
open GeneratedLean.VDec.CliV5RtRustBeginUnwindDecomp (cliRtRustBeginUnwind_cc cliRtRustBeginUnwind_ccTable cliRtRustBeginUnwind_hints cliRtRustBeginUnwind_l2 cliRtRustBeginUnwind_lowerSoundWith)
open GeneratedLean.VDec.CliV5RtPanicFmtDecomp (cliRtPanicFmt_cc cliRtPanicFmt_ccTable cliRtPanicFmt_hints cliRtPanicFmt_l2 cliRtPanicFmt_lowerSoundWith)
open GeneratedLean.VDec.CliV5RtPanicConstAddDecomp (cliRtPanicConstAdd_cc cliRtPanicConstAdd_ccTable cliRtPanicConstAdd_hints cliRtPanicConstAdd_l2 cliRtPanicConstAdd_lowerSoundWith)
open GeneratedLean.VDec.CliV5RtPanicConstSubDecomp (cliRtPanicConstSub_cc cliRtPanicConstSub_ccTable cliRtPanicConstSub_hints cliRtPanicConstSub_l2 cliRtPanicConstSub_lowerSoundWith)
open GeneratedLean.VDec.CliV5RtExpectFailedDecomp (cliRtExpectFailed_cc cliRtExpectFailed_ccTable cliRtExpectFailed_hints cliRtExpectFailed_l2 cliRtExpectFailed_lowerSoundWith)

export LibsignalBinary.Proofs.Cli.LinkPanicHook1 (hookLockGlobals defaultHookClosure0Spec default_hook_closure0_atom_ok)

attribute [local simp] aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30 defaultHookClosure0Spec_frameX16 defaultHookClosure0Spec_frameX30 formatStringPayloadGetSpec_frameX16 formatStringPayloadGetSpec_frameX30 getBacktraceStyleSpec_frameX16 getBacktraceStyleSpec_frameX30 outlined59UnlockSpec_frameX16 outlined59UnlockSpec_frameX30 panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30 trySetOutputCaptureZeroSpec_frameX16 trySetOutputCaptureZeroSpec_frameX30

/-! ## 1. `std::panicking::default_hook` (`stackNeed := 1536`) -/

private theorem split_dh_128 (s : BitVec 64) :
    ptsToUninit s 128 = (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 16 ∗ ptsToUninit (s + 24#64) 16 ∗ ptsToUninit (s + 40#64) 8 ∗ ptsToUninit (s + 48#64) 32 ∗ ptsToUninit (s + 80#64) 16 ∗ ptsToUninit (s + 96#64) 8 ∗ ptsToUninit (s + 104#64) 4 ∗ ptsToUninit (s + 108#64) 1 ∗ ptsToUninit (s + 109#64) 3 ∗ ptsToUninit (s + 112#64) 16) := by
  rw [ptsToUninit_add (addr := s) (m := 8) (n := 120) (by omega), ptsToUninit_add (addr := s + 8#64) (m := 16) (n := 104) (by omega), bv_add_add_c s 8#64 16#64 24#64, ptsToUninit_add (addr := s + 24#64) (m := 16) (n := 88) (by omega), bv_add_add_c s 24#64 16#64 40#64, ptsToUninit_add (addr := s + 40#64) (m := 8) (n := 80) (by omega), bv_add_add_c s 40#64 8#64 48#64, ptsToUninit_add (addr := s + 48#64) (m := 32) (n := 48) (by omega), bv_add_add_c s 48#64 32#64 80#64, ptsToUninit_add (addr := s + 80#64) (m := 16) (n := 32) (by omega), bv_add_add_c s 80#64 16#64 96#64, ptsToUninit_add (addr := s + 96#64) (m := 8) (n := 24) (by omega), bv_add_add_c s 96#64 8#64 104#64, ptsToUninit_add (addr := s + 104#64) (m := 4) (n := 20) (by omega), bv_add_add_c s 104#64 4#64 108#64, ptsToUninit_add (addr := s + 108#64) (m := 1) (n := 19) (by omega), bv_add_add_c s 108#64 1#64 109#64, ptsToUninit_add (addr := s + 109#64) (m := 3) (n := 16) (by omega), bv_add_add_c s 109#64 3#64 112#64]

private theorem reclaim_dh_128 (s : BitVec 64) (b0 b8 b24 b40 b80 b96 b108 b112 : List (BitVec 8))
    (h0 : b0.length = 8) (h8 : b8.length = 16) (h24 : b24.length = 16) (h40 : b40.length = 8) (h80 : b80.length = 16) (h96 : b96.length = 8) (h108 : b108.length = 1) (h112 : b112.length = 16) :
    (ptsTo s .full b0 ∗ ptsTo (s + 8#64) .full b8 ∗ ptsTo (s + 24#64) .full b24 ∗ ptsTo (s + 40#64) .full b40 ∗ ptsToUninit (s + 48#64) 32 ∗ ptsTo (s + 80#64) .full b80 ∗ ptsTo (s + 96#64) .full b96 ∗ ptsToUninit (s + 104#64) 4 ∗ ptsTo (s + 108#64) .full b108 ∗ ptsToUninit (s + 109#64) 3 ∗ ptsTo (s + 112#64) .full b112) ⊢ |==> ptsToUninit s 128 := by
  rw [split_dh_128 s]; exact bupd_pair (ptsTo_uninit_len h0) (bupd_pair (ptsTo_uninit_len h8) (bupd_pair (ptsTo_uninit_len h24) (bupd_pair (ptsTo_uninit_len h40) (bupd_of_l _ (bupd_pair (ptsTo_uninit_len h80) (bupd_pair (ptsTo_uninit_len h96) (bupd_of_l _ (bupd_pair (ptsTo_uninit_len h108) (bupd_of_l _ (ptsTo_uninit_len h112))))))))))

@[expose] def defaultHookSpec (pl : LinkPlacement) (tp infoPtr payDataPtr anyVtable locPtr filePtr msgPtr envpPtr : BitVec 64)
    (fieldOff : Nat) (infoDq dqLse dqPtr dqNull dqGpc dqLpc dqCur dqOc bpDq mdq : Dfrac) (lseFlag poisonByte : BitVec 8) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32) : AbiSpec where
  stackNeed := 1536
  pre := fun rb =>
    ⌜rb.x0 = infoPtr ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 26 ≤ 2 ^ 64 ∧ payDataPtr.toNat % 8 = 0 ∧ payDataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧
      (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 8 ≤ 2 ^ 64 ∧ (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
      locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 infoPtr infoDq payDataPtr ∗ ptsTo (infoPtr + 8#64) infoDq (leBytes64 anyVtable ++ leBytes64 locPtr) ∗ ptsToU8 (infoPtr + 25#64) infoDq 0#8 ∗
    ptsTo (payDataPtr + BitVec.ofNat 64 fieldOff) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
    ptsTo msgPtr mdq msgBytes ∗ locDataRes locPtr filePtr fileBytes line col ∗ hookLockGlobals pl tp dqLse dqGpc dqLpc dqCur bpDq lseFlag poisonByte 1#8 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) dqOc 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr ∗ stderrStream errInit
  post := fun _ _ =>
    ptsToU64 infoPtr infoDq payDataPtr ∗ ptsTo (infoPtr + 8#64) infoDq (leBytes64 anyVtable ++ leBytes64 locPtr) ∗ ptsToU8 (infoPtr + 25#64) infoDq 0#8 ∗
    ptsTo (payDataPtr + BitVec.ofNat 64 fieldOff) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
    ptsTo msgPtr mdq msgBytes ∗ locDataRes locPtr filePtr fileBytes line col ∗ hookLockGlobals pl tp dqLse dqGpc dqLpc dqCur bpDq lseFlag poisonByte 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 3#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) dqOc 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr ∗ stderrStream (errInit ++ panicBannerBytes fileBytes line col msgBytes)
#derive_abi_frames defaultHookSpec

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem default_hook_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp infoPtr payDataPtr anyVtable locPtr filePtr msgPtr envpPtr : BitVec 64) (fieldOff : Nat) (infoDq dqLse dqPtr dqNull dqGpc dqLpc dqCur dqOc bpDq mdq : Dfrac)
    (lseFlag poisonByte : BitVec 8) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp) (hmain : ctx ⊢ AtomSep.isMainThread)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp dqLpc 1#64))
    (hpay_as_str : AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx (payloadAsStrSpec payDataPtr anyVtable msgPtr (BitVec.ofNat 64 msgBytes.length) .full fieldOff)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking12default_hook") ctx
      (defaultHookSpec pl tp infoPtr payDataPtr anyVtable locPtr filePtr msgPtr envpPtr fieldOff infoDq dqLse dqPtr dqNull dqGpc dqLpc dqCur dqOc bpDq mdq lseFlag poisonByte fileBytes msgBytes errInit line col) := by
  rw [hplPh.sym_ph_10]; let dhAtom := rNvNtCsiKaSbYLw9fL_3std9panicking12default_hookAtom
  have hcode : ctx ⊢ CodeAtomLoaded dhAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hven_bs := hplPh.no_veneers dhAtom.id 80; have hven_ps := hplPh.no_veneers dhAtom.id 100
  have hven_oc := hplPh.no_veneers dhAtom.id 132; have hven_c0 := hplPh.no_veneers dhAtom.id 268
  dsimp only [dhAtom] at hcode hven_bs hven_ps hven_oc hven_c0
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [defaultHookSpec, hookLockGlobals]
  apply Reaches.assert_pure (φ := rb.x0 = infoPtr ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 26 ≤ 2 ^ 64 ∧
    payDataPtr.toNat % 8 = 0 ∧ payDataPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧ (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 8 ≤ 2 ^ 64 ∧
    (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
    filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hinfo_al, hinfo_bnd, hpd_al, hpd_bnd, htp40_al, htp40_bnd, htp50_al, htp50_bnd, hloc_al, hloc_bnd, hfile_bnd, hmsg_bnd⟩
  have hinfo8_al := align8_add infoPtr 8 hinfo_al rfl (by omega); sym_stack_alloc 128
  have hs_al8 := sp_sub_al8 128 hsp hsp_bound rfl; have hs8_al := sp_sub_off_al8 128 8 hsp hsp_bound rfl rfl (by decide)
  have hs24_al := sp_sub_off_al8 128 24 hsp hsp_bound rfl rfl (by decide); have hs40_al := sp_sub_off_al8 128 40 hsp hsp_bound rfl rfl (by decide)
  have hs80_al := sp_sub_off_al8 128 80 hsp hsp_bound rfl rfl (by decide); have hs96_al := sp_sub_off_al8 128 96 hsp hsp_bound rfl rfl (by decide)
  have hs112_al := sp_sub_off_al8 128 112 hsp hsp_bound rfl rfl (by decide)
  have hs_bnd8 : (rb.sp - 128#64).toNat + 8 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 128 0 8 hsp_bound (by decide)
  have hs8_bnd16 := sp_sub_off_bnd 128 8 16 hsp_bound (by decide); have hs24_bnd24 := sp_sub_off_bnd 128 24 24 hsp_bound (by decide); have hs108_bnd1 := sp_sub_off_bnd 128 108 1 hsp_bound (by decide)
  (conv => arg 3; rw [split_dh_128 (rb.sp - 128#64)]); dsimp only [ptsToU8, ptsToU64]; sym_steps 7; rw [hx0]
  sym_branch htbz_nb <;> try (exfalso; simp at htbz_nb; done)
  sym_steps 4; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
  rw [show pl.symAddr tlsLocalPanicCountSym = 0x40#64 from hplEx.sym_tls_local_panic_count]
  refine reaches_with_pers htp ?_; sym_steps 3; refine reaches_drop_4th ?_
  sym_branch hbls_lpc <;> try (exfalso; simp at hbls_lpc; done)
  have hgbs := get_backtrace_style_sym_ok (onExit := onExit) dqLse dqPtr dqNull lseFlag envpPtr hplPh hplEx hctxPh hlse_cpu
  dsimp only [getBacktraceStyleSpec, ptsToU8, ptsToU32] at hgbs; sym_call hgbs; have hup1 := UpperPreserved.after_call (UpperPreserved.refl rb) hcs
  apply Reaches.assert_pure (φ := rb_ret.x0.truncate 32 = 2#32) (by sep_frame); intro hw0_bs
  have hw0_b8 : rb_ret.x0.truncate 8 = 2#8 := by have htr : (rb_ret.x0.truncate 32).truncate 8 = rb_ret.x0.truncate 8 := by ext i hi; simp
                                                 rw [← htr, hw0_bs]; rfl
  sym_steps 4; try rw [bv_add_add_c (rb.sp - 128#64) 80#64 28#64 108#64]
  rw [hw0_b8]; sym_call hpay_as_str; have hup2 := UpperPreserved.after_call hup1 hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = msgPtr ∧ rb_ret.x1 = BitVec.ofNat 64 msgBytes.length) (by sep_frame)
  rintro ⟨hx0_ps, hx1_ps⟩; rw [hx0_ps, hx1_ps]; sym_steps 7; try rw [bv_add_add_c (rb.sp - 128#64) 80#64 28#64 108#64]
  have htoc := try_set_output_capture_zero_sym_ok (onExit := onExit) dqOc hplPh hctxPh
  dsimp only [trySetOutputCaptureZeroSpec, ptsToU8] at htoc; sym_call htoc; have hup3 := UpperPreserved.after_call hup2 hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64 ∧ rb_ret.x1 = 0#64) (by sep_frame); rintro ⟨hx0_oc, hx1_oc⟩
  sym_branch htbnz_oc <;> try (exfalso; simp [hx0_oc] at htbnz_oc; done)
  sym_step; sym_branch hcbz_oc <;> try (exfalso; simp [hx1_oc] at hcbz_oc; done)
  sym_steps 4; try rw [show BitVec.ofNat 64 (80 + 31) = 111#64 from rfl]; try rw [bv_add_add_c (rb.sp - 128#64) 80#64 31#64 111#64]
  have hc0 := default_hook_closure0_atom_ok (onExit := onExit) tp ((rb.sp - 128#64) + 24#64) ((rb.sp - 128#64) + 111#64) ((rb.sp - 128#64) + 108#64)
    (rb.sp - 128#64) locPtr filePtr ((rb.sp - 128#64) + 8#64) msgPtr dqLse dqGpc dqLpc dqCur .full .full bpDq mdq lseFlag poisonByte fileBytes msgBytes errInit line col h381_ne0 hplPh hplEx hctxPh hctxEx htp hmain hlse_cpu his_zero
  dsimp only [defaultHookClosure0Spec, hookLockGlobals, ptsToU64, ptsToU32, ptsToU8] at hc0
  rw [bv_add_add_c (rb.sp - 128#64) 24#64 16#64 40#64] at hc0; sym_call hc0; have hup4 := UpperPreserved.after_call hup3 hcs; sym_steps 5
  refine reaches_bupd_sub (by sep_cancel; exact Entails.rfl) (reclaim_dh_128 (rb.sp - 128#64) _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) ?_
  sym_stack_free; dsimp only [hookLockGlobals, ptsToU64, ptsToU32, ptsToU8]; sym_ret
  try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup4.d8_eq, hup4.d9_eq, hup4.d10_eq, hup4.d11_eq, hup4.d12_eq, hup4.d13_eq, hup4.d14_eq, hup4.d15_eq⟩

/-! ## 2. `std::panicking::panic_with_hook` (Terminating via `rust_panic` / `SIGABRT`) -/

private theorem split_pwh_144 (s : BitVec 64) :
    ptsToUninit s 144 = (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 16#64) 16 ∗ ptsToUninit (s + 32#64) 16 ∗ ptsToUninit (s + 48#64) 16 ∗ ptsToUninit (s + 64#64) 8 ∗ ptsToUninit (s + 72#64) 1 ∗ ptsToUninit (s + 73#64) 1 ∗ ptsToUninit (s + 74#64) 6 ∗ ptsToUninit (s + 80#64) 16 ∗ ptsToUninit (s + 96#64) 8 ∗ ptsToUninit (s + 104#64) 8 ∗ ptsToUninit (s + 112#64) 16 ∗ ptsToUninit (s + 128#64) 16) := by
  rw [ptsToUninit_add (addr := s) (m := 8) (n := 136) (by omega), ptsToUninit_add (addr := s + 8#64) (m := 8) (n := 128) (by omega), bv_add_add_c s 8#64 8#64 16#64, ptsToUninit_add (addr := s + 16#64) (m := 16) (n := 112) (by omega), bv_add_add_c s 16#64 16#64 32#64, ptsToUninit_add (addr := s + 32#64) (m := 16) (n := 96) (by omega), bv_add_add_c s 32#64 16#64 48#64, ptsToUninit_add (addr := s + 48#64) (m := 16) (n := 80) (by omega), bv_add_add_c s 48#64 16#64 64#64, ptsToUninit_add (addr := s + 64#64) (m := 8) (n := 72) (by omega), bv_add_add_c s 64#64 8#64 72#64, ptsToUninit_add (addr := s + 72#64) (m := 1) (n := 71) (by omega), bv_add_add_c s 72#64 1#64 73#64, ptsToUninit_add (addr := s + 73#64) (m := 1) (n := 70) (by omega), bv_add_add_c s 73#64 1#64 74#64, ptsToUninit_add (addr := s + 74#64) (m := 6) (n := 64) (by omega), bv_add_add_c s 74#64 6#64 80#64, ptsToUninit_add (addr := s + 80#64) (m := 16) (n := 48) (by omega), bv_add_add_c s 80#64 16#64 96#64, ptsToUninit_add (addr := s + 96#64) (m := 8) (n := 40) (by omega), bv_add_add_c s 96#64 8#64 104#64, ptsToUninit_add (addr := s + 104#64) (m := 8) (n := 32) (by omega), bv_add_add_c s 104#64 8#64 112#64, ptsToUninit_add (addr := s + 112#64) (m := 16) (n := 16) (by omega), bv_add_add_c s 112#64 16#64 128#64]

private theorem reorg_1_2_to_2_1 (s a b c : BitVec 64) : (ptsTo s .full (leBytes64 a) ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) = (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) := by
  rw [ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 b) (bs2 := leBytes64 c) (by simp), show BitVec.ofNat 64 (leBytes64 b).length = 8#64 from rfl, bv_add_add_c s 8#64 8#64 16#64, ← sepConj_assoc, ← show BitVec.ofNat 64 (leBytes64 a).length = 8#64 from rfl, ← ptsTo_append (addr := s) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)]
private theorem reorg_2_1_to_1_2 (s a b c : BitVec 64) : (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) = (ptsToU64 s .full a ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) := (reorg_1_2_to_2_1 s a b c).symm

private theorem and32_ff_eq_two {x : BitVec 64} (h : x.truncate 8 = 2#8) : ((x.truncate 32).zeroExtend 64 &&& 1095216660735#64).truncate 32 = 2#32 := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.val = decide (k.val < 8) := by decide
  have hr8 : ∀ k : Fin 8, (2#8).getLsbD k.val = (2#32).getLsbD k.val := by decide
  have hr32 : ∀ k : Fin 32, ¬ k.val < 8 → (2#32).getLsbD k.val = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hmi := hm ⟨i, hi⟩
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, show i < 64 by omega, decide_true, Bool.true_and, hmi]
  by_cases hlt : i < 8
  · have hx8 := congrArg (fun v : BitVec 8 => v.getLsbD i) h
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and] at hx8; rw [decide_eq_true hlt, Bool.and_true, hx8, hr8 ⟨i, hlt⟩]
  · rw [decide_eq_false hlt, Bool.and_false, hr32 ⟨i, hi⟩ hlt]

@[expose] def payGetSpec (getStack : Nat) (payPtr anyVtable : BitVec 64) (fieldOff : Nat) (mdq : Dfrac) (msgBytes : List (BitVec 8)) (payPre : SepProp) : AbiSpec where
  stackNeed := getStack
  pre := fun rb => ⌜rb.x0 = payPtr⌝ ∗ payPre
  post := fun _ rb' => ⌜rb'.x0 = payPtr ∧ rb'.x1 = anyVtable⌝ ∗ ∃ₛ (msgPtr : BitVec 64) (payPost : SepProp), ⌜msgPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo (payPtr + BitVec.ofNat 64 fieldOff) .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ ptsTo msgPtr mdq msgBytes ∗ payPost
#derive_abi_frames payGetSpec

@[expose] def panicWithHookSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (getStack : Nat) (tp payPtr payVtable locPtr filePtr envpPtr : BitVec 64)
    (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs : Dfrac) (lseFlag poisonByte : BitVec 8) (fileBytes outBytes : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) (payPre : SepProp) : AbiSpec where
  stackNeed := 144 + Nat.max getStack 1536
  pre := fun rb =>
    ⌜rb.x0 = payPtr ∧ rb.x1 = payVtable ∧ rb.x2 = locPtr ∧ rb.x3.truncate 32 = 1#32 ∧ rb.x4.truncate 32 = 0#32 ∧ payPtr.toNat % 8 = 0 ∧ payPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧
      (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64 ∧ (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
      locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes fs, errBytes ∈ cliAbortStderrBanners → fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    payPre ∗ locDataRes locPtr filePtr fileBytes line col ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗ ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗ ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗ ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full poisonByte ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr ∗ ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝
#derive_abi_frames panicWithHookSpec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem panic_with_hook_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (getStack : Nat) (tp payPtr payVtable getFn anyVtable locPtr filePtr envpPtr : BitVec 64) (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs mdq : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes msgBytes outBytes : List (BitVec 8)) (line col : BitVec 32) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) (payPre : SepProp)
    (hban : panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64))
    (hvtable_40 : ctx ⊢ ⌜(payVtable + 40#64).toNat % 8 = 0⌝ ∗ ptsTo (payVtable + 40#64) .discarded (leBytes64 getFn))
    (hget : AbiCallOk onExit getFn ctx (payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre))
    (hpay_as_str : ∀ msgPtr, AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx (payloadAsStrSpec payPtr anyVtable msgPtr (BitVec.ofNat 64 msgBytes.length) .full fieldOff)) :
    AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx
      (panicWithHookSpec onExit pl getStack tp payPtr payVtable locPtr filePtr envpPtr fieldOff dqLse dqPtr dqNull dqTid dqFs lseFlag poisonByte fileBytes outBytes line col acts mask entries payPre) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hook") _ _; rw [hplPh.sym_ph_8]
  let pwhAtom := rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom
  have hcode : ctx ⊢ CodeAtomLoaded pwhAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_hook : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl := Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_inc := hplPh.no_veneers pwhAtom.id 52; have hven_cas := hplPh.no_veneers pwhAtom.id 108; have hven_dh := hplPh.no_veneers pwhAtom.id 168
  have hven_u59 := hplPh.no_veneers pwhAtom.id 228; have hven_rp := hplPh.no_veneers pwhAtom.id 272; have hhook_al8 := hplPh.hook_align
  dsimp only [pwhAtom] at hcode hven_inc hven_cas hven_dh hven_u59 hven_rp
  have hhook_al4 : (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id).toNat % 4 = 0 := by omega
  have hhook8_al := align8_add _ 8 hhook_al8 rfl (by have := hplPh.hook_bound; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicWithHookSpec]
  apply Reaches.assert_pure (φ := rb.x0 = payPtr ∧ rb.x1 = payVtable ∧ rb.x2 = locPtr ∧ rb.x3.truncate 32 = 1#32 ∧ rb.x4.truncate 32 = 0#32 ∧
    payPtr.toNat % 8 = 0 ∧ payPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧ (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64 ∧
    (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
    filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
    (∀ errBytes fs, errBytes ∈ cliAbortStderrBanners → fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hw3, hw4, hpay_al, hpay_bnd, htp40_al, htp40_bnd9, htp50_al, htp50_bnd, hloc_al, hloc_bnd, hfile_bnd, hact, hmask, hexit⟩
  have htp48_bnd : (tp + 0x48#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 8#64 0x48#64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 8 < 2 ^ 64)]; omega
  sym_stack_alloc 144; rw [Nat.add_sub_cancel_left]
  have hs_al16 := sp_sub_al16 144 hsp hsp_bound rfl; have hs8_al := sp_sub_off_al8 144 8 hsp hsp_bound rfl rfl (by decide)
  have hs16_al := sp_sub_off_al8 144 16 hsp hsp_bound rfl rfl (by decide); have hs24_al := sp_sub_off_al8 144 24 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 144 48 hsp hsp_bound rfl rfl (by decide); have hs64_al := sp_sub_off_al8 144 64 hsp hsp_bound rfl rfl (by decide)
  have hs80_al := sp_sub_off_al8 144 80 hsp hsp_bound rfl rfl (by decide); have hs96_al := sp_sub_off_al8 144 96 hsp hsp_bound rfl rfl (by decide)
  have hs112_al := sp_sub_off_al8 144 112 hsp hsp_bound rfl rfl (by decide); have hs128_al := sp_sub_off_al8 144 128 hsp hsp_bound rfl rfl (by decide)
  have hs48_bnd26 := sp_sub_off_bnd 144 48 26 hsp_bound (by decide); have hs72_bnd1 := sp_sub_off_bnd 144 72 1 hsp_bound (by decide); have hs73_bnd1 := sp_sub_off_bnd 144 73 1 hsp_bound (by decide)
  (conv => arg 3; rw [split_pwh_144 (rb.sp - 144#64)]); sym_steps 13; rw [hx0, hx1, hx2, hw3, hw4]; refine reaches_with_pers htp ?_
  let ctx_tp := ctx ∗ tpidrOwn .discarded tp
  have hcode_tp : ctx_tp ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom pl := Entails.trans (sepConj_elim_left ctx _) hcode
  have hinc := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _) (panic_count_increase_sym_ok (onExit := onExit) tp dqLse lseFlag hplPh hplRt hplEx hctxPh hctxRt hlse_cpu)
  sym_call hinc; refine reaches_drop_ctx_ro ?_; refine reaches_pure_4th fun hw0_inc => ?_
  sym_steps 2; rw [and32_ff_eq_two hw0_inc]; sym_branch hbne_inc <;> try (exfalso; simp at hbne_inc; done)
  dsimp only [ptsToU32, ptsToU64, ptsToU8]; sym_steps 3
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  sym_steps 2; sym_branch hbhs_hk <;> try (exfalso; simp at hbhs_hk; done)
  sym_steps 4; rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  have hcas4 := AbiCallOk.mono_ctx (VerifiedLibraries.RustStd.ctx_with_lseFlagGuard hcas4_code hlse_cpu) (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  dsimp only [aarch64Cas4AcqSpec, ptsToU8, ptsToU32] at hcas4; sym_call hcas4
  (conv => arg 3; rw [show (if (0#32 == BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true then BitVec.truncate 32 0#64 + BitVec.truncate 32 1#64 else 0#32) = 1#32 from rfl])
  refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
  sym_step; sym_branch hbne_cas <;> try (exfalso; simp [hx0_cas] at hbne_cas; done)
  sym_step; sym_branch hcbnz_hk <;> try (exfalso; simp at hcbnz_hk; done)
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (reorg_1_2_to_2_1 ((rb.sp - 144#64) + 8#64) payPtr payVtable locPtr) ?_
  rw [bv_add_add_c (rb.sp - 144#64) 8#64 16#64 24#64]; refine reaches_with_ro_slot hvtable_40 fun _ => ?_; sym_steps 3; refine reaches_drop_3rd ?_
  refine step_atom_call_blr (R := ?R_blr1) (off := 140) (rn := .gpr 8#5) (cap := Nat.max getStack 1536)
    (spec := payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre) (hfx30 := payGetSpec_frameX30 _ _ _ _ _ _ _)
    (hpre_perm := ?hpre_blr1) (hcode := hcode) (htarget := rfl) (hsp := hs_al16) (hcap := Nat.le_max_left _ _) (hok := hget) (hcont := ?hk_blr1)
  case hpre_blr1 => dsimp only [payGetSpec]; exact intro_pure_in_tail_pre rfl (by sep_cancel; exact Entails.rfl)
  case hk_blr1 =>
    intro rb_get hcs_get; dsimp only [payGetSpec]; (conv => arg 3; rw [sepConj_assoc ⌜_⌝])
    refine reaches_pure_4th fun ⟨hx0_get, hx1_get⟩ => ?_
    refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun msgPtr => ?_; refine reaches_pull_exists_raw SepProp (by sep_cancel; exact Entails.rfl) fun _payPost => ?_
    refine reaches_pull_pure_after_regs fun hmsg_bnd => ?_; rw [blr_regs_x01 hcs_get hx0_get hx1_get]; dsimp only; sym_steps 6
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 32#64 48#64]; try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 16#64 64#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 8#64 72#64]; try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 7#64 73#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xffffffffffffffe0#64 48#64]; try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff0#64 64#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff8#64 72#64]; try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff9#64 73#64]
    refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (reorg_2_1_to_1_2 ((rb.sp - 144#64) + 48#64) payPtr anyVtable locPtr) ?_
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64]
    have hdh := default_hook_sym_ok (onExit := onExit) tp ((rb.sp - 144#64) + 48#64) payPtr anyVtable locPtr filePtr msgPtr envpPtr
      fieldOff .full dqLse dqPtr dqNull .full .full .full .full .full mdq lseFlag poisonByte fileBytes msgBytes [] line col h381_ne0 hplPh hplEx hctxPh hctxEx htp (Entails.trans hmain AtomSep.singleThreadMode_to_isMainThread) hlse_cpu his_zero (hpay_as_str msgPtr)
    dsimp only [defaultHookSpec, hookLockGlobals, ptsToU64, ptsToU32, ptsToU8] at hdh
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64, bv_add_add_c (rb.sp - 144#64) 48#64 25#64 73#64, List.nil_append] at hdh; sym_call hdh; sym_step
    have hu59 := outlined_59_rwlock_unlock_ok (onExit := onExit) dqLse lseFlag hplPh hctxPh hlse_cpu
    dsimp only [outlined59UnlockSpec, ptsToU8, ptsToU32] at hu59
    rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15] at hu59
    sym_call hu59; sym_steps 4; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
    rw [show pl.symAddr tlsLocalPanicCountSym = 0x40#64 from hplEx.sym_tls_local_panic_count]
    refine reaches_with_pers htp ?_; have htp48 : (tp + 0x40#64) + 8#64 = tp + 0x48#64 := bv_add_add_c tp 0x40#64 8#64 0x48#64
    sym_steps 3; refine reaches_drop_4th ?_; sym_branch htbz_u <;> try (exfalso; simp at htbz_u; done)
    sym_steps 2
    have hctx_abort : ctx ⊢ RustStdPanicAbortCtx pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    let ctx_ab := ctx ∗ AtomSep.singleThreadMode ∗ tpidrOwn .discarded tp
    have hcode_ab : ctx_ab ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom pl :=
      Entails.trans (sepConj_elim_left ctx _) hcode
    have hrp := AbiCallOk.mono_ctx (ctx' := ctx_ab) (sepConj_elim_left ctx _) (rust_panic_ok_of_ctx (onExit := onExit) hplRt.panicAbort hctx_abort tp dqTid dqFs acts mask outBytes (panicBannerBytes fileBytes line col msgBytes) entries)
    dsimp only [rustPanicSpec, sigabrtAbortPre, ptsToU32] at hrp; refine reaches_with_pers htp ?_; refine reaches_with_pers hmain ?_
    refine reaches_ent_sub
      (A := ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (B := ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧ (∀ fs : FsState, fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := panicBannerBytes fileBytes line col msgBytes, fs := fs })⌝ ∗
        ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (by sep_cancel; exact Entails.rfl) (pure_sepConj_intro_left ⟨hact, hmask, fun fs hfs => hexit (panicBannerBytes fileBytes line col msgBytes) fs hban hfs⟩ Entails.rfl) ?_
    sym_call hrp; refine reaches_drop_ctx_ro (reaches_drop_ctx_ro ?_); apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-! ## 3. `PanicHookAbortPre` & Location-Aware `SIGABRT` Entry Wrappers -/

@[expose] def PanicHookAbortPre (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (tp : BitVec 64) : SepProp :=
  ∃ₛ (dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (outBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
    ⌜(tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes fs, errBytes ∈ cliAbortStderrBanners → fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ |==> fsEntries dqFs entries

theorem firstPanic_init_ptsTo (pl : LinkPlacement) :
    RWDataAtomInit rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom pl ⊢ ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 := by
  unfold RWDataAtomInit ptsToU8; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal; change slice.length = 1 ∧ _ at hb
  rcases slice with _ | ⟨b0, _ | ⟨_, _⟩⟩ <;> try (simp at hb; done)
  unfold dataAtomRealizesSlice dataAtomRealizesBytes relocSiteAt rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom at hreal
  dsimp only [List.headD, List.tail, dataAtomRealizesBytes] at hreal
  cases hb0 : (b0 == 1#8)
  · simp [hb0] at hreal
  · rw [beq_iff_eq.mp hb0]; exact Entails.rfl

private theorem rep_add (m n : Nat) : List.replicate (m + n) (0#8 : BitVec 8) = List.replicate m 0#8 ++ List.replicate n 0#8 := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem split_zero_bytes (addr : BitVec 64) (m n : Nat) (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsTo addr .full (List.replicate (m + n) 0#8) = (ptsTo addr .full (List.replicate m 0#8) ∗ ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  rw [rep_add]; simpa [List.length_replicate] using ptsTo_append (addr := addr) (dq := .full) (bs1 := List.replicate m 0#8) (bs2 := List.replicate n 0#8) (by simp; omega)
private theorem split_zero_at (addr : BitVec 64) (k m n : Nat) (hk : k = m + n := by rfl) (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsTo addr .full (List.replicate k 0#8) = (ptsTo addr .full (List.replicate m 0#8) ∗ ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by subst hk; exact split_zero_bytes addr m n hm
private theorem rep8_z : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
private theorem rep4_z : List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 := rfl
private theorem rep1_z : List.replicate 1 (0#8 : BitVec 8) = [0#8] := rfl

private theorem unpack_abort_globals (pl : LinkPlacement) (tp : BitVec 64) (hplPh : PanicHookPlacement pl) :
    (ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl) ⊢
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗ ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗ ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗ ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 := by
  dsimp only [PanicHookWritableInit, BssDataAtomInit]
  rw [hplPh.sym_global_panic_count, show rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.size = 8 from rfl,
    show rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.size = 1 from rfl, show rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.size = 24 from rfl,
    show rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.size = 1 from rfl, show rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.size = 8 from rfl,
    show rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.size = 124 from rfl,
    split_zero_at (tp + 0x40#64) 24 8 16, bv_add_add_c tp 0x40#64 8#64 0x48#64, split_zero_at (tp + 0x48#64) 16 1 15, bv_add_add_c tp 0x48#64 1#64 0x49#64, split_zero_at (tp + 0x49#64) 15 7 8, bv_add_add_c tp 0x49#64 7#64 0x50#64,
    split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) 24 4 20, split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 4#64) 20 4 16, bv_add_add_c (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) 4#64 4#64 8#64, split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) 16 8 8,
    split_zero_at (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) 8 4 4, split_zero_at (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) 4 1 3,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 124 16 108, split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) 108 8 100, bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 16#64 8#64 24#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 24#64) 100 88 12, bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 24#64 88#64 112#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) 12 4 8, bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 112#64 4#64 116#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 116#64) 8 4 4, bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 116#64 4#64 120#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) 4 1 3]
  have hfp := firstPanic_init_ptsTo pl; dsimp only [ptsToU64, ptsToU32, ptsToU8] at hfp ⊢; rw [rep8_z, rep4_z, rep1_z]; sep_cancel
  exact Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ RWDataAtomInit rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom pl ∗ _) (Entails.trans (sepConj_elim_left _ _) hfp)

private def panicHandlerClosure0Spec (hookStack : Nat) (closurePtr argsPtr infoPtr a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 64 + hookStack
  pre := fun rb => ⌜rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗ ptsTo argsPtr .full (leBytes64 a0 ++ leBytes64 a1) ∗ ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ P
  post := fun _ _ => ⌜False⌝
private #derive_abi_frames panicHandlerClosure0Spec

private def esbSpec (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec := { stackNeed := 16 + (64 + hs), pre := (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).pre, post := fun _ _ => ⌜False⌝ }
private #derive_abi_frames esbSpec

private def rbuSpec (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 48 + (16 + (64 + hs))
  pre := fun rb => ⌜rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗ ptsTo ip .full (leBytes64 ap ++ leBytes64 lp) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P
  post := fun _ _ => ⌜False⌝
private #derive_abi_frames rbuSpec

private def panicFmtArgsSpec (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec := { stackNeed := 192 + hs, pre := fun rb => ⌜rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr⌝ ∗ P, post := fun _ _ => ⌜False⌝ }
private #derive_abi_frames panicFmtArgsSpec

private theorem ctx_no_veneers {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (hno : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers hno)

private theorem midAlloca_elim {F Q : SepProp} {ab : AllocaId → BitVec 64}
    {frame sz : Nat} {chunks : List ProofLib.Arm64.V4.FrameChunk}
    (hOff : ProofLib.V4.L1.intToBv64 ((frameChunkAllocaOffAux (-↑frame) 0 chunks).getD (-↑frame)) = -BitVec.ofNat 64 frame)
    (hFrame8 : frame % 8 = 0)
    (hAb : FrameChunksAbLayout frame chunks ab)
    (hk : (ab 0).toNat % 8 = 0 → (ab 0).toNat + sz ≤ 2 ^ 64 → (F ∗ ptsToUninit (ab 0) sz) ⊢ Q) :
    (F ∗ midAllocaRes arm64V4Arch.logic [{ size := sz, align := 16 }] ab) ⊢ Q := by
  rcases hAb with ⟨entrySp, hsp16, hEq⟩
  have hab0 : ab 0 = entrySp - BitVec.ofNat 64 frame := by
    rw [hEq]; dsimp only [frameChunksAb, frameChunkAllocaOff]; rw [hOff, ← BitVec.sub_eq_add_neg]
  have hal8 : (ab 0).toNat % 8 = 0 := by
    rw [hab0, BitVec.toNat_sub]; have := entrySp.isLt; simp only [BitVec.toNat_ofNat]; omega
  have hEqRes : midAllocaRes arm64V4Arch.logic [{ size := sz, align := 16 }] ab =
      (⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) sz) := by
    simp [midAllocaRes, midAllocaResAux, AtomSep.sepConj_emp]
  rw [hEqRes]
  exact Entails.trans (Q := ⌜(ab 0).toNat + sz ≤ 2 ^ 64⌝ ∗ (F ∗ ptsToUninit (ab 0) sz))
    (by sep_perm) (pure_sepConj_elim_left fun hbnd => hk hal8 hbnd)

private def rbuSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr endShortBacktraceSym
  | _ => pl.atomAddr rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom.id

private def pfmtSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustBeginUnwindSym
  | _ => pl.atomAddr rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom.id

private theorem panic_fmt_to_closure0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp) (hplRt : RuntimePlacement pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hcl0 : ∀ cp ap ip, AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx (panicHandlerClosure0Spec hs cp ap ip a0 a1 locPtr P)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (panicFmtArgsSpec hs a0 a1 locPtr P) := by
  have hesb : ∀ cp ap ip, AbiCallOk onExit (pl.symAddr endShortBacktraceSym) ctx (esbSpec hs cp ap ip a0 a1 locPtr P) := by
    intro cp ap ip; rw [hplRt.sym_end_short_backtrace]
    have hcode : ctx ⊢ CodeAtomLoaded rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_end_short_backtrace; have hc := hcl0 cp ap ip; apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [esbSpec, panicHandlerClosure0Spec]
    apply Reaches.assert_pure (φ := rb.x0 = cp ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 24 ≤ 2 ^ 64 ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨_, _, _, _, _, _, _⟩; sym_stack_alloc 16; sym_steps; sym_call hc; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  have hrbu : ∀ ap ip, AbiCallOk onExit (pl.symAddr rustBeginUnwindSym) ctx (rbuSpec hs ap ip a0 a1 locPtr P) := by
    intro ap ip; rw [hplRt.sym_rust_begin_unwind]
    have hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    let esbStack := 16 + (64 + hs)
    let stackOf : SymId → Nat := fun s => if s == 1 then 48 + esbStack else esbStack
    let ext0 := Arm64EnvCtx.empty (rbuSymAddr pl) cliRtRustBeginUnwind_ccTable
    have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
      arm64ExtSound_empty (rbuSymAddr pl) cliRtRustBeginUnwind_ccTable stackOf
    have hCc0 : cliRtRustBeginUnwind_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
    have hCc1 : cliRtRustBeginUnwind_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
    let esbPre : BitVec 64 → List (BitVec 64) → SepProp := fun cp xs =>
      ⌜xs = [cp] ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 24 ≤ 2 ^ 64 ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
      ptsToU64 cp .full ap ∗ ptsTo (cp + 8#64) .full (leBytes64 locPtr ++ leBytes64 ip) ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ P
    let esbPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => ⌜False⌝
    have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64)
      (sym := 0) (ccId := 1) (nArgs := 1) (nRets := 1)
      (abiSpec := fun cp => esbSpec hs cp ap ip a0 a1 locPtr P)
      (preFn := esbPre) (postFn := esbPost)
      hExt0 hCc1 (fun _ => Nat.le_refl _)
      (fun cp rb => by
        dsimp only [esbPre, esbSpec, panicHandlerClosure0Spec, aapcs64GprVals]
        exact pure_sepConj_elim_left fun ⟨hxs, hrest⟩ => by
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs, hrest⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl) (fun cp => hesb cp ap ip)
    let ext := ext0.withCallFam 0 1 (fun cp => mkV4GprSpec 1 1 1 (esbPre cp) (esbPost cp))
    let Prg := MidProg.add MidProg.empty 1
      { fn := cliRtRustBeginUnwind_l2, cc := 0,
        abPred := FrameChunksAbLayout cliRtRustBeginUnwind_hints.frameSize cliRtRustBeginUnwind_hints.chunks }
    have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
      refine (arm64ProgLinked_empty hExt).add hCc0 ?_
      intro envCtx hSym hInd hCc hCalls
      have hLow := cliRtRustBeginUnwind_lowerSoundWith onExit pl ctx envCtx esbStack
        (fun _ => esbStack) hcode
        (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
          have hall : ∀ r ∈ rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom.relocs,
              (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x1c := by decide
          rw [hall r hr hk]; exact hplRt.ven_rust_begin_unwind))
        (fun _ _ => Nat.le_refl _)
        (fun desc calleeCc sig spec hmem hlu hsig hcall => by
          simp only [cliRtRustBeginUnwind_hints, List.mem_singleton] at hmem; subst hmem
          refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, rbuSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 0 1 calleeCc sig spec hlu hsig hcall)
      have hccEq : cliRtRustBeginUnwind_cc = aapcs64CallConv 1 1 0 0 false := by decide +kernel
      have hsnEq : cliRtRustBeginUnwind_hints.frameSize + esbStack = 48 + esbStack := rfl
      rw [hccEq, hsnEq] at hLow
      simpa [stackOf, ext0, Arm64EnvCtx.empty, rbuSymAddr] using hLow
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [ip] ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
        ptsTo ip .full (leBytes64 ap ++ leBytes64 locPtr) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P)
      (fun _ _ => ⌜False⌝)
      (fun rb => by
        dsimp only [rbuSpec, aapcs64GprVals]
        exact pure_sepConj_elim_left fun ⟨hx0, hrest⟩ => pure_sepConj_intro_left ⟨by simp [hx0], hrest⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    refine Entails.trans (Q := ⌜xs = [ip] ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
        (ptsTo ip .full (leBytes64 ap ++ leBytes64 locPtr) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P))
      (by sep_cancel) (pure_sepConj_elim_left fun ⟨hxs, ha_al, ha_bnd, hi_al, hi_bnd⟩ => ?_)
    subst hxs
    rw [split_pair_u64 ip ap locPtr]
    refine wpProgCall_enter (A := arm64V4Arch) (P := Prg) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
    refine midAlloca_elim (frame := 48) (sz := 32) (by decide +kernel) (by decide) hAb fun habAl habBnd => ?_
    have hsplit32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide), bv_add_add_c (ab 0) 8#64 8#64 16#64,
        ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 8) (by decide), bv_add_add_c (ab 0) 16#64 8#64 24#64]
    rw [hsplit32]
    prog_enter
    prog_steps_block
    have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
    simp only [hEnc64]
    have hcpAl : (ab 0 + 8#64).toNat % 8 = 0 := align8_add (ab 0) 8 habAl rfl (by omega)
    have hcpBnd : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 8 < 2 ^ 64)]; omega
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl)
      (hExt := ext0.withCallFam_self 0 1 (fun cp => mkV4GprSpec 1 1 1 (esbPre cp) (esbPost cp)) (ab 0 + 8#64))
      (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 ip .full ap ∗ ptsToU64 (ip + 8#64) .full locPtr) ?_ ?_
    · change _ ⊢ (esbPre (ab 0 + 8#64) [ab 0 + 8#64] ∗ _)
      dsimp only [esbPre]
      rw [bv_add_add_c (ab 0) 8#64 8#64 16#64, split_pair_u64 (ab 0 + 16#64) locPtr ip, bv_add_add_c (ab 0) 16#64 8#64 24#64]
      dsimp only [ptsToU64]
      have hpr : [ab 0 + 8#64] = [ab 0 + 8#64] ∧ (ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
          ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64 :=
        ⟨rfl, hcpAl, hcpBnd, ha_al, ha_bnd, hi_al, hi_bnd⟩
      exact Entails.trans (pure_sepConj_intro_left hpr Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (esbPost (ab 0 + 8#64) [ab 0 + 8#64]) ∗ _) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  rw [hplRt.sym_panic_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  let rbuStack := 48 + (16 + (64 + hs))
  let stackOf : SymId → Nat := fun s => if s == 1 then 192 + hs else rbuStack
  let ext0 := Arm64EnvCtx.empty (pfmtSymAddr pl) cliRtPanicFmt_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty (pfmtSymAddr pl) cliRtPanicFmt_ccTable stackOf
  have hCc0 : cliRtPanicFmt_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hCc1 : cliRtPanicFmt_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
  let rbuPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun ⟨ap, ip⟩ xs =>
    ⌜xs = [ip] ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsTo ip .full (leBytes64 ap ++ leBytes64 locPtr) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P
  let rbuPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := BitVec 64 × BitVec 64)
    (sym := 0) (ccId := 1) (nArgs := 1) (nRets := 1)
    (abiSpec := fun ⟨ap, ip⟩ => rbuSpec hs ap ip a0 a1 locPtr P)
    (preFn := rbuPre) (postFn := rbuPost)
    hExt0 hCc1 (fun _ => Nat.le_refl _)
    (fun ⟨ap, ip⟩ rb => by
      dsimp only [rbuPre, rbuSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun ⟨hxs, hrest⟩ => by
        simp only [List.cons.injEq, and_true] at hxs
        exact pure_sepConj_intro_left ⟨hxs, hrest⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl) (fun ⟨ap, ip⟩ => hrbu ap ip)
  let ext := ext0.withCallFam 0 1 (fun p => mkV4GprSpec 1 1 1 (rbuPre p) (rbuPost p))
  let Prg := MidProg.add MidProg.empty 1
    { fn := cliRtPanicFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout cliRtPanicFmt_hints.frameSize cliRtPanicFmt_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliRtPanicFmt_lowerSoundWith onExit pl ctx envCtx rbuStack
      (fun _ => rbuStack) hcode
      (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
        have hall : ∀ r ∈ rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x24 := by decide
        rw [hall r hr hk]; exact hplRt.ven_panic_fmt))
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliRtPanicFmt_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, pfmtSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 0 1 calleeCc sig spec hlu hsig hcall)
    have hccEq : cliRtPanicFmt_cc = aapcs64CallConv 3 1 0 0 false := by decide +kernel
    have hsnEq : cliRtPanicFmt_hints.frameSize + rbuStack = 192 + hs := by
      dsimp only [cliRtPanicFmt_hints, rbuStack]; omega
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, ext0, Arm64EnvCtx.empty, pfmtSymAddr] using hLow
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked hCc0 (Nat.le_refl _)
    (fun xs => ⌜xs = [a0, a1, locPtr]⌝ ∗ P)
    (fun _ _ => ⌜False⌝)
    (fun rb => by
      dsimp only [panicFmtArgsSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => pure_sepConj_intro_left (by simp [h0, h1, h2]) Entails.rfl)
    (fun _ _ => Entails.rfl) ?_
  intro xs _
  refine Entails.trans (Q := ⌜xs = [a0, a1, locPtr]⌝ ∗ P) (by sep_cancel) (pure_sepConj_elim_left fun hxs => ?_)
  subst hxs
  refine wpProgCall_enter (A := arm64V4Arch) (P := Prg) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
  refine midAlloca_elim (frame := 64) (sz := 48) (by decide +kernel) (by decide) hAb fun habAl habBnd => ?_
  have hsplit48 : ptsToUninit (ab 0) 48 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 2 ∗ ptsToUninit (ab 0 + 42#64) 6) := by
    rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 32) (by decide), bv_add_add_c (ab 0) 8#64 8#64 16#64,
      ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 24) (by decide), bv_add_add_c (ab 0) 16#64 8#64 24#64,
      ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 16) (by decide), bv_add_add_c (ab 0) 24#64 8#64 32#64,
      ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 8) (by decide), bv_add_add_c (ab 0) 32#64 8#64 40#64,
      ptsToUninit_add (addr := ab 0 + 40#64) (m := 2) (n := 6) (by decide), bv_add_add_c (ab 0) 40#64 2#64 42#64]
  rw [hsplit48]
  prog_enter
  prog_steps_block
  have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
  simp only [hEnc64]
  have hapAl : (ab 0 + 8#64).toNat % 8 = 0 := align8_add (ab 0) 8 habAl rfl (by omega)
  have hapBnd : (ab 0 + 8#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 8 < 2 ^ 64)]; omega
  have hipAl : (ab 0 + 24#64).toNat % 8 = 0 := align8_add (ab 0) 24 habAl rfl (by omega)
  have hipBnd : (ab 0 + 24#64).toNat + 18 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + 24 < 2 ^ 64)]; omega
  refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl)
    (hExt := ext0.withCallFam_self 0 1 (fun p => mkV4GprSpec 1 1 1 (rbuPre p) (rbuPost p)) (ab 0 + 8#64, ab 0 + 24#64))
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 42#64) 6) ?_ ?_
  · change _ ⊢ (rbuPre (ab 0 + 8#64, ab 0 + 24#64) [ab 0 + 24#64] ∗ _)
    dsimp only [rbuPre]
    rw [bv_add_add_c (ab 0) 24#64 16#64 40#64,
      split_pair_u64 (ab 0 + 8#64) a0 a1, bv_add_add_c (ab 0) 8#64 8#64 16#64,
      split_pair_u64 (ab 0 + 24#64) (ab 0 + 8#64) locPtr, bv_add_add_c (ab 0) 24#64 8#64 32#64]
    dsimp only [ptsToU64]
    have hpr : [ab 0 + 24#64] = [ab 0 + 24#64] ∧ (ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
        (ab 0 + 24#64).toNat % 8 = 0 ∧ (ab 0 + 24#64).toNat + 18 ≤ 2 ^ 64 :=
      ⟨rfl, hapAl, hapBnd, hipAl, hipBnd⟩
    exact Entails.trans (pure_sepConj_intro_left hpr Entails.rfl) (by sep_perm)
  · intro rets
    change (matchGprList 1 rets (rbuPost (ab 0 + 8#64, ab 0 + 24#64) [ab 0 + 24#64]) ∗ _) ⊢ _
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
      pure_sepConj_elim_left False.elim)

private theorem lsr1_inline_tag {n : Nat} (hn : n < 2 ^ 63) : BitVec.ofNat 64 (2 * n + 1) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega
private theorem inline_tag_bit0 {n : Nat} (_hn : n < 2 ^ 63) : (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, show (0 : Nat) < 64 by decide]
private theorem aligned8_bit0_false {p : BitVec 64} (h : p.toNat % 8 = 0) : p.getLsbD 0 = false := by rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]; simp [Nat.testBit_zero]; omega

private def locHold (locPtr : BitVec 64) (fileBytes : List (BitVec 8)) (line col : BitVec 32) : SepProp :=
  PanicLocationAt locPtr fileBytes line col
private def roBytesHold (p : BitVec 64) (bs : List (BitVec 8)) : SepProp := ptsTo p .discarded bs
private def staticPayPre (payPtr strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp := ptsTo payPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr .discarded bs

private theorem pull_exists_3rd {α : Type} {C R Rest : SepProp} {F : α → SepProp} :
    (C ∗ R ∗ ((∃ₛ x, F x) ∗ Rest)) ⊢ ∃ₛ x, (C ∗ R ∗ (F x ∗ Rest)) := by
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ x, F x) ∗ (C ∗ R ∗ Rest)) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

private theorem reaches_unpack_const_loc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R Rest : SepProp} {msgBytes : List (BitVec 8)} {locPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hk : ∀ fileBytes line col, panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners →
      Reaches onExit pc (C ∗ R ∗ (locHold locPtr fileBytes line col ∗ Rest)) post) :
    Reaches onExit pc (C ∗ R ∗ (PanicConstLocationCtx msgBytes locPtr ∗ Rest)) post := by
  unfold PanicConstLocationCtx
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun fb => ?_)
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun ln => ?_)
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun cl => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜panicBannerBytes fb ln cl msgBytes ∈ cliAbortStderrBanners⌝ ∗ (C ∗ R ∗ (PanicLocationAt locPtr fb ln cl ∗ Rest))) ?_
  exact Reaches.pure_left fun hban => hk fb ln cl hban

private theorem reaches_unpack_option_expect {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R Rest : SepProp} {msgPtr : BitVec 64} {msgLen : Nat} {locPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hk : ∀ msgBytes fileBytes line col,
      msgBytes.length = msgLen →
      panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners →
      msgPtr ≠ 0#64 → msgPtr.toNat + msgBytes.length ≤ 2 ^ 64 → msgBytes.length ≤ 1024 →
      Reaches onExit pc (C ∗ R ∗ (roBytesHold msgPtr msgBytes ∗ locHold locPtr fileBytes line col ∗ Rest)) post) :
    Reaches onExit pc (C ∗ R ∗ (OptionExpectCtx msgPtr msgLen locPtr ∗ Rest)) post := by
  unfold OptionExpectCtx StaticStrAt
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun mb => ?_)
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun fb => ?_)
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun ln => ?_)
  refine Reaches.mono_pre pull_exists_3rd (Reaches.exists_left fun cl => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜mb.length = msgLen ∧ panicBannerBytes fb ln cl mb ∈ cliAbortStderrBanners⌝ ∗ ⌜msgPtr ≠ 0#64 ∧ msgPtr.toNat + mb.length ≤ 2 ^ 64 ∧ mb.length ≤ 1024⌝ ∗ (C ∗ R ∗ (ptsTo msgPtr .discarded mb ∗ PanicLocationAt locPtr fb ln cl ∗ Rest))) ?_
  exact Reaches.pure_left fun ⟨hlen, hban⟩ => Reaches.pure_left fun ⟨hne, hbnd, hle⟩ => hk mb fb ln cl hlen hban hne hbnd hle

private theorem static_pay_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (payPtr strPtr : BitVec 64) (bs : List (BitVec 8)) (hbnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      ctx (payGetSpec 0 payPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) 0 .discarded bs (staticPayPre payPtr strPtr bs)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payGetSpec]
  refine exec_abi_tail_jump (rb0 := rb) (cap := 0) (R := staticPayPre payPtr strPtr bs) (by dsimp only [staticStrPayloadGetSpec]; sep_perm) ?_ hsp (Nat.le_refl 0) (static_str_payload_get_atom_ok payPtr hctxEx) rfl rfl {}
  intro rb' _; dsimp only [staticStrPayloadGetSpec, staticPayPre]; rw [BitVec.add_zero]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ strPtr); refine Entails.trans ?_ (sepExists_intro _ emp); exact pure_sepConj_intro_left hbnd (by sep_perm)

private def fmtPayPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (payPtr closurePtr argsPtr tplPtr faPtr refPtr strPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ptsToU64 payPtr .full 0xffffffffffffffff#64 ∗ ptsToUninit (payPtr + 8#64) 16 ∗ ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr .full argsPtr ∗
  ptsTo argsPtr .full (leBytes64 tplPtr ++ leBytes64 faPtr) ∗ ptsTo tplPtr .discarded [0xc0#8, 0x00#8] ∗
  ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
  ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr .discarded bs ∗ m.Heap pa sa

private theorem expect_cost_le1024 {n pa sa : Nat} (hn : n ≤ 1024) (hpa : PANIC_HOOK_HEAP_PHYS ≤ pa) (hsa : PANIC_HOOK_HEAP_SLOTS ≤ sa) :
    rawVecGrowCap 0 n ≤ MAX_MALLOC_REQ ∧ mallocPhysCost (rawVecGrowCap 0 n) ≤ pa ∧ mallocSlotsCost (rawVecGrowCap 0 n) ≤ sa := by
  dsimp only [PANIC_HOOK_HEAP_PHYS] at hpa; dsimp only [PANIC_HOOK_HEAP_SLOTS] at hsa
  have hcap : rawVecGrowCap 0 n = Nat.max n 8 := by unfold rawVecGrowCap MIN_NON_ZERO_CAP_U8; simp
  rw [hcap]; have hle : Nat.max n 8 ≤ 1024 := Nat.max_le.mpr ⟨hn, by decide⟩; have hlt : Nat.max n 8 < MMAP_THRESHOLD := Nat.lt_of_le_of_lt hle (by decide)
  unfold mallocPhysCost mallocSlotsCost; simp only [hlt, ↓reduceIte]; exact ⟨Nat.le_trans hle (by decide), Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩

private theorem fmt_pay_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (payPtr closurePtr argsPtr tplPtr faPtr refPtr strPtr : BitVec 64) (bs : List (BitVec 8)) (pa sa : Nat)
    (hpay_al : payPtr.toNat % 8 = 0) (hpay_bnd : payPtr.toNat + 32 ≤ 2 ^ 64) (hcl_al : closurePtr.toNat % 8 = 0) (hcl_bnd : closurePtr.toNat + 8 ≤ 2 ^ 64)
    (ha_al : argsPtr.toNat % 8 = 0) (ha_bnd : argsPtr.toNat + 16 ≤ 2 ^ 64) (htpl_bnd : tplPtr.toNat + 2 ≤ 2 ^ 64)
    (hfa_al : faPtr.toNat % 8 = 0) (hfa_bnd : faPtr.toNat + 16 ≤ 2 ^ 64) (href_al : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hlen : bs.length ≤ 1024) (hpa : PANIC_HOOK_HEAP_PHYS ≤ pa) (hsa : PANIC_HOOK_HEAP_SLOTS ≤ sa)
    (hplRt : RuntimePlacement pl) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get")
      ctx (payGetSpec (352 + m.mallocStackNeed) payPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) 8 .full bs (fmtPayPre m payPtr closurePtr argsPtr tplPtr faPtr refPtr strPtr bs pa sa)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payGetSpec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = payPtr⌝ ∗ _) (by sep_cancel; exact Entails.rfl) (Reaches.pure_left fun hx0 => ?_)
  refine exec_abi_tail_jump (rb0 := rb) (cap := 352 + m.mallocStackNeed) (R := emp) ?_ ?_ hsp (Nat.le_refl _)
    (format_string_payload_get_sym_ok m payPtr closurePtr argsPtr tplPtr faPtr refPtr strPtr .full .full .discarded .full .full .discarded bs pa sa hplRt hplPh hplEx hctxRt hctxPh hctxEx hm) rfl rfl {}
  · dsimp only [formatStringPayloadGetSpec, fmtPayPre]
    exact intro_pure_in_tail_pre ⟨hx0, hpay_al, hpay_bnd, hcl_al, hcl_bnd, ha_al, ha_bnd, htpl_bnd, hfa_al, hfa_bnd, href_al, href_bnd, hstr_bnd, by omega, fun _ => expect_cost_le1024 hlen hpa hsa⟩ (by sep_perm)
  · intro rb' _; dsimp only [formatStringPayloadGetSpec]; sep_cancel
    let Keep := ptsToU64 (payPtr + 24#64) .full closurePtr ∗ ptsToU64 closurePtr .full argsPtr ∗ ptsTo argsPtr .full (leBytes64 tplPtr ++ leBytes64 faPtr) ∗ ptsTo tplPtr .discarded [0xc0#8, 0x00#8] ∗
      ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗ ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo strPtr .discarded bs
    refine Entails.trans (by dsimp only [Keep]; sep_perm : _ ⊢ (∃ₛ (capVal ptrVal : BitVec 64) (pa' sa' : Nat) (extra : SepProp),
      ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗ ptsToU64 payPtr .full capVal ∗ ptsTo (payPtr + 8#64) .full (leBytes64 ptrVal ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo ptrVal .full bs ∗ m.Heap pa' sa' ∗ extra) ∗ Keep) ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro capVal; rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptrVal
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'; rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'; rw [sepExists_sepConj_left]; apply sepExists_elim; intro extra
    refine Entails.trans (by sep_cancel; exact Entails.rfl : _ ⊢ ⌜capVal ≠ 0xffffffffffffffff#64 ∧ ptrVal.toNat + bs.length ≤ 2 ^ 64 ∧ pa' ≤ pa ∧ sa' ≤ sa⌝ ∗ _) (pure_sepConj_elim_left fun ⟨_, hpv_bnd, _, _⟩ => ?_)
    refine Entails.trans ?_ (sepExists_intro _ ptrVal)
    refine Entails.trans ?_ (sepExists_intro _ (ptsToU64 payPtr .full capVal ∗ m.Heap pa' sa' ∗ extra ∗ Keep)); exact pure_sepConj_intro_left hpv_bnd (by sep_perm)

private theorem val_decodeLE_w64_take8 (v : BitVec 64) :
    ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 0 (leBytes64 v))) = Val.int ProofLib.V4.W.w64 v := by
  rw [List.drop_zero, List.take_of_length_le (by simp)]
  exact ProofLib.Core.V5.val_decodeLE_leBytes64 v

private theorem val_decodeLE_w8_take1 (b : BitVec 8) :
    ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w8 (List.take 1 (List.drop 0 [b])) = Val.int ProofLib.V4.W.w8 b := rfl

private def killBlocksHints (h : Arm64AtomHints) (deadIds : List Nat) : Arm64AtomHints :=
  { h with blocks := h.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with insnsLen := 0, dead := true } else b }

private def killBlocksFn (fn : V4Fn) (deadIds : List Nat) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i ∈ deadIds then { b with ops := [], term := .unreachable } else b }

private def cl0CcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf (cliRtPanicHandlerCl0_ccEntries ++ [(2, aapcs64CallConv 5 1 0 0 false)])

private def cl0HintsRaw : Arm64AtomHints :=
  { cliRtPanicHandlerCl0_hints with
    callees := cliRtPanicHandlerCl0_hints.callees.map fun d =>
      if d.sym == 1 then { d with ccId := 2 } else d }

private def cl0PatchOp1 : Op → Op
  | .call 1 1 [0, 1] => .call 1 2 [0, 1, 16, 6, 2]
  | op => op

private def cl0PatchOp2 : Op → Op
  | .call 1 1 [11, 12] => .call 1 2 [11, 12, 19, 7, 3]
  | op => op

private def cl0L1Raw : V4Fn :=
  { cliRtPanicHandlerCl0_l1 with
    blocks := cliRtPanicHandlerCl0_l1.blocks.zipIdx.map fun (b, i) =>
      if i == 1 then { b with ops := b.ops.map cl0PatchOp1 }
      else if i == 2 then { b with ops := b.ops.map cl0PatchOp2 }
      else b }

private def cl0Hints : Arm64AtomHints :=
  killBlocksHints cl0HintsRaw [3, 4, 5]

private def cl0L1 : V4Fn :=
  killBlocksFn cl0L1Raw [3, 4, 5]

private theorem cl0Patched_atom_ok :
    checkArm64Atom rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom
      cl0CcTable cl0Hints cl0L1 = true := by
  decide +kernel

private theorem cl0Patched_no_tls : ProofLib.Arm64.V4.fnUsesTlsBase cl0L1 = false := by
  decide +kernel

private def cl0SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom.id
  | 1 => pl.symAddr panicWithHookSym
  | 2 => pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id
  | 3 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 4 => pl.symAddr "_Unwind_Resume"
  | _ => pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id

private theorem cl0_lowerSoundWith {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (envCtx : Arm64EnvCtx) (hookStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl)
    (hplRt : RuntimePlacement pl)
    (hCalls : ∀ (desc : ProofLib.Arm64.V4.Arm64AtomCalleeDesc) (calleeCc : ProofLib.V4.CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ cl0Hints.callees → cl0CcTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc hookStack desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ cl0Hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx envCtx
      (aapcs64CallConv 1 1 0 0 false) (64 + hookStack) .sysv
      (FrameChunksAbLayout cl0Hints.frameSize cl0Hints.chunks) cl0L1 := by
  have hVenLive : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded
      rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom cl0Hints pl := by
    refine Entails.trans (AtomSep.affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hLive => ?_)
    have hall : ∀ r ∈ rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        r.offset = 0x40 ∨ r.offset = 0x6c ∨ r.offset ∈ ([140, 148] : List Nat) := by decide
    rcases hall r hr hk with h40 | h6c | hCold
    · rw [h40]; exact hplRt.ven_panic_handler_hook1
    · rw [h6c]; exact hplRt.ven_panic_handler_hook2
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCold
      rcases hCold with h | h <;> rw [h] at hLive <;>
        simp [isLiveAtomOffset, cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at hLive
  have hLow := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl ctx cl0CcTable
    (aapcs64CallConv 1 1 0 0 false) cl0Hints cl0L1 envCtx hookStack (fun _ => hookStack)
    (by decide +kernel) (fun _ h => h) cl0Patched_no_tls hcode hVenLive cl0Patched_atom_ok
    (fun _ _ => Nat.le_refl _) hCalls
    (hDataRefs := fun _ h => by simp [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at h)
    (hIndStackLe := fun _ h => by simp [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at h)
    (hCallsInd := fun _ _ _ _ _ h => by simp [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at h)
    (hGotPairs := fun _ h => by simp [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at h)
    (hTlsDescRefs := fun _ h => by simp [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] at h)
    (hSyms := hSyms)
  simpa [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints] using hLow

private theorem panic_const_closure0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32)
    (hban : panicBannerBytes fileBytes line col msgAtom.bytes ∈ cliAbortStderrBanners)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size) (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec 1680 closurePtr argsPtr infoPtr (pl.atomAddr msgAtom.id) (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom) (pl := pl) (off := 40) (tgt := .atom rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id 0))
  simp only [LinkPlacement.targetBase, ptsToU64, BitVec.add_zero] at hvt40
  intro rb cap hsp hcap
  refine ro_bounds_from_ctx msgAtom pl hro_msg fun _ hmsg_b48 => ?_
  have hmsg_bnd : (pl.atomAddr msgAtom.id).toNat + msgAtom.bytes.length ≤ 2 ^ 64 := Nat.le_trans (hmsg_sz ▸ hmsg_b48) (by decide)
  have hmsg_pts : ctx ⊢ ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes :=
    Entails.trans hro_msg (AtomSep.roDataAtomLoaded_noRelocs hmsg_rel hmsg_sz)
  dsimp only [panicHandlerClosure0Spec, PanicHookAbortPre, locHold]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩ => ?_)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_
  refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl) fun acts => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun outBytes => ?_
  refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl) fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  refine Reaches.bupd_in_pre (A := |==> fsEntries dqFs entries) (B := fsEntries dqFs entries) (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]; exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]; omega
  let stackOf : SymId → Nat := fun s => if s == 5 then 64 + 1680 else 1680
  let vtable124 := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id
  let ext0 := Arm64EnvCtx.empty (cl0SymAddr pl) cl0CcTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty (cl0SymAddr pl) cl0CcTable stackOf
  have hCc0 : cl0CcTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
  have hCc2 : cl0CcTable.lookup 2 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  let Idx := { p : BitVec 64 // p.toNat % 8 = 0 ∧ p.toNat + 16 ≤ 2 ^ 64 }
  let hkSpec : Idx → AbiSpec := fun p =>
    panicWithHookSpec onExit pl 0 tp p.1 vtable124 locPtr filePtr envpPtr 0 .discarded .discarded .discarded .discarded dqFs
      lseFlag 0#8 fileBytes outBytes line col acts mask entries (staticPayPre p.1 (pl.atomAddr msgAtom.id) msgAtom.bytes)
  let hkPre : Idx → List (BitVec 64) → SepProp := fun p xs =>
    ⌜xs = [p.1, vtable124, locPtr, 1#64, 0#64]⌝ ∗
    staticPayPre p.1 (pl.atomAddr msgAtom.id) msgAtom.bytes ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗ ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗ ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗ ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl .discarded .discarded envpPtr ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
  let hkPost : Idx → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Idx)
    (sym := 1) (ccId := 2) (nArgs := 5) (nRets := 1) (abiSpec := hkSpec) (preFn := hkPre) (postFn := hkPost)
    hExt0 hCc2 (fun _ => by dsimp only [hkSpec, panicWithHookSpec, stackOf]; decide)
    (fun p rb1 => by
      dsimp only [hkPre, hkSpec, panicWithHookSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h
        rcases h with ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, by rw [h3]; decide, by rw [h4]; decide,
          p.2.1, p.2.2, htp40_al, by omega, htp50_al, htp50_bnd, hloc_al, hloc_bnd, hfile_bnd, hact, hmask, hexit⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => panic_with_hook_sym_ok 0 tp p.1 vtable124
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) locPtr filePtr envpPtr 0 .discarded .discarded .discarded .discarded dqFs .discarded lseFlag 0#8
      fileBytes msgAtom.bytes outBytes line col acts mask entries (staticPayPre p.1 (pl.atomAddr msgAtom.id) msgAtom.bytes) hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp hmain hlse_cpu his_zero hvt40
      (static_pay_get_ok p.1 (pl.atomAddr msgAtom.id) msgAtom.bytes hmsg_bnd hctxEx) (fun mp => payload_as_str_static_sym_ok p.1 mp _ .full hplPh hctxPh hctxEx))
  let ext := ext0.withCallFam 1 2 (fun p => mkV4GprSpec 2 5 1 (hkPre p) (hkPost p))
  let Prg := MidProg.add MidProg.empty 5
    { fn := cl0L1, cc := 0, abPred := FrameChunksAbLayout cl0Hints.frameSize cl0Hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cl0_lowerSoundWith (onExit := onExit) envCtx 1680 hcode hplRt
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 1 2 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 3 1 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 4 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          (simp [hSym, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl))
    simpa [stackOf, ext0, Arm64EnvCtx.empty, cl0SymAddr] using hLow
  have hok : AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      { stackNeed := 64 + 1680
        pre := fun rb1 => ⌜rb1.x0 = closurePtr⌝ ∗
          ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
          ptsTo argsPtr .full (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1))) ∗
          ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ locDataRes locPtr filePtr fileBytes line col ∗
          ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
          sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
        post := fun _ _ => ⌜False⌝ } := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 1) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [closurePtr]⌝ ∗
        ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
        ptsTo argsPtr .full (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1))) ∗
        ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ locDataRes locPtr filePtr fileBytes line col ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries)
      (fun _ _ => ⌜False⌝)
      (fun rb1 => by
        dsimp only [aapcs64GprVals]
        exact pure_sepConj_elim_left fun h0 => pure_sepConj_intro_left (by simp [h0]) Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    have hpers : ctx ⊢ (ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
        EmptyEnviron pl .discarded .discarded envpPtr ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) := by
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hmsg_pts ?_)
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hlse ?_)
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono henv htid)
    refine Entails.trans (AtomSep.sepConj_mono_left _ hpers) ?_
    refine Entails.trans (Q := ⌜xs = [closurePtr]⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hxs => ?_)
    subst hxs
    refine Entails.trans (Q := (ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
        BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl) ∗ _)
      (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (unpack_abort_globals pl tp hplPh)) ?_)
    have h16 : ptsTo (infoPtr + 16#64) .full [1#8, 0#8] =
        (ptsTo (infoPtr + 16#64) .full [1#8] ∗ ptsTo (infoPtr + 17#64) .full [0#8]) := by
      simpa [bv_add_add_c infoPtr 16#64 1#64 17#64] using
        ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)
    rw [split_pair_u64 (closurePtr + 8#64) locPtr infoPtr, bv_add_add_c closurePtr 8#64 8#64 16#64,
      split_pair_u64 argsPtr (pl.atomAddr msgAtom.id) (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)), h16]
    refine wpProgCall_enter (A := arm64V4Arch) (P := Prg) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
    refine midAlloca_elim (frame := 64) (sz := 32) (by decide +kernel) (by decide) hAb fun habAl habBnd => ?_
    have hsplit32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16) := by
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide), bv_add_add_c (ab 0) 8#64 8#64 16#64]
    rw [hsplit32]
    dsimp only [ptsToU64]
    prog_enter
    prog_steps
    have hbit : (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1) &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 2 * msgAtom.bytes.length + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod]; omega
    simp only [hbit, bne_iff_ne, ne_eq,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, not_false_eq_true, ↓reduceIte]
    prog_enter
    dsimp only [cl0PatchOp2, List.map]
    prog_steps
    have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
    have hSym2 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 2 = vtable124 := rfl
    simp only [hEnc64, hSym2, lsr1_inline_tag hmsg_lt]
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl)
      (hExt := ext0.withCallFam_self 1 2 (fun p => mkV4GprSpec 2 5 1 (hkPre p) (hkPost p)) ⟨ab 0, habAl, by omega⟩)
      (F := ptsToU64 closurePtr .full argsPtr ∗ ptsToU64 (closurePtr + 8#64) .full locPtr ∗ ptsToU64 (closurePtr + 16#64) .full infoPtr ∗
        ptsToU64 argsPtr .full (pl.atomAddr msgAtom.id) ∗ ptsToU64 (argsPtr + 8#64) .full (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) ∗
        ptsTo (infoPtr + 16#64) .full [1#8] ∗ ptsTo (infoPtr + 17#64) .full [0#8] ∗ ptsToUninit (ab 0 + 16#64) 16) ?_ ?_
    · change _ ⊢ (hkPre ⟨ab 0, habAl, by omega⟩ [ab 0, vtable124, locPtr, 1#64, 0#64] ∗ _)
      dsimp only [hkPre, staticPayPre]
      rw [split_pair_u64 (ab 0) (pl.atomAddr msgAtom.id) (BitVec.ofNat 64 msgAtom.bytes.length)]
      dsimp only [ptsToU64]
      exact Entails.trans (pure_sepConj_intro_left (rfl : [ab 0, vtable124, locPtr, 1#64, 0#64] = _) Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (hkPost ⟨ab 0, habAl, by omega⟩ [ab 0, vtable124, locPtr, 1#64, 0#64]) ∗ _) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hok rb cap hsp hcap)
  refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
        ptsTo argsPtr .full (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1))) ∗
        ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ locDataRes locPtr filePtr fileBytes line col ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries))
    (by sep_cancel) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left hx0 Entails.rfl

private def panicConstSymAddr (pl : LinkPlacement) (msgAtom : ObjDataAtom) (fnAtom : AtomSep.ObjLink.CodeAtom) : SymId → BitVec 64
  | 0 => pl.atomAddr msgAtom.id
  | 1 => pl.symAddr panicFmtSym
  | _ => pl.atomAddr fnAtom.id

theorem panic_const_add_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx (panicConstLocSpec (bytesOfString "attempt to add with overflow") stackNeed locPtr abortPre) := by
  rw [hplRt.sym_panic_const_add]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hmsg221 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.bytes = bytesOfString "attempt to add with overflow" := by decide
  intro rb cap hsp hcap
  dsimp only [panicConstLocSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hst⟩ => ?_)
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr ∗ StackBelow rb.sp cap ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_const_loc fun fileBytes line col hban => ?_
  have hpfmt := panic_fmt_to_closure0 1680 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id) 57#64 locPtr _ hplRt hctxRt
    (panic_const_closure0_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom tp envpPtr locPtr lseFlag fileBytes line col (hmsg221 ▸ hban) hro rfl (by change 28 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hmain hlse hlse_cpu henv his_zero)
  let pfmtStack := 192 + 1680
  let stackOf : SymId → Nat := fun s => if s == 2 then 16 + pfmtStack else pfmtStack
  let symFn := panicConstSymAddr pl lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom
  let ext0 := Arm64EnvCtx.empty symFn cliRtPanicConstAdd_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty symFn cliRtPanicConstAdd_ccTable stackOf
  have hCc0 : cliRtPanicConstAdd_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
  have hCc1 : cliRtPanicConstAdd_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  let pfPre : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id, 57#64, locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)
  let pfPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 1)
    (preFn := pfPre) (postFn := pfPost) hExt0 hCc1 (Nat.le_refl _)
    (fun rb1 => by
      dsimp only [pfPre, panicFmtArgsSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
    (fun _ _ => Entails.rfl) hpfmt
  let ext := ext0.withCall 1 1 (mkV4GprSpec 1 3 1 pfPre pfPost)
  let Prg := MidProg.add MidProg.empty 2
    { fn := cliRtPanicConstAdd_l2, cc := 0,
      abPred := FrameChunksAbLayout cliRtPanicConstAdd_hints.frameSize cliRtPanicConstAdd_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliRtPanicConstAdd_lowerSoundWith onExit pl ctx envCtx pfmtStack (fun _ => pfmtStack) hcode
      (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
        have hall : ∀ r ∈ rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x18 := by decide
        rw [hall r hr hk]; exact hplRt.ven_panic_const_add))
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliRtPanicConstAdd_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symFn, panicConstSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 1 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliRtPanicConstAdd_hints, List.mem_singleton] at hmem; subst hmem
        simp [hSym, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symFn, panicConstSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl)
    have hccEq : cliRtPanicConstAdd_cc = aapcs64CallConv 1 1 0 0 false := by decide +kernel
    have hsnEq : cliRtPanicConstAdd_hints.frameSize + pfmtStack = 16 + pfmtStack := rfl
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, ext0, Arm64EnvCtx.empty, symFn, panicConstSymAddr] using hLow
  have hok : AbiCallOk onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom.id) ctx
      { stackNeed := 16 + pfmtStack
        pre := fun rb1 => ⌜rb1.x0 = locPtr⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)
        post := fun _ _ => ⌜False⌝ } := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
      (fun _ _ => ⌜False⌝)
      (fun rb1 => by dsimp only [aapcs64GprVals]; exact pure_sepConj_elim_left fun h0 => pure_sepConj_intro_left (by simp [h0]) Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    refine Entails.trans (Q := ⌜xs = [locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
      (by sep_cancel) (pure_sepConj_elim_left fun hxs => ?_)
    subst hxs
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := Prg) rfl rfl rfl fun ab _ => ?_
    prog_enter
    prog_steps_block
    have hSym0 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 0 =
        pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id := rfl
    rw [hSym0]
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl) (hExt := Or.inl ⟨rfl, rfl, rfl⟩)
      (F := emp) ?_ ?_
    · change _ ⊢ (pfPre [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id, 57#64, locPtr] ∗ emp)
      dsimp only [pfPre]
      exact Entails.trans (pure_sepConj_intro_left (rfl : [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id, 57#64, locPtr] = _) Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (pfPost [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id, 57#64, locPtr]) ∗ emp) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hok rb cap hsp (by unfold PANIC_HOOK_STACK at hst; dsimp only [pfmtStack]; omega))
  refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (locHold locPtr fileBytes line col ∗ abortPre))
    (by sep_perm) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left hx0 (AtomSep.sepConj_mono_right _ habort)

theorem panic_const_sub_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx (panicConstLocSpec (bytesOfString "attempt to subtract with overflow") stackNeed locPtr abortPre) := by
  rw [hplRt.sym_panic_const_sub]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hmsg228 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.bytes = bytesOfString "attempt to subtract with overflow" := by decide
  intro rb cap hsp hcap
  dsimp only [panicConstLocSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hst⟩ => ?_)
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (PanicConstLocationCtx (bytesOfString "attempt to subtract with overflow") locPtr ∗ StackBelow rb.sp cap ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_const_loc fun fileBytes line col hban => ?_
  have hpfmt := panic_fmt_to_closure0 1680 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id) 67#64 locPtr _ hplRt hctxRt
    (panic_const_closure0_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom tp envpPtr locPtr lseFlag fileBytes line col (hmsg228 ▸ hban) hro rfl (by change 33 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hmain hlse hlse_cpu henv his_zero)
  let pfmtStack := 192 + 1680
  let stackOf : SymId → Nat := fun s => if s == 2 then 16 + pfmtStack else pfmtStack
  let symFn := panicConstSymAddr pl lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom
  let ext0 := Arm64EnvCtx.empty symFn cliRtPanicConstSub_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty symFn cliRtPanicConstSub_ccTable stackOf
  have hCc0 : cliRtPanicConstSub_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
  have hCc1 : cliRtPanicConstSub_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  let pfPre : List (BitVec 64) → SepProp := fun xs =>
    ⌜xs = [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id, 67#64, locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)
  let pfPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 1)
    (preFn := pfPre) (postFn := pfPost) hExt0 hCc1 (Nat.le_refl _)
    (fun rb1 => by
      dsimp only [pfPre, panicFmtArgsSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
    (fun _ _ => Entails.rfl) hpfmt
  let ext := ext0.withCall 1 1 (mkV4GprSpec 1 3 1 pfPre pfPost)
  let Prg := MidProg.add MidProg.empty 2
    { fn := cliRtPanicConstSub_l2, cc := 0,
      abPred := FrameChunksAbLayout cliRtPanicConstSub_hints.frameSize cliRtPanicConstSub_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliRtPanicConstSub_lowerSoundWith onExit pl ctx envCtx pfmtStack (fun _ => pfmtStack) hcode
      (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
        have hall : ∀ r ∈ rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x18 := by decide
        rw [hall r hr hk]; exact hplRt.ven_panic_const_sub))
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliRtPanicConstSub_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symFn, panicConstSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 1 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliRtPanicConstSub_hints, List.mem_singleton] at hmem; subst hmem
        simp [hSym, ext0, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty, symFn, panicConstSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl)
    have hccEq : cliRtPanicConstSub_cc = aapcs64CallConv 1 1 0 0 false := by decide +kernel
    have hsnEq : cliRtPanicConstSub_hints.frameSize + pfmtStack = 16 + pfmtStack := rfl
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, ext0, Arm64EnvCtx.empty, symFn, panicConstSymAddr] using hLow
  have hok : AbiCallOk onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom.id) ctx
      { stackNeed := 16 + pfmtStack
        pre := fun rb1 => ⌜rb1.x0 = locPtr⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)
        post := fun _ _ => ⌜False⌝ } := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
      (fun _ _ => ⌜False⌝)
      (fun rb1 => by dsimp only [aapcs64GprVals]; exact pure_sepConj_elim_left fun h0 => pure_sepConj_intro_left (by simp [h0]) Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    refine Entails.trans (Q := ⌜xs = [locPtr]⌝ ∗ (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
      (by sep_cancel) (pure_sepConj_elim_left fun hxs => ?_)
    subst hxs
    refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := Prg) rfl rfl rfl fun ab _ => ?_
    prog_enter
    prog_steps_block
    have hSym0 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 0 =
        pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id := rfl
    rw [hSym0]
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl) (hExt := Or.inl ⟨rfl, rfl, rfl⟩)
      (F := emp) ?_ ?_
    · change _ ⊢ (pfPre [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id, 67#64, locPtr] ∗ emp)
      dsimp only [pfPre]
      exact Entails.trans (pure_sepConj_intro_left (rfl : [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id, 67#64, locPtr] = _) Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (pfPost [pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id, 67#64, locPtr]) ∗ emp) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hok rb cap hsp (by unfold PANIC_HOOK_STACK at hst; dsimp only [pfmtStack]; omega))
  refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (locHold locPtr fileBytes line col ∗ abortPre))
    (by sep_perm) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left hx0 (AtomSep.sepConj_mono_right _ habort)

private theorem expect_closure0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr faPtr refPtr msgPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (msgBytes fileBytes : List (BitVec 8)) (line col : BitVec 32) (pa sa : Nat)
    (hban : panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners)
    (hfa_al : faPtr.toNat % 8 = 0) (hfa_bnd : faPtr.toNat + 16 ≤ 2 ^ 64) (href_al : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + msgBytes.length ≤ 2 ^ 64) (hlen : msgBytes.length ≤ 1024) (hpa : PANIC_HOOK_HEAP_PHYS ≤ pa) (hsa : PANIC_HOOK_HEAP_SLOTS ≤ sa)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec (144 + Nat.max (352 + m.mallocStackNeed) 1536) closurePtr argsPtr infoPtr (pl.atomAddr str1_1_off271Atom.id) faPtr locPtr
        (ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
          ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro_271 : ctx ⊢ RODataAtomLoaded str1_1_off271Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom) (pl := pl) (off := 40) (tgt := .sym "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get" false))
  simp only [LinkPlacement.targetBase, ptsToU64] at hvt40
  intro rb cap hsp hcap
  refine ro_bounds_from_ctx str1_1_off271Atom pl hro_271 fun _ h271_b48 => ?_
  have h271_bnd : (pl.atomAddr str1_1_off271Atom.id).toNat + 2 ≤ 2 ^ 64 := by
    change (pl.atomAddr str1_1_off271Atom.id).toNat + 2 ≤ 2 ^ 48 at h271_b48; omega
  have h271_pts : ctx ⊢ ptsTo (pl.atomAddr str1_1_off271Atom.id) .discarded [0xc0#8, 0x00#8] :=
    Entails.trans hro_271 (AtomSep.roDataAtomLoaded_noRelocs rfl rfl)
  dsimp only [panicHandlerClosure0Spec, PanicHookAbortPre, locHold]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩ => ?_)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_
  refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl) fun acts => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun outBytes => ?_
  refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl) fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  refine Reaches.bupd_in_pre (A := |==> fsEntries dqFs entries) (B := fsEntries dqFs entries) (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]; exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]; omega
  let hookStack := 144 + Nat.max (352 + m.mallocStackNeed) 1536
  let stackOf : SymId → Nat := fun s => if s == 5 then 64 + hookStack else hookStack
  let vtable125 := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom.id
  let ext0 := Arm64EnvCtx.empty (cl0SymAddr pl) cl0CcTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty (cl0SymAddr pl) cl0CcTable stackOf
  have hCc0 : cl0CcTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel
  have hCc2 : cl0CcTable.lookup 2 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  let Idx := { p : BitVec 64 // p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 }
  let hkSpec : Idx → AbiSpec := fun p =>
    panicWithHookSpec onExit pl (352 + m.mallocStackNeed) tp p.1 vtable125 locPtr filePtr envpPtr 8 .discarded .discarded .discarded .discarded dqFs
      lseFlag 0#8 fileBytes outBytes line col acts mask entries
      (fmtPayPre m p.1 closurePtr argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa)
  let hkPre : Idx → List (BitVec 64) → SepProp := fun p xs =>
    ⌜xs = [p.1, vtable125, locPtr, 1#64, 0#64]⌝ ∗
    fmtPayPre m p.1 closurePtr argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa ∗
    locDataRes locPtr filePtr fileBytes line col ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗ ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗ ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗ ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗ ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl .discarded .discarded envpPtr ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
  let hkPost : Idx → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Idx)
    (sym := 1) (ccId := 2) (nArgs := 5) (nRets := 1) (abiSpec := hkSpec) (preFn := hkPre) (postFn := hkPost)
    hExt0 hCc2 (fun _ => Nat.le_refl _)
    (fun p rb1 => by
      dsimp only [hkPre, hkSpec, panicWithHookSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h
        rcases h with ⟨h0, h1, h2, h3, h4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, by rw [h3]; decide, by rw [h4]; decide,
          p.2.1, by omega, htp40_al, by omega, htp50_al, htp50_bnd, hloc_al, hloc_bnd, hfile_bnd, hact, hmask, hexit⟩ Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => panic_with_hook_sym_ok (352 + m.mallocStackNeed) tp p.1 vtable125
      (pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get")
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) locPtr filePtr envpPtr 8 .discarded .discarded .discarded .discarded dqFs .full lseFlag 0#8
      fileBytes msgBytes outBytes line col acts mask entries
      (fmtPayPre m p.1 closurePtr argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa)
      hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp hmain hlse_cpu his_zero hvt40
      (fmt_pay_get_ok m p.1 closurePtr argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa p.2.1 p.2.2 hcl_al (by omega) ha_al ha_bnd h271_bnd hfa_al hfa_bnd href_al href_bnd hmsg_bnd hlen hpa hsa hplRt hplPh hplEx hctxRt hctxPh hctxEx hm)
      (fun mp => payload_as_str_string_sym_ok p.1 mp _ .full hplPh hctxPh))
  let ext := ext0.withCallFam 1 2 (fun p => mkV4GprSpec 2 5 1 (hkPre p) (hkPost p))
  let Prg := MidProg.add MidProg.empty 5
    { fn := cl0L1, cc := 0, abPred := FrameChunksAbLayout cl0Hints.frameSize cl0Hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cl0_lowerSoundWith (onExit := onExit) envCtx hookStack hcode hplRt
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints, List.map, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 1 2 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 3 1 calleeCc sig spec hlu hsig hcall
        · refine ⟨rfl, ?_⟩
          simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 4 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cl0Hints, cl0HintsRaw, killBlocksHints, cliRtPanicHandlerCl0_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          (simp [hSym, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, cl0SymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl))
    simpa [stackOf, ext0, Arm64EnvCtx.empty, cl0SymAddr] using hLow
  have hok : AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      { stackNeed := 64 + hookStack
        pre := fun rb1 => ⌜rb1.x0 = closurePtr⌝ ∗
          ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
          ptsTo argsPtr .full (leBytes64 (pl.atomAddr str1_1_off271Atom.id) ++ leBytes64 faPtr) ∗
          ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗
          ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
          ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
          roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locDataRes locPtr filePtr fileBytes line col ∗
          ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
          sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
        post := fun _ _ => ⌜False⌝ } := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 5) (ccId := 0) (nArgs := 1) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [closurePtr]⌝ ∗
        ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
        ptsTo argsPtr .full (leBytes64 (pl.atomAddr str1_1_off271Atom.id) ++ leBytes64 faPtr) ∗
        ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗
        ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
        ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
        roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locDataRes locPtr filePtr fileBytes line col ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries)
      (fun _ _ => ⌜False⌝)
      (fun rb1 => by dsimp only [aapcs64GprVals]; exact pure_sepConj_elim_left fun h0 => pure_sepConj_intro_left (by simp [h0]) Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    have hpers : ctx ⊢ (ptsTo (pl.atomAddr str1_1_off271Atom.id) .discarded [0xc0#8, 0x00#8] ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
        EmptyEnviron pl .discarded .discarded envpPtr ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) := by
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono h271_pts ?_)
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hlse ?_)
      refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono henv htid)
    refine Entails.trans (AtomSep.sepConj_mono_left _ hpers) ?_
    refine Entails.trans (Q := ⌜xs = [closurePtr]⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left fun hxs => ?_)
    subst hxs
    refine Entails.trans (Q := (ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
        BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl) ∗ _)
      (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ (unpack_abort_globals pl tp hplPh)) ?_)
    have h16 : ptsTo (infoPtr + 16#64) .full [1#8, 0#8] =
        (ptsTo (infoPtr + 16#64) .full [1#8] ∗ ptsTo (infoPtr + 17#64) .full [0#8]) := by
      simpa [bv_add_add_c infoPtr 16#64 1#64 17#64] using
        ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)
    rw [split_pair_u64 (closurePtr + 8#64) locPtr infoPtr, bv_add_add_c closurePtr 8#64 8#64 16#64,
      split_pair_u64 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr, h16]
    refine wpProgCall_enter (A := arm64V4Arch) (P := Prg) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
    refine midAlloca_elim (frame := 64) (sz := 32) (by decide +kernel) (by decide) hAb fun habAl habBnd => ?_
    have hsplit32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64) (m := 16) (n := 8) (by decide), bv_add_add_c (ab 0) 8#64 16#64 24#64]
    rw [hsplit32]
    dsimp only [ptsToU64]
    prog_enter
    prog_steps
    have hbit : (faPtr &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod]
      simp only [BitVec.toNat_ofNat]; omega
    simp only [hbit, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    dsimp only [cl0PatchOp1, List.map]
    prog_steps
    have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
    have hSym0 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 0 = vtable125 := rfl
    simp only [hEnc64, hSym0]
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl)
      (hExt := ext0.withCallFam_self 1 2 (fun p => mkV4GprSpec 2 5 1 (hkPre p) (hkPost p)) ⟨ab 0, habAl, habBnd⟩)
      (F := ptsToU64 (closurePtr + 8#64) .full locPtr ∗ ptsToU64 (closurePtr + 16#64) .full infoPtr ∗
        ptsTo (infoPtr + 16#64) .full [1#8] ∗ ptsTo (infoPtr + 17#64) .full [0#8]) ?_ ?_
    · change _ ⊢ (hkPre ⟨ab 0, habAl, habBnd⟩ [ab 0, vtable125, locPtr, 1#64, 0#64] ∗ _)
      dsimp only [hkPre, fmtPayPre, roBytesHold]
      rw [split_pair_u64 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr]
      dsimp only [ptsToU64]
      exact Entails.trans (pure_sepConj_intro_left (rfl : [ab 0, vtable125, locPtr, 1#64, 0#64] = _) Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (hkPost ⟨ab 0, habAl, habBnd⟩ [ab 0, vtable125, locPtr, 1#64, 0#64]) ∗ _) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hok rb cap hsp hcap)
  refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToU64 closurePtr .full argsPtr ∗ ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
        ptsTo argsPtr .full (leBytes64 (pl.atomAddr str1_1_off271Atom.id) ++ leBytes64 faPtr) ∗
        ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗
        ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
        ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
        roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locDataRes locPtr filePtr fileBytes line col ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗ PanicHookWritableInit pl ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries))
    (by sep_cancel) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left hx0 Entails.rfl

private def expectFailedSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr { unit := "core_cli", idx := 40 }
  | 1 => pl.atomAddr { unit := "core_cli", idx := 104 }
  | 2 => pl.symAddr panicFmtSym
  | _ => pl.atomAddr rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom.id

theorem option_expect_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx (optionExpectLocSpec m.Heap stackNeed msgPtr msgLen locPtr pa sa abortPre) := by
  rw [hplRt.sym_option_expect_failed]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  let hs := 144 + Nat.max (352 + m.mallocStackNeed) 1536
  intro rb cap hsp hcap
  dsimp only [optionExpectLocSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed ∧ PANIC_HOOK_HEAP_PHYS ≤ pa ∧ PANIC_HOOK_HEAP_SLOTS ≤ sa⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hst, hpa, hsa⟩ => ?_)
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (OptionExpectCtx msgPtr msgLen locPtr ∗ StackBelow rb.sp cap ∗ m.Heap pa sa ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_option_expect fun msgBytes fileBytes line col hmb_len hban _ hmb_bnd hlen => ?_
  subst hmb_len
  have hmax : Nat.max (352 + m.mallocStackNeed) 1536 ≤ 8544 := Nat.max_le.mpr ⟨by have := m.mallocStackNeed_le; omega, by decide⟩
  let pfmtStack := 192 + hs
  let stackOf : SymId → Nat := fun s => if s == 3 then 48 + pfmtStack else pfmtStack
  let ext0 := Arm64EnvCtx.empty (expectFailedSymAddr pl) cliRtExpectFailed_ccTable
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty (expectFailedSymAddr pl) cliRtExpectFailed_ccTable stackOf
  have hCc0 : cliRtExpectFailed_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hCc1 : cliRtExpectFailed_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  let Idx := { p : BitVec 64 // p.toNat % 8 = 0 ∧ p.toNat + 32 ≤ 2 ^ 64 }
  let pfPre : Idx → List (BitVec 64) → SepProp := fun p xs =>
    ⌜xs = [pl.atomAddr str1_1_off271Atom.id, p.1 + 16#64, locPtr]⌝ ∗
    ptsTo (p.1 + 16#64) .full (leBytes64 p.1 ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
    ptsTo p.1 .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
    roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp
  let pfPost : Idx → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ => ⌜False⌝
  have hExt := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Idx)
    (sym := 2) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => panicFmtArgsSpec hs (pl.atomAddr str1_1_off271Atom.id) (p.1 + 16#64) locPtr
      (ptsTo (p.1 + 16#64) .full (leBytes64 p.1 ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
        ptsTo p.1 .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗
        roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
    (preFn := pfPre) (postFn := pfPost) hExt0 hCc1 (fun _ => Nat.le_refl _)
    (fun p rb1 => by
      dsimp only [pfPre, panicFmtArgsSpec, aapcs64GprVals]
      exact pure_sepConj_elim_left fun h => by
        simp only [List.cons.injEq, and_true] at h; exact pure_sepConj_intro_left h Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (fun p => panic_fmt_to_closure0 hs (pl.atomAddr str1_1_off271Atom.id) (p.1 + 16#64) locPtr _ hplRt hctxRt
      (expect_closure0_ok m tp envpPtr (p.1 + 16#64) p.1 msgPtr locPtr lseFlag msgBytes fileBytes line col pa sa hban
        (align8_add p.1 16 p.2.1 rfl (by omega))
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : p.1.toNat + 16 < 2 ^ 64)]; omega)
        p.2.1 (by omega) hmb_bnd hlen hpa hsa h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx hm htp htid hmain hlse hlse_cpu henv his_zero))
  let ext := ext0.withCallFam 2 1 (fun p => mkV4GprSpec 1 3 1 (pfPre p) (pfPost p))
  let Prg := MidProg.add MidProg.empty 3
    { fn := cliRtExpectFailed_l2, cc := 0,
      abPred := FrameChunksAbLayout cliRtExpectFailed_hints.frameSize cliRtExpectFailed_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx Prg ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hCc0 ?_
    intro envCtx hSym hInd hCc hCalls
    have hLow := cliRtExpectFailed_lowerSoundWith onExit pl ctx envCtx pfmtStack (fun _ => pfmtStack) hcode
      (Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
        have hall : ∀ r ∈ rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x2c := by decide
        rw [hall r hr hk]; exact hplRt.ven_option_expect_failed))
      (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hlu hsig hcall => by
        simp only [cliRtExpectFailed_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, expectFailedSymAddr,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 2 1 calleeCc sig spec hlu hsig hcall)
      (fun desc hmem => by
        simp only [cliRtExpectFailed_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
          (simp [hSym, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, expectFailedSymAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]; rfl))
    have hccEq : cliRtExpectFailed_cc = aapcs64CallConv 3 1 0 0 false := by decide +kernel
    have hsnEq : cliRtExpectFailed_hints.frameSize + pfmtStack = 48 + pfmtStack := rfl
    rw [hccEq, hsnEq] at hLow
    simpa [stackOf, ext0, Arm64EnvCtx.empty, expectFailedSymAddr] using hLow
  have hok : AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom.id) ctx
      { stackNeed := 48 + pfmtStack
        pre := fun rb1 => ⌜rb1.x0 = msgPtr ∧ rb1.x1 = BitVec.ofNat 64 msgBytes.length ∧ rb1.x2 = locPtr⌝ ∗
          roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp
        post := fun _ _ => ⌜False⌝ } := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 3) (nRets := 1)
      hLinked hCc0 (Nat.le_refl _)
      (fun xs => ⌜xs = [msgPtr, BitVec.ofNat 64 msgBytes.length, locPtr]⌝ ∗
        roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)
      (fun _ _ => ⌜False⌝)
      (fun rb1 => by
        dsimp only [aapcs64GprVals]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => pure_sepConj_intro_left (by simp [h0, h1, h2]) Entails.rfl)
      (fun _ _ => Entails.rfl) ?_
    intro xs _
    refine Entails.trans (Q := ⌜xs = [msgPtr, BitVec.ofNat 64 msgBytes.length, locPtr]⌝ ∗
        (roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp))
      (by sep_cancel) (pure_sepConj_elim_left fun hxs => ?_)
    subst hxs
    refine wpProgCall_enter (A := arm64V4Arch) (P := Prg) (hLookup := rfl) (hCc := rfl) fun ab hAb => ?_
    refine midAlloca_elim (frame := 48) (sz := 32) (by decide +kernel) (by decide) hAb fun habAl habBnd => ?_
    have hsplit32 : ptsToUninit (ab 0) 32 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide), bv_add_add_c (ab 0) 8#64 8#64 16#64,
        ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 8) (by decide), bv_add_add_c (ab 0) 16#64 8#64 24#64]
    rw [hsplit32]
    prog_enter
    prog_steps_block
    have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
    have hSym0 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 0 =
        pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id := rfl
    have hSym1 : (progArch arm64V4Arch LeakModel.erased Prg ext {} (fun o _ => onExit o)).symAddr ext 1 =
        pl.atomAddr str1_1_off271Atom.id := rfl
    simp only [hEnc64, hSym0, hSym1]
    refine arm64WpProgOps_call_ext (P := Prg) (ext := ext) (hNone := rfl)
      (hExt := ext0.withCallFam_self 2 1 (fun p => mkV4GprSpec 1 3 1 (pfPre p) (pfPost p)) ⟨ab 0, habAl, habBnd⟩)
      (F := emp) ?_ ?_
    · change _ ⊢ (pfPre ⟨ab 0, habAl, habBnd⟩ [pl.atomAddr str1_1_off271Atom.id, ab 0 + 16#64, locPtr] ∗ emp)
      dsimp only [pfPre]
      rw [split_pair_u64 (ab 0) msgPtr (BitVec.ofNat 64 msgBytes.length),
        split_pair_u64 (ab 0 + 16#64) (ab 0) (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id),
        bv_add_add_c (ab 0) 16#64 8#64 24#64]
      dsimp only [ptsToU64]
      exact Entails.trans (pure_sepConj_intro_left (rfl : [pl.atomAddr str1_1_off271Atom.id, ab 0 + 16#64, locPtr] = _) Entails.rfl) (by sep_perm)
    · intro rets
      change (matchGprList 1 rets (pfPost ⟨ab 0, habAl, habBnd⟩ [pl.atomAddr str1_1_off271Atom.id, ab 0 + 16#64, locPtr]) ∗ emp) ⊢ _
      exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1 (Q := fun _ => _) (fun _ =>
        pure_sepConj_elim_left False.elim)
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hok rb cap hsp (by unfold PANIC_HOOK_STACK at hst; dsimp only [pfmtStack, hs]; omega))
  refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ abortPre))
    (by sep_perm) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx2⟩ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ habort)))

theorem cliPanicLocContracts_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32) (hmain : ctx ⊢ AtomSep.singleThreadMode)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlse_cpu : ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) :
    CliPanicLocContracts onExit pl ctx m.Heap abortPre :=
  let his_zero := is_zero_slow_path_sym_ok tp .full 1#64 hplPh hplEx hctxPh
  { panic_const_add_loc_ok := fun stackNeed locPtr =>
      panic_const_add_loc_ok tp envpPtr lseFlag stackNeed locPtr abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hmain hlse hlse_cpu henv habort his_zero
    panic_const_sub_loc_ok := fun stackNeed locPtr =>
      panic_const_sub_loc_ok tp envpPtr lseFlag stackNeed locPtr abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hmain hlse hlse_cpu henv habort his_zero
    option_expect_loc_ok := fun stackNeed msgPtr msgLen locPtr pa sa =>
      option_expect_loc_ok m tp envpPtr lseFlag stackNeed msgPtr msgLen locPtr pa sa abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx hm htp htid hmain hlse hlse_cpu henv habort his_zero }

end LibsignalBinary.Proofs.Cli.LinkPanicHook
