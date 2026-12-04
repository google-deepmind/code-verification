/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHook1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import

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
open Carbon (AbiSpec AbiCallOk BssDataAtomInit CalleeSavedPreserved CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs RWDataAtomInit RODataAtomLoaded Reaches SepPersistent SepProp StackBelow emp fsEntries ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_left sepExists_elim sepExists_intro sepExists_mono sepExists_sepConj_left sigActionsOwn sigMaskOwn sigPendingOwn stackBelow_shrink stderrStream stdoutStream tpidrOwn)
open Carbon.ObjLink (LinkPlacement ObjDataAtom dataAtomRealizesBytes dataAtomRealizesSlice dataAtomRealizesSlice_bounds relocSiteAt)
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
@[simp] theorem defaultHookSpec_frameX16 (pl : LinkPlacement) (tp ip pd av lp fp mp ep : BitVec 64) (fo : Nat) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Dfrac) (lf pb : BitVec 8) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (defaultHookSpec pl tp ip pd av lp fp mp ep fo d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 lf pb fb mb ei ln cl).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem defaultHookSpec_frameX30 (pl : LinkPlacement) (tp ip pd av lp fp mp ep : BitVec 64) (fo : Nat) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Dfrac) (lf pb : BitVec 8) (fb mb ei : List (BitVec 8)) (ln cl : BitVec 32) : (defaultHookSpec pl tp ip pd av lp fp mp ep fo d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 lf pb fb mb ei ln cl).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem default_hook_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp infoPtr payDataPtr anyVtable locPtr filePtr msgPtr envpPtr : BitVec 64) (fieldOff : Nat) (infoDq dqLse dqPtr dqNull dqGpc dqLpc dqCur dqOc bpDq mdq : Dfrac)
    (lseFlag poisonByte : BitVec 8) (fileBytes msgBytes errInit : List (BitVec 8)) (line col : BitVec 32)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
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
  have hgbs := get_backtrace_style_sym_ok (onExit := onExit) dqLse dqPtr dqNull lseFlag envpPtr hplPh hplEx hctxPh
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
    (rb.sp - 128#64) locPtr filePtr ((rb.sp - 128#64) + 8#64) msgPtr dqLse dqGpc dqLpc dqCur .full .full bpDq mdq lseFlag poisonByte fileBytes msgBytes errInit line col h381_ne0 hplPh hplEx hctxPh hctxEx htp his_zero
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
@[simp] theorem payGetSpec_frameX16 (gs : Nat) (pp av : BitVec 64) (fo : Nat) (md : Dfrac) (mb : List (BitVec 8)) (pr : SepProp) : (payGetSpec gs pp av fo md mb pr).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem payGetSpec_frameX30 (gs : Nat) (pp av : BitVec 64) (fo : Nat) (md : Dfrac) (mb : List (BitVec 8)) (pr : SepProp) : (payGetSpec gs pp av fo md mb pr).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
@[simp] theorem panicWithHookSpec_frameX16 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (gs : Nat) (tp pp pv lp fp ep : BitVec 64) (fo : Nat) (d1 d2 d3 d4 d5 : Dfrac) (lf pb : BitVec 8) (fb ob : List (BitVec 8)) (ln cl : BitVec 32) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) (pr : SepProp) : (panicWithHookSpec onExit pl gs tp pp pv lp fp ep fo d1 d2 d3 d4 d5 lf pb fb ob ln cl acts mask entries pr).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem panicWithHookSpec_frameX30 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (gs : Nat) (tp pp pv lp fp ep : BitVec 64) (fo : Nat) (d1 d2 d3 d4 d5 : Dfrac) (lf pb : BitVec 8) (fb ob : List (BitVec 8)) (ln cl : BitVec 32) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) (pr : SepProp) : (panicWithHookSpec onExit pl gs tp pp pv lp fp ep fo d1 d2 d3 d4 d5 lf pb fb ob ln cl acts mask entries pr).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem panic_with_hook_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (getStack : Nat) (tp payPtr payVtable getFn anyVtable locPtr filePtr envpPtr : BitVec 64) (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs mdq : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes msgBytes outBytes : List (BitVec 8)) (line col : BitVec 32) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) (payPre : SepProp)
    (hban : panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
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
  have hinc := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _) (panic_count_increase_sym_ok (onExit := onExit) tp dqLse lseFlag hplPh hplRt hplEx hctxPh hctxRt)
  sym_call hinc; refine reaches_drop_ctx_ro ?_; refine reaches_pure_4th fun hw0_inc => ?_
  sym_steps 2; rw [and32_ff_eq_two hw0_inc]; sym_branch hbne_inc <;> try (exfalso; simp at hbne_inc; done)
  dsimp only [ptsToU32, ptsToU64, ptsToU8]; sym_steps 3
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  sym_steps 2; sym_branch hbhs_hk <;> try (exfalso; simp at hbhs_hk; done)
  sym_steps 4; rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  have hcas4 := AbiCallOk.mono_ctx hcas4_code (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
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
      fieldOff .full dqLse dqPtr dqNull .full .full .full .full .full mdq lseFlag poisonByte fileBytes msgBytes [] line col h381_ne0 hplPh hplEx hctxPh hctxEx htp his_zero (hpay_as_str msgPtr)
    dsimp only [defaultHookSpec, hookLockGlobals, ptsToU64, ptsToU32, ptsToU8] at hdh
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64, bv_add_add_c (rb.sp - 144#64) 48#64 25#64 73#64, List.nil_append] at hdh; sym_call hdh; sym_step
    have hu59 := outlined_59_rwlock_unlock_ok (onExit := onExit) dqLse lseFlag hplPh hctxPh
    dsimp only [outlined59UnlockSpec, ptsToU8, ptsToU32] at hu59
    rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15] at hu59
    sym_call hu59; sym_steps 4; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
    rw [show pl.symAddr tlsLocalPanicCountSym = 0x40#64 from hplEx.sym_tls_local_panic_count]
    refine reaches_with_pers htp ?_; have htp48 : (tp + 0x40#64) + 8#64 = tp + 0x48#64 := bv_add_add_c tp 0x40#64 8#64 0x48#64
    sym_steps 3; refine reaches_drop_4th ?_; sym_branch htbz_u <;> try (exfalso; simp at htbz_u; done)
    sym_steps 2
    have hctx_abort : ctx ⊢ RustStdPanicAbortCtx pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hrp := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _) (rust_panic_ok_of_ctx (onExit := onExit) hplRt.panicAbort hctx_abort tp dqTid dqFs acts mask outBytes (panicBannerBytes fileBytes line col msgBytes) entries)
    dsimp only [rustPanicSpec, sigabrtAbortPre, ptsToU32] at hrp; refine reaches_with_pers htp ?_
    refine reaches_ent_sub
      (A := ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (B := ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧ (∀ fs : FsState, fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := panicBannerBytes fileBytes line col msgBytes, fs := fs })⌝ ∗
        ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (by sep_cancel; exact Entails.rfl) (pure_sepConj_intro_left ⟨hact, hmask, fun fs hfs => hexit (panicBannerBytes fileBytes line col msgBytes) fs hban hfs⟩ Entails.rfl) ?_
    sym_call hrp; refine reaches_drop_ctx_ro ?_; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-! ## 3. `PanicHookAbortPre` & Location-Aware `SIGABRT` Entry Wrappers -/

@[expose] def PanicHookAbortPre (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (tp : BitVec 64) : SepProp :=
  ∃ₛ (dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64) (outBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
    ⌜(tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes fs, errBytes ∈ cliAbortStderrBanners → fs.entries = entries → onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
    ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗ BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries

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
@[local simp] private theorem panicHandlerClosure0Spec_frameX16 (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] private theorem panicHandlerClosure0Spec_frameX30 (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def esbSpec (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec := { stackNeed := 16 + (64 + hs), pre := (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).pre, post := fun _ _ => ⌜False⌝ }
@[local simp] private theorem esbSpec_frameX16 (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (esbSpec hs cp ap ip a0 a1 lp P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] private theorem esbSpec_frameX30 (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (esbSpec hs cp ap ip a0 a1 lp P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def rbuSpec (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 48 + (16 + (64 + hs))
  pre := fun rb => ⌜rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗ ptsTo ip .full (leBytes64 ap ++ leBytes64 lp) ∗ ptsTo (ip + 16#64) .full [1#8, 0#8] ∗ ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P
  post := fun _ _ => ⌜False⌝
@[local simp] private theorem rbuSpec_frameX16 (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (rbuSpec hs ap ip a0 a1 lp P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] private theorem rbuSpec_frameX30 (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : (rbuSpec hs ap ip a0 a1 lp P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def panicFmtArgsSpec (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec := { stackNeed := 192 + hs, pre := fun rb => ⌜rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr⌝ ∗ P, post := fun _ _ => ⌜False⌝ }
@[local simp] private theorem panicFmtArgsSpec_frameX16 (hs : Nat) (a0 a1 lp : BitVec 64) (P : SepProp) : (panicFmtArgsSpec hs a0 a1 lp P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] private theorem panicFmtArgsSpec_frameX30 (hs : Nat) (a0 a1 lp : BitVec 64) (P : SepProp) : (panicFmtArgsSpec hs a0 a1 lp P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    have hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_rust_begin_unwind; apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rbuSpec]
    apply Reaches.assert_pure (φ := rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨rfl, ha_al, ha_bnd, hi_al, hi_bnd⟩; sym_stack_alloc 48
    have hs8_al := sp_sub_off_al8 48 8 hsp hsp_bound rfl rfl (by decide); have hs8_bnd := sp_sub_off_bnd 48 8 24 hsp_bound (by decide)
    have hs24_al := sp_sub_off_al8 48 24 hsp hsp_bound rfl rfl (by decide); have hs32_al := sp_sub_off_al8 48 32 hsp hsp_bound rfl rfl (by decide)
    sym_steps; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (reorg_2_1_to_1_2 ((rb.sp - 48#64) + 8#64) ap locPtr rb.x0) ?_
    rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64]; have he := hesb ((rb.sp - 48#64) + 8#64) ap rb.x0
    dsimp only [esbSpec, panicHandlerClosure0Spec, ptsToU64] at he; rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64] at he
    sym_call he; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  rw [hplRt.sym_panic_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplRt.ven_panic_fmt; apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicFmtArgsSpec]
  apply Reaches.assert_pure (φ := rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr) (by sep_frame); rintro ⟨rfl, rfl, rfl⟩; sym_stack_alloc 64
  have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide); have hs8_bnd := sp_sub_off_bnd 64 8 16 hsp_bound (by decide)
  have hs24_al := sp_sub_off_al8 64 24 hsp hsp_bound rfl rfl (by decide); have hs24_bnd := sp_sub_off_bnd 64 24 18 hsp_bound (by decide)
  have hs40_al : ((rb.sp - 64#64) + 40#64).toNat % 2 = 0 := by have := sp_sub_off_al8 64 40 hsp hsp_bound rfl rfl (by decide); omega
  have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  sym_steps; have hu := hrbu ((rb.sp - 64#64) + 8#64) ((rb.sp - 64#64) + 24#64)
  dsimp only [rbuSpec] at hu; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64] at hu
  (conv => arg 3; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64, show leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) = [1#8, 0#8] from rfl])
  sym_call hu; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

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

set_option maxRecDepth 6000 in
private theorem panic_const_closure0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32)
    (hban : panicBannerBytes fileBytes line col msgAtom.bytes ∈ cliAbortStderrBanners)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size) (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec 1680 closurePtr argsPtr infoPtr (pl.atomAddr msgAtom.id) (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr (locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven2 := hplRt.ven_panic_handler_hook2
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom) (pl := pl) (off := 40) (tgt := .atom rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id 0))
  simp only [LinkPlacement.targetBase, ptsToU64, BitVec.add_zero] at hvt40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicHandlerClosure0Spec, PanicHookAbortPre, locHold]
  refine ro_bounds_from_ctx msgAtom pl hro_msg fun _ hmsg_b48 => ?_
  have hmsg_bnd : (pl.atomAddr msgAtom.id).toNat + msgAtom.bytes.length ≤ 2 ^ 64 := Nat.le_trans (hmsg_sz ▸ hmsg_b48) (by decide)
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨rfl, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩
  have hcl8_al := align8_add rb.x0 8 hcl_al rfl (by omega); have ha8_al := align8_add argsPtr 8 ha_al rfl (by omega)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_; refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl) fun acts => ?_; refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun outBytes => ?_; refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl) fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]; exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]; omega
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (unpack_abort_globals pl tp hplPh) ?_; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 argsPtr (pl.atomAddr msgAtom.id) _) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)) ?_
  (conv => arg 3; rw [show BitVec.ofNat 64 [1#8].length = 1#64 from rfl, bv_add_add_c infoPtr 16#64 1#64 17#64])
  sym_stack_alloc 64; have hs_al8 := sp_sub_al8 64 hsp hsp_bound rfl
  have hs_bnd16 : (rb.sp - 64#64).toNat + 16 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 64 0 16 hsp_bound (by decide)
  have hs32_al := sp_sub_off_al8 64 32 hsp hsp_bound rfl rfl (by decide); have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  dsimp only [ptsToU64]; sym_steps 6; sym_branch htbnz
  · sym_steps 9; rw [lsr1_inline_tag hmsg_lt]; refine reaches_with_ro_bytes hro_msg (hrel := hmsg_rel) (hlen := hmsg_sz) ?_
    refine reaches_ent_sub (A := ptsTo (rb.sp - 64#64) .full (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 msgAtom.bytes.length)) ∗ ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes)
      (B := staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes) (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
    refine reaches_with_pers hlse ?_; refine reaches_with_pers henv ?_; refine reaches_with_pers htid ?_
    have hhook := panic_with_hook_sym_ok 0 tp (rb.sp - 64#64) (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id)
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) locPtr filePtr envpPtr 0 .discarded .discarded .discarded .discarded dqFs .discarded lseFlag 0#8
      fileBytes msgAtom.bytes outBytes line col acts mask entries (staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes) hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp his_zero hvt40
      (static_pay_get_ok (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes hmsg_bnd hctxEx) (fun mp => payload_as_str_static_sym_ok (rb.sp - 64#64) mp _ .full hplPh hctxPh hctxEx)
    let ctx_hk := ctx ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗ ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes ∗ PanicLocationAt locPtr fileBytes line col
    have hcode_hk : ctx_hk ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl := Entails.trans (sepConj_elim_left ctx _) hcode
    dsimp only [panicWithHookSpec, ptsToU64] at hhook; sym_call (AbiCallOk.mono_ctx (ctx' := ctx_hk) (sepConj_elim_left ctx _) hhook)
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  · rw [inline_tag_bit0 hmsg_lt] at htbnz; simp at htbnz

theorem panic_const_add_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx (panicConstLocSpec (bytesOfString "attempt to add with overflow") stackNeed locPtr abortPre) := by
  rw [hplRt.sym_panic_const_add]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom pl := Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hven := hplRt.ven_panic_const_add
  have hmsg221 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.bytes = bytesOfString "attempt to add with overflow" := by decide
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [panicConstLocSpec]
  apply Reaches.assert_pure (φ := rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed) (by sep_frame); rintro ⟨hx0, hst⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (PanicConstLocationCtx (bytesOfString "attempt to add with overflow") locPtr ∗ StackBelow rb.sp stackNeed ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_const_loc fun fileBytes line col hban => ?_
  have hpfmt := panic_fmt_to_closure0 1680 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom.id) 57#64 locPtr _ hplRt hctxRt
    (panic_const_closure0_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_221Atom tp envpPtr locPtr lseFlag fileBytes line col (hmsg221 ▸ hban) hro rfl (by change 28 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hlse henv his_zero)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (stackBelow_shrink (need := 16 + (192 + 1680)) (by unfold PANIC_HOOK_STACK at hst; omega)) ?_; refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) habort ?_
  sym_stack_alloc 16; sym_steps; rw [hx0]; sym_call hpfmt
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

theorem panic_const_sub_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx (panicConstLocSpec (bytesOfString "attempt to subtract with overflow") stackNeed locPtr abortPre) := by
  rw [hplRt.sym_panic_const_sub]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl := Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hven := hplRt.ven_panic_const_sub
  have hmsg228 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.bytes = bytesOfString "attempt to subtract with overflow" := by decide
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [panicConstLocSpec]
  apply Reaches.assert_pure (φ := rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed) (by sep_frame); rintro ⟨hx0, hst⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (PanicConstLocationCtx (bytesOfString "attempt to subtract with overflow") locPtr ∗ StackBelow rb.sp stackNeed ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_const_loc fun fileBytes line col hban => ?_
  have hpfmt := panic_fmt_to_closure0 1680 (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id) 67#64 locPtr _ hplRt hctxRt
    (panic_const_closure0_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom tp envpPtr locPtr lseFlag fileBytes line col (hmsg228 ▸ hban) hro rfl (by change 33 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hlse henv his_zero)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (stackBelow_shrink (need := 16 + (192 + 1680)) (by unfold PANIC_HOOK_STACK at hst; omega)) ?_; refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) habort ?_
  sym_stack_alloc 16; sym_steps; rw [hx0]; sym_call hpfmt
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

private theorem split_cl0_fmt64 (s : BitVec 64) : ptsToUninit s 64 = (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 16 ∗ ptsToUninit (s + 24#64) 8 ∗ ptsToUninit (s + 32#64) 16 ∗ ptsToUninit (s + 48#64) 8 ∗ ptsToUninit (s + 56#64) 8) := by
  rw [ptsToUninit_add (addr := s) (m := 8) (n := 56) (by omega), ptsToUninit_add (addr := s + 8#64) (m := 16) (n := 40) (by omega), bv_add_add_c s 8#64 16#64 24#64, ptsToUninit_add (addr := s + 24#64) (m := 8) (n := 32) (by omega), bv_add_add_c s 24#64 8#64 32#64, ptsToUninit_add (addr := s + 32#64) (m := 16) (n := 16) (by omega), bv_add_add_c s 32#64 16#64 48#64, ptsToUninit_add (addr := s + 48#64) (m := 8) (n := 8) (by omega), bv_add_add_c s 48#64 8#64 56#64]

set_option maxRecDepth 6000 in
private theorem expect_closure0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr faPtr refPtr msgPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (msgBytes fileBytes : List (BitVec 8)) (line col : BitVec 32) (pa sa : Nat)
    (hban : panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners)
    (hfa_al : faPtr.toNat % 8 = 0) (hfa_bnd : faPtr.toNat + 16 ≤ 2 ^ 64) (href_al : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + msgBytes.length ≤ 2 ^ 64) (hlen : msgBytes.length ≤ 1024) (hpa : PANIC_HOOK_HEAP_PHYS ≤ pa) (hsa : PANIC_HOOK_HEAP_SLOTS ≤ sa)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec (144 + Nat.max (352 + m.mallocStackNeed) 1536) closurePtr argsPtr infoPtr (pl.atomAddr str1_1_off271Atom.id) faPtr locPtr
        (ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
          ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ roBytesHold msgPtr msgBytes ∗ m.Heap pa sa ∗ locHold locPtr fileBytes line col ∗ PanicHookAbortPre onExit pl tp)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven1 := hplRt.ven_panic_handler_hook1; have hro_271 : ctx ⊢ RODataAtomLoaded str1_1_off271Atom pl := Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom) (pl := pl) (off := 40) (tgt := .sym "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get" false))
  simp only [LinkPlacement.targetBase, ptsToU64] at hvt40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicHandlerClosure0Spec, PanicHookAbortPre, locHold]
  refine ro_bounds_from_ctx str1_1_off271Atom pl hro_271 fun _ h271_b48 => ?_
  have h271_bnd : (pl.atomAddr str1_1_off271Atom.id).toNat + 2 ≤ 2 ^ 64 := by change (pl.atomAddr str1_1_off271Atom.id).toNat + 2 ≤ 2 ^ 48 at h271_b48; omega
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨rfl, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩
  have hcl8_al := align8_add rb.x0 8 hcl_al rfl (by omega); have ha8_al := align8_add argsPtr 8 ha_al rfl (by omega)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_; refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl) fun acts => ?_; refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun outBytes => ?_; refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl) fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]; exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]; omega
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (unpack_abort_globals pl tp hplPh) ?_; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)) ?_
  (conv => arg 3; rw [show BitVec.ofNat 64 [1#8].length = 1#64 from rfl, bv_add_add_c infoPtr 16#64 1#64 17#64])
  sym_stack_alloc 64; have hs_al8 := sp_sub_al8 64 hsp hsp_bound rfl
  have hs_bnd32 : (rb.sp - 64#64).toNat + 32 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 64 0 32 hsp_bound (by decide)
  have hs24_al := sp_sub_off_al8 64 24 hsp hsp_bound rfl rfl (by decide); have hs32_al := sp_sub_off_al8 64 32 hsp hsp_bound rfl rfl (by decide); have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  (conv => arg 3; rw [split_cl0_fmt64 (rb.sp - 64#64)]); dsimp only [ptsToU64]; sym_steps 6; sym_branch htbnz
  · rw [aligned8_bit0_false hfa_al] at htbnz; simp at htbnz
  · sym_steps 9; refine reaches_eq_sub (by sep_cancel; exact Entails.rfl) (split_pair_u64 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr).symm ?_; refine reaches_with_ro_bytes hro_271 ?_
    refine reaches_ent_sub
      (A := ptsTo (rb.sp - 64#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsToUninit ((rb.sp - 64#64) + 8#64) 16 ∗ ptsTo ((rb.sp - 64#64) + 24#64) .full (leBytes64 rb.x0) ∗ ptsTo rb.x0 .full (leBytes64 argsPtr) ∗
        ptsTo argsPtr .full (leBytes64 (pl.atomAddr str1_1_off271Atom.id) ++ leBytes64 faPtr) ∗ ptsTo (pl.atomAddr str1_1_off271Atom.id) .discarded str1_1_off271Atom.bytes ∗
        ptsTo faPtr .full (leBytes64 refPtr ++ leBytes64 (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtB8Atom.id)) ∗
        ptsTo refPtr .full (leBytes64 msgPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)) ∗ roBytesHold msgPtr msgBytes ∗ m.Heap pa sa)
      (B := fmtPayPre m (rb.sp - 64#64) rb.x0 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa)
      (by sep_cancel; exact Entails.rfl) (by dsimp only [fmtPayPre, roBytesHold, ptsToU64, str1_1_off271Atom]; exact Entails.rfl) ?_
    refine reaches_with_pers hlse ?_; refine reaches_with_pers henv ?_; refine reaches_with_pers htid ?_
    have hhook := panic_with_hook_sym_ok (352 + m.mallocStackNeed) tp (rb.sp - 64#64) (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_125Atom.id)
      (pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get")
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom.id) locPtr filePtr envpPtr 8 .discarded .discarded .discarded .discarded dqFs .full lseFlag 0#8
      fileBytes msgBytes outBytes line col acts mask entries (fmtPayPre m (rb.sp - 64#64) rb.x0 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa)
      hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp his_zero hvt40
      (fmt_pay_get_ok m (rb.sp - 64#64) rb.x0 argsPtr (pl.atomAddr str1_1_off271Atom.id) faPtr refPtr msgPtr msgBytes pa sa hs_al8 hs_bnd32 hcl_al (by omega) ha_al ha_bnd h271_bnd hfa_al hfa_bnd href_al href_bnd hmsg_bnd hlen hpa hsa hplRt hplPh hplEx hctxRt hctxPh hctxEx hm)
      (fun mp => payload_as_str_string_sym_ok (rb.sp - 64#64) mp _ .full hplPh hctxPh)
    let ctx_hk := ctx ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗ ptsTo (pl.atomAddr str1_1_off271Atom.id) .discarded str1_1_off271Atom.bytes ∗ PanicLocationAt locPtr fileBytes line col
    have hcode_hk : ctx_hk ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl := Entails.trans (sepConj_elim_left ctx _) hcode
    dsimp only [panicWithHookSpec, ptsToU64] at hhook; sym_call (AbiCallOk.mono_ctx (ctx' := ctx_hk) (sepConj_elim_left ctx _) hhook)
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

theorem option_expect_loc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx (optionExpectLocSpec m.Heap stackNeed msgPtr msgLen locPtr pa sa abortPre) := by
  rw [hplRt.sym_option_expect_failed]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom pl := Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplRt.ven_option_expect_failed; let hs := 144 + Nat.max (352 + m.mallocStackNeed) 1536
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [optionExpectLocSpec]
  apply Reaches.assert_pure (φ := rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed ∧ PANIC_HOOK_HEAP_PHYS ≤ pa ∧ PANIC_HOOK_HEAP_SLOTS ≤ sa) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hst, hpa, hsa⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (OptionExpectCtx msgPtr msgLen locPtr ∗ StackBelow rb.sp stackNeed ∗ m.Heap pa sa ∗ abortPre)) (by sep_cancel) ?_
  refine reaches_unpack_option_expect fun msgBytes fileBytes line col hmb_len hban _ hmb_bnd hlen => ?_
  subst hmb_len
  have hmax : Nat.max (352 + m.mallocStackNeed) 1536 ≤ 8544 := Nat.max_le.mpr ⟨by have := m.mallocStackNeed_le; omega, by decide⟩
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) habort ?_
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (stackBelow_shrink (need := 48 + (192 + hs)) (by unfold PANIC_HOOK_STACK at hst; dsimp only [hs]; omega)) ?_
  sym_stack_alloc 48; have hs_al8 := sp_sub_al8 48 hsp hsp_bound rfl
  have hs_bnd16 : (rb.sp - 48#64).toNat + 16 ≤ 2 ^ 64 := by simpa [BitVec.add_zero] using sp_sub_off_bnd 48 0 16 hsp_bound (by decide)
  have hs16_al := sp_sub_off_al8 48 16 hsp hsp_bound rfl rfl (by decide); have hs16_bnd := sp_sub_off_bnd 48 16 16 hsp_bound (by decide)
  have hs32_al := sp_sub_off_al8 48 32 hsp hsp_bound rfl rfl (by decide)
  have hsp48 : ptsToUninit (rb.sp - 48#64) 48 = (ptsToUninit (rb.sp - 48#64) 16 ∗ ptsToUninit ((rb.sp - 48#64) + 16#64) 16 ∗ ptsToUninit ((rb.sp - 48#64) + 32#64) 16) := by
    rw [ptsToUninit_add (addr := rb.sp - 48#64) (m := 16) (n := 32) (by omega), ptsToUninit_add (addr := (rb.sp - 48#64) + 16#64) (m := 16) (n := 16) (by omega), bv_add_add_c (rb.sp - 48#64) 16#64 16#64 32#64]
  (conv => arg 3; rw [hsp48]); sym_steps; rw [hx0, hx1, hx2]
  have hpfmt := panic_fmt_to_closure0 hs (pl.atomAddr str1_1_off271Atom.id) ((rb.sp - 48#64) + 16#64) locPtr _ hplRt hctxRt
    (expect_closure0_ok m tp envpPtr ((rb.sp - 48#64) + 16#64) (rb.sp - 48#64) msgPtr locPtr lseFlag msgBytes fileBytes line col pa sa hban hs16_al hs16_bnd hs_al8 hs_bnd16 hmb_bnd hlen hpa hsa h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx hm htp htid hlse henv his_zero)
  sym_call hpfmt
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

theorem cliPanicLocContracts_of_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (abortPre : SepProp)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64) (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hm : ctx ⊢ m.Ctx)
    (htp : ctx ⊢ tpidrOwn .discarded tp) (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ PanicHookAbortPre onExit pl tp) :
    CliPanicLocContracts onExit pl ctx m.Heap abortPre :=
  let his_zero := is_zero_slow_path_sym_ok tp .full 1#64 hplPh hplEx hctxPh
  { panic_const_add_loc_ok := fun stackNeed locPtr =>
      panic_const_add_loc_ok tp envpPtr lseFlag stackNeed locPtr abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hlse henv habort his_zero
    panic_const_sub_loc_ok := fun stackNeed locPtr =>
      panic_const_sub_loc_ok tp envpPtr lseFlag stackNeed locPtr abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp htid hlse henv habort his_zero
    option_expect_loc_ok := fun stackNeed msgPtr msgLen locPtr pa sa =>
      option_expect_loc_ok m tp envpPtr lseFlag stackNeed msgPtr msgLen locPtr pa sa abortPre h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx hm htp htid hlse henv habort his_zero }

end LibsignalBinary.Proofs.Cli.LinkPanicHook
