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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Runtime.StartupCli.Top
public import LibsignalBinary.Proofs.ExecveLink
public import LibsignalBinary.Proofs.Cli.LinkPanicHook
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import ProofLib.ABI.FrameAuto

/-!
# Arbitrary-Banner `SIGABRT` Panic Contract & Whole-Process Abort Adequacy (`NatTail.AnyBannerAbort`)

Image-free helper module supporting computational disproofs of mutants whose live execution
triggers a checked-arithmetic `SIGABRT` panic whose stderr banner is **not** in the trusted
`cliAbortStderrBanners` allowlist (e.g. `Natural/Bug37`, `double_ratchet.rs:213:20`).

Provides:
1. **`AnyBannerAbortPre` & `anyBanner_panic_const_sub_ok`:**
   Generalizes `Cli.LinkPanicHook.{PanicHookAbortPre, panic_with_hook_sym_ok,
   panic_const_sub_loc_ok}` from `errBytes ∈ cliAbortStderrBanners` to an arbitrary exact
   stderr banner `banner : List (BitVec 8)` and arbitrary `onExit : ProcessOutcome → Prop`,
   reusing stock `default_hook_sym_ok`, `panic_count_increase_sym_ok`, `rust_panic_ok_of_ctx`,
   and `firstPanic_init_ptsTo` verbatim.
2. **`anyBannerAbortPre_of_cliAbortPre`:**
   Entails `AnyBannerAbortPre onExit pl tp banner` from `CliAbortPre (CliAbortEnv pl tp tdataBytes)`.
3. **`AnyBannerMainStepAt` & `cli_mutant_abort_runsTo_gib2`:**
   Generalizes `MutantStartup.cli_mutant_runsTo_of_main_gib2` to arbitrary `onExit` when
   `main` diverges/aborts (`post := fun _ _ => ⌜False⌝`), returning
   `ProcessRunsTo Program.pureMem s0 onExit`.
4. **`processRunsTo_disjoint_false` & `cliRun_eq_none_of_processRunsTo_unmatched`:**
   Establishes `cliRun elf i = none` whenever a `ProcessRunsTo Program.pureMem s0 onExit` run
   satisfies `∀ o out, onExit out → ¬ OutcomeMatchesProcess o out`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.AnyBannerAbort

open Arm64 ProofLib
open Arm64.Process (
  ElfImage ProcessInit ProcessOutcome ProcessRunsTo ProcessTerminatedOutcome
  STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk AbiSpec BssDataAtomInit CalleeSavedPreserved CodeAtomLoaded Dfrac Entails
  ExecAt GName GotSlotFrozen MachineRegs RODataAtomLoaded RWDataAtomInit Reaches
  SepPersistent SepProp StackBelow VaGranularity bupd_bind bupd_frame_r bupd_mono
  elf_loadState_adequacy_at emp false_elim fdCredit fdCredit_add fdOwn fsEntries
  fullStateWorldAt memPool pers_dup physMem ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append ptsTo_persist pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_assoc sepConj_elim_left sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro
  sepExists_mono sepExists_sepConj_left sigActionsOwn sigAltStackOwn sigMaskOwn
  sigPendingOwn stackBelow_shrink stderrStream stdinStream stdioOutFdEntry stdoutStream
  tpidrOwn vaSlotsAt brkOwn
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open AtomSep.Process (execveArgvPtr execveAuxvPtr execveStackBaseNat initMachineRegs)
open VerifiedLibraries.MuslRust (
  ErrnoOwn LibcPostInitCtx MuslAllocDepsCtx MuslRustStage2Hooks
  MuslRustStartupGlobalsInit MuslRustStdioGlobalsInit MuslRustTlsPhdrLayout
  StdioExitUntouchedGlobals UntouchedFileBytes abort_lockAtom builtin_tlsAtom
  crtbegin_finiAtom crtbegin_initAtom doFiniCtx doFiniSpec doFiniSpec_frameX30
  doInitCtx doInitSpec doInitSpec_frameX30 do_finiAtom do_fini_atom_ok do_initAtom
  do_init_atom_ok encodeAuxvPairs errno_locationAtom exitRustSpec finalized_3275Atom
  getauxvalAtom getauxvalSpec getauxval_sym_ok initLibcRustCtx
  initLibcRustGlobalsInit initialized_3266Atom libcPostInitCtx_need_locks_zero
  lockNoopSpec lock_sym_ok lookupAuxvFirst memcpy_sym_ok memset_uninit_sym_ok
  muslRustStartCtx stage2StackNeed stderr_FILEAtom unpack_muslRustStdioGlobalsInit
)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8 copyTlsTp8_mod8)
open VerifiedLibraries.Mallocng (
  MallocngGlobalsInit MallocngIface MallocngLibcAuxvCtx MallocngLoadedAtoms
  mkMallocngIfaceGib2 mkMallocngIfaceGib2_ctx_of_loaded
  mkMallocngIfaceGib2_init_heapCore
)
open VerifiedLibraries.RustStd (
  RustStdPanicAbortCtx aarch64Cas4AcqSpec aarch64Cas4AcqSpec_frameX16
  aarch64Cas4AcqSpec_frameX30 aarch64_cas4_acqAtom aarch64_cas4_acq_sym_ok
  aarch64_cpu_featuresAtom aarch64_have_lse_atomicsAtom
  cb_aarch64_cpu_features_init_array_s8Atom initCpuFeaturesSpec
  initCpuFeaturesSpec_frameX30 initHaveLseAtomicsSpec initHaveLseAtomicsSpec_frameX30
  init_cpu_features_sym_ok init_have_lse_atomicsAtom init_have_lse_atomics_atom_ok
  lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom lseFlagOfHwcap
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom rustPanicSpec
  rust_panic_ok_of_ctx s_00090Atom sigabrtAbortPre
)
open CryptoVerification.SignalSession (
  ArgvFitsInitialStack CliRunsTo Inputs LoadablePath Outcome OutcomeMatchesProcess
  PrintableAsciiArg cliProcessInputs cliRun
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliRustStdWritable LibsignalCliStaticWritable MuslRustWritableInit
)
open LibsignalBinary.Proofs.Runtime.Defs (
  endShortBacktraceSym panicConstSubSym panicFmtSym panicWithHookSym
  rustBeginUnwindSym
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PANIC_HOOK_STACK PanicHookChunk0 PanicHookChunk4 PanicHookChunk6 PanicHookLoadedCtx
  PanicHookPlacement PanicHookWritableInit PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  TransparentExecveStackLayout initLibcTidSpec transparentArgvPairs
  transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (
  init_libc_with_tid_sym_ok muslRust_start_tid_reaches transparent_auxv_encode
  transparent_auxv_props transparent_random_ptsTo
)
open LibsignalBinary.Generated.PanicHook (
  rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom
  rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom
  rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom
  rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
  rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom
)
open LibsignalBinary.Generated.Runtime (
  lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom
  rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom
  rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom
  rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom
  rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom
  rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
)
open LibsignalBinary.Generated.Cli (
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvCsgkHwHkA7nyL_3log5STATEAtom
  rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  AesHwStorageInv AesHwStorageInv_init
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  Sha256HwStorageInv Sha256HwStorageInv_init
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Sha512HwStorageInv Sha512HwStorageInv_init
)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Cli.Base (CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn coinsGlobals_of_writableInit)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  brk_bounds_of_wellFormed cliInputs0 cliInputs0_valid cliMainSym cliMuslAllocDepsGib2
  cliMuslAllocDepsGib2_ctx cli_loadState_ok cli_loadState_sp_and_cap cli_world_init_at
  transparentArgvPairs_cliInputs0_length transparent_cliArgvCstrsOwn
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliMainSpatialPre CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraCtx PanicHookExtraPlacement isZeroSlowPathSym tlsLocalPanicCountSym
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre step_atom_call_blr
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (locDataRes panicLocationAt_unpack)
open LibsignalBinary.Proofs.Cli.LinkPanicHookHook (
  payloadAsStrSpec payload_as_str_static_sym_ok reaches_eq_sub
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (
  align8_add reaches_pull_exists_raw reaches_pull_pure_after_regs rodata_slot_both
  staticStrPayloadGetSpec static_str_payload_get_atom_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (
  isZeroSlowPathSpec outlined59UnlockSpec outlined59UnlockSpec_frameX16
  outlined59UnlockSpec_frameX30 outlined_59_rwlock_unlock_ok panicCountIncreaseSpec
  panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30
  panic_count_increase_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHook1 (
  blr_regs_x01 bv_add_add_c bv_add_sub_c hookLockGlobals reaches_drop_3rd
  reaches_drop_4th reaches_drop_ctx_ro reaches_ent_sub reaches_with_pers
  reaches_with_ro_bytes reaches_with_ro_slot ro_bounds_from_ctx sp_sub_al8 sp_sub_al16
  sp_sub_off_al8 sp_sub_off_bnd split_pair_u64
)
open LibsignalBinary.Proofs.Cli.LinkPanicHook (
  defaultHookSpec defaultHookSpec_frameX16 defaultHookSpec_frameX30 default_hook_sym_ok
  firstPanic_init_ptsTo payGetSpec payGetSpec_frameX30 split_zero_bytes
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement MutantStartupCliCtx
)

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  defaultHookSpec_frameX16 defaultHookSpec_frameX30
  outlined59UnlockSpec_frameX16 outlined59UnlockSpec_frameX30
  panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30

/-! ## 1. Arbitrary-Banner `panic_with_hook` & `panic_const_sub_overflow` -/

private theorem split_pwh_144 (s : BitVec 64) :
    ptsToUninit s 144 =
      (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 16#64) 16 ∗
       ptsToUninit (s + 32#64) 16 ∗ ptsToUninit (s + 48#64) 16 ∗
       ptsToUninit (s + 64#64) 8 ∗ ptsToUninit (s + 72#64) 1 ∗
       ptsToUninit (s + 73#64) 1 ∗ ptsToUninit (s + 74#64) 6 ∗
       ptsToUninit (s + 80#64) 16 ∗ ptsToUninit (s + 96#64) 8 ∗
       ptsToUninit (s + 104#64) 8 ∗ ptsToUninit (s + 112#64) 16 ∗
       ptsToUninit (s + 128#64) 16) := by
  rw [ptsToUninit_add (addr := s) (m := 8) (n := 136) (by omega),
      ptsToUninit_add (addr := s + 8#64) (m := 8) (n := 128) (by omega),
      bv_add_add_c s 8#64 8#64 16#64,
      ptsToUninit_add (addr := s + 16#64) (m := 16) (n := 112) (by omega),
      bv_add_add_c s 16#64 16#64 32#64,
      ptsToUninit_add (addr := s + 32#64) (m := 16) (n := 96) (by omega),
      bv_add_add_c s 32#64 16#64 48#64,
      ptsToUninit_add (addr := s + 48#64) (m := 16) (n := 80) (by omega),
      bv_add_add_c s 48#64 16#64 64#64,
      ptsToUninit_add (addr := s + 64#64) (m := 8) (n := 72) (by omega),
      bv_add_add_c s 64#64 8#64 72#64,
      ptsToUninit_add (addr := s + 72#64) (m := 1) (n := 71) (by omega),
      bv_add_add_c s 72#64 1#64 73#64,
      ptsToUninit_add (addr := s + 73#64) (m := 1) (n := 70) (by omega),
      bv_add_add_c s 73#64 1#64 74#64,
      ptsToUninit_add (addr := s + 74#64) (m := 6) (n := 64) (by omega),
      bv_add_add_c s 74#64 6#64 80#64,
      ptsToUninit_add (addr := s + 80#64) (m := 16) (n := 48) (by omega),
      bv_add_add_c s 80#64 16#64 96#64,
      ptsToUninit_add (addr := s + 96#64) (m := 8) (n := 40) (by omega),
      bv_add_add_c s 96#64 8#64 104#64,
      ptsToUninit_add (addr := s + 104#64) (m := 8) (n := 32) (by omega),
      bv_add_add_c s 104#64 8#64 112#64,
      ptsToUninit_add (addr := s + 112#64) (m := 16) (n := 16) (by omega),
      bv_add_add_c s 112#64 16#64 128#64]

private theorem reorg_1_2_to_2_1 (s a b c : BitVec 64) :
    (ptsTo s .full (leBytes64 a) ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) =
      (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) := by
  rw [ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 b) (bs2 := leBytes64 c)
        (by simp),
      show BitVec.ofNat 64 (leBytes64 b).length = 8#64 from rfl,
      bv_add_add_c s 8#64 8#64 16#64, ← sepConj_assoc,
      ← show BitVec.ofNat 64 (leBytes64 a).length = 8#64 from rfl,
      ← ptsTo_append (addr := s) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)]

private theorem reorg_2_1_to_1_2 (s a b c : BitVec 64) :
    (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) =
      (ptsToU64 s .full a ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) :=
  (reorg_1_2_to_2_1 s a b c).symm

private theorem and32_ff_eq_two {x : BitVec 64} (h : x.truncate 8 = 2#8) :
    ((x.truncate 32).zeroExtend 64 &&& 1095216660735#64).truncate 32 = 2#32 := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.val = decide (k.val < 8) := by decide
  have hr8 : ∀ k : Fin 8, (2#8).getLsbD k.val = (2#32).getLsbD k.val := by decide
  have hr32 : ∀ k : Fin 32, ¬ k.val < 8 → (2#32).getLsbD k.val = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have hmi := hm ⟨i, hi⟩
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 64 by omega, decide_true, Bool.true_and, hmi]
  by_cases hlt : i < 8
  · have hx8 := congrArg (fun v : BitVec 8 => v.getLsbD i) h
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and] at hx8
    rw [decide_eq_true hlt, Bool.and_true, hx8, hr8 ⟨i, hlt⟩]
  · rw [decide_eq_false hlt, Bool.and_false, hr32 ⟨i, hi⟩ hlt]

private theorem split_zero_at (addr : BitVec 64) (k m n : Nat) (hk : k = m + n := by rfl)
    (hm : m + n ≤ 2 ^ 64 := by decide) :
    ptsTo addr .full (List.replicate k 0#8) =
      (ptsTo addr .full (List.replicate m 0#8) ∗
       ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  subst hk; exact split_zero_bytes addr m n hm

private theorem rep8_z : List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 := rfl
private theorem rep4_z : List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 := rfl
private theorem rep1_z : List.replicate 1 (0#8 : BitVec 8) = [0#8] := rfl

private theorem unpack_abort_globals (pl : LinkPlacement) (tp : BitVec 64)
    (hplPh : PanicHookPlacement pl) :
    (ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
     BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
     PanicHookWritableInit pl) ⊢
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗
    ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗
    ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 := by
  dsimp only [PanicHookWritableInit, BssDataAtomInit]
  rw [hplPh.sym_global_panic_count,
    show rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.size = 8 from rfl,
    show rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.size = 1 from rfl,
    show rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.size = 24 from rfl,
    show rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.size = 1 from rfl,
    show rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.size = 8 from rfl,
    show rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.size = 124 from rfl,
    split_zero_at (tp + 0x40#64) 24 8 16, bv_add_add_c tp 0x40#64 8#64 0x48#64,
    split_zero_at (tp + 0x48#64) 16 1 15, bv_add_add_c tp 0x48#64 1#64 0x49#64,
    split_zero_at (tp + 0x49#64) 15 7 8, bv_add_add_c tp 0x49#64 7#64 0x50#64,
    split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) 24 4 20,
    split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 4#64) 20 4 16,
    bv_add_add_c (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) 4#64 4#64 8#64,
    split_zero_at (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) 16 8 8,
    split_zero_at (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) 8 4 4,
    split_zero_at (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) 4 1 3,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 124 16 108,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) 108 8 100,
    bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 16#64 8#64 24#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 24#64) 100 88 12,
    bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 24#64 88#64 112#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) 12 4 8,
    bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 112#64 4#64 116#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 116#64) 8 4 4,
    bv_add_add_c (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id) 116#64 4#64 120#64,
    split_zero_at (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) 4 1 3]
  have hfp := firstPanic_init_ptsTo pl
  dsimp only [ptsToU64, ptsToU32, ptsToU8] at hfp ⊢
  rw [rep8_z, rep4_z, rep1_z]; sep_cancel
  exact Entails.trans
    (by sep_cancel; exact Entails.rfl :
      _ ⊢ RWDataAtomInit rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom pl ∗ _)
    (Entails.trans (sepConj_elim_left _ _) hfp)

/-- Arbitrary-banner `SIGABRT` abort precondition matching an exact stderr `banner`. -/
@[expose] def AnyBannerAbortPre (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (banner : List (BitVec 8)) : SepProp :=
  ∃ₛ (dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
     (outBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
    ⌜(tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                 stderr := banner, fs := fs })⌝ ∗
    ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries

@[expose] def anyBannerPanicWithHookSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (getStack : Nat) (tp payPtr payVtable locPtr filePtr envpPtr : BitVec 64) (fieldOff : Nat)
    (dqLse dqPtr dqNull dqTid dqFs : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes outBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry)
    (payPre : SepProp) : AbiSpec where
  stackNeed := 144 + Nat.max getStack 1536
  pre := fun rb =>
    ⌜rb.x0 = payPtr ∧ rb.x1 = payVtable ∧ rb.x2 = locPtr ∧ rb.x3.truncate 32 = 1#32 ∧
      rb.x4.truncate 32 = 0#32 ∧ payPtr.toNat % 8 = 0 ∧
      payPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧
      (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64 ∧
      (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
      locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
      filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                 stderr := banner, fs := fs })⌝ ∗
    payPre ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT") .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗
    ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗
    ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64) .full poisonByte ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id) .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr ∗ ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
    sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝
#derive_abi_frames anyBannerPanicWithHookSpec

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem anyBanner_panic_with_hook_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (getStack : Nat) (tp payPtr payVtable getFn anyVtable locPtr filePtr envpPtr : BitVec 64)
    (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs mdq : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes msgBytes outBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry)
    (payPre : SepProp)
    (hban : panicBannerBytes fileBytes line col msgBytes = banner)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64))
    (hvtable_40 : ctx ⊢ ⌜(payVtable + 40#64).toNat % 8 = 0⌝ ∗
      ptsTo (payVtable + 40#64) .discarded (leBytes64 getFn))
    (hget : AbiCallOk onExit getFn ctx
      (payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre))
    (hpay_as_str : ∀ msgPtr, AbiCallOk onExit
      (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec payPtr anyVtable msgPtr (BitVec.ofNat 64 msgBytes.length) .full fieldOff)) :
    AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx
      (anyBannerPanicWithHookSpec onExit pl getStack tp payPtr payVtable locPtr filePtr envpPtr
        fieldOff dqLse dqPtr dqNull dqTid dqFs lseFlag poisonByte fileBytes outBytes banner
        line col acts mask entries payPre) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hook") _ _
  rw [hplPh.sym_ph_8]
  let pwhAtom := rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom
  have hcode : ctx ⊢ CodeAtomLoaded pwhAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_hook : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_inc := hplPh.no_veneers pwhAtom.id 52
  have hven_cas := hplPh.no_veneers pwhAtom.id 108
  have hven_dh := hplPh.no_veneers pwhAtom.id 168
  have hven_u59 := hplPh.no_veneers pwhAtom.id 228
  have hven_rp := hplPh.no_veneers pwhAtom.id 272
  have hhook_al8 := hplPh.hook_align
  dsimp only [pwhAtom] at hcode hven_inc hven_cas hven_dh hven_u59 hven_rp
  have hhook_al4 : (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id).toNat % 4 = 0 := by
    omega
  have hhook8_al := align8_add _ 8 hhook_al8 rfl (by have := hplPh.hook_bound; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [anyBannerPanicWithHookSpec]
  apply Reaches.assert_pure (φ := rb.x0 = payPtr ∧ rb.x1 = payVtable ∧ rb.x2 = locPtr ∧
    rb.x3.truncate 32 = 1#32 ∧ rb.x4.truncate 32 = 0#32 ∧ payPtr.toNat % 8 = 0 ∧
    payPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧ (tp + 0x40#64).toNat % 8 = 0 ∧
    (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64 ∧ (tp + 0x50#64).toNat % 8 = 0 ∧
    (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
    filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧
    (mask &&& SIGABRT_BIT) = 0#64 ∧
    (∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
               stderr := banner, fs := fs })) (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hw3, hw4, hpay_al, hpay_bnd, htp40_al, htp40_bnd9, htp50_al, htp50_bnd,
    hloc_al, hloc_bnd, hfile_bnd, hact, hmask, hexit⟩
  have htp48_bnd : (tp + 0x48#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 8#64 0x48#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 8 < 2 ^ 64)]
    omega
  sym_stack_alloc 144; rw [Nat.add_sub_cancel_left]
  have hs_al16 := sp_sub_al16 144 hsp hsp_bound rfl
  have hs8_al := sp_sub_off_al8 144 8 hsp hsp_bound rfl rfl (by decide)
  have hs16_al := sp_sub_off_al8 144 16 hsp hsp_bound rfl rfl (by decide)
  have hs24_al := sp_sub_off_al8 144 24 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 144 48 hsp hsp_bound rfl rfl (by decide)
  have hs64_al := sp_sub_off_al8 144 64 hsp hsp_bound rfl rfl (by decide)
  have hs80_al := sp_sub_off_al8 144 80 hsp hsp_bound rfl rfl (by decide)
  have hs96_al := sp_sub_off_al8 144 96 hsp hsp_bound rfl rfl (by decide)
  have hs112_al := sp_sub_off_al8 144 112 hsp hsp_bound rfl rfl (by decide)
  have hs128_al := sp_sub_off_al8 144 128 hsp hsp_bound rfl rfl (by decide)
  have hs48_bnd26 := sp_sub_off_bnd 144 48 26 hsp_bound (by decide)
  have hs72_bnd1 := sp_sub_off_bnd 144 72 1 hsp_bound (by decide)
  have hs73_bnd1 := sp_sub_off_bnd 144 73 1 hsp_bound (by decide)
  (conv => arg 3; rw [split_pwh_144 (rb.sp - 144#64)])
  sym_steps 13; rw [hx0, hx1, hx2, hw3, hw4]; refine reaches_with_pers htp ?_
  let ctx_tp := ctx ∗ tpidrOwn .discarded tp
  have hcode_tp : ctx_tp ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom pl :=
    Entails.trans (sepConj_elim_left ctx _) hcode
  have hinc := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _)
    (panic_count_increase_sym_ok (onExit := onExit) tp dqLse lseFlag hplPh hplRt hplEx hctxPh hctxRt)
  sym_call hinc; refine reaches_drop_ctx_ro ?_; refine reaches_pure_4th fun hw0_inc => ?_
  sym_steps 2; rw [and32_ff_eq_two hw0_inc]
  sym_branch hbne_inc
  dsimp only [ptsToU32, ptsToU64, ptsToU8]; sym_steps 3
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
    pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  sym_steps 2; sym_branch hbhs_hk
  sym_steps 4
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
    pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  have hcas4 := AbiCallOk.mono_ctx hcas4_code
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  dsimp only [aarch64Cas4AcqSpec, ptsToU8, ptsToU32] at hcas4; sym_call hcas4
  (conv => arg 3; rw [show (if (0#32 == BitVec.truncate 32 (BitVec.zeroExtend 64
    (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
    then BitVec.truncate 32 0#64 + BitVec.truncate 32 1#64 else 0#32) = 1#32 from rfl])
  refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
  sym_step; sym_branch hbne_cas <;> try (exfalso; simp [hx0_cas] at hbne_cas; done)
  sym_step; sym_branch hcbnz_hk
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (reorg_1_2_to_2_1 ((rb.sp - 144#64) + 8#64) payPtr payVtable locPtr) ?_
  rw [bv_add_add_c (rb.sp - 144#64) 8#64 16#64 24#64]
  refine reaches_with_ro_slot hvtable_40 fun _ => ?_; sym_steps 3; refine reaches_drop_3rd ?_
  refine step_atom_call_blr (R := ?R_blr1) (off := 140) (rn := .gpr 8#5)
    (cap := Nat.max getStack 1536)
    (spec := payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre)
    (hfx30 := payGetSpec_frameX30 _ _ _ _ _ _ _)
    (hpre_perm := ?hpre_blr1) (hcode := hcode) (htarget := rfl) (hsp := hs_al16)
    (hcap := Nat.le_max_left _ _) (hok := hget) (hcont := ?hk_blr1)
  case hpre_blr1 =>
    dsimp only [payGetSpec]
    exact intro_pure_in_tail_pre rfl (by sep_cancel; exact Entails.rfl)
  case hk_blr1 =>
    intro rb_get hcs_get; dsimp only [payGetSpec]
    (conv => arg 3; rw [sepConj_assoc ⌜_⌝])
    refine reaches_pure_4th fun ⟨hx0_get, hx1_get⟩ => ?_
    refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun msgPtr => ?_
    refine reaches_pull_exists_raw SepProp (by sep_cancel; exact Entails.rfl) fun _payPost => ?_
    refine reaches_pull_pure_after_regs fun hmsg_bnd => ?_
    rw [blr_regs_x01 hcs_get hx0_get hx1_get]; dsimp only; sym_steps 6
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 32#64 48#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 16#64 64#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 8#64 72#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 7#64 73#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xffffffffffffffe0#64 48#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff0#64 64#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff8#64 72#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff9#64 73#64]
    refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
      (reorg_2_1_to_1_2 ((rb.sp - 144#64) + 48#64) payPtr anyVtable locPtr) ?_
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64]
    have hdh := default_hook_sym_ok (onExit := onExit) tp ((rb.sp - 144#64) + 48#64)
      payPtr anyVtable locPtr filePtr msgPtr envpPtr fieldOff .full dqLse dqPtr dqNull
      .full .full .full .full .full mdq lseFlag poisonByte fileBytes msgBytes [] line col
      h381_ne0 hplPh hplEx hctxPh hctxEx htp his_zero (hpay_as_str msgPtr)
    dsimp only [defaultHookSpec, hookLockGlobals, ptsToU64, ptsToU32, ptsToU8] at hdh
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64,
        bv_add_add_c (rb.sp - 144#64) 48#64 25#64 73#64, List.nil_append] at hdh
    sym_call hdh; sym_step
    have hu59 := outlined_59_rwlock_unlock_ok (onExit := onExit) dqLse lseFlag hplPh hctxPh
    dsimp only [outlined59UnlockSpec, ptsToU8, ptsToU32] at hu59
    rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
      pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15] at hu59
    sym_call hu59; sym_steps 4
    dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
    rw [show pl.symAddr tlsLocalPanicCountSym = 0x40#64 from hplEx.sym_tls_local_panic_count]
    refine reaches_with_pers htp ?_
    have htp48 : (tp + 0x40#64) + 8#64 = tp + 0x48#64 := bv_add_add_c tp 0x40#64 8#64 0x48#64
    sym_steps 3; refine reaches_drop_4th ?_
    sym_branch htbz_u
    sym_steps 2
    have hctx_abort : ctx ⊢ RustStdPanicAbortCtx pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hrp := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _)
      (rust_panic_ok_of_ctx (onExit := onExit) hplRt.panicAbort hctx_abort tp dqTid dqFs
        acts mask outBytes (panicBannerBytes fileBytes line col msgBytes) entries)
    dsimp only [rustPanicSpec, sigabrtAbortPre, ptsToU32] at hrp
    refine reaches_with_pers htp ?_
    refine reaches_ent_sub
      (A := ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
        sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗
        stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (B := ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
        (∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                   stderr := panicBannerBytes fileBytes line col msgBytes, fs := fs })⌝ ∗
        ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
        sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗
        stderrStream (panicBannerBytes fileBytes line col msgBytes) ∗ fsEntries dqFs entries)
      (by sep_cancel; exact Entails.rfl)
      (pure_sepConj_intro_left ⟨hact, hmask, fun fs hfs => hban ▸ hexit fs hfs⟩ Entails.rfl) ?_
    sym_call hrp; refine reaches_drop_ctx_ro ?_
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

private def panicHandlerClosure0Spec (hookStack : Nat) (closurePtr argsPtr infoPtr a0 a1 locPtr : BitVec 64)
    (P : SepProp) : AbiSpec where
  stackNeed := 64 + hookStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsToU64 closurePtr .full argsPtr ∗
    ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
    ptsTo argsPtr .full (leBytes64 a0 ++ leBytes64 a1) ∗
    ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ P
  post := fun _ _ => ⌜False⌝
private #derive_abi_frames panicHandlerClosure0Spec

private def esbSpec (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec :=
  { stackNeed := 16 + (64 + hs)
    pre := (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).pre
    post := fun _ _ => ⌜False⌝ }
private #derive_abi_frames esbSpec

private def rbuSpec (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 48 + (16 + (64 + hs))
  pre := fun rb =>
    ⌜rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧
      ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsTo ip .full (leBytes64 ap ++ leBytes64 lp) ∗
    ptsTo (ip + 16#64) .full [1#8, 0#8] ∗
    ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P
  post := fun _ _ => ⌜False⌝
private #derive_abi_frames rbuSpec

private def panicFmtArgsSpec (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec :=
  { stackNeed := 192 + hs
    pre := fun rb => ⌜rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr⌝ ∗ P
    post := fun _ _ => ⌜False⌝ }
private #derive_abi_frames panicFmtArgsSpec

private theorem panic_fmt_to_closure0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp)
    (hplRt : RuntimePlacement pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hcl0 : ∀ cp ap ip, AbiCallOk onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec hs cp ap ip a0 a1 locPtr P)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (panicFmtArgsSpec hs a0 a1 locPtr P) := by
  have hesb : ∀ cp ap ip, AbiCallOk onExit (pl.symAddr endShortBacktraceSym) ctx
      (esbSpec hs cp ap ip a0 a1 locPtr P) := by
    intro cp ap ip; rw [hplRt.sym_end_short_backtrace]
    have hcode : ctx ⊢ CodeAtomLoaded rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_end_short_backtrace; have hc := hcl0 cp ap ip
    apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [esbSpec, panicHandlerClosure0Spec]
    apply Reaches.assert_pure (φ := rb.x0 = cp ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 24 ≤ 2 ^ 64 ∧
      ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64)
      (by sep_frame)
    rintro ⟨_, _, _, _, _, _, _⟩; sym_stack_alloc 16; sym_steps; sym_call hc
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  have hrbu : ∀ ap ip, AbiCallOk onExit (pl.symAddr rustBeginUnwindSym) ctx
      (rbuSpec hs ap ip a0 a1 locPtr P) := by
    intro ap ip; rw [hplRt.sym_rust_begin_unwind]
    have hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_rust_begin_unwind
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rbuSpec]
    apply Reaches.assert_pure (φ := rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧
      ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨rfl, ha_al, ha_bnd, hi_al, hi_bnd⟩; sym_stack_alloc 48
    have hs8_al := sp_sub_off_al8 48 8 hsp hsp_bound rfl rfl (by decide)
    have hs8_bnd := sp_sub_off_bnd 48 8 24 hsp_bound (by decide)
    have hs24_al := sp_sub_off_al8 48 24 hsp hsp_bound rfl rfl (by decide)
    have hs32_al := sp_sub_off_al8 48 32 hsp hsp_bound rfl rfl (by decide)
    sym_steps
    refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
      (reorg_2_1_to_1_2 ((rb.sp - 48#64) + 8#64) ap locPtr rb.x0) ?_
    rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64]
    have he := hesb ((rb.sp - 48#64) + 8#64) ap rb.x0
    dsimp only [esbSpec, panicHandlerClosure0Spec, ptsToU64] at he
    rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64] at he
    sym_call he; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  rw [hplRt.sym_panic_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplRt.ven_panic_fmt
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicFmtArgsSpec]
  apply Reaches.assert_pure (φ := rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr) (by sep_frame)
  rintro ⟨rfl, rfl, rfl⟩; sym_stack_alloc 64
  have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide)
  have hs8_bnd := sp_sub_off_bnd 64 8 16 hsp_bound (by decide)
  have hs24_al := sp_sub_off_al8 64 24 hsp hsp_bound rfl rfl (by decide)
  have hs24_bnd := sp_sub_off_bnd 64 24 18 hsp_bound (by decide)
  have hs40_al : ((rb.sp - 64#64) + 40#64).toNat % 2 = 0 := by
    have := sp_sub_off_al8 64 40 hsp hsp_bound rfl rfl (by decide); omega
  have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  sym_steps; have hu := hrbu ((rb.sp - 64#64) + 8#64) ((rb.sp - 64#64) + 24#64)
  dsimp only [rbuSpec] at hu; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64] at hu
  (conv => arg 3; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64,
    show leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
      [1#8, 0#8] from rfl])
  sym_call hu; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

private theorem lsr1_inline_tag {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (2 * n + 1) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem inline_tag_bit0 {n : Nat} (_hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, show (0 : Nat) < 64 by decide]

private def locHold (locPtr : BitVec 64) (fileBytes : List (BitVec 8)) (line col : BitVec 32) :
    SepProp :=
  PanicLocationAt locPtr fileBytes line col

private def staticPayPre (payPtr strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo payPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
  ptsTo strPtr .discarded bs

private theorem static_pay_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (payPtr strPtr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      ctx (payGetSpec 0 payPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) 0
        .discarded bs (staticPayPre payPtr strPtr bs)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payGetSpec]
  refine exec_abi_tail_jump (rb0 := rb) (cap := 0) (R := staticPayPre payPtr strPtr bs)
    (by dsimp only [staticStrPayloadGetSpec]; sep_perm) ?_ hsp (Nat.le_refl 0)
    (static_str_payload_get_atom_ok payPtr hctxEx) rfl rfl {}
  intro rb' _; dsimp only [staticStrPayloadGetSpec, staticPayPre]; rw [BitVec.add_zero]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ strPtr)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  exact pure_sepConj_intro_left hbnd (by sep_perm)

set_option maxRecDepth 6000 in
private theorem anyBanner_panic_const_closure0_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (hban : panicBannerBytes fileBytes line col msgAtom.bytes = banner)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec 1680 closurePtr argsPtr infoPtr (pl.atomAddr msgAtom.id)
        (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr
        (locHold locPtr fileBytes line col ∗ AnyBannerAbortPre onExit pl tp banner)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven2 := hplRt.ven_panic_handler_hook2
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom) (pl := pl)
      (off := 40)
      (tgt := .atom rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id 0))
  simp only [LinkPlacement.targetBase, ptsToU64, BitVec.add_zero] at hvt40
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [panicHandlerClosure0Spec, AnyBannerAbortPre, locHold]
  refine ro_bounds_from_ctx msgAtom pl hro_msg fun _ hmsg_b48 => ?_
  have hmsg_bnd : (pl.atomAddr msgAtom.id).toNat + msgAtom.bytes.length ≤ 2 ^ 64 :=
    Nat.le_trans (hmsg_sz ▸ hmsg_b48) (by decide)
  apply Reaches.assert_pure (φ := rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧
    closurePtr.toNat + 24 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
    infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨rfl, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩
  have hcl8_al := align8_add rb.x0 8 hcl_al rfl (by omega)
  have ha8_al := align8_add argsPtr 8 ha_al rfl (by omega)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl)
    (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_
  refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl)
    fun acts => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl)
    fun outBytes => ?_
  refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl)
    fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]
    exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]
    omega
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (unpack_abort_globals pl tp hplPh) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (split_pair_u64 argsPtr (pl.atomAddr msgAtom.id) _) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)) ?_
  (conv => arg 3; rw [show BitVec.ofNat 64 [1#8].length = 1#64 from rfl,
    bv_add_add_c infoPtr 16#64 1#64 17#64])
  sym_stack_alloc 64; have hs_al8 := sp_sub_al8 64 hsp hsp_bound rfl
  have hs_bnd16 : (rb.sp - 64#64).toNat + 16 ≤ 2 ^ 64 := by
    simpa [BitVec.add_zero] using sp_sub_off_bnd 64 0 16 hsp_bound (by decide)
  have hs32_al := sp_sub_off_al8 64 32 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  dsimp only [ptsToU64]; sym_steps 6; sym_branch htbnz
  · sym_steps 9; rw [lsr1_inline_tag hmsg_lt]
    refine reaches_with_ro_bytes hro_msg (hrel := hmsg_rel) (hlen := hmsg_sz) ?_
    refine reaches_ent_sub
      (A := ptsTo (rb.sp - 64#64) .full
          (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 msgAtom.bytes.length)) ∗
        ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes)
      (B := staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes)
      (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
    refine reaches_with_pers hlse ?_; refine reaches_with_pers henv ?_
    refine reaches_with_pers htid ?_
    have hhook := anyBanner_panic_with_hook_sym_ok 0 tp (rb.sp - 64#64)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id)
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) locPtr filePtr envpPtr
      0 .discarded .discarded .discarded .discarded dqFs .discarded lseFlag 0#8
      fileBytes msgAtom.bytes outBytes banner line col acts mask entries
      (staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes)
      hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp his_zero hvt40
      (static_pay_get_ok (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes hmsg_bnd hctxEx)
      (fun mp => payload_as_str_static_sym_ok (rb.sp - 64#64) mp _ .full hplPh hctxPh hctxEx)
    let ctx_hk := ctx ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes ∗
      PanicLocationAt locPtr fileBytes line col
    have hcode_hk : ctx_hk ⊢
        CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
      Entails.trans (sepConj_elim_left ctx _) hcode
    dsimp only [anyBannerPanicWithHookSpec, ptsToU64] at hhook
    sym_call (AbiCallOk.mono_ctx (ctx' := ctx_hk) (sepConj_elim_left ctx _) hhook)
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  · rw [inline_tag_bit0 hmsg_lt] at htbnz; simp at htbnz

/-- Arbitrary-banner spec for `core::panicking::panic_const::panic_const_sub_overflow`. -/
@[expose] def anyBannerPanicConstSubSpec (stackNeed : Nat) (locPtr : BitVec 64)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed⌝ ∗
    PanicLocationAt locPtr fileBytes line col ∗ abortPre
  post := fun _ _ => ⌜False⌝
#derive_abi_frames anyBannerPanicConstSubSpec

/-- `core::panicking::panic_const::panic_const_sub_overflow` terminates with `SIGABRT` and
the exact banner `panicBannerBytes fileBytes line col "attempt to subtract with overflow"`. -/
theorem anyBanner_panic_const_sub_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64)
    (fileBytes banner : List (BitVec 8)) (line col : BitVec 32) (abortPre : SepProp)
    (hban : panicBannerBytes fileBytes line col
      (bytesOfString "attempt to subtract with overflow") = banner)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ AnyBannerAbortPre onExit pl tp banner)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx
      (anyBannerPanicConstSubSpec stackNeed locPtr fileBytes line col abortPre) := by
  rw [hplRt.sym_panic_const_sub]
  have hcode : ctx ⊢
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hven := hplRt.ven_panic_const_sub
  have hmsg228 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.bytes =
      bytesOfString "attempt to subtract with overflow" := by decide
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [anyBannerPanicConstSubSpec]
  apply Reaches.assert_pure (φ := rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed) (by sep_frame)
  rintro ⟨hx0, hst⟩
  have hpfmt := panic_fmt_to_closure0 1680
    (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id) 67#64 locPtr _ hplRt hctxRt
    (anyBanner_panic_const_closure0_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom tp envpPtr
      locPtr lseFlag fileBytes banner line col (hmsg228 ▸ hban) hro rfl
      (by change 33 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx
      htp htid hlse henv his_zero)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl)
    (stackBelow_shrink (need := 16 + (192 + 1680)) (by unfold PANIC_HOOK_STACK at hst; omega)) ?_
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) habort ?_
  refine reaches_ent_sub
    (A := PanicLocationAt locPtr fileBytes line col)
    (B := locHold locPtr fileBytes line col)
    (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
  let ctx_sub := ctx ∗ PanicLocationAt locPtr fileBytes line col
  have hcode_sub : ctx_sub ⊢
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl :=
    Entails.trans (sepConj_elim_left ctx _) hcode
  sym_stack_alloc 16; sym_steps; rw [hx0]
  sym_call (AbiCallOk.mono_ctx (ctx' := ctx_sub) (sepConj_elim_left ctx _) hpfmt)
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-! ## 2. Entailment from `CliAbortPre (CliAbortEnv pl tp tdataBytes)` -/

theorem anyBannerAbortPre_of_cliAbortPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes banner : List (BitVec 8)}
    (htp_bnd : (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64).toNat + 80 ≤ 2 ^ 64)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (honExit : ∀ fs : FsState,
      onExit { exitCode := 134#64, signal := some 6, stdout := [], stderr := banner, fs := fs }) :
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    CliAbortPre (CliAbortEnv pl tp tdataBytes) ⊢ AnyBannerAbortPre onExit pl tp banner := by
  intro tp
  have hp16_bnd : (tp + 0x10#64).toNat + 80 ≤ 2 ^ 64 := htp_bnd
  have htp_mod : tp.toNat % 8 = 0 := copyTlsTp8_mod8 (pl.atomAddr builtin_tlsAtom.id)
  have hp16_mod : (tp + 0x10#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; change (tp.toNat + 16) % 2 ^ 64 % 8 = 0; omega
  have hp40_eq : tp + 0x40#64 = (tp + 0x10#64) + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp40_nat : (tp + 0x40#64).toNat = (tp + 0x10#64).toNat + 48 := by
    rw [hp40_eq, BitVec.toNat_add]; change ((tp + 0x10#64).toNat + 48) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have htls40_align : (tp + 0x40#64).toNat % 8 = 0 := by omega
  have htls40_bound : (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have htlen : tdataBytes.length = 48 := htls.tdata_len
  have hrep32 : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 24 0#8 ++ List.replicate 8 0#8 := rfl
  have hsplit_tls : ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ⊢
      ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) := by
    rw [hrep32]
    have hb1 : tdataBytes.length +
        (List.replicate 24 (0#8 : BitVec 8) ++ List.replicate 8 0#8).length ≤ 2 ^ 64 := by
      simp [htlen]
    rw [ptsTo_append (addr := tp + 16#64) (dq := .full) (bs1 := tdataBytes) hb1]
    have hadj : (tp + 16#64) + BitVec.ofNat 64 tdataBytes.length = tp + 0x40#64 := by
      rw [htlen]; exact hp40_eq.symm
    rw [hadj]
    have hb2 : (List.replicate 24 (0#8 : BitVec 8)).length +
        (List.replicate 8 (0#8 : BitVec 8)).length ≤ 2 ^ 64 := by simp
    rw [ptsTo_append (addr := tp + 0x40#64) (dq := .full) (bs1 := List.replicate 24 0#8)
      (bs2 := List.replicate 8 0#8) hb2]
    sep_frame
  dsimp only [CliAbortPre, CliAbortEnv, AnyBannerAbortPre]
  apply sepExists_elim; intro curEntries
  refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
  refine Entails.trans ?_ (sepExists_intro _ (fun _ => ({} : Arm64.SigAction)))
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine Entails.trans ?_ (sepExists_intro _ curEntries)
  have hpure : (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (({} : Arm64.SigAction)).handler = Arm64.SIG_DFL ∧
      (0#64 &&& Arm64.SIGABRT_BIT) = 0#64 ∧
      (∀ fs : Arm64.FsState, fs.entries = curEntries →
        onExit { exitCode := 134#64, signal := some 6, stdout := [],
                 stderr := banner, fs := fs }) :=
    ⟨htls40_align, htls40_bound, rfl, by simp, fun fs _ => honExit fs⟩
  refine Entails.trans ?_ (pure_sepConj_intro_left hpure Entails.rfl)
  have hkeep : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 168#64) .discarded 1#32 ∗
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ BssDataAtomInit abort_lockAtom pl ∗
      sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ fdOwn 1#64 .full stdioOutFdEntry ∗
      fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []) ∗
      stdoutStream [] ∗ fsEntries .full curEntries ⊢
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full curEntries := by
    sep_frame
  refine Entails.trans hkeep ?_
  sep_rw [hsplit_tls]; sep_perm

/-! ## 3. Whole-Process Abort Adequacy for Arbitrary `onExit` (`cli_mutant_abort_runsTo_gib2`) -/

private theorem init_fini_arrays_of_rodata {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    (RODataAtomLoaded s_00090Atom pl ∗ RODataAtomLoaded crtbegin_initAtom pl ∗
     RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
     RODataAtomLoaded crtbegin_finiAtom pl) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
  intro fn0 fn1 fn2 fnFini0
  have h0 : RODataAtomLoaded s_00090Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 := by
    rw [← hpl.init_arr0]
    simpa [LinkPlacement.targetBase] using
      (LibsignalBinary.Proofs.ExecveLink.roDataAtomLoaded_abs64_single (.atom init_have_lse_atomicsAtom.id 0)
        (atom := s_00090Atom) (pl := pl))
  have h1 : RODataAtomLoaded crtbegin_initAtom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 := by
    rw [← hpl.init_arr1]
    simpa [LinkPlacement.targetBase] using
      (LibsignalBinary.Proofs.ExecveLink.roDataAtomLoaded_abs64_single (.atom do_initAtom.id 0)
        (atom := crtbegin_initAtom) (pl := pl))
  have h2 : RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2 := by
    rw [← hpl.init_arr2]
    simpa [LinkPlacement.targetBase] using
      (LibsignalBinary.Proofs.ExecveLink.roDataAtomLoaded_abs64_single (.sym "__init_cpu_features" false)
        (atom := cb_aarch64_cpu_features_init_array_s8Atom) (pl := pl))
  have hf : RODataAtomLoaded crtbegin_finiAtom pl ⊢
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
    rw [← hpl.fini_arr0]
    simpa [LinkPlacement.targetBase] using
      (LibsignalBinary.Proofs.ExecveLink.roDataAtomLoaded_abs64_single (.atom do_finiAtom.id 0)
        (atom := crtbegin_finiAtom) (pl := pl))
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 hf))) ?_
  have hb1 : (leBytes64 fn0 ++ leBytes64 fn1).length + (leBytes64 fn2).length ≤ 2 ^ 64 := by
    change 16 + 8 ≤ 2 ^ 64; decide
  have hb0 : (leBytes64 fn0).length + (leBytes64 fn1).length ≤ 2 ^ 64 := by
    change 8 + 8 ≤ 2 ^ 64; decide
  have hl01 : BitVec.ofNat 64 (leBytes64 fn0 ++ leBytes64 fn1).length = 16#64 := rfl
  have hl0 : BitVec.ofNat 64 (leBytes64 fn0).length = 8#64 := rfl
  have hmerge : (ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) := by
    unfold ptsToU64; rw [ptsTo_append hb1, ptsTo_append hb0, hl01, hl0]; sep_cancel
  exact Entails.trans (by sep_cancel) (sepConj_mono_left _ hmerge)

/-- Core startup, CRT, `MuslRust`, `Mallocng`, `Runtime`, and `Cli` loaded bundle
(`LibsignalCliCoreLoaded` without `CryptoLoadedCtx`, so RO-masked ELF disproofs may leave
`libcrux_ml_kem` uncarved). -/
@[expose] def AnyBannerCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.startAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.libc_start_mainAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.libc_start_initAtom pl ∗
  VerifiedLibraries.MuslRust.crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  RODataAtomLoaded s_00090Atom pl ∗
  RODataAtomLoaded crtbegin_initAtom pl ∗
  RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.exit_exitAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.funcs_on_exitAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.exitAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.libc_exit_finiAtom pl ∗
  VerifiedLibraries.MuslRust.crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  RODataAtomLoaded crtbegin_finiAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.stdio_exitAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.close_fileAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.ofl_lockAtom pl ∗
  initLibcRustCtx pl ∗
  doInitCtx pl ∗
  doFiniCtx pl ∗
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.readAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.writeAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.memmoveAtom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl ∗
  MallocngLoadedAtoms pl ∗
  RuntimeLoadedCtx pl ∗
  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx pl

instance instSepPersistentAnyBannerCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold AnyBannerCoreLoaded; infer_instance

private theorem coreLoaded_to_muslStartCtx {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    (hpl : MutantCliStartupPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ⊢
      muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗
      doFiniCtx pl ∗ CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗
      RuntimeLoadedCtx pl := by
  intro fn0 fn1 fn2 fnFini0
  let L := AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
  have hdup : L ⊢ L ∗ L := by rw [← pers_dup L]; exact Entails.rfl
  have harr : L ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 :=
    Entails.trans (by dsimp only [L]; unfold AnyBannerCoreLoaded; sep_cancel)
      (init_fini_arrays_of_rodata hpl)
  refine Entails.trans hdup (Entails.trans (sepConj_mono_right L harr) ?_)
  dsimp only [L]
  unfold AnyBannerCoreLoaded muslRustStartCtx VerifiedLibraries.MuslRust.startCRustCtx
    VerifiedLibraries.MuslRust.libcStartMainRustCtx
    VerifiedLibraries.MuslRust.libcStartInitRustCtx
    VerifiedLibraries.MuslRust.libcExitFiniRustCtx
  sep_cancel

private theorem cliWritableInit_to_coins_and_maxLog {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) :
    CliWritableInit pl ⊢ |==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl) := by
  unfold CliWritableInit MaxLogOffCtx
  have hcoins := coinsGlobals_of_writableInit pl
  have hlog0 : BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ⊢
      |==> ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
    rw [hpl.sym_max_log_filter]; unfold BssDataAtomInit ptsToU64
    rw [show List.replicate rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom.size
      (0#8 : BitVec 8) = leBytes64 0#64 by decide]
    exact ptsTo_persist _ _ _
  have hdrop :
      (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
        BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl ∗
        RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl) ⊢
      BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
          BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl) := by
    sep_cancel
  refine Entails.trans hdrop (Entails.trans (sepConj_mono hlog0 hcoins) ?_)
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

private theorem cryptoWritableInit_to_storageInvs {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) :
    CryptoWritableInit pl ⊢
      AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl := by
  unfold CryptoWritableInit
  exact sepConj_mono (AesHwStorageInv_init hpl.sym_aes_storage)
    (sepConj_mono (Sha256HwStorageInv_init pl) (Sha512HwStorageInv_init pl))

/-- `.gib2` `MallocngIface` factory parametric in an arbitrary `onExit : ProcessOutcome → Prop`. -/
@[expose] noncomputable def mutantMkMallocngGib2OnExit {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (onExit : ProcessOutcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) :
    GName → MallocngIface onExit pl :=
  let inputs := cliInputs0 i
  fun γ =>
    mallocngWithFrame
      (mkMallocngIfaceGib2 hpl.mallocng (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno)
        (execveAuxvPtr sp0 inputs)
        (transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr inputs) inputs.init.auxv.randomBytes 0#8 γ)
      (cliShaHwStorageInv pl)

/-- Main-function obligation for a whole-process aborting run under an arbitrary `onExit`. -/
@[expose] def AnyBannerMainStepAt (vg : VaGranularity) (pl : LinkPlacement)
    (onExit : ProcessOutcome → Prop) (ExtraLoaded : SepProp)
    (sp0 : BitVec 64) (i : Inputs) (mkM : GName → MallocngIface onExit pl)
    (phdrAddr entryAddr : BitVec 64) (phnum : Nat) (tdataBytes : List (BitVec 8)) : Prop :=
  ∀ (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64), featWord ≠ 0#64 →
    let m := mkM γ
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let mainCtx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord
    let entries0 := (initFsState (cliProcessInputs i)).entries
    ∃ (mainSpec : AbiSpec) (R_keep : SepProp),
      mainSpec.stackNeed ≤ 6283264 ∧
      AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx mainSpec ∧
      (∀ rb0 : MachineRegs,
        rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb0.x1 = execveArgvPtr sp0 →
        CliMainSpatialPre pl m sp0 i entries0 vg.initSupply ∗
          CliAbortEnv pl tp tdataBytes ⊢ mainSpec.pre rb0 ∗ R_keep) ∧
      (∀ rb0 rb' : MachineRegs, CalleeSavedPreserved rb0 rb' →
        rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb0.x1 = execveArgvPtr sp0 →
        mainSpec.post rb0 rb' ∗ R_keep ⊢ ⌜False⌝)

set_option maxHeartbeats 600000 in
/-- Whole-process `_start → __init_libc → .init_array → main (aborts via onExit)` adequacy
for arbitrary `onExit : ProcessOutcome → Prop` on a mutant (or RO-masked) `ElfImage`. -/
theorem cli_mutant_abort_runsTo_gib2 {elf : ElfImage} {i : Inputs}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      AnyBannerMainStepAt .gib2 pl onExit (LoadedCtx ∗ emp) s0.sp i
        (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes) :
    ∃ s0, elf.loadState (cliProcessInputs i) = .ok s0 ∧
      ProcessRunsTo Program.pureMem s0 onExit := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf' hentry hpl.entry_ge_mmap_min hbrk
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  let mkM := mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum
  let inputs := cliInputs0 i; let sp0 := s0.sp
  let auxvPtr := execveAuxvPtr sp0 inputs
  let auxvPairs := transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let randPtr := transparentRandomAddr inputs; let rand16 := inputs.init.auxv.randomBytes
  let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let entries0 := (initFsState (cliProcessInputs i)).entries
  let lseVal := lseFlagOfHwcap (lookupAuxvFirst auxvPairs 16#64)
  have hmk_ctx : ∀ γ, (MallocngLoadedAtoms pl ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      auxvPtr auxvPairs randPtr rand16 0#8 ∗ MuslAllocDepsCtx pl) ⊢ (mkM γ).Ctx := fun γ => by
    have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.mallocng muslDeps
      auxvPtr auxvPairs randPtr rand16 0#8 γ
    rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc
  have hmk_init : ((MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗
      physMem (2 ^ 30) ∗ vaSlotsAt .gib2 VaGranularity.gib2.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) VaGranularity.gib2.initSupply := by
    have hinit := mkMallocngIfaceGib2_init_heapCore hpl.mallocng muslDeps
      auxvPtr auxvPairs randPtr rand16 0#8 elf.brkStart (2 ^ 30) 130800 hb_min hb_lim
      (by decide : 2 ^ 30 ≤ VaGranularity.gib2.slotBytes)
    refine Entails.trans (sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
    refine Entails.trans (bupd_frame_r _ (cliShaHwStorageInv pl)) (bupd_mono ?_)
    rw [sepExists_sepConj_left]; exact Entails.rfl
  have hexec : fullStateWorldAt .gib2 s0 ⊢ ExecAt onExit elf.entry := by
    rw [← sepConj_emp (fullStateWorldAt .gib2 s0)]
    obtain ⟨_, hsp_init, _, hcap_raw⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have hv0 := cliInputs0_valid hascii hfit
    have hauxv_props := transparent_auxv_props (phdrAddr := phdrAddr) (phent := 56)
      (phnum := phnum) (entryAddr := entryAddr) hv0
    dsimp only at hauxv_props; rw [← hsp_init] at hauxv_props
    rcases hauxv_props with ⟨hauxv_nz, hauxv_rand, _, _, _, hauxv_end, hrand_len, hrand_end⟩
    have hcarve' :
        memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
          |==> (LoadedCtx ∗
            (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
              (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗
              SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl))) := by
      refine Entails.trans (hcarve s0 hload) (bupd_bind ?_)
      refine Entails.trans (sepConj_mono_right LoadedCtx hwritable) ?_
      unfold LibsignalCliStaticWritable
      refine Entails.trans (sepConj_mono_right LoadedCtx
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono (cryptoWritableInit_to_storageInvs hpl.cliAll)
            (sepConj_mono_right _ (cliWritableInit_to_coins_and_maxLog hpl.cliAll))))))) ?_
      let RestW := LoadedCtx ∗ MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗
        LibsignalCliRustStdWritable pl ∗
        (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗
        SpqrWritableInit pl
      refine Entails.trans (by dsimp only [RestW]; sep_perm :
        _ ⊢ (|==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗ RestW) ?_
      exact Entails.trans (bupd_frame_r _ RestW) (bupd_mono (by dsimp only [RestW]; sep_perm))
    have hworld := cli_world_init_at .gib2 hcarve' hentry hphdr hphent hphnum hbrk hascii hfit hload
    refine ExecAt.bupd_left (Entails.trans (sepConj_mono_left emp hworld) (bupd_frame_r _ emp)) ?_
    let E := TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
    have hauxv_enc := transparent_auxv_encode (sp := sp0) (phdrAddr := phdrAddr) (phent := 56)
      (phnum := phnum) (entryAddr := entryAddr) hv0
    have hrand_pts := transparent_random_ptsTo (sp := sp0) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
    have hargv_own := transparent_cliArgvCstrsOwn (sp := sp0) (phdrAddr := phdrAddr)
      (phnum := phnum) (entryAddr := entryAddr) hv0
    have hphdr_tdata :
        LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes :=
      Entails.trans hloaded_core (by unfold AnyBannerCoreLoaded; sep_cancel)
    have hmusl_loaded := Entails.trans hloaded_core (coreLoaded_to_muslStartCtx hpl)
    have hfdc_split :
        fdCredit (FsState.maxOpenFds - 3) = (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
      conv => lhs; rw [show FsState.maxOpenFds - 3 = 1 + (FsState.maxOpenFds - 4) by decide]
      exact fdCredit_add 1 (FsState.maxOpenFds - 4)
    have hfeat_bss :
        BssDataAtomInit aarch64_cpu_featuresAtom pl =
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 := by
      unfold BssDataAtomInit ptsToU64
      rw [show List.replicate aarch64_cpu_featuresAtom.size (0#8 : BitVec 8) =
        leBytes64 0#64 by decide]
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id; let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"; let fnFini0 := pl.atomAddr do_finiAtom.id
    let crtCtx : SepProp :=
      muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗ doFiniCtx pl ∗
      CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗ RuntimeLoadedCtx pl ∗
      MutantStartupCliCtx pl ∗ LoadedCtx ∗ emp ∗ MaxLogOffCtx pl ∗
      CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ptsTo randPtr .discarded rand16 ∗ E
    have : SepPersistent crtCtx := by dsimp only [crtCtx, E]; unfold MaxLogOffCtx; infer_instance
    let initArrGlobals : SepProp :=
      ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
      ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 ∗
      ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64
    let abortCore : SepProp :=
      RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ BssDataAtomInit abort_lockAtom pl ∗
      sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
      fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []
    let mainNonHeap : SepProp :=
      CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
      CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
      fsEntries .full entries0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
      fdCredit (FsState.maxOpenFds - 4)
    let mallocPre : SepProp :=
      (MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
        vaSlotsAt .gib2 VaGranularity.gib2.initSupply) ∗
        (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)
    let mainRest : SepProp :=
      mallocPre ∗ mainNonHeap ∗ ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗ abortCore
    have hprep :
        ((LoadedCtx ∗
            (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
              (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗
              SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗
            regsOwn (initMachineRegs sp0) ∗ E ∗
            StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
            tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
            fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt .gib2 VaGranularity.gib2.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗ stdinStream i.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
            stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries0) ∗ emp) ⊢
        (crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
          StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          MuslRustStartupGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals ∗ mainRest) := by
      have hL4 := Entails.trans
        (by rw [← pers_dup LoadedCtx, ← pers_dup LoadedCtx, ← pers_dup LoadedCtx]; exact Entails.rfl :
          LoadedCtx ⊢ LoadedCtx ∗ LoadedCtx ∗ LoadedCtx ∗ LoadedCtx)
        (sepConj_mono hmusl_loaded (sepConj_mono hphdr_tdata (sepConj_mono hloaded_cli Entails.rfl)))
      have hE7 : E ⊢ E ∗ E ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
          ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ptsTo randPtr .discarded rand16 ∗
          CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
          CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) := by
        have hd : E ⊢ E ∗ E ∗ E ∗ E ∗ E ∗ E ∗ E := by
          rw [← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E]
          exact Entails.rfl
        exact Entails.trans hd (sepConj_mono_right E (sepConj_mono_right E
          (sepConj_mono hauxv_enc (sepConj_mono hauxv_enc
            (sepConj_mono hrand_pts (sepConj_mono hargv_own hargv_own))))))
      let Wrest := (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
        (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗
        SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗
        regsOwn (initMachineRegs sp0) ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
        tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
        fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt .gib2 VaGranularity.gib2.initSupply ∗
        sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
        sigPendingOwn 0#64 ∗ stdinStream i.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗
        fdOwn 2#64 .full stdioOutFdEntry ∗ stdoutStream [] ∗ stderrStream [] ∗
        fsEntries .full entries0 ∗ emp
      refine Entails.trans (by dsimp only [Wrest]; sep_perm : _ ⊢ LoadedCtx ∗ E ∗ Wrest) ?_
      refine Entails.trans (sepConj_mono hL4 (sepConj_mono_left Wrest hE7)) ?_
      dsimp only [Wrest, crtCtx, initArrGlobals, mainRest, mallocPre, mainNonHeap, abortCore, E]
      unfold MuslRustWritableInit LibsignalCliRustStdWritable
      rw [hfdc_split, hfeat_bss,
        show BssDataAtomInit aarch64_have_lse_atomicsAtom pl =
          ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 from rfl,
        show BssDataAtomInit initialized_3266Atom pl =
          ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] from rfl,
        show BssDataAtomInit finalized_3275Atom pl =
          ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] from rfl]
      sep_cancel
    refine Entails.trans hprep ?_; rw [hentry, hpl.entry_eq]
    refine Reaches.to_execAt (post := fun _ => ⌜False⌝) ?_ (fun _ => false_elim _)
    have hunpack_stdio :
        (crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
          StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          MuslRustStartupGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals ∗ mainRest) ⊢
        ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
          (crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
            StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
            (ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
              initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals) ∗
            (mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
              (pl.atomAddr stderr_FILEAtom.id) fileBs)) := by
      unfold MuslRustStartupGlobalsInit
      let Urest := crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
        StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals ∗ mainRest
      refine Entails.trans (by dsimp only [Urest]; sep_perm :
        _ ⊢ MuslRustStdioGlobalsInit pl ∗ Urest) ?_
      refine Entails.trans
        (sepConj_mono_left Urest (unpack_muslRustStdioGlobalsInit hpl.startup)) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun _ => by dsimp only [Urest]; sep_perm
    refine Reaches.mono_pre hunpack_stdio
      (Reaches.exists_left fun fileBs => Reaches.pure_left fun hunt => ?_)
    let postCtx := LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
    let stage2Ctx := crtCtx ∗ postCtx
    let auxCalleeCtx := CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
    have hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") auxCalleeCtx
        (getauxvalSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs) :=
      getauxval_sym_ok auxvPtr .discarded .discarded auxvPairs
        hpl.sym_getauxval hpl.cliAll.sym_errno_alias hpl.ven_getauxval_errno
    have hfn0_ok : AbiCallOk onExit fn0 stage2Ctx
        (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
          (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#8) :=
      AbiCallOk.mono_ctx
        (by dsimp only [stage2Ctx, crtCtx, auxCalleeCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
        (init_have_lse_atomics_atom_ok onExit pl auxCalleeCtx (pl.symAddr "__libc") auxvPtr
          .discarded .discarded auxvPairs 0#8 hgetauxval hpl.cliAll.ven_lse_aux)
    have hfn1_ok : AbiCallOk onExit fn1 stage2Ctx (doInitSpec pl) :=
      AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtx]; sep_cancel)
        (do_init_atom_ok onExit pl hpl.reg_frame_zero)
    have hfn2_ok : AbiCallOk onExit fn2 stage2Ctx
        (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
          (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#64) :=
      AbiCallOk.mono_ctx
        (by dsimp only [stage2Ctx, crtCtx, auxCalleeCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
        (init_cpu_features_sym_ok auxCalleeCtx (pl.symAddr "__libc") auxvPtr .discarded .discarded
          auxvPairs 0#64 hpl.cliAll.sym_init_cpu_features hgetauxval
          hpl.cliAll.ven_cpu_aux1 hpl.cliAll.ven_cpu_aux2 hpl.cliAll.ven_cpu_ctor)
    have hfini_ok : AbiCallOk onExit fnFini0 stage2Ctx (doFiniSpec pl) :=
      AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtx]; sep_cancel)
        (do_fini_atom_ok onExit pl hpl.cxa_fin_zero hpl.dereg_frame_zero)
    have hlock_ok : AbiCallOk onExit (pl.symAddr "__lock") stage2Ctx
        (lockNoopSpec (pl.symAddr "__libc") .discarded) :=
      AbiCallOk.mono_ctx
        (by dsimp only [stage2Ctx, crtCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
        (lock_sym_ok .discarded hpl.cliAll.sym_lock)
    let tlsTail := ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
    let envSlot := ptsToU64 (pl.symAddr "__environ") .full
      (AtomSep.Process.execveEnvpPtr sp0 inputs)
    let auxShared := ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ErrnoOwn
    let P0 := auxShared ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 ∗
      ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
    let P1 := auxShared ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
      ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
    let P2 := auxShared ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
      ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
    let P3 := ErrnoOwn ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
      (∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord) ∗ envSlot ∗ tlsTail
    let hk : MuslRustStage2Hooks onExit pl stage2Ctx :=
      { fn0 := fn0, fn1 := fn1, fn2 := fn2, fnFini0 := fnFini0, sInit := 112, sFini := 0
        spec0 := initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
          (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#8
        spec1 := doInitSpec pl
        spec2 := initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
          (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#64
        specFini0 := doFiniSpec pl
        P0 := P0, P1 := P1, P2 := P2, P3 := P3
        R0 := ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
        R1 := auxShared ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
        R2 := ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗ envSlot ∗ tlsTail
        QFini0 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
        QFini1 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8], RFini0 := emp
        dqOfl := .full, dqStdin := .full, dqStdout := .full, dqStderr := .full, dqFile := .full
        fPtr := pl.atomAddr stderr_FILEAtom.id, fileBs := fileBs
        outBytes := [], errBytes := [], dqFs := .full, entries := entries0
        hs0 := by dsimp only [initHaveLseAtomicsSpec]; decide
        hs1 := by dsimp only [doInitSpec]; decide
        hs2 := by dsimp only [initCpuFeaturesSpec]; decide
        hx30_0 := initHaveLseAtomicsSpec_frameX30 _ _ _ _ _ _ _
        hx30_1 := doInitSpec_frameX30 pl
        hx30_2 := initCpuFeaturesSpec_frameX30 _ _ _ _ _ _ _
        hfn0 := hfn0_ok, hfn1 := hfn1_ok, hfn2 := hfn2_ok
        hpre0 := fun _ => by
          dsimp only [P0, auxShared, initHaveLseAtomicsSpec]; conv => rhs; rw [sepConj_assoc]
          exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_end⟩ (by sep_perm)
        hpost0 := fun _ _ _ => by dsimp only [P1, auxShared, initHaveLseAtomicsSpec, lseVal]; sep_perm
        hpre1 := fun _ => by dsimp only [P1, doInitSpec]; sep_perm
        hpost1 := fun _ _ _ => by dsimp only [P2, auxShared, doInitSpec]; sep_cancel
        hpre2 := fun _ => by
          dsimp only [P2, auxShared, initCpuFeaturesSpec]; conv => rhs; rw [sepConj_assoc]
          exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_end⟩ (by sep_perm)
        hpost2 := fun _ _ _ => by dsimp only [P3, initCpuFeaturesSpec]; sep_cancel
        hsFini := by dsimp only [doFiniSpec]; decide
        hx30_fini := doFiniSpec_frameX30 pl, hfnFini0 := hfini_ok
        hpreFini0 := fun _ => by dsimp only [doFiniSpec]; sep_frame
        hpostFini0 := fun _ _ _ => by dsimp only [doFiniSpec]; sep_cancel
        hf_ne := hpl.startup.stderr_file_ne_zero, huntouched := hunt, hlock := hlock_ok }
    let outerMainSpec : AbiSpec :=
      { stackNeed := 6283264
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧
            rb.x1 = execveArgvPtr sp0⌝ ∗
          P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore
        post := fun _ _ => ⌜False⌝ }
    have houter_ok : AbiCallOk onExit (pl.symAddr "main") stage2Ctx outerMainSpec := by
      apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [outerMainSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧
          rb0.x1 = execveArgvPtr sp0⌝ ∗
          (stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ P3 ∗ mallocPre ∗
            mainNonHeap ∗ abortCore))
        (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
      let callKeep := stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗
        tlsTail ∗ mainNonHeap ∗ abortCore
      have hex_feat :
          (stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ P3 ∗ mallocPre ∗
            mainNonHeap ∗ abortCore) ⊢
          ∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗
            ((mallocPre ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
              ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord ∗ envSlot) ∗
              callKeep) := by
        dsimp only [P3, callKeep]
        simp only [sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
        exact sepExists_mono fun _ => by sep_perm
      refine Reaches.mono_pre hex_feat
        (Reaches.exists_left fun featWord => Reaches.pure_left fun hfeat_nz => ?_)
      let envPers := ptsToU64 (pl.symAddr "__environ") .discarded
        (AtomSep.Process.execveEnvpPtr sp0 inputs)
      have hbupd_m :
          (mallocPre ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord ∗ envSlot) ⊢
          |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) VaGranularity.gib2.initSupply ∗
            ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers := by
        refine Entails.trans (sepConj_mono hmk_init (sepConj_mono (ptsTo_persist _ _ _)
          (sepConj_mono (ptsTo_persist _ _ _) (ptsTo_persist _ _ _)))) ?_
        refine Entails.trans
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
        refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
        refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
        rw [sepExists_sepConj_left]; exact Entails.rfl
      refine Reaches.bupd_left
        (Entails.trans (sepConj_mono_left callKeep hbupd_m) (bupd_frame_r _ callKeep)) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun γ => ?_
      let m := mkM γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 i phdrAddr entryAddr
        tp phnum lseVal featWord
      let abortEnv := CliAbortEnv pl tp tdataBytes
      let tpTid := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
      have hm_ctx : (stage2Ctx ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid) ⊢
          mainCtx := by
        have hm_aux : (postCtx ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
            ptsTo randPtr .discarded rand16) ⊢
            MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 0#8 :=
          pure_sepConj_intro_left ⟨hauxv_nz, hauxv_rand, hauxv_end, hrand_len, hrand_end⟩ Entails.rfl
        have hm_in : (MallocngLoadedAtoms pl ∗ (postCtx ∗
            ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
            ptsTo randPtr .discarded rand16) ∗ MutantStartupCliCtx pl) ⊢ m.Ctx :=
          Entails.trans
            (sepConj_mono Entails.rfl (sepConj_mono hm_aux (by unfold MutantStartupCliCtx; sep_cancel)))
            (hmk_ctx γ)
        have hdup_p : postCtx ⊢ postCtx ∗ postCtx := by rw [← pers_dup postCtx]; exact Entails.rfl
        let Ckeep := (LoadedCtx ∗ emp) ∗ MaxLogOffCtx pl ∗
          CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
          ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid ∗ E
        let Min := MallocngLoadedAtoms pl ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
          ptsTo randPtr .discarded rand16 ∗ MutantStartupCliCtx pl
        have h1 : (stage2Ctx ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid) ⊢
            postCtx ∗ (Min ∗ Ckeep) := by dsimp only [stage2Ctx, crtCtx, Min, Ckeep]; sep_cancel
        refine Entails.trans h1 (Entails.trans (sepConj_mono_left _ hdup_p) ?_)
        have h2 : (postCtx ∗ postCtx) ∗ (Min ∗ Ckeep) ⊢
            (MallocngLoadedAtoms pl ∗ (postCtx ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
              ptsTo randPtr .discarded rand16) ∗ MutantStartupCliCtx pl) ∗ (postCtx ∗ Ckeep) := by
          dsimp only [Min]; sep_perm
        refine Entails.trans h2 (Entails.trans (sepConj_mono_left _ hm_in) ?_)
        dsimp only [mainCtx, CliMainStartupCtx, postCtx, Ckeep, tpTid, envPers, inputs, E]; sep_perm
      obtain ⟨innerSpec, R_keep, hneed, hinner_ok, hinner_pre, hinner_post⟩ :=
        hmain s0 hload γ lseVal featWord hfeat_nz
      have hcall := (AbiCallOk.frame R_keep hinner_ok) rb0 6283264 hsp0 hneed
      unfold cliMainSym at hcall
      have htp_step : tlsTail ∗ abortCore ⊢ tpTid ∗ abortEnv := by
        dsimp only [tlsTail, tpTid, abortEnv, CliAbortEnv, abortCore]
        have hdup_tp : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
          rw [← pers_dup (tpidrOwn .discarded tp)]; exact Entails.rfl
        have hdup_tid : ptsToU32 (tp - 0xa8#64) .discarded 1#32 ⊢
            ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 := by
          rw [← pers_dup (ptsToU32 (tp - 0xa8#64) .discarded 1#32)]; exact Entails.rfl
        exact Entails.trans
          (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono hdup_tp hdup_tid)))
          (by sep_perm)
      have hheap_eq : (ErrnoOwn ∗ m.HeapCore (2 ^ 30) VaGranularity.gib2.initSupply) =
          m.Heap (2 ^ 30) VaGranularity.gib2.initSupply :=
        (m.heap_eq_errno_sep (2 ^ 30) VaGranularity.gib2.initSupply).symm
      have hpre_all :
          ((m.HeapCore (2 ^ 30) VaGranularity.gib2.initSupply ∗
              ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
              ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers) ∗
            callKeep) ⊢
          mainCtx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ (innerSpec.frame R_keep).pre rb0 := by
        dsimp only [callKeep, AbiSpec.frame]
        let Cpre := stage2Ctx ∗
          ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers
        have hg1 :
            ((m.HeapCore (2 ^ 30) VaGranularity.gib2.initSupply ∗
                ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
                ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers) ∗
              stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗ tlsTail ∗
              mainNonHeap ∗ abortCore) ⊢
            (tlsTail ∗ abortCore) ∗ Cpre ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
              (ErrnoOwn ∗ m.HeapCore (2 ^ 30) VaGranularity.gib2.initSupply) ∗ mainNonHeap := by
          dsimp only [Cpre]; sep_perm
        rw [hheap_eq] at hg1
        refine Entails.trans hg1 (Entails.trans (sepConj_mono_left _ htp_step) ?_)
        have hg2 :
            (tpTid ∗ abortEnv) ∗ Cpre ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
              m.Heap (2 ^ 30) VaGranularity.gib2.initSupply ∗ mainNonHeap ⊢
            (Cpre ∗ tpTid) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
              (CliMainSpatialPre pl m sp0 i entries0 VaGranularity.gib2.initSupply ∗ abortEnv) := by
          dsimp only [Cpre, CliMainSpatialPre, mainNonHeap]; sep_perm
        refine Entails.trans hg2 (sepConj_mono (Entails.trans (by dsimp only [Cpre]; sep_perm) hm_ctx)
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
        exact hinner_pre rb0 hx0 hx1
      refine Reaches.mono_pre hpre_all (Reaches.mono_post ?_ hcall)
      intro pc'; dsimp only [AbiSpec.frame]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_)
      exact sepConj_mono_right _ (sepConj_mono_right _ (hinner_post rb0 rb' hcs hx0 hx1))
    have hinit_libc_ok : AbiCallOk onExit (pl.symAddr "__init_libc") crtCtx
        ((initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes 0#64).frame initArrGlobals) := by
      have hmset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) _ :=
        AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
          (memset_uninit_sym_ok hpl.sym_memset)
      have hmcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl) _ :=
        AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel)
          (memcpy_sym_ok .discarded (List.replicate 48 0#8) tdataBytes hpl.cliAll.hrm.sym_memcpy)
      exact AbiCallOk.mono_ctx (by dsimp only [crtCtx]; sep_cancel) (AbiCallOk.frame initArrGlobals
        (init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
          phdrBytes tdataBytes 0#64 hpl.startup.toMuslRustInitLibcPlacement hmset hmcpy))
    have hargc_eq : BitVec.ofNat 64 inputs.argv.length =
        BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) := by
      rw [transparentArgvPairs_cliInputs0_length]
      simp [inputs, cliInputs0, cliProcessInputs, CryptoVerification.SignalSession.processInputs]
    exact muslRust_start_tid_reaches
      (postCtx := postCtx)
      (preInit := ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals)
      (initLibcSpec := (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes 0#64).frame initArrGlobals)
      (mainSpec := outerMainSpec)
      (R := mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
        (pl.atomAddr stderr_FILEAtom.id) fileBs)
      (R_main := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗
        StdioExitUntouchedGlobals pl .full .full .full .full .full
          (pl.atomAddr stderr_FILEAtom.id) fileBs)
      (R_exit := emp)
      hpl.startup.toMuslRustStartPlacement hk
      (by dsimp only [crtCtx]; sep_cancel)
      (by dsimp only [AbiSpec.frame, initLibcTidSpec, outerMainSpec, hk, stage2StackNeed,
        sp0, inputs] at hcap_raw ⊢; omega)
      hinit_libc_ok
      (fun rb_in _ hx0 hx1 => by
        dsimp only [AbiSpec.frame, initLibcTidSpec, initMachineRegs] at hx0 ⊢; rw [sepConj_assoc]
        exact pure_sepConj_intro_left
          ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
            htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
            htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩
          (by sep_perm))
      (fun _ _ _ _ _ _ => by
        dsimp only [AbiSpec.frame, initLibcTidSpec, VerifiedLibraries.MuslRust.initLibcRustGlobalsPost,
          postCtx, hk, P0, auxShared, envSlot, tlsTail, initArrGlobals]
        have hdup_p : LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ⊢
            LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr := by
          conv => lhs; rw [pers_dup (LibcPostInitCtx (pl.symAddr "__libc") auxvPtr)]
          exact sepConj_mono_right _ (by unfold LibcPostInitCtx; sep_cancel)
        refine Entails.trans (by sep_cancel : _ ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗
          (ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ErrnoOwn ∗
            ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 ∗
            ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗
            ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs) ∗
            ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32)) ?_
        exact Entails.trans (sepConj_mono_left _ hdup_p) (by sep_perm))
      libcPostInitCtx_need_locks_zero houter_ok ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      (fun rb_in _ hx0 hx1 _ => by
        dsimp only [outerMainSpec, mainRest, hk, initMachineRegs] at hx0 hx1 ⊢
        rw [hargc_eq] at hx0; conv => rhs; rw [sepConj_assoc]
        exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (by sep_cancel))
      (fun _ _ _ _ _ _ _ => by
        dsimp only [outerMainSpec]
        exact Entails.trans (sepConj_elim_left _ _) (false_elim _))
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  exact ⟨s0, hload, elf_loadState_adequacy_at .gib2 htop hload hexec⟩

/-! ## 4. Disjoint `ProcessRunsTo` Contradiction → `cliRun elf i = none` -/

/-- Two total `ProcessRunsTo` derivations from the same state with disjoint outcome
predicates contradict each other. -/
theorem processRunsTo_disjoint_false {prog : Program} {s0 : State}
    {P1 P2 : ProcessOutcome → Prop}
    (h1 : ProcessRunsTo prog s0 P1) (h2 : ProcessRunsTo prog s0 P2)
    (hdisj : ∀ out, P1 out → P2 out → False) : False := by
  unfold ProcessRunsTo at h1 h2
  generalize ([] : List Effect) = tr at h1 h2
  induction h1 with
  | @here s tr hd1 =>
    rcases hd1 with ⟨out1, ht1, hp1, _⟩ | ⟨_, hfalse⟩
    · have hnr : s.status ≠ .Running := by
        rcases ht1 with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> (intro h; rw [h] at hs; cases hs)
      cases h2 with
      | here hd2 =>
        rcases hd2 with ⟨out2, ht2, hp2, _⟩ | ⟨_, hfalse⟩
        · have heq : out1 = out2 := by
            rcases ht1 with ⟨c1, hs1, rfl⟩ | ⟨sg1, hs1, rfl⟩ <;>
              rcases ht2 with ⟨c2, hs2, rfl⟩ | ⟨sg2, hs2, rfl⟩ <;> simp_all
          exact hdisj out1 hp1 (heq ▸ hp2)
        · exact hfalse
      | step hrun _ _ => exact hnr hrun
    · exact hfalse
  | @step s tr hrun hprog _ ih =>
    cases h2 with
    | here hd2 =>
      rcases hd2 with ⟨_, ht2, _, _⟩ | ⟨hoom, _⟩
      · rcases ht2 with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> (rw [hrun] at hs; cases hs)
      · rw [hrun] at hoom; cases hoom
    | step _ _ hnext2 =>
      obtain ⟨s', hstep⟩ := hprog
      exact ih s' hstep (hnext2 s' hstep)

/-- If `elf` loads to `s0` on `i` and `ProcessRunsTo Program.pureMem s0 onExit` holds for an
`onExit` predicate matching NO `Outcome`, then `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_processRunsTo_unmatched {elf : ElfImage} {i : Inputs} {s0 : State}
    {onExit : ProcessOutcome → Prop}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hruns : ProcessRunsTo Program.pureMem s0 onExit)
    (hunmatched : ∀ o out, onExit out → ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  unfold cliRun
  split
  · rename_i hex
    exfalso
    obtain ⟨o, s0', hload', hruns'⟩ := hex
    rw [hload] at hload'; injection hload' with heq; subst heq
    exact processRunsTo_disjoint_false hruns hruns' (fun out h1 h2 => hunmatched o out h1 h2)
  · rfl

end BugInjection.Proofs.Computational.NatTail.AnyBannerAbort
