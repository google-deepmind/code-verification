/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.StartupCli.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import

/-!
# `libsignal-cli` Whole-Process `_start → .init_array → main → exit` Core (`Cli.MainExecStartup2`)

Defines the 3-tier `SIGABRT` abort environment (`CliAbortEnv`, `CliAbortTidEnv`, `CliAbortRunEnv`,
`CliAbortPre`), `CliPanicWrappers`, `CliMainStartupCtx` (persisting
`ptsToU32 (tp - 0xa8#64) .discarded 1#32` and `TransparentExecveStackLayout`), `CliMainSpatialPre`,
and proves the zero-`ExecveInfoUnfold` whole-process CRT bridge `cli_start_execAt_of_mallocng` via
`LibsignalBinary.Proofs.Runtime.StartupCli.Top` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecStartup2

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessOutcome STACK_BASE_MIN initFsState)
open AtomSep (SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs AbiSpec AbiCallOk
  CalleeSavedPreserved ExecAt Reaches fullStateWorldTreeAt memPool StackBelow emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsTo_persist regsOwn tpidrOwn brkOwn physMem fdCredit fdCredit_add
  vaSlotsAt sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn stdinStream fdOwn stdioOutFdEntry
  stdoutStream stderrStream fsEntries fsTreeOwn fsTreeOwn_to_fsEntries false_elim pers_dup
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_emp sepConj_mono
  sepConj_mono_left sepConj_mono_right bupd_bind bupd_frame_r bupd_mono)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit BssDataAtomInit)
open AtomSep.Process (initMachineRegs execveStackBaseNat execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout MuslRustStage2Hooks MuslRustStartupGlobalsInit
  MuslRustStdioGlobalsInit LibcPostInitCtx ErrnoOwn MuslAllocDepsCtx StdioExitUntouchedGlobals
  UntouchedFileBytes getauxvalSpec
  muslRustStartCtx initLibcRustCtx initLibcRustGlobalsInit
  doInitCtx doFiniCtx doInitSpec doInitSpec_frameX30 doFiniSpec doFiniSpec_frameX30 lockNoopSpec
  exitRustSpec stage2StackNeed encodeAuxvPairs lookupAuxvFirst unpack_muslRustStdioGlobalsInit
  libcPostInitCtx_need_locks_zero getauxval_sym_ok
  do_init_atom_ok do_fini_atom_ok lock_sym_ok memset_uninit_sym_ok memcpy_sym_ok
  builtin_tlsAtom stderr_FILEAtom errno_locationAtom getauxvalAtom
  do_initAtom do_finiAtom initialized_3266Atom finalized_3275Atom abort_lockAtom)
open VerifiedLibraries.Mallocng (MallocngIface MallocngLoadedAtoms
  MallocngGlobalsInit MallocngLibcAuxvCtx)
open VerifiedLibraries.RustStd (divergeSpec sigabrtAbortPre lseFlagOfHwcap initHaveLseAtomicsSpec
  initHaveLseAtomicsSpec_frameX30 init_have_lse_atomics_atom_ok initCpuFeaturesSpec
  initCpuFeaturesSpec_frameX30 init_cpu_features_sym_ok
  init_have_lse_atomicsAtom aarch64_have_lse_atomicsAtom aarch64_cpu_featuresAtom
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess cliProcessInputs
  fsView PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvCsgkHwHkA7nyL_3log5STATEAtom)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv AesHwStorageInv_init)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv Sha256HwStorageInv_init)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv Sha512HwStorageInv_init)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookWritableInit)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  TransparentExecveStackLayout initLibcTidSpec
  transparentRandomAddr transparentAuxvEntries transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (
  transparent_random_ptsTo transparent_auxv_encode transparent_auxv_props
  init_libc_with_tid_sym_ok muslRust_start_tid_reaches)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliCoreLoaded LibsignalCliStaticLoaded
  LibsignalCliRustStdWritable MuslRustWritableInit LibsignalCliStaticWritable
  CliAllPlacement CliAllLoadedCtx)
open LibsignalBinary.Proofs.Cli.Base (CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn coinsGlobals_of_writableInit)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliCpuCryptoCtx cli_loadState_cpuProfileOwn_ctx
  outcomeMatchesProcess_exited_of_u8 outcomeMatchesProcess_aborted
  cliInputs0 cliInputs0_valid cli_loadState_sp_and_cap cli_world_init_at
  transparentArgvPairs_cliInputs0_length transparent_cliArgvCstrsOwn
  cliMainSym CliStartupPlacement fsViewOfEntries fsView_eq_fsViewOfEntries fsView_eq_of_entries_eq staticLoaded_to_muslStartCtx)

export MainExecStartup1 (cliMainSym SampleNttStuckAdequacyAt sampleNttStuckAdequacyAt_gib2)
export MainExecStartup1 (CliStartupPlacement fsView_eq_of_entries_eq init_fini_arrays_of_rodata)

/-! ## 1. 3-Tier `SIGABRT` Abort Env (`CliAbortEnv`, `CliAbortTidEnv`, `CliAbortRunEnv`, `CliAbortPre`) -/

/-- Spatial abort/cleanup environment (`td->tid = 1#32`, TLS, Rust panic globals, signal table/mask,
stdio fds, and `stderrStream []`), preserved on normal exit when `needAbort = false`. -/
@[expose] def CliAbortEnv (pl : LinkPlacement) (tp : BitVec 64) (tdataBytes : List (BitVec 8)) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
  ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
  RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
  BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
  PanicHookWritableInit pl ∗
  BssDataAtomInit abort_lockAtom pl ∗
  sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
  fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []

/-- `cliMainSpec` panic-branch environment (`⌜P .aborted⌝ ∗ CliAbortEnv pl tp tdataBytes`). -/
@[expose] def CliAbortTidEnv (pl : LinkPlacement) (P : Outcome → Prop) (tp : BitVec 64)
    (tdataBytes : List (BitVec 8)) : SepProp :=
  ⌜P .aborted⌝ ∗ CliAbortEnv pl tp tdataBytes

/-- `HrmSpecs` (`cliRunSpec` / `handshake*Spec` / `ratchet*Spec`) panic environment bundling
`abortTidEnv` with `stdoutStream []` absorbed by `MainExec` on the panic branch. -/
@[expose] def CliAbortRunEnv (abortTidEnv : SepProp) : SepProp :=
  abortTidEnv ∗ stdoutStream []

/-- `CliExtProtocol` / `CliExtStoresSpqr` `abortPre` bundling `abortTidEnv`
with `stdoutStream []` and an updateable `|==> fsEntries .full curEntries` (`dqFs = .full` on panic),
so both `fsEntries` and `fsTreeOwn` callers can enter panic hooks via `fsTreeOwn_to_fsEntries`. -/
@[expose] def CliAbortPre (abortTidEnv : SepProp) : SepProp :=
  ∃ₛ curEntries : FsPath → Option FsEntry,
    abortTidEnv ∗ stdoutStream [] ∗ |==> fsEntries .full curEntries

theorem cliAbortTidEnv_to_runEnv (abortTidEnv : SepProp) :
    abortTidEnv ∗ stdoutStream [] ⊢ CliAbortRunEnv abortTidEnv :=
  Entails.rfl

theorem cliAbortRunEnv_with_fsEntries (abortTidEnv : SepProp)
    (curEntries : FsPath → Option FsEntry) :
    CliAbortRunEnv abortTidEnv ∗ fsEntries .full curEntries ⊢ CliAbortPre abortTidEnv := by
  unfold CliAbortRunEnv CliAbortPre
  refine Entails.trans ?_
    (sepExists_intro (fun e => abortTidEnv ∗ stdoutStream [] ∗ |==> fsEntries .full e) curEntries)
  rw [sepConj_assoc]
  exact sepConj_mono_right abortTidEnv (sepConj_mono_right (stdoutStream []) (AtomSep.bupd_intro _))

theorem cliAbortRunEnv_with_fsTree (abortTidEnv : SepProp)
    (curTree : FsTree) :
    CliAbortRunEnv abortTidEnv ∗ fsTreeOwn .full curTree ⊢ CliAbortPre abortTidEnv := by
  unfold CliAbortRunEnv CliAbortPre
  refine Entails.trans ?_
    (sepExists_intro (fun e => abortTidEnv ∗ stdoutStream [] ∗ |==> fsEntries .full e) curTree.entries)
  rw [sepConj_assoc]
  exact sepConj_mono_right abortTidEnv (sepConj_mono_right (stdoutStream []) (fsTreeOwn_to_fsEntries curTree))

theorem abiCallOk_divergeSpec_mono {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P1 P2 : SepProp} {s1 s2 : Nat} (hs : s1 ≤ s2) (hpre : P2 ⊢ P1)
    (hok : AbiCallOk onExit entry ctx (divergeSpec s1 P1)) :
    AbiCallOk onExit entry ctx (divergeSpec s2 P2) :=
  AbiCallOk.conseq (spec := divergeSpec s1 P1) (spec' := divergeSpec s2 P2)
    hs (fun _ => hpre) (fun _ _ => Entails.rfl) hok

theorem abiCallOk_divergeSpec_exists {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {s : Nat} {Q : α → SepProp}
    (hok : ∀ a, AbiCallOk onExit entry ctx (divergeSpec s (Q a))) :
    AbiCallOk onExit entry ctx (divergeSpec s (∃ₛ a : α, Q a)) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [divergeSpec]
  have hex :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp s ∗ ∃ₛ a : α, Q a) ⊢
      ∃ₛ a : α, ctx ∗ regsOwn rb ∗ StackBelow rb.sp s ∗ Q a := by
    simp only [AtomSep.sepExists_sepConj_right]
    exact Entails.rfl
  refine Reaches.mono_pre hex (Reaches.exists_left fun a => ?_)
  exact hok a rb s hsp (Nat.le_refl s)

@[expose] def CliMainStartupCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ExtraLoaded : SepProp) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr entryAddr tp : BitVec 64) (phnum : Nat) (lseFlag : BitVec 8) (featWord : BitVec 64) : SepProp :=
  ExtraLoaded ∗ m.Ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 (cliInputs0 i)) ∗
  MaxLogOffCtx pl ∗ CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs (cliInputs0 i)) ∗
  ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseFlag ∗
  ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗ AtomSep.singleThreadMode ∗
  ptsToU64 (pl.symAddr "__environ") .discarded (AtomSep.Process.execveEnvpPtr sp0 (cliInputs0 i)) ∗
  TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr ∗
  CliCpuCryptoCtx

instance instSepPersistentCliMainStartupCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ExtraLoaded : SepProp) [SepPersistent ExtraLoaded]
    (sp0 : BitVec 64) (i : Inputs) (phdrAddr entryAddr tp : BitVec 64)
    (phnum : Nat) (lseFlag : BitVec 8) (featWord : BitVec 64) :
    SepPersistent (CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord) := by
  unfold CliMainStartupCtx MaxLogOffCtx; have := m.isPers; infer_instance

@[expose] def CliMainSpatialPre {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (sp0 : BitVec 64) (i : Inputs)
    (tree0 : FsTree) (slotsInit : Nat) : SepProp :=
  CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs (cliInputs0 i)) ∗
  CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
  fsTreeOwn .full tree0 ∗ stdoutStream [] ∗ m.Heap (2 ^ 30) slotsInit ∗
  SpqrWritableInit pl ∗ fdCredit (FsState.maxOpenFds - 4)

@[expose] def CliMainStepPlainAt (vg : VaGranularity) (pl : LinkPlacement)
    (ExtraLoaded : SepProp) (sp0 : BitVec 64) (i : Inputs) (P : Outcome → Prop)
    (mkM : GName → MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl)
    (phdrAddr entryAddr : BitVec 64) (phnum : Nat) (tdataBytes finalOut : List (BitVec 8))
    (finalTree : FsTree) : Prop :=
  let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let tree0 := (initFsState (cliProcessInputs i)).tree
  ∀ (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64), featWord ≠ 0#64 →
      let m := mkM γ
      let mainCtx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      let abortEnv := CliAbortEnv pl tp tdataBytes
      ∃ (innerSpec : AbiSpec) (needAbort : Bool) (R_keep : SepProp),
        innerSpec.FrameX30 ∧ innerSpec.stackNeed ≤ 6283264 ∧
        AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx innerSpec ∧
        (∀ rb_in : MachineRegs,
          rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
          rb_in.x1 = execveArgvPtr sp0 →
          (CliMainSpatialPre pl m sp0 i tree0 vg.initSupply ∗
            (if needAbort then abortEnv else emp)) ⊢ innerSpec.pre rb_in ∗ R_keep) ∧
        (∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
          rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
          rb_in.x1 = execveArgvPtr sp0 →
          (innerSpec.post rb_in rb_out ∗ R_keep ∗ (if needAbort then emp else abortEnv)) ⊢
            ∃ₛ code : Nat,
              ⌜code < 256 ∧ rb_out.x0 = BitVec.ofNat 64 code ∧
                P (.exited code finalOut (fsViewOfEntries finalTree.entries))⌝ ∗
              stdoutStream finalOut ∗ stderrStream [] ∗ fsTreeOwn .full finalTree)

/-! ## 2. Shared `_start → __init_libc → .init_array[0..2] → main → .fini_array[0] → exit` Core -/

private theorem cliWritableInit_to_coins_and_maxLog {pl : LinkPlacement} (hpl : CliAllPlacement pl) :
    CliWritableInit pl ⊢ |==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl) := by
  unfold CliWritableInit MaxLogOffCtx
  have hcoins := coinsGlobals_of_writableInit pl
  have hlog0 : BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ⊢
      |==> ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
    rw [hpl.sym_max_log_filter]; unfold BssDataAtomInit ptsToU64
    rw [show List.replicate rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom.size (0#8 : BitVec 8) =
      leBytes64 0#64 by decide]
    exact ptsTo_persist _ _ _
  have hdrop :
      (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
        BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl ∗
        RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl) ⊢
      BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
          BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl) := by sep_cancel
  refine Entails.trans hdrop (Entails.trans (sepConj_mono hlog0 hcoins) ?_)
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

private theorem cryptoWritableInit_to_storageInvs {pl : LinkPlacement} (hpl : CliAllPlacement pl) :
    (CryptoWritableInit pl ∗ CliCpuCryptoCtx) ⊢
      AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl := by
  unfold CryptoWritableInit CliCpuCryptoCtx
  refine Entails.trans ?_
    (sepConj_mono (AesHwStorageInv_init hpl.sym_aes_storage)
      (sepConj_mono (Sha256HwStorageInv_init pl) (Sha512HwStorageInv_init pl)))
  sep_cancel

set_option maxHeartbeats 400000 in
theorem cli_start_execAt_of_mallocng (vg : VaGranularity) {elf : ElfImage} {i : Inputs}
    {cpu : Arm64.CpuProfile} {s0 : State}
    {P : Outcome → Prop} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalTree : FsTree} {LoadedCtx ExtraCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hentry : elf.entry = entryAddr) (hphdr : elf.phdrVaddr = phdrAddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hvalid : cpu.Valid) (hauxv : cpu.AuxvConsistent (cliProcessInputs i).init.auxv)
    (hload : elf.loadState (cliProcessInputs i) cpu = .ok s0)
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (mkM : GName → MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl)
    (hmk_ctx : ∀ γ, (MallocngLoadedAtoms pl ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr s0.sp (cliInputs0 i)) (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 ∗
      MuslAllocDepsCtx pl ∗ CliCpuCryptoCtx) ⊢ (mkM γ).Ctx)
    (hmk_init : ((MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗ vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply)
    (hmain : CliMainStepPlainAt vg pl (LoadedCtx ∗ ExtraCtx) s0.sp i P mkM phdrAddr entryAddr phnum tdataBytes finalOut finalTree) :
    (fullStateWorldTreeAt vg s0 ∗ AtomSep.cpuProfileOwn s0.cpu ∗ ExtraCtx) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry := by
  let onExit : ProcessOutcome → Prop := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
  let inputs := cliInputs0 i; let sp0 := s0.sp
  let auxvPtr := execveAuxvPtr sp0 inputs
  let auxvPairs := transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let randPtr := transparentRandomAddr inputs; let rand16 := inputs.init.auxv.randomBytes
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let tree0 := (initFsState (cliProcessInputs i)).tree
  let lseVal := lseFlagOfHwcap (lookupAuxvFirst auxvPairs 16#64)
  obtain ⟨_, hsp_init, _, hcap_raw⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
  have hv0 := cliInputs0_valid hascii hfit
  have hauxv_props := transparent_auxv_props (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum)
    (entryAddr := entryAddr) hv0
  dsimp only at hauxv_props; rw [← hsp_init] at hauxv_props
  rcases hauxv_props with ⟨hauxv_nz, hauxv_rand, _, _, _, hauxv_end, hrand_len, hrand_end⟩
  have hcarve' :
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗
          (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
            CryptoWritableInit pl ∗ SpqrWritableInit pl ∗
            (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl))) := by
    refine Entails.trans hcarve (bupd_bind ?_)
    refine Entails.trans (sepConj_mono_right LoadedCtx hwritable) ?_
    unfold LibsignalCliStaticWritable
    refine Entails.trans (sepConj_mono_right LoadedCtx
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (cliWritableInit_to_coins_and_maxLog hpl.cliAll))))))) ?_
    let RestW := LoadedCtx ∗ MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗
      LibsignalCliRustStdWritable pl ∗ CryptoWritableInit pl ∗ SpqrWritableInit pl
    refine Entails.trans (by dsimp only [RestW]; sep_perm :
      _ ⊢ (|==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗ RestW) ?_
    exact Entails.trans (bupd_frame_r _ RestW) (bupd_mono (by dsimp only [RestW]; sep_perm))
  have hworld := cli_world_init_at vg hcarve' hentry hphdr hphent hphnum hbrk hascii hfit hload
  have hcpu_ctx : AtomSep.cpuProfileOwn s0.cpu ⊢ CliCpuCryptoCtx :=
    cli_loadState_cpuProfileOwn_ctx hvalid hauxv hload
  refine ExecAt.bupd_left
    (Entails.trans (sepConj_mono hworld (sepConj_mono_left ExtraCtx hcpu_ctx))
      (bupd_frame_r _ (CliCpuCryptoCtx ∗ ExtraCtx))) ?_
  let E := TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hauxv_enc := transparent_auxv_encode (sp := sp0) (phdrAddr := phdrAddr) (phent := 56)
    (phnum := phnum) (entryAddr := entryAddr) hv0
  have hrand_pts := transparent_random_ptsTo (sp := sp0) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
  have hargv_own := transparent_cliArgvCstrsOwn (sp := sp0) (phdrAddr := phdrAddr)
    (phnum := phnum) (entryAddr := entryAddr) hv0
  have hphdr_tdata : LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes :=
    Entails.trans hloaded_static (by unfold LibsignalCliStaticLoaded LibsignalCliCoreLoaded; sep_cancel)
  have hmusl_loaded := Entails.trans hloaded_static (staticLoaded_to_muslStartCtx hpl.full)
  have hfdc_split : fdCredit (FsState.maxOpenFds - 3) = (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
    conv => lhs; rw [show FsState.maxOpenFds - 3 = 1 + (FsState.maxOpenFds - 4) by decide]
    exact fdCredit_add 1 (FsState.maxOpenFds - 4)
  have hfeat_bss : BssDataAtomInit aarch64_cpu_featuresAtom pl = ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 := by
    unfold BssDataAtomInit ptsToU64
    rw [show List.replicate aarch64_cpu_featuresAtom.size (0#8 : BitVec 8) = leBytes64 0#64 by decide]
  let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id; let fn1 := pl.atomAddr do_initAtom.id
  let fn2 := pl.symAddr "__init_cpu_features"; let fnFini0 := pl.atomAddr do_finiAtom.id
  let crtCtx : SepProp :=
    muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗ doFiniCtx pl ∗
    CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗ RuntimeLoadedCtx pl ∗
    CliAllLoadedCtx pl ∗ LoadedCtx ∗ ExtraCtx ∗ MaxLogOffCtx pl ∗
    CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ptsTo randPtr .discarded rand16 ∗ E ∗
    CliCpuCryptoCtx
  have : SepPersistent crtCtx := by dsimp only [crtCtx, E]; unfold MaxLogOffCtx; infer_instance
  let initArrGlobals : SepProp :=
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
    ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 ∗
    ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗
    ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64
  let abortCore : SepProp :=
    RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗
    BssDataAtomInit abort_lockAtom pl ∗
    sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []
  let mainNonHeap : SepProp :=
    CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
    fsTreeOwn .full tree0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗ fdCredit (FsState.maxOpenFds - 4)
  let mallocPre : SepProp :=
    (MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗ vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)
  let mainRest : SepProp := mallocPre ∗ mainNonHeap ∗ ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗ abortCore
  have hprep :
      ((LoadedCtx ∗
          (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
            CryptoWritableInit pl ∗
            SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗
          regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
          tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
          fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt vg vg.initSupply ∗ sigActionsOwn (fun _ => {}) ∗
          sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗ stdinStream i.stdin ∗
          fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full tree0) ∗ (CliCpuCryptoCtx ∗ ExtraCtx)) ⊢
      (crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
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
        rw [← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E]; exact Entails.rfl
      exact Entails.trans hd (sepConj_mono_right E (sepConj_mono_right E
        (sepConj_mono hauxv_enc (sepConj_mono hauxv_enc (sepConj_mono hrand_pts (sepConj_mono hargv_own hargv_own))))))
    have hcpu2 : (CryptoWritableInit pl ∗ CliCpuCryptoCtx) ⊢
        (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗ CliCpuCryptoCtx := by
      have hd : CliCpuCryptoCtx ⊢ CliCpuCryptoCtx ∗ CliCpuCryptoCtx := by
        rw [← pers_dup CliCpuCryptoCtx]; exact Entails.rfl
      exact Entails.trans (sepConj_mono_right (CryptoWritableInit pl) hd)
        (Entails.trans (by sep_perm) (sepConj_mono_left CliCpuCryptoCtx (cryptoWritableInit_to_storageInvs hpl.cliAll)))
    let Wrest := (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
      SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗
      regsOwn (initMachineRegs sp0) ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
      tpidrOwn .full 0#64 ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
      fdCredit (FsState.maxOpenFds - 3) ∗ vaSlotsAt vg vg.initSupply ∗ sigActionsOwn (fun _ => {}) ∗
      sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗ stdinStream i.stdin ∗
      fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
      stdoutStream [] ∗ stderrStream [] ∗ fsTreeOwn .full tree0 ∗ ExtraCtx
    refine Entails.trans (by dsimp only [Wrest]; sep_perm :
      _ ⊢ LoadedCtx ∗ E ∗ (CryptoWritableInit pl ∗ CliCpuCryptoCtx) ∗ Wrest) ?_
    refine Entails.trans (sepConj_mono hL4 (sepConj_mono hE7 (sepConj_mono_left Wrest hcpu2))) ?_
    dsimp only [Wrest, crtCtx, initArrGlobals, mainRest, mallocPre, mainNonHeap, abortCore, E]
    unfold MuslRustWritableInit LibsignalCliRustStdWritable
    rw [hfdc_split, hfeat_bss,
      show BssDataAtomInit aarch64_have_lse_atomicsAtom pl = ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full 0#8 from rfl,
      show BssDataAtomInit initialized_3266Atom pl = ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] from rfl,
      show BssDataAtomInit finalized_3275Atom pl = ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] from rfl]
    sep_cancel
  refine Entails.trans hprep ?_; rw [hentry, hpl.full.entry_eq]
  refine Reaches.to_execAt (post := fun _ => ⌜False⌝) ?_ (fun _ => false_elim _)
  refine Reaches.mono_pre (P' := tpidrOwn .full 0#64 ∗
      (crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗ initArrGlobals ∗ mainRest)) (by sep_perm) ?_
  refine Reaches.intro_singleThread_of_tpidr_full ?_
  refine Reaches.mono_pre (AtomSep.sepConj_mono_right AtomSep.singleThreadMode (AtomSep.sepConj_elim_right AtomSep.isMainThread _)) ?_
  let crtCtxM := crtCtx ∗ AtomSep.singleThreadMode
  have hunpack_stdio :
      (AtomSep.singleThreadMode ∗ tpidrOwn .full 0#64 ∗
        crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗ initArrGlobals ∗ mainRest) ⊢
      ∃ₛ fileBs, ⌜UntouchedFileBytes fileBs⌝ ∗
        (crtCtxM ∗ regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
          (ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
            initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals) ∗
          (mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full (pl.atomAddr stderr_FILEAtom.id) fileBs)) := by
    unfold MuslRustStartupGlobalsInit
    let Urest := crtCtxM ∗ regsOwn (initMachineRegs sp0) ∗ E ∗ StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals ∗ mainRest
    refine Entails.trans (by dsimp only [Urest, crtCtxM]; sep_perm : _ ⊢ MuslRustStdioGlobalsInit pl ∗ Urest) ?_
    refine Entails.trans (sepConj_mono_left Urest (unpack_muslRustStdioGlobalsInit hpl.full.startup)) ?_
    rw [AtomSep.sepExists_sepConj_left]; exact sepExists_mono fun _ => by dsimp only [Urest]; sep_perm
  refine Reaches.mono_pre hunpack_stdio (Reaches.exists_left fun fileBs => Reaches.pure_left fun hunt => ?_)
  let postCtx := LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
  let stage2Ctx := crtCtxM ∗ postCtx
  let auxCalleeCtx := CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") auxCalleeCtx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs) :=
    getauxval_sym_ok auxvPtr .discarded .discarded auxvPairs
      hpl.sym_getauxval hpl.cliAll.sym_errno_alias hpl.ven_getauxval_errno
  have hfn0_ok : AbiCallOk onExit fn0 stage2Ctx
      (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
        (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#8) :=
    AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtxM, crtCtx, auxCalleeCtx]; unfold CliAllLoadedCtx MuslAllocDepsCtx; sep_cancel)
      (init_have_lse_atomics_atom_ok onExit pl auxCalleeCtx (pl.symAddr "__libc") auxvPtr
        .discarded .discarded auxvPairs 0#8 hgetauxval hpl.cliAll.ven_lse_aux)
  have hfn1_ok : AbiCallOk onExit fn1 stage2Ctx (doInitSpec pl) :=
    AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtxM, crtCtx]; sep_cancel) (do_init_atom_ok onExit pl hpl.full.reg_frame_zero)
  have hfn2_ok : AbiCallOk onExit fn2 stage2Ctx
      (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#64) :=
    AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtxM, crtCtx, auxCalleeCtx]; unfold CliAllLoadedCtx MuslAllocDepsCtx; sep_cancel)
      (init_cpu_features_sym_ok auxCalleeCtx (pl.symAddr "__libc") auxvPtr .discarded .discarded
        auxvPairs 0#64 hpl.cliAll.sym_init_cpu_features hgetauxval
        hpl.cliAll.ven_cpu_aux1 hpl.cliAll.ven_cpu_aux2 hpl.cliAll.ven_cpu_ctor)
  have hfini_ok : AbiCallOk onExit fnFini0 stage2Ctx (doFiniSpec pl) :=
    AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtxM, crtCtx]; sep_cancel)
      (do_fini_atom_ok onExit pl hpl.full.cxa_fin_zero hpl.full.dereg_frame_zero)
  have hlock_ok : AbiCallOk onExit (pl.symAddr "__lock") stage2Ctx (lockNoopSpec (pl.symAddr "__libc") .discarded) :=
    AbiCallOk.mono_ctx (by dsimp only [stage2Ctx, crtCtxM, crtCtx]; unfold CliAllLoadedCtx MuslAllocDepsCtx; sep_cancel)
      (lock_sym_ok .discarded hpl.cliAll.sym_lock)
  let tlsTail := ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
  let envSlot := ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs)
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
    (∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗ ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord) ∗ envSlot ∗ tlsTail
  let hk : MuslRustStage2Hooks onExit pl stage2Ctx :=
    { fn0 := fn0, fn1 := fn1, fn2 := fn2, fnFini0 := fnFini0, sInit := 112, sFini := 0
      spec0 := initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id) (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#8
      spec1 := doInitSpec pl
      spec2 := initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id) (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#64
      specFini0 := doFiniSpec pl
      P0 := P0, P1 := P1, P2 := P2, P3 := P3
      R0 := ptsTo (pl.atomAddr initialized_3266Atom.id) .full [0#8] ∗ ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
      R1 := auxShared ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗ ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full 0#64 ∗ envSlot ∗ tlsTail
      R2 := ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗ envSlot ∗ tlsTail
      QFini0 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8]
      QFini1 := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [1#8], RFini0 := emp
      dqOfl := .full, dqStdin := .full, dqStdout := .full, dqStderr := .full, dqFile := .full
      fPtr := pl.atomAddr stderr_FILEAtom.id, fileBs := fileBs
      outBytes := finalOut, errBytes := [], dqFs := .full, entries := finalTree.entries
      hs0 := by dsimp only [initHaveLseAtomicsSpec]; decide
      hs1 := by dsimp only [doInitSpec]; decide
      hs2 := by dsimp only [initCpuFeaturesSpec]; decide
      hx30_0 := initHaveLseAtomicsSpec_frameX30 _ _ _ _ _ _ _
      hx30_1 := doInitSpec_frameX30 pl, hx30_2 := initCpuFeaturesSpec_frameX30 _ _ _ _ _ _ _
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
      hf_ne := hpl.full.startup.stderr_file_ne_zero, huntouched := hunt, hlock := hlock_ok }
  let outerMainSpec : AbiSpec :=
    { stackNeed := 6283264
      pre := fun rb =>
        ⌜rb.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧ rb.x1 = execveArgvPtr sp0⌝ ∗
        P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore
      post := fun _ rbOut =>
        ∃ₛ code : Nat,
          ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
            P (.exited code finalOut (fsViewOfEntries finalTree.entries))⌝ ∗
          stdoutStream finalOut ∗ stderrStream [] ∗ fsEntries .full finalTree.entries }
  have houter_ok : AbiCallOk onExit (pl.symAddr "main") stage2Ctx outerMainSpec := by
    apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [outerMainSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧ rb0.x1 = execveArgvPtr sp0⌝ ∗
        (stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
    let callKeep := stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗ tlsTail ∗ mainNonHeap ∗ abortCore
    have hex_feat :
        (stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore) ⊢
        ∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗
          ((mallocPre ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord ∗ envSlot) ∗ callKeep) := by
      dsimp only [P3, callKeep]
      simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      exact sepExists_mono fun _ => by sep_perm
    refine Reaches.mono_pre hex_feat (Reaches.exists_left fun featWord => Reaches.pure_left fun hfeat_nz => ?_)
    let envPers := ptsToU64 (pl.symAddr "__environ") .discarded (AtomSep.Process.execveEnvpPtr sp0 inputs)
    have hbupd_m :
        (mallocPre ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord ∗ envSlot) ⊢
        |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply ∗
          ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers := by
      refine Entails.trans (sepConj_mono hmk_init (sepConj_mono (ptsTo_persist _ _ _)
        (sepConj_mono (ptsTo_persist _ _ _) (ptsTo_persist _ _ _)))) ?_
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
      refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
      refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
      rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl
    refine Reaches.bupd_left (Entails.trans (sepConj_mono_left callKeep hbupd_m) (bupd_frame_r _ callKeep)) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine Reaches.exists_left fun γ => ?_
    let m := mkM γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx) sp0 i phdrAddr entryAddr tp phnum lseVal featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    let tpTid := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
    have hm_ctx : (stage2Ctx ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid) ⊢ mainCtx := by
      have hm_aux : (postCtx ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
          ptsTo randPtr .discarded rand16) ⊢
          MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 0#8 :=
        pure_sepConj_intro_left ⟨hauxv_nz, hauxv_rand, hauxv_end, hrand_len, hrand_end⟩ Entails.rfl
      have hm_in : (MallocngLoadedAtoms pl ∗ (postCtx ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
          ptsTo randPtr .discarded rand16) ∗ CliAllLoadedCtx pl ∗ CliCpuCryptoCtx) ⊢ m.Ctx :=
        Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hm_aux
          (sepConj_mono (by unfold CliAllLoadedCtx; sep_cancel) Entails.rfl))) (hmk_ctx γ)
      have hdup_p : postCtx ⊢ postCtx ∗ postCtx := by rw [← pers_dup postCtx]; exact Entails.rfl
      have hdup_c : CliCpuCryptoCtx ⊢ CliCpuCryptoCtx ∗ CliCpuCryptoCtx := by
        rw [← pers_dup CliCpuCryptoCtx]; exact Entails.rfl
      let Ckeep := (LoadedCtx ∗ ExtraCtx) ∗ MaxLogOffCtx pl ∗
        CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
        ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid ∗ AtomSep.singleThreadMode ∗ E
      let Min := MallocngLoadedAtoms pl ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
        ptsTo randPtr .discarded rand16 ∗ CliAllLoadedCtx pl
      have h1 : (stage2Ctx ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
          ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers ∗ tpTid) ⊢
          (postCtx ∗ CliCpuCryptoCtx) ∗ (Min ∗ Ckeep) := by
        dsimp only [stage2Ctx, crtCtxM, crtCtx, Min, Ckeep]; sep_cancel
      refine Entails.trans h1 (Entails.trans (sepConj_mono_left _ (sepConj_mono hdup_p hdup_c)) ?_)
      have h2 : ((postCtx ∗ postCtx) ∗ (CliCpuCryptoCtx ∗ CliCpuCryptoCtx)) ∗ (Min ∗ Ckeep) ⊢
          (MallocngLoadedAtoms pl ∗ (postCtx ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
            ptsTo randPtr .discarded rand16) ∗ CliAllLoadedCtx pl ∗ CliCpuCryptoCtx) ∗
          (postCtx ∗ CliCpuCryptoCtx ∗ Ckeep) := by
        dsimp only [Min]; sep_perm
      refine Entails.trans h2 (Entails.trans (sepConj_mono_left _ hm_in) ?_)
      dsimp only [mainCtx, CliMainStartupCtx, postCtx, Ckeep, tpTid, envPers, inputs, E]; sep_perm
    obtain ⟨innerSpec, needAbort, R_keep, _, hneed, hinner_ok, hinner_pre, hinner_post⟩ :=
      hmain γ lseVal featWord hfeat_nz
    have hcall := (AbiCallOk.frame (R_keep ∗ (if needAbort then emp else abortEnv)) hinner_ok)
      rb0 6283264 hsp0 hneed
    unfold cliMainSym at hcall
    have habort_split : abortEnv ⊢ (if needAbort then abortEnv else emp) ∗ (if needAbort then emp else abortEnv) := by
      cases needAbort <;> simp [sepConj_emp] <;> sep_perm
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
    have hheap_eq : (ErrnoOwn ∗ m.HeapCore (2 ^ 30) vg.initSupply) = m.Heap (2 ^ 30) vg.initSupply :=
      (m.heap_eq_errno_sep (2 ^ 30) vg.initSupply).symm
    have hpre_all :
        ((m.HeapCore (2 ^ 30) vg.initSupply ∗
            ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
            ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers) ∗ callKeep) ⊢
        mainCtx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
          (innerSpec.frame (R_keep ∗ (if needAbort then emp else abortEnv))).pre rb0 := by
      dsimp only [callKeep, AbiSpec.frame]
      let Cpre := stage2Ctx ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers
      have hg1 :
          ((m.HeapCore (2 ^ 30) vg.initSupply ∗
              ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .discarded lseVal ∗
              ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .discarded featWord ∗ envPers) ∗
            stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗ tlsTail ∗ mainNonHeap ∗ abortCore) ⊢
          (tlsTail ∗ abortCore) ∗ Cpre ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
            (ErrnoOwn ∗ m.HeapCore (2 ^ 30) vg.initSupply) ∗ mainNonHeap := by dsimp only [Cpre]; sep_perm
      rw [hheap_eq] at hg1
      refine Entails.trans hg1 (Entails.trans (sepConj_mono_left _ htp_step) ?_)
      have hg2 :
          (tpTid ∗ abortEnv) ∗ Cpre ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
            m.Heap (2 ^ 30) vg.initSupply ∗ mainNonHeap ⊢
          (Cpre ∗ tpTid) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
            (CliMainSpatialPre pl m sp0 i tree0 vg.initSupply ∗ abortEnv) := by
        dsimp only [Cpre, CliMainSpatialPre, mainNonHeap]; sep_perm
      refine Entails.trans hg2 (sepConj_mono (Entails.trans (by dsimp only [Cpre]; sep_perm) hm_ctx)
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
      refine Entails.trans (sepConj_mono_right _ habort_split) ?_
      let Arem := if needAbort then emp else abortEnv
      have hsp_assoc : CliMainSpatialPre pl m sp0 i tree0 vg.initSupply ∗ ((if needAbort then abortEnv else emp) ∗ Arem) ⊢
          (CliMainSpatialPre pl m s0.sp i (initFsState (cliProcessInputs i)).tree vg.initSupply ∗
            (if needAbort then abortEnv else emp)) ∗ Arem := by dsimp only [sp0, tree0, Arem, abortEnv, tp]; sep_perm
      exact Entails.trans hsp_assoc (Entails.trans (sepConj_mono_left Arem (hinner_pre rb0 hx0 hx1)) (by dsimp only [Arem]; sep_perm))
    refine Reaches.trans (Reaches.mono_pre hpre_all hcall) (fun pc' => ?_)
    dsimp only [AbiSpec.frame]
    refine Reaches.pure_left fun hpc' => Reaches.exists_left fun rb' => Reaches.pure_left fun hcs => ?_
    refine Reaches.mono_pre
      (sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans (by sep_perm) (hinner_post rb0 rb' hcs hx0 hx1)))) ?_
    refine Reaches.mono_pre
      (by simp only [AtomSep.sepExists_sepConj_right]; exact Entails.rfl)
      (Reaches.exists_left fun code => ?_)
    refine Reaches.bupd_in_pre
      (A := fsTreeOwn .full finalTree)
      (Pre := regsOwn rb' ∗ StackBelow rb0.sp 6283264 ∗
        ⌜code < 256 ∧ rb'.x0 = BitVec.ofNat 64 code ∧
          P (.exited code finalOut (fsViewOfEntries finalTree.entries))⌝ ∗
        stdoutStream finalOut ∗ stderrStream [])
      (by sep_perm) (fsTreeOwn_to_fsEntries finalTree) ?_
    refine Reaches.mono_pre ?_ (Reaches.refl_post onExit pc' _)
    refine pure_sepConj_intro_left hpc' (Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_intro_left hcs (Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro _ code))))
    sep_perm
  have hinit_libc_ok : AbiCallOk onExit (pl.symAddr "__init_libc") crtCtxM
      ((initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes 0#64).frame initArrGlobals) := by
    have hmset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) _ :=
      AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel) (memset_uninit_sym_ok hpl.sym_memset)
    have hmcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl) _ :=
      AbiCallOk.mono_ctx (by unfold initLibcRustCtx; sep_cancel) (memcpy_sym_ok .discarded (List.replicate 48 0#8) tdataBytes hpl.cliAll.hrm.sym_memcpy)
    exact AbiCallOk.mono_ctx (by dsimp only [crtCtxM, crtCtx]; sep_cancel) (AbiCallOk.frame initArrGlobals
      (init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes 0#64 hpl.full.startup.toMuslRustInitLibcPlacement hmset hmcpy))
  have hargc_eq : BitVec.ofNat 64 inputs.argv.length = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) := by
    rw [transparentArgvPairs_cliInputs0_length]; simp [inputs, cliInputs0, cliProcessInputs, CryptoVerification.SignalSession.processInputs]
  exact muslRust_start_tid_reaches
    (postCtx := postCtx)
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals)
    (initLibcSpec := (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      phdrBytes tdataBytes 0#64).frame initArrGlobals)
    (mainSpec := outerMainSpec)
    (R := mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full (pl.atomAddr stderr_FILEAtom.id) fileBs)
    (R_main := ptsTo (pl.atomAddr finalized_3275Atom.id) .full [0#8] ∗
      StdioExitUntouchedGlobals pl .full .full .full .full .full (pl.atomAddr stderr_FILEAtom.id) fileBs)
    (R_exit := emp)
    hpl.full.startup.toMuslRustStartPlacement hk
    (by dsimp only [crtCtxM, crtCtx]; sep_cancel)
    (by dsimp only [AbiSpec.frame, initLibcTidSpec, outerMainSpec, hk, stage2StackNeed, sp0, inputs] at hcap_raw ⊢; omega)
    hinit_libc_ok
    (fun rb_in _ hx0 hx1 => by
      dsimp only [AbiSpec.frame, initLibcTidSpec, initMachineRegs] at hx0 ⊢; rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
          htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
          htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩ (by sep_perm))
    (fun _ _ _ _ _ _ => by
      dsimp only [AbiSpec.frame, initLibcTidSpec, VerifiedLibraries.MuslRust.initLibcRustGlobalsPost, postCtx, hk, P0, auxShared, envSlot, tlsTail, initArrGlobals]
      have hdup_p : LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ⊢
          LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr := by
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
    (fun _ rb_main _ _ _ _ _ => by
      dsimp only [outerMainSpec, MuslRustStage2Hooks.exitSpec, exitRustSpec, hk]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun code => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcode, hx0_c, hP⟩ => ?_
      rw [sepConj_emp]; refine pure_sepConj_intro_left (fun fs hfs_ent => ?_) (by sep_perm)
      refine ⟨.exited code finalOut (fsView fs), ?_, ?_⟩
      · rw [fsView_eq_fsViewOfEntries fs, hfs_ent]
        exact hP
      · rw [hx0_c]; exact outcomeMatchesProcess_exited_of_u8 hcode)

end LibsignalBinary.Proofs.Cli.MainExecStartup2
