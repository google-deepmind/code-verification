/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Generated.MuslRustX86Atoms
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.ReadWrite
public import VerifiedLibraries.MuslRustX86.Proofs.Getauxval
public import VerifiedLibraries.MuslRustX86.Proofs.IoOracles
public import VerifiedLibraries.MuslRustX86.Proofs.VmOps
public import VerifiedLibraries.MuslRustX86.Proofs.VmMmap
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps
public import VerifiedLibraries.MuslRustX86.Proofs.Memset
public import VerifiedLibraries.MuslRustX86.Proofs.Syscall
public import VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio
public import VerifiedLibraries.MuslRustX86.Proofs.Signals
public import VerifiedLibraries.MuslRustX86.Proofs.Sigaction
import ProofLib.X86.Sep.Tactics

/-!
# Complete Rust-Sysroot Musl x86-64 Existential Interface (`VerifiedLibraries.MuslRustX86.Proofs.FullIface`)

Turnkey existential contract bundle (`MuslRustX86FullIface`) combining all verified
`x86_64-unknown-linux-musl` leaf runtime contracts under one unified placement
(`MuslRustX86FullPlacement`) and persistent code context (`muslRustX86FullCodeBundle`):

- Core I/O, TLS/errno, locking, and process exit (`MuslRustX86Iface`),
- Allocator virtual-memory and VMA syscalls (`MuslRustX86AllocVmaDepsIface`),
- Bulk memory operations `memcpy`/`memmove`/`memset` (`MuslRustX86MemIface`),
- Auxiliary vector lookup (`getauxval`), `poll`, `sysconf(_SC_PAGESIZE)`, and `__stdio_exit`,
- Signal masks, `sigaltstack`, `raise`, `__libc_sigaction`, `sigaction`, and `signal`.
-/

set_option autoImplicit false

open AtomSep
open X86 X86.ObjLink
open ProofLib.X86.ABI
open scoped X86.SepNotation

namespace VerifiedLibraries.MuslRustX86

public section

/-- Unified link-placement obligations for the complete verified `MuslRustX86` leaf runtime. -/
structure MuslRustX86FullPlacement (pl : LinkPlacement) : Prop where
  exitPl : MuslRustX86ExitPlacement pl
  rtPl : MuslRustX86RuntimePlacement pl
  pollPl : MuslRustX86PollSyscallPlacement pl
  vmPl : MuslRustX86VmPlacement pl
  memPl : MuslRustX86MemPlacement pl
  miscPl : MuslRustX86MiscPlacement pl
  sigPl : MuslRustX86SignalPlacement pl
  sigactPl : MuslRustX86SigactionPlacement pl
  getauxval_addr : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtomId
  sysconf_addr : pl.symAddr "sysconf" = pl.atomAddr sysconfAtomId
  stdio_exit_addr : pl.symAddr "__stdio_exit" = pl.atomAddr stdio_exitAtomId
  get_handler_set_addr : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtomId
  sigaltstack_addr : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtomId
  sigaction_addr : pl.symAddr "sigaction" = pl.atomAddr sigactionAtomId
  signal_addr : pl.symAddr "signal" = pl.atomAddr sysv_signalAtomId

/-- Unified persistent code and `.rodata` bundle covering all verified `MuslRustX86` leaves. -/
@[expose] def muslRustX86FullCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  muslRustX86IfaceCode pl ∗
  pollSyscallCodeBundle pl ∗
  vmCodeBundle pl ∗
  memCodeBundle pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  sysconfCodeBundle pl ∗
  stdioExitCodeBundle pl ∗
  signalCodeBundle pl ∗
  sysvSignalCodeBundle pl

instance sepPersistent_muslRustX86FullCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (muslRustX86FullCodeBundle pl) := by
  unfold muslRustX86FullCodeBundle signalCodeBundle abortCodeBundle raiseCodeBundle
    blockAllSigsCodeBundle blockAppSigsCodeBundle restoreSigsCodeBundle
    sigaltstackCodeBundle getHandlerSetCodeBundle
  infer_instance

/-- Complete existential runtime contract bundle for `x86_64-unknown-linux-musl`, packaging
    core I/O + exit, allocator VM/VMA syscalls, memory operations, `getauxval`, `poll`,
    `sysconf`, `__stdio_exit`, signal masks, `sigaltstack`, `raise`, `sigaction`, and `signal`
    under a single persistent code context `ctx`. -/
structure MuslRustX86FullIface (g : AtomSep.VaGranularity) (pl : LinkPlacement)
    (ctx : X86.SepProp) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False) : Prop
    extends MuslRustX86Iface pl ctx onExit oom onFault where
  allocVma : MuslRustX86AllocVmaDepsIface g onExit oom onFault pl ctx
  mem : MuslRustX86MemIface pl ctx onExit oom onFault
  getauxval : ∀ (tp auxvPtr key : BitVec 64) (secureByte : BitVec 8)
      (pairs : List (BitVec 64 × BitVec 64)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "getauxval") ctx
      (getauxvalFnSpec tp (pl.symAddr "__libc") auxvPtr key secureByte pairs)
  poll_zero : ∀ (ufds : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") ctx (pollZeroFnSpec ufds)
  poll_stdio : ∀ (ufds : BitVec 64) (nfds : Nat) (ufdsBs rem : List (BitVec 8))
      (q1 q2 : Dfrac) (e1 e2 : AsmCore.FdEntry),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "poll") ctx
      (pollStdioFnSpec ufds nfds ufdsBs rem q1 q2 e1 e2)
  sysconf_pagesize :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sysconf") ctx sysconfPagesizeFnSpec
  stdio_exit_empty : ∀ (qOfl qIn qOut qErr : Dfrac),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__stdio_exit") ctx
      (stdioExitEmptyFnSpec (pl.symAddr "__libc") (pl.atomAddr ofl_headAtomId)
        (pl.symAddr "__stdin_used") (pl.symAddr "__stdout_used") (pl.symAddr "__stderr_used")
        qOfl qIn qOut qErr)
  block_all_sigs_null : ∀ (mask pend : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__block_all_sigs") ctx
      (blockAllSigsNullFnSpec mask pend)
  block_all_sigs_old_uninit : ∀ (oldset mask pend : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__block_all_sigs") ctx
      (blockAllSigsOldUninitFnSpec oldset mask pend)
  block_app_sigs_old_uninit : ∀ (oldset mask pend : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__block_app_sigs") ctx
      (blockAppSigsOldUninitFnSpec oldset mask pend)
  restore_sigs : ∀ (setPtr : BitVec 64) (qSet : Dfrac) (setBs : List (BitVec 8))
      (mask pend : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__restore_sigs") ctx
      (restoreSigsFnSpec setPtr qSet setBs mask pend)
  get_handler_set : ∀ (dst : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__get_handler_set") ctx
      (getHandlerSetFnSpec (pl.atomAddr handler_setAtomId) dst qSrc srcBs dstOld)
  sigaltstack_query_null :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      sigaltstackQueryNullFnSpec
  sigaltstack_query_uoss : ∀ (uoss : BitVec 64) (sas : AsmCore.SigAltStack),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      (sigaltstackQueryUossFnSpec uoss sas)
  sigaltstack_set_null : ∀ (uss : BitVec 64) (qUss : Dfrac) (ussBs : List (BitVec 8))
      (sas : AsmCore.SigAltStack),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      (sigaltstackSetNullFnSpec uss qUss ussBs sas)
  sigaltstack_set_uoss : ∀ (uss uoss : BitVec 64) (qUss : Dfrac) (ussBs : List (BitVec 8))
      (sas : AsmCore.SigAltStack),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaltstack") ctx
      (sigaltstackSetUossFnSpec uss uoss qUss ussBs sas)
  raise_sigabrt_blocked : ∀ (tp mask pend : BitVec 64) (qTid : Dfrac),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "raise") ctx
      (raiseSigabrtBlockedFnSpec tp mask pend qTid)
  libc_sigaction_query_null :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      libcSigactionQueryNullFnSpec
  libc_sigaction_query_old_uninit : ∀ (oldPtr : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionQueryOldUninitFnSpec oldPtr)
  libc_sigaction_query_old_own_uninit : ∀ (oldPtr : BitVec 64) (acts : BitVec 32 → AsmCore.SigAction),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionQueryOldOwnUninitFnSpec oldPtr acts)
  libc_sigaction_query_old : ∀ (oldPtr : BitVec 64) (oldBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionQueryOldFnSpec oldPtr oldBs)
  libc_sigaction_set_null : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr : BitVec 64) (actBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionSetNullFnSpec pl dqThr dqAct thrByte acts actPtr actBs)
  libc_sigaction_set_old_uninit : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr oldPtr : BitVec 64) (actBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionSetOldUninitFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs)
  libc_sigaction_set_old : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr oldPtr : BitVec 64)
      (actBs oldBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "__libc_sigaction") ctx
      (libcSigactionSetOldFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs)
  sigaction_query_null :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionQueryNullFnSpec with stackNeed := 192 }
  sigaction_query_old_uninit : ∀ (oldPtr : BitVec 64),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionQueryOldUninitFnSpec oldPtr with stackNeed := 192 }
  sigaction_query_old_own_uninit : ∀ (oldPtr : BitVec 64) (acts : BitVec 32 → AsmCore.SigAction),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionQueryOldOwnUninitFnSpec oldPtr acts with stackNeed := 192 }
  sigaction_query_old : ∀ (oldPtr : BitVec 64) (oldBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionQueryOldFnSpec oldPtr oldBs with stackNeed := 192 }
  sigaction_set_null : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr : BitVec 64) (actBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionSetNullFnSpec pl dqThr dqAct thrByte acts actPtr actBs with stackNeed := 192 }
  sigaction_set_old_uninit : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr oldPtr : BitVec 64) (actBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionSetOldUninitFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs with stackNeed := 192 }
  sigaction_set_old : ∀ (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
      (acts : BitVec 32 → AsmCore.SigAction) (actPtr oldPtr : BitVec 64)
      (actBs oldBs : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "sigaction") ctx
      { libcSigactionSetOldFnSpec pl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs with stackNeed := 192 }
  signal : ∀ (dqThr : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → AsmCore.SigAction),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "signal") ctx
      (signalFnSpec pl dqThr thrByte acts)

end

private theorem fnSpecAt_weaken_full {cfg : RunCfg} {entry : BitVec 64}
    {ctx1 ctx2 : X86.SepProp} {fs : FnSpec}
    (h : ctx2 ⊢ ctx1) (hf : FnSpecAt cfg entry ctx1 fs) :
    FnSpecAt cfg entry ctx2 fs := by
  intro rb retAddr cap halign hdf hcap
  exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ h) (hf rb retAddr cap halign hdf hcap)

private theorem exitTerminatesAt_weaken_full {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {entry : BitVec 64} {ctx1 ctx2 : X86.SepProp} {minCap : Nat}
    (h : ctx2 ⊢ ctx1) (he : ExitTerminatesAt onExit oom onFault entry ctx1 minCap) :
    ExitTerminatesAt onExit oom onFault entry ctx2 minCap := by
  intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
  exact X86.Reaches.mono_pre (X86.sepConj_mono_left _ h)
    (he rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit)

private theorem muslRustX86Iface_weaken_ctx {pl : LinkPlacement}
    {ctx1 ctx2 : X86.SepProp} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    (h : ctx2 ⊢ ctx1) (hi : MuslRustX86Iface pl ctx1 onExit oom onFault) :
    MuslRustX86Iface pl ctx2 onExit oom onFault where
  write_stdout buf q bufBs oldOut := fnSpecAt_weaken_full h (hi.write_stdout buf q bufBs oldOut)
  write_stderr buf q bufBs oldErr := fnSpecAt_weaken_full h (hi.write_stderr buf q bufBs oldErr)
  read_stdin_uninit buf bufLen rem := fnSpecAt_weaken_full h (hi.read_stdin_uninit buf bufLen rem)
  read_stdin buf oldBs rem := fnSpecAt_weaken_full h (hi.read_stdin buf oldBs rem)
  errno_location tp := fnSpecAt_weaken_full h (hi.errno_location tp)
  syscall_ret tp r := fnSpecAt_weaken_full h (hi.syscall_ret tp r)
  lock_noop := fnSpecAt_weaken_full h hi.lock_noop
  unlock_noop l q v := fnSpecAt_weaken_full h (hi.unlock_noop l q v)
  exit_exit_terminates := exitTerminatesAt_weaken_full h hi.exit_exit_terminates
  exit_terminates := exitTerminatesAt_weaken_full h hi.exit_terminates

private theorem muslRustX86AllocVmaDepsIface_weaken_ctx {g : AtomSep.VaGranularity}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx1 ctx2 : X86.SepProp}
    (h : ctx2 ⊢ ctx1) (hi : MuslRustX86AllocVmaDepsIface g onExit oom onFault pl ctx1) :
    MuslRustX86AllocVmaDepsIface g onExit oom onFault pl ctx2 where
  mmap_anon_rw len := fnSpecAt_weaken_full h (hi.mmap_anon_rw len)
  mmap_anon_rw_zero len := fnSpecAt_weaken_full h (hi.mmap_anon_rw_zero len)
  mmap_anon_protNone len := fnSpecAt_weaken_full h (hi.mmap_anon_protNone len)
  mmap_fixed_protNone addr len Preg refund hreg :=
    fnSpecAt_weaken_full h (hi.mmap_fixed_protNone addr len Preg refund hreg)
  mprotect_zero addr := fnSpecAt_weaken_full h (hi.mprotect_zero addr)
  mprotect_uninit_to_protNone addr len := fnSpecAt_weaken_full h (hi.mprotect_uninit_to_protNone addr len)
  mprotect_protNone_to_uninit addr len := fnSpecAt_weaken_full h (hi.mprotect_protNone_to_uninit addr len)
  mprotect_uninit_to_uninit addr len := fnSpecAt_weaken_full h (hi.mprotect_uninit_to_uninit addr len)
  munmap addr len Preg refund hreg := fnSpecAt_weaken_full h (hi.munmap addr len Preg refund hreg)
  mremap_maymove tp oldAddr oldSize newSize bs :=
    fnSpecAt_weaken_full h (hi.mremap_maymove tp oldAddr oldSize newSize bs)
  mmap_anon_rw_vma len := fnSpecAt_weaken_full h (hi.mmap_anon_rw_vma len)
  mmap_anon_rw_zero_vma len := fnSpecAt_weaken_full h (hi.mmap_anon_rw_zero_vma len)
  munmap_vma addr len Preg refund hreg := fnSpecAt_weaken_full h (hi.munmap_vma addr len Preg refund hreg)
  munmap_vma_exact addr len Preg refund hreg :=
    fnSpecAt_weaken_full h (hi.munmap_vma_exact addr len Preg refund hreg)
  mremap_maymove_vma tp oldAddr oldSize newSize bs :=
    fnSpecAt_weaken_full h (hi.mremap_maymove_vma tp oldAddr oldSize newSize bs)

private theorem muslRustX86MemIface_weaken_ctx {pl : LinkPlacement}
    {ctx1 ctx2 : X86.SepProp} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    (h : ctx2 ⊢ ctx1) (hi : MuslRustX86MemIface pl ctx1 onExit oom onFault) :
    MuslRustX86MemIface pl ctx2 onExit oom onFault where
  memcpy_spec dst src qSrc srcBs dstOld := fnSpecAt_weaken_full h (hi.memcpy_spec dst src qSrc srcBs dstOld)
  memcpy_uninit_spec dst src qSrc srcBs := fnSpecAt_weaken_full h (hi.memcpy_uninit_spec dst src qSrc srcBs)
  memmove_spec dst src qSrc srcBs dstOld := fnSpecAt_weaken_full h (hi.memmove_spec dst src qSrc srcBs dstOld)
  memmove_uninit_spec dst src qSrc srcBs := fnSpecAt_weaken_full h (hi.memmove_uninit_spec dst src qSrc srcBs)
  memset_spec dst c oldBs := fnSpecAt_weaken_full h (hi.memset_spec dst c oldBs)
  memset_uninit_spec dst c n := fnSpecAt_weaken_full h (hi.memset_uninit_spec dst c n)

public section

/-- Instantiate `MuslRustX86FullIface` from the verified Rust-sysroot musl x86-64 atoms under
    `MuslRustX86FullPlacement pl` and `muslRustX86FullCodeBundle pl`. -/
theorem muslRustX86FullIface_of_atoms (g : AtomSep.VaGranularity) {pl : LinkPlacement}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} (hpl : MuslRustX86FullPlacement pl) :
    MuslRustX86FullIface g pl (muslRustX86FullCodeBundle pl) onExit oom onFault := by
  have hBase : muslRustX86FullCodeBundle pl ⊢ muslRustX86IfaceCode pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (muslRustX86IfaceCode pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hPoll : muslRustX86FullCodeBundle pl ⊢ pollSyscallCodeBundle pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (pollSyscallCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hVm : muslRustX86FullCodeBundle pl ⊢ vmCodeBundle pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (vmCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hMem : muslRustX86FullCodeBundle pl ⊢
      (CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memsetAtom pl) :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle memCodeBundle; sep_perm :
        _ ⊢ ((CodeAtomLoaded memcpyAtom pl ∗ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memsetAtom pl) ∗ _))
      (X86.sepConj_elim_left _ _)
  have hAux : muslRustX86FullCodeBundle pl ⊢
      (CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle pollSyscallCodeBundle; sep_perm :
        _ ⊢ ((CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗ _))
      (X86.sepConj_elim_left _ _)
  have hSysconf : muslRustX86FullCodeBundle pl ⊢ sysconfCodeBundle pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (sysconfCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hStdio : muslRustX86FullCodeBundle pl ⊢ stdioExitCodeBundle pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (stdioExitCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hBlockAll : muslRustX86FullCodeBundle pl ⊢ blockAllSigsCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle abortCodeBundle; sep_perm :
        _ ⊢ (blockAllSigsCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hBlockApp : muslRustX86FullCodeBundle pl ⊢ blockAppSigsCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle abortCodeBundle raiseCodeBundle; sep_perm :
        _ ⊢ (blockAppSigsCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hRestore : muslRustX86FullCodeBundle pl ⊢ restoreSigsCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle abortCodeBundle raiseCodeBundle; sep_perm :
        _ ⊢ (restoreSigsCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hGetHs : muslRustX86FullCodeBundle pl ⊢ getHandlerSetCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle; sep_perm :
        _ ⊢ (getHandlerSetCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hAlt : muslRustX86FullCodeBundle pl ⊢ sigaltstackCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle; sep_perm :
        _ ⊢ (sigaltstackCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hRaise : muslRustX86FullCodeBundle pl ⊢ raiseCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle signalCodeBundle abortCodeBundle; sep_perm :
        _ ⊢ (raiseCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hSysvSig : muslRustX86FullCodeBundle pl ⊢ sysvSignalCodeBundle pl :=
    X86.Entails.trans (by unfold muslRustX86FullCodeBundle; sep_perm : _ ⊢ (sysvSignalCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hSigact : muslRustX86FullCodeBundle pl ⊢ sigactionCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle sysvSignalCodeBundle; sep_perm :
        _ ⊢ (sigactionCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  have hLibcSigact : muslRustX86FullCodeBundle pl ⊢ libcSigactionCodeBundle pl :=
    X86.Entails.trans
      (by unfold muslRustX86FullCodeBundle sysvSignalCodeBundle sigactionCodeBundle; sep_perm :
        _ ⊢ (libcSigactionCodeBundle pl ∗ _))
      (X86.sepConj_elim_left _ _)
  exact
    { toMuslRustX86Iface := muslRustX86Iface_weaken_ctx hBase
        (muslRustX86Iface_of_atoms hpl.pollPl.toMuslRustX86IoPlacement hpl.exitPl hpl.rtPl)
      allocVma := muslRustX86AllocVmaDepsIface_weaken_ctx hVm
        (muslRustX86AllocVmaDepsIface_of_atoms g hpl.vmPl)
      mem := muslRustX86MemIface_weaken_ctx hMem (muslRustX86MemIface_of_atoms hpl.memPl)
      getauxval := fun tp auxvPtr key secureByte pairs => by
        rw [hpl.getauxval_addr]
        exact fnSpecAt_weaken_full hAux
          (getauxval_fnSpecAt rfl hpl.miscPl.libcDef hpl.miscPl.errnoAddr hpl.miscPl.errnoDef)
      poll_zero := fun ufds =>
        fnSpecAt_weaken_full hPoll (poll_zero_fnSpecAt hpl.pollPl ufds)
      poll_stdio := fun ufds nfds ufdsBs rem q1 q2 e1 e2 =>
        fnSpecAt_weaken_full hPoll (poll_stdio_fnSpecAt hpl.pollPl ufds nfds ufdsBs rem q1 q2 e1 e2)
      sysconf_pagesize := by
        rw [hpl.sysconf_addr]
        exact fnSpecAt_weaken_full hSysconf (sysconf_pagesize_fnSpecAt rfl)
      stdio_exit_empty := fun qOfl qIn qOut qErr => by
        rw [hpl.stdio_exit_addr]
        exact fnSpecAt_weaken_full hStdio
          (stdio_exit_empty_fnSpecAt qOfl qIn qOut qErr rfl hpl.miscPl)
      block_all_sigs_null := fun mask pend => by
        rw [hpl.sigPl.blockAllAddr]
        exact fnSpecAt_weaken_full hBlockAll
          (block_all_sigs_null_fnSpecAt mask pend hpl.sigPl.allMaskNe)
      block_all_sigs_old_uninit := fun oldset mask pend => by
        rw [hpl.sigPl.blockAllAddr]
        exact fnSpecAt_weaken_full hBlockAll
          (block_all_sigs_old_uninit_fnSpecAt oldset mask pend hpl.sigPl.allMaskNe)
      block_app_sigs_old_uninit := fun oldset mask pend => by
        rw [hpl.sigPl.blockAppAddr]
        exact fnSpecAt_weaken_full hBlockApp
          (block_app_sigs_old_uninit_fnSpecAt oldset mask pend hpl.sigPl.appMaskNe)
      restore_sigs := fun setPtr qSet setBs mask pend => by
        rw [hpl.sigPl.restoreSigsAddr]
        exact fnSpecAt_weaken_full hRestore (restore_sigs_fnSpecAt setPtr qSet setBs mask pend)
      get_handler_set := fun dst qSrc srcBs dstOld => by
        rw [hpl.get_handler_set_addr]
        exact fnSpecAt_weaken_full hGetHs
          (get_handler_set_fnSpecAt dst qSrc srcBs dstOld rfl hpl.sigPl.memcpyAddr hpl.sigPl.memcpyDef)
      sigaltstack_query_null := by
        rw [hpl.sigaltstack_addr]
        exact fnSpecAt_weaken_full hAlt
          (sigaltstack_query_null_fnSpecAt hpl.sigPl.syscallRetAddr hpl.sigPl.syscallRetDef)
      sigaltstack_query_uoss := fun uoss sas => by
        rw [hpl.sigaltstack_addr]
        exact fnSpecAt_weaken_full hAlt
          (sigaltstack_query_uoss_fnSpecAt uoss sas hpl.sigPl.syscallRetAddr hpl.sigPl.syscallRetDef)
      sigaltstack_set_null := fun uss qUss ussBs sas => by
        rw [hpl.sigaltstack_addr]
        exact fnSpecAt_weaken_full hAlt
          (sigaltstack_set_null_fnSpecAt uss qUss ussBs sas hpl.sigPl.syscallRetAddr hpl.sigPl.syscallRetDef)
      sigaltstack_set_uoss := fun uss uoss qUss ussBs sas => by
        rw [hpl.sigaltstack_addr]
        exact fnSpecAt_weaken_full hAlt
          (sigaltstack_set_uoss_fnSpecAt uss uoss qUss ussBs sas hpl.sigPl.syscallRetAddr hpl.sigPl.syscallRetDef)
      raise_sigabrt_blocked := fun tp mask pend qTid => by
        rw [hpl.sigPl.raiseAddr]
        exact fnSpecAt_weaken_full hRaise
          (raise_sigabrt_blocked_fnSpecAt tp mask pend qTid hpl.sigPl)
      libc_sigaction_query_null := by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact (libc_sigaction_query_null_fnSpecAt hpl.sigactPl)
      libc_sigaction_query_old_uninit := fun oldPtr => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_query_old_uninit_fnSpecAt hpl.sigactPl oldPtr)
      libc_sigaction_query_old_own_uninit := fun oldPtr acts => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_query_old_own_uninit_fnSpecAt hpl.sigactPl oldPtr acts)
      libc_sigaction_query_old := fun oldPtr oldBs => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_query_old_fnSpecAt hpl.sigactPl oldPtr oldBs)
      libc_sigaction_set_null := fun dqThr dqAct thrByte acts actPtr actBs => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_set_null_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr actBs)
      libc_sigaction_set_old_uninit := fun dqThr dqAct thrByte acts actPtr oldPtr actBs => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_set_old_uninit_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr oldPtr actBs)
      libc_sigaction_set_old := fun dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs => by
        rw [hpl.sigactPl.hLibcSigactionAddr]
        exact fnSpecAt_weaken_full hLibcSigact
          (libc_sigaction_set_old_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs)
      sigaction_query_null := by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact (sigaction_query_null_fnSpecAt hpl.sigactPl)
      sigaction_query_old_uninit := fun oldPtr => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact (sigaction_query_old_uninit_fnSpecAt hpl.sigactPl oldPtr)
      sigaction_query_old_own_uninit := fun oldPtr acts => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact
          (sigaction_query_old_own_uninit_fnSpecAt hpl.sigactPl oldPtr acts)
      sigaction_query_old := fun oldPtr oldBs => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact (sigaction_query_old_fnSpecAt hpl.sigactPl oldPtr oldBs)
      sigaction_set_null := fun dqThr dqAct thrByte acts actPtr actBs => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact
          (sigaction_set_null_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr actBs)
      sigaction_set_old_uninit := fun dqThr dqAct thrByte acts actPtr oldPtr actBs => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact
          (sigaction_set_old_uninit_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr oldPtr actBs)
      sigaction_set_old := fun dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs => by
        rw [hpl.sigaction_addr]
        exact fnSpecAt_weaken_full hSigact
          (sigaction_set_old_fnSpecAt hpl.sigactPl dqThr dqAct thrByte acts actPtr oldPtr actBs oldBs)
      signal := fun dqThr thrByte acts => by
        rw [hpl.signal_addr]
        exact fnSpecAt_weaken_full hSysvSig (signal_fnSpecAt hpl.sigactPl dqThr thrByte acts) }

end

end VerifiedLibraries.MuslRustX86
