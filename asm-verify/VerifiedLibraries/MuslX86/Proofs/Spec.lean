/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Process.ElfInit
public import VerifiedLibraries.MuslX86.Generated.MuslX86Atoms

/-!
# Canonical x86-64 Musl Runtime Contracts & Placement (`VerifiedLibraries.MuslX86.Proofs.Spec`)

Defines the placement predicates, TLS/`errno` ownership invariant, canonical `ProofLib.X86.ABI.FnSpec`
contracts (`write`, `read`, `__syscall_ret`, `__errno_location`, `memset`/`memcpy`/`memmove`,
init/fini stubs), diverging process-exit specs (`_Exit`, `exit`), and existential `MuslX86Iface`
runtime bundle for stock x86-64 musl 1.2.5 (`EM_X86_64`, System V AMD64 ABI).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Canonical SysV AMD64 Calling Convention & TLS/`errno` Invariant -/

/-- Standard 6-argument System V AMD64 C calling convention (`rdi..r9 -> rax`, matching `ccSysv6`). -/
@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

theorem lookup_sysv6Cc : x86CallConvTable.lookup ccSysv6 = some sysv6Cc :=
  lookup_ccSysv6

theorem rsp_not_in_sysv6Cc_argLocs : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  simp [sysv6Cc, mkX86Cc]

theorem rsp_not_in_sysv6Cc_preservedLocs : X86Loc.gpr .rsp ∉ sysv6Cc.preservedLocs := by
  simp [sysv6Cc, mkX86Cc, x86PreservedLocs]

/-- Standard `X86.RunCfg` for hook-free Linux x86-64 execution (`X86.Program.pureMem`). -/
@[expose] def pureMemCfg (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False) : X86.RunCfg :=
  { prog := X86.Program.pureMem, onExit := onExit, oom := oom, onFault := onFault }

/-- Persistent TLS self-pointer (`[tp + 0] = tp`) needed by `__errno_location` (`mov rax, fs:[0]`). -/
@[expose] def TlsSelfPtr (tp : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 tp .discarded tp

instance sepPersistent_tlsSelfPtr (tp : BitVec 64) : X86.SepPersistent (TlsSelfPtr tp) := by
  unfold TlsSelfPtr; infer_instance

/-- Exclusive ownership of the thread-local 4-byte `errno` slot at `[tp + 0x34]`. -/
@[expose] def ErrnoSlot (tp : BitVec 64) : X86.SepProp :=
  ∃ₛ errVal : BitVec 32, X86.ptsToU32 (tp + 0x34#64) .full errVal

/-- Combined TLS self-pointer and `errno` slot invariant at thread pointer `tp`. -/
@[expose] def ErrnoOwn (tp : BitVec 64) : X86.SepProp :=
  TlsSelfPtr tp ∗ ErrnoSlot tp

/-! ## 2. Link Placement Predicates (`MuslX86Placement`) -/

/-- Placement obligations for the core exit & init/fini runtime atoms. -/
structure MuslX86ExitPlacement (pl : LinkPlacement) : Prop where
  exit_addr : pl.symAddr "exit" = pl.atomAddr exitAtomId
  exit_exit_addr : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtomId
  exit_exit_def : pl.isUndefWeakTarget (.sym "_Exit" false) = false
  funcs_on_exit_addr : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtomId
  funcs_on_exit_def : pl.isUndefWeakTarget (.sym "__funcs_on_exit" true) = false
  libc_exit_fini_addr : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtomId
  libc_exit_fini_def : pl.isUndefWeakTarget (.sym "__libc_exit_fini" true) = false
  stdio_exit_addr : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtomId
  stdio_exit_def : pl.isUndefWeakTarget (.sym "__stdio_exit" true) = false
  fini_addr : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtomId
  fini_def : pl.isUndefWeakTarget (.sym "_fini" true) = false
  fini_array_empty : pl.symAddr "__fini_array_end" ≤ pl.symAddr "__fini_array_start"
  fini_array_end_def : pl.isUndefWeakTarget (.sym "__fini_array_end" true) = false
  fini_array_start_def : pl.isUndefWeakTarget (.sym "__fini_array_start" true) = false

/-- Placement obligations for the `read` / `write` / `__syscall_cp` / `__syscall_ret` cluster. -/
structure MuslX86IoPlacement (pl : LinkPlacement) : Prop where
  read_addr : pl.symAddr "read" = pl.atomAddr readAtomId
  write_addr : pl.symAddr "write" = pl.atomAddr writeAtomId
  syscall_cp_addr : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtomId
  syscall_cp_def : pl.isUndefWeakTarget (.sym "__syscall_cp" false) = false
  syscall_cp_c_addr : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtomId
  syscall_cp_c_def : pl.isUndefWeakTarget (.sym "__syscall_cp_c" true) = false
  syscall_ret_addr : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  syscall_ret_def : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  errno_loc_addr : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId
  errno_loc_pub_addr : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId
  errno_loc_def : pl.isUndefWeakTarget (.sym "___errno_location" false) = false

/-- Placement obligations for the CRT startup chain (`_start` → `_start_c` → `__libc_start_main`
    → `libc_start_main_stage2` → `libc_start_init` → `main` → `exit`). -/
structure MuslX86CrtPlacement (pl : LinkPlacement) extends MuslX86ExitPlacement pl where
  start_addr : pl.symAddr "_start" = pl.atomAddr startAtomId
  start_c_addr : pl.symAddr "_start_c" = pl.atomAddr start_cAtomId
  start_c_def : pl.isUndefWeakTarget (.sym "_start_c" false) = false
  libc_start_main_addr : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtomId
  libc_start_main_def : pl.isUndefWeakTarget (.sym "__libc_start_main" false) = false
  init_libc_def : pl.isUndefWeakTarget (.sym "__init_libc" false) = false
  libc_start_init_addr : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtomId
  libc_start_init_def : pl.isUndefWeakTarget (.sym "__libc_start_init" true) = false
  init_addr : pl.symAddr "_init" = pl.atomAddr initAtomId
  init_def : pl.isUndefWeakTarget (.sym "_init" true) = false
  main_def : pl.isUndefWeakTarget (.sym "main" false) = false
  exit_def : pl.isUndefWeakTarget (.sym "exit" false) = false
  init_array_empty : pl.symAddr "__init_array_end" ≤ pl.symAddr "__init_array_start"
  init_array_start_def : pl.isUndefWeakTarget (.sym "__init_array_start" true) = false
  init_array_end_def : pl.isUndefWeakTarget (.sym "__init_array_end" true) = false

/-! ## 3. Canonical `FnSpec` Contracts -/

/-- No-op stub contract (`_init`, `__init_ssp`, `_fini`, `__funcs_on_exit`, `__stdio_exit`,
    `libc_start_init`, `libc_exit_fini` on empty init/fini arrays). -/
@[expose] def dummyFnSpec (stackNeed : Nat := 32) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

/-- Contract for `__errno_location()` / `___errno_location()` under TLS base `tp`:
    returns `tp + 0x34` in `rax` without modifying memory. -/
@[expose] def errnoLocationFnSpec (tp : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun _ => TlsSelfPtr tp
      post := fun _ rets => ⌜rets = [.int .w64 (tp + 0x34#64)]⌝ ∗ TlsSelfPtr tp }

/-- Contract for `__syscall_ret(r)` on the success path (`r < -4095`, i.e., `r < 0xfffffffffffff001#64`):
    returns `r` directly in `rax` without touching TLS or `errno`. -/
@[expose] def syscallRetOkFnSpec (r : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = r ∧ r < 0xfffffffffffff001#64⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 r]⌝ }

/-- Full contract for `__syscall_ret(r)` covering both success (`r < -4095`) and error
    (`-4095 ≤ r`, writing `-(r.truncate 32)` to `errno` and returning `-1#64`). -/
@[expose] def syscallRetFnSpec (tp r : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 48
  tls := some tp
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = r⌝ ∗ ErrnoOwn tp
        | _ => ⌜False⌝
      post := fun _ rets =>
        if r < 0xfffffffffffff001#64 then
          ⌜rets = [.int .w64 r]⌝ ∗ ErrnoOwn tp
        else
          ⌜rets = [.int .w64 0xffffffffffffffff#64]⌝ ∗
          TlsSelfPtr tp ∗ X86.ptsToU32 (tp + 0x34#64) .full (0#32 - r.truncate 32) }

/-- Contract for `write(1, buf, len)` appending `bufBs` to `stdoutOwn` and returning `len`. -/
@[expose] def writeStdoutFnSpec (buf : BitVec 64) (q : Dfrac) (bufBs oldOut : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 1#32 ∧ ptr = buf ∧ cnt.toNat = bufBs.length ∧
           bufBs.length ≤ AsmCore.MAX_RW_COUNT ∧
           buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo buf q bufBs ∗ X86.stdoutOwn oldOut
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 bufBs.length)]⌝ ∗
        X86.ptsTo buf q bufBs ∗ X86.stdoutOwn (oldOut ++ bufBs) }

/-- Contract for `write(2, buf, len)` appending `bufBs` to `stderrOwn` and returning `len`. -/
@[expose] def writeStderrFnSpec (buf : BitVec 64) (q : Dfrac) (bufBs oldErr : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 2#32 ∧ ptr = buf ∧ cnt.toNat = bufBs.length ∧
           bufBs.length ≤ AsmCore.MAX_RW_COUNT ∧
           buf.toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo buf q bufBs ∗ X86.stderrOwn oldErr
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 bufBs.length)]⌝ ∗
        X86.ptsTo buf q bufBs ∗ X86.stderrOwn (oldErr ++ bufBs) }

/-- Contract for `read(0, buf, bufLen)` reading up to `bufLen` bytes from `stdinOwn rem` into
    an uninitialized buffer `ptsToUninit buf bufLen`, returning `n = min bufLen rem.length`. -/
@[expose] def readStdinUninitFnSpec (buf : BitVec 64) (bufLen : Nat) (rem : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 0#32 ∧ ptr = buf ∧ cnt.toNat = bufLen ∧
           bufLen ≤ AsmCore.MAX_RW_COUNT ∧
           buf.toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit buf bufLen ∗ X86.stdinOwn rem
        | _ => ⌜False⌝
      post := fun _ rets =>
        let n := Nat.min bufLen rem.length
        ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
        X86.ptsTo buf .full (rem.take n) ∗
        X86.ptsToUninit (buf + BitVec.ofNat 64 n) (bufLen - n) ∗
        X86.stdinOwn (rem.drop n) }

/-- Contract for `read(0, buf, oldBs.length)` reading into an initialized buffer `ptsTo buf .full oldBs`,
    overwriting the leading `n = min oldBs.length rem.length` bytes and returning `n`. -/
@[expose] def readStdinFnSpec (buf : BitVec 64) (oldBs rem : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 64
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 fd :: .int .w64 ptr :: .int .w64 cnt :: _ =>
          ⌜fd.truncate 32 = 0#32 ∧ ptr = buf ∧ cnt.toNat = oldBs.length ∧
           oldBs.length ≤ AsmCore.MAX_RW_COUNT ∧
           buf.toNat + oldBs.length ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo buf .full oldBs ∗ X86.stdinOwn rem
        | _ => ⌜False⌝
      post := fun _ rets =>
        let n := Nat.min oldBs.length rem.length
        ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
        X86.ptsTo buf .full (rem.take n ++ oldBs.drop n) ∗
        X86.stdinOwn (rem.drop n) }

/-- Contract for `memset(dst, c, n)` writing `n` copies of `c.truncate 8` into `dst` and returning `dst`. -/
@[expose] def memsetFnSpec (dst : BitVec 64) (c : BitVec 8) (oldBs : List (BitVec 8)) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 byte :: .int .w64 len :: _ =>
          ⌜p = dst ∧ byte.truncate 8 = c ∧ len.toNat = oldBs.length ∧
           dst.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full oldBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full (List.replicate oldBs.length c) }

/-- Contract for `memcpy(dst, src, n)` copying `srcBs` into disjoint `dst` and returning `dst`. -/
@[expose] def memcpyFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 32
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 len :: _ =>
          ⌜d = dst ∧ s = src ∧ len.toNat = srcBs.length ∧ dstOld.length = srcBs.length ∧
           dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo src qSrc srcBs
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 dst]⌝ ∗ X86.ptsTo dst .full srcBs ∗ X86.ptsTo src qSrc srcBs }

/-- Contract for `memmove(dst, src, n)` on disjoint buffers (overlapping move generalizes via slice). -/
@[expose] def memmoveFnSpec (dst src : BitVec 64) (qSrc : Dfrac) (srcBs dstOld : List (BitVec 8)) :
    FnSpec :=
  memcpyFnSpec dst src qSrc srcBs dstOld

/-- Diverging process-termination contract for `_Exit(code)` / `exit(code)` under `pureMemCfg`. -/
@[expose] def ExitTerminatesAt (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop)
    (entryAddr : BitVec 64) (ctx : X86.SepProp) (stackNeed : Nat) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (outBs errBs : List (BitVec 8)) (qFs : Dfrac)
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry)
    (post : BitVec 64 → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    (∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := ((rb.readReg64 .rdi).truncate 32).signExtend 64 &&& 0xff#64
               signal := none
               stdout := outBs
               stderr := errBs
               fs := fs }) →
    X86.Reaches (pureMemCfg onExit oom onFault) entryAddr
      (ctx ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post

/-! ## 4. Existential `MuslX86Iface` Bundle -/

/-- Existential runtime contract bundle for stock x86-64 musl I/O and process termination,
    parameterized by a link placement `pl` and persistent loaded-code context `ctx`. -/
structure MuslX86Iface (pl : LinkPlacement) (ctx : X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop := fun _ => False) : Prop where
  write_stdout : ∀ (buf : BitVec 64) (q : Dfrac) (bufBs oldOut : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "write") ctx
      (writeStdoutFnSpec buf q bufBs oldOut)
  write_stderr : ∀ (buf : BitVec 64) (q : Dfrac) (bufBs oldErr : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "write") ctx
      (writeStderrFnSpec buf q bufBs oldErr)
  read_stdin_uninit : ∀ (buf : BitVec 64) (bufLen : Nat) (rem : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "read") ctx
      (readStdinUninitFnSpec buf bufLen rem)
  read_stdin : ∀ (buf : BitVec 64) (oldBs rem : List (BitVec 8)),
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "read") ctx
      (readStdinFnSpec buf oldBs rem)
  exit_exit_terminates :
    ExitTerminatesAt onExit oom onFault (pl.symAddr "_Exit") ctx 16
  exit_terminates :
    ExitTerminatesAt onExit oom onFault (pl.symAddr "exit") ctx 96

end VerifiedLibraries.MuslX86

end
