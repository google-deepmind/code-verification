/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls
public import X86.Trusted.Linux.State
public import X86.Trusted.Syscalls.Include.Uapi

/-!
# Linux `7.3` x86-64 Syscall ABI Adapter & Bundles (`X86.Trusted.Syscalls`)

Connects the ISA-neutral `AsmCore.Syscalls` handlers to the x86-64 Linux `SYSCALL` calling
convention (`RAX` = syscall number / return value; `RDI, RSI, RDX, R10, R8, R9` = arguments;
`RCX` = return `RIP`; `R11` = saved `RFLAGS`), adds x86-64-specific `arch_prctl` (`ARCH_SET_FS`,
`ARCH_GET_FS`, `ARCH_SET_GS`, `ARCH_GET_GS`) and legacy x86-64 wrappers (`open`, `stat`, `lstat`,
`newfstatat`, `poll`), and exports modular syscall bundles
(`Syscall.stdioWrite`, `Syscall.stdioCli`, `Syscall.fileIo`, `Syscall.alloc`, `Syscall.standard`).
`dup`/`dup2`/`dup3` intentionally fail closed as unmodeled syscalls (matching `Arm64/Trusted/Syscalls/`)
because `AsmCore.FsState` does not model shared open-file-description offsets.
-/

@[expose] public section

namespace X86

/-! ## x86-64 Linux Syscall ABI Bridge -/

/-- Linux `7.3` x86-64 `AsmCore.SyscallAbi` parameters. -/
def x86Abi : AsmCore.SyscallAbi where
  userVaLimit := X86_USER_VA_LIMIT
  untagAddr   := id
  oDirectory  := X86_O_DIRECTORY
  oNofollow   := X86_O_NOFOLLOW
  oLargefile  := X86_O_LARGEFILE
  encodeStat    := encodeX86Stat
  encodeDevStat := encodeX86DevStat
  minSigStkSz   := X86_MINSIGSTKSZ
  uapiSaFlags := X86_UAPI_SA_FLAGS

/-- Extract Linux x86-64 `SYSCALL` arguments `(rdi, rsi, rdx, r10, r8, r9)` and `rsp`. -/
def x86Args (s : State) : AsmCore.SyscallArgs :=
  { a0 := s.readReg64 .rdi
    a1 := s.readReg64 .rsi
    a2 := s.readReg64 .rdx
    a3 := s.readReg64 .r10
    a4 := s.readReg64 .r8
    a5 := s.readReg64 .r9
    sp := s.readReg64 .rsp }

/-- Apply an ISA-neutral `AsmCore.SyscallResult` to an x86-64 `State`.
    On normal return (`advancePc = true`), restores `rip := s.readReg64 .rcx` (saved by
    `execInstWithSvc` on `SYSCALL`, matching hardware `SYSRETQ`). -/
def applySyscallResult (s : State) (res : AsmCore.SyscallResult) : State :=
  let s1 : State := { s with mem := res.mem, os := res.os, status := res.status }
  let s2 := if res.writeRet then s1.writeReg64 .rax res.ret else s1
  if res.advancePc then s2.setRip (s.readReg64 .rcx) else s2

/-- Lift a deterministic ISA-neutral `AsmCore.SyscallHandler` into a `State → State` x86-64 handler. -/
def liftHandler (h : AsmCore.SyscallHandler) (s : State) : State :=
  applySyscallResult s (h x86Abi (x86Args s) s.mem s.os)

/-- Lift a relational ISA-neutral `AsmCore.SyscallHandlerRel` into a `State → State → Prop`
    x86-64 transition relation. -/
def liftRel (h : AsmCore.SyscallHandlerRel) (s s' : State) : Prop :=
  h x86Abi (x86Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Valid page-aligned unmapped placement `[base, base + size)` within
    `[AsmCore.MMAP_MIN_ADDR, X86_USER_VA_LIMIT)`. -/
abbrev ValidMmapAddr (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  AsmCore.ValidMmapAddr X86_USER_VA_LIMIT.toNat m base size

/-- Post-state of an anonymous `mmap` placed at `base` for `size` bytes with protection
    `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}` over `baseMem` (default `s.mem`) with `reclaimed`
    previously-committed `Perm.rw` bytes (default `0`), `oldMapped` previously-mapped bytes
    (default `0`), and `oldData` previously-accounted non-stack data bytes (default `0`). -/
def execMmapAt (s : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory := s.mem) (reclaimed : Nat := 0) (oldMapped : Nat := 0)
    (oldData : Nat := 0) : State :=
  applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData)

/-- Relational anonymous private `mmap` (`__NR_mmap = 9`). -/
def execMmapRel (s s' : State) : Prop :=
  liftRel AsmCore.execMmapRel s s'

/-- Relational `mremap` (`__NR_mremap = 25`). -/
def execMremapRel (s s' : State) : Prop :=
  liftRel AsmCore.execMremapRel s s'

/-- Relational `clock_gettime` (`__NR_clock_gettime = 228`). -/
def execClockGettimeRel (s s' : State) : Prop :=
  liftRel AsmCore.execClockGettimeRel s s'

/-- Relational `read` (`__NR_read = 0`). -/
def execReadRel (s s' : State) : Prop :=
  liftRel AsmCore.execReadRel s s'

/-- Relational `getrandom` (`__NR_getrandom = 318`). -/
def execGetrandomRel (s s' : State) : Prop :=
  liftRel AsmCore.execGetrandomRel s s'

/-- Relational `sched_getaffinity` (`__NR_sched_getaffinity = 204`). -/
def execSchedGetaffinityRel (s s' : State) : Prop :=
  liftRel AsmCore.execSchedGetaffinityRel s s'

/-! ## x86-64-Specific & Legacy Syscall Handlers -/

/-- `arch_prctl(code, addr)` (`arch/x86/kernel/process_64.c` `do_arch_prctl_64`):
    - `ARCH_SET_FS` (`0x1002`) / `ARCH_SET_GS` (`0x1001`): validates canonical user address
      (`addr < X86_USER_VA_LIMIT`, returning `-EPERM` otherwise) and updates `fsBase`/`gsBase`;
    - `ARCH_GET_FS` (`0x1003`) / `ARCH_GET_GS` (`0x1004`): writes 8-byte `fsBase`/`gsBase` to
      `[addr]` (returning `-EFAULT` if unwritable);
    - unmodeled `code`: fails closed with `.Exception "unmodeled arch_prctl"`. -/
def execArchPrctl (s : State) : State :=
  let code := ((s.readReg64 .rdi).truncate 32).zeroExtend 64
  let addr := s.readReg64 .rsi
  let nextRip := s.readReg64 .rcx
  if code == ARCH_SET_FS then
    if addr.toNat ≥ X86_USER_VA_LIMIT.toNat then
      (s.writeReg64 .rax (-AsmCore.EPERM)).setRip nextRip
    else
      ((s.setFsBase addr).writeReg64 .rax (BitVec.ofNat 64 0)).setRip nextRip
  else if code == ARCH_SET_GS then
    if addr.toNat ≥ X86_USER_VA_LIMIT.toNat then
      (s.writeReg64 .rax (-AsmCore.EPERM)).setRip nextRip
    else
      ((s.setGsBase addr).writeReg64 .rax (BitVec.ofNat 64 0)).setRip nextRip
  else if code == ARCH_GET_FS then
    if !s.mem.canWrite addr 8 then
      (s.writeReg64 .rax AsmCore.EFAULT_RET).setRip nextRip
    else
      ((s.setMem (s.mem.write64 addr s.fsBase)).writeReg64 .rax (BitVec.ofNat 64 0)).setRip nextRip
  else if code == ARCH_GET_GS then
    if !s.mem.canWrite addr 8 then
      (s.writeReg64 .rax AsmCore.EFAULT_RET).setRip nextRip
    else
      ((s.setMem (s.mem.write64 addr s.gsBase)).writeReg64 .rax (BitVec.ofNat 64 0)).setRip nextRip
  else
    s.setStatus (.Exception "unmodeled arch_prctl")

/-- Legacy x86-64 `open(pathname, flags, mode)` forwarded to `openat(AT_FDCWD, pathname, flags, mode)`. -/
def execOpen (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  let openatArgs : AsmCore.SyscallArgs :=
    { a0 := AsmCore.AT_FDCWD_W32.signExtend 64
      a1 := args.a0
      a2 := args.a1
      a3 := args.a2
      a4 := 0#64
      a5 := 0#64
      sp := args.sp }
  AsmCore.execOpenat abi openatArgs mem os

/-- `newfstatat(dfd, pathname, statbuf, flags)` (`fs/stat.c`) over the working-directory `FsState`.
    Supports `AT_FDCWD` relative paths and `AT_EMPTY_PATH` on open `.localFile`/`.localDir` fds. -/
def execNewfstatat (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  let dfd     := args.a0.truncate 32
  let pathPtr := args.a1
  let statbuf := args.a2
  let flags   := args.a3.truncate 32
  let knownMask := AT_SYMLINK_NOFOLLOW_W32 ||| AT_EMPTY_PATH_W32
  if (flags &&& (~~~knownMask)) != 0#32 then
    AsmCore.SyscallResult.trap mem os "unmodeled newfstatat flags"
  else
    match AsmCore.readCString mem pathPtr with
    | .trap msg  => AsmCore.SyscallResult.trap mem os msg
    | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
    | .ok rawPath =>
      let allowEmpty := (flags &&& AT_EMPTY_PATH_W32) != 0#32
      let followLast := (flags &&& AT_SYMLINK_NOFOLLOW_W32) == 0#32
      if rawPath.isEmpty && allowEmpty && !dfd.slt 0#32 then
        AsmCore.execFstat abi { args with a0 := args.a0, a1 := statbuf } mem os
      else
        match AsmCore.resolveAtPath os.fs dfd rawPath (followLast := followLast) (allowEmpty := allowEmpty) with
        | .trap msg  => AsmCore.SyscallResult.trap mem os msg
        | .errno err => AsmCore.SyscallResult.retVal mem os (-err)
        | .ok (_, _, none) => AsmCore.SyscallResult.retVal mem os (-AsmCore.ENOENT)
        | .ok (_, _, some targetIno) =>
          match os.fs.tree.inodes targetIno with
          | none => AsmCore.SyscallResult.retVal mem os (-AsmCore.ENOENT)
          | some inode =>
            let statBytes := abi.encodeStat targetIno inode (os.fs.tree.linkCount targetIno)
            if !mem.canWrite statbuf statBytes.length then
              AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
            else
              AsmCore.SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64

/-- Legacy x86-64 `stat(pathname, statbuf)` forwarded to `newfstatat(AT_FDCWD, pathname, statbuf, 0)`. -/
def execStat (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  execNewfstatat abi
    { a0 := AsmCore.AT_FDCWD_W32.signExtend 64, a1 := args.a0, a2 := args.a1, a3 := 0#64, sp := args.sp }
    mem os

/-- Legacy x86-64 `lstat(pathname, statbuf)` forwarded to `newfstatat(AT_FDCWD, pathname, statbuf, AT_SYMLINK_NOFOLLOW)`. -/
def execLstat (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  execNewfstatat abi
    { a0 := AsmCore.AT_FDCWD_W32.signExtend 64, a1 := args.a0, a2 := args.a1,
      a3 := AT_SYMLINK_NOFOLLOW_W32.zeroExtend 64, sp := args.sp }
    mem os

/-- Legacy x86-64 `poll(ufds, nfds, timeout_ms)` (`fs/select.c`): non-blocking (`timeout == 0`)
    standard-descriptor validity probe matching `AsmCore.execPpollRel`. -/
def execPoll (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : AsmCore.LinuxOsState) : AsmCore.SyscallResult :=
  let ufds    := args.a0
  let nfds    := (args.a1.truncate 32).toNat
  let timeout := args.a2.truncate 32
  let vaLim   := abi.userVaLimit.toNat
  if timeout != 0#32 then
    AsmCore.SyscallResult.trap mem os "unmodeled poll (non-zero timeout)"
  else if nfds > AsmCore.FsState.maxOpenFds then
    AsmCore.SyscallResult.retVal mem os (-AsmCore.EINVAL)
  else if nfds == 0 then
    if ufds.toNat > vaLim then AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
    else AsmCore.SyscallResult.retVal mem os 0#64
  else
    let totalBytes := nfds * 8
    if !decide (ufds.toNat + totalBytes ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds totalBytes then
      AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
    else if !mem.canRead ufds totalBytes then
      AsmCore.SyscallResult.trap mem os "poll ufds in lazy-free memory"
    else
      match AsmCore.evalPpollEntries os.fs mem ufds nfds 0 0 with
      | none => AsmCore.SyscallResult.trap mem os "unmodeled poll"
      | some (mem', count) =>
        if AsmCore.allPpollReventsWritable mem ufds nfds then
          AsmCore.SyscallResult.retVal mem' os (BitVec.ofNat 64 count)
        else if !AsmCore.anyPpollReventsWritable mem ufds nfds then
          AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
        else
          AsmCore.SyscallResult.trap mem os "poll partial revents write fault"

/-! ## Modular x86-64 Syscall Dispatch Tables & Bundles -/

namespace Syscall

/-- Relational Linux x86-64 supervisor-call handler (`State → State → Prop`). -/
abbrev SyscallRel := State → State → Prop

/-- Lift a deterministic Linux x86-64 syscall handler (`State → State`) to a relational `SyscallRel`. -/
def SyscallRel.ofFn (h : State → State) : SyscallRel :=
  fun s s' => s' = h s

/-- Dispatch a Linux x86-64 `SYSCALL` on `RAX` over an explicit `(nr, rel)` table, failing
    closed with `.Exception "unmodeled syscall"` for any absent syscall number. -/
def dispatch (table : List (BitVec 64 × SyscallRel)) (s s' : State) : Prop :=
  match table.find? (·.1 == s.readReg64 .rax) with
  | some (_, h) => h s s'
  | none        => s' = s.setStatus (.Exception "unmodeled syscall")

/-- Empty dispatch table: every `SYSCALL` fails closed. -/
def none : SyscallRel := dispatch []

/-- Stdio-write-only table (`write`). -/
def stdioWriteTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_write, SyscallRel.ofFn (liftHandler AsmCore.execWrite)) ]

/-- Minimal stdio CLI table (`read`, `write`, `exit`, `exit_group`). -/
def stdioTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_read,       execReadRel)
  , (__NR_write,      SyscallRel.ofFn (liftHandler AsmCore.execWrite))
  , (__NR_exit,       SyscallRel.ofFn (liftHandler AsmCore.execExit))
  , (__NR_exit_group, SyscallRel.ofFn (liftHandler AsmCore.execExit)) ]

/-- File-descriptor and local filesystem table (excluding `stdioTable`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_open,       SyscallRel.ofFn (liftHandler execOpen))
  , (__NR_openat,     SyscallRel.ofFn (liftHandler AsmCore.execOpenat))
  , (__NR_close,      SyscallRel.ofFn (liftHandler AsmCore.execClose))
  , (__NR_stat,       SyscallRel.ofFn (liftHandler execStat))
  , (__NR_fstat,      SyscallRel.ofFn (liftHandler AsmCore.execFstat))
  , (__NR_lstat,      SyscallRel.ofFn (liftHandler execLstat))
  , (__NR_newfstatat, SyscallRel.ofFn (liftHandler execNewfstatat))
  , (__NR_lseek,      SyscallRel.ofFn (liftHandler AsmCore.execLseek))
  , (__NR_pread64,    liftRel AsmCore.execPread64Rel)
  , (__NR_readv,      SyscallRel.ofFn (liftHandler AsmCore.execReadv))
  , (__NR_writev,     SyscallRel.ofFn (liftHandler AsmCore.execWritev))
  , (__NR_fcntl,      SyscallRel.ofFn (liftHandler AsmCore.execFcntl))
  , (__NR_ioctl,      SyscallRel.ofFn (liftHandler AsmCore.execIoctl)) ]

/-- Descriptor-probe poll table (`poll`, `ppoll`). -/
def pollTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_poll,  SyscallRel.ofFn (liftHandler execPoll))
  , (__NR_ppoll, liftRel AsmCore.execPpollRel) ]

/-- Virtual-memory allocator table (`brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`). -/
def allocTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_brk,      SyscallRel.ofFn (liftHandler AsmCore.execBrk))
  , (__NR_mmap,     execMmapRel)
  , (__NR_munmap,   SyscallRel.ofFn (liftHandler AsmCore.execMunmap))
  , (__NR_mprotect, SyscallRel.ofFn (liftHandler AsmCore.execMprotect))
  , (__NR_mremap,   execMremapRel)
  , (__NR_madvise,  SyscallRel.ofFn (liftHandler AsmCore.execMadvise)) ]

/-- Signal-handling table (`rt_sigaction`, `rt_sigprocmask`, `sigaltstack`, `tkill`, `tgkill`). -/
def signalsTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_rt_sigaction,   SyscallRel.ofFn (liftHandler AsmCore.execRtSigaction))
  , (__NR_rt_sigprocmask, SyscallRel.ofFn (liftHandler AsmCore.execRtSigprocmask))
  , (__NR_sigaltstack,    SyscallRel.ofFn (liftHandler AsmCore.execSigaltstack))
  , (__NR_tkill,          SyscallRel.ofFn (liftHandler AsmCore.execTkill))
  , (__NR_tgkill,         SyscallRel.ofFn (liftHandler AsmCore.execTgkill)) ]

/-- Clock table (`clock_gettime`). -/
def timeTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_clock_gettime, execClockGettimeRel) ]

/-- Randomness table (`getrandom`). -/
def randomTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_getrandom, execGetrandomRel) ]

/-- Virtual-memory allocator plus `getrandom` table (`allocTable ++ randomTable`), excluding
    stdio, filesystem, and signal syscalls. -/
def allocRandTable : List (BitVec 64 × SyscallRel) :=
  allocTable ++ randomTable

/-- Process, thread, TLS, and futex table (`arch_prctl`, `getpid`, `gettid`, `set_tid_address`,
    `futex`, `sched_getaffinity`). -/
def miscTable : List (BitVec 64 × SyscallRel) :=
  [ (__NR_arch_prctl,        SyscallRel.ofFn execArchPrctl)
  , (__NR_getpid,            SyscallRel.ofFn (liftHandler AsmCore.execGetpid))
  , (__NR_gettid,            SyscallRel.ofFn (liftHandler AsmCore.execGetpid))
  , (__NR_set_tid_address,   SyscallRel.ofFn (liftHandler AsmCore.execSetTidAddress))
  , (__NR_futex,             SyscallRel.ofFn (liftHandler AsmCore.execFutex))
  , (__NR_sched_getaffinity, execSchedGetaffinityRel) ]

/-- Complete Linux `7.3` x86-64 syscall dispatch table combining all modeled families. -/
def standardTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable ++ pollTable ++ allocTable ++
  signalsTable ++ timeTable ++ randomTable ++ miscTable

/-- Bundle permitting only `write`. -/
def stdioWrite : SyscallRel := dispatch stdioWriteTable

/-- Bundle permitting `read`, `write`, `exit`, and `exit_group`. -/
def stdioCli : SyscallRel := dispatch stdioTable

/-- Bundle permitting stdio and file-descriptor / filesystem syscalls. -/
def fileIo : SyscallRel := dispatch (stdioTable ++ fileIoOnlyTable)

/-- Bundle permitting virtual-memory allocator syscalls. -/
def alloc : SyscallRel := dispatch allocTable

/-- Bundle permitting virtual-memory allocator syscalls and `getrandom`. -/
def allocRand : SyscallRel := dispatch allocRandTable

/-- Full modeled Linux `7.3` x86-64 syscall relation. -/
def standard : SyscallRel := dispatch standardTable

end Syscall

end X86
