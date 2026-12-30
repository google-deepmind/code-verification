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

Connects the shared ISA-neutral `AsmCore.Syscalls` per-family tables (all 64 shared Linux `7.3`
syscalls across `Stdio`, `FileIo`, `Poll`, `Eventpoll`, `Alloc`, `Signals`, `Time`, `Random`,
`Misc`, and `Net`) to the x86-64 Linux `SYSCALL` calling convention (`RAX` = syscall number /
return value; `RDI, RSI, RDX, R10, R8, R9` = arguments; `RCX` = return `RIP`; `R11` = saved
`RFLAGS`), adds x86-64-specific `arch_prctl` (`ARCH_SET_FS`, `ARCH_GET_FS`, `ARCH_SET_GS`,
`ARCH_GET_GS`) and legacy x86-64 wrappers (`open`, `stat`, `lstat`, `poll` from `AsmCore`), and
exports modular per-family syscall bundles matching `Arm64.Trusted.Syscalls`.
`dup`/`dup2`/`dup3` intentionally fail closed as unmodeled syscalls (matching
`Arm64/Trusted/Syscalls/`) because `AsmCore.FsState` does not model shared open-file-description
offsets.
-/

@[expose] public section

namespace X86

export AsmCore (execOpen execNewfstatat execStat execLstat execPoll)

/-! ## x86-64 Linux Syscall ABI Bridge -/

/-- Linux `7.3` x86-64 `AsmCore.SyscallAbi` parameters. -/
def x86Abi : AsmCore.SyscallAbi where
  userVaLimit      := X86_USER_VA_LIMIT
  untagAddr        := id
  oDirectory       := X86_O_DIRECTORY
  oNofollow        := X86_O_NOFOLLOW
  oLargefile       := X86_O_LARGEFILE
  encodeStat       := encodeX86Stat
  encodeDevStat    := encodeX86DevStat
  minSigStkSz      := X86_MINSIGSTKSZ
  uapiSaFlags      := X86_UAPI_SA_FLAGS
  epollEventLayout := .packed12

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

/-- Lift an ISA-neutral `(nr, SyscallHandlerRel)` table into an x86-64 `(nr, State → State → Prop)`
    dispatch table. -/
abbrev liftTable (table : List (BitVec 64 × AsmCore.SyscallHandlerRel)) :
    List (BitVec 64 × (State → State → Prop)) :=
  table.map fun (nr, h) => (nr, liftRel h)

/-- Valid page-aligned unmapped placement `[base, base + size)` within
    `[AsmCore.MMAP_MIN_ADDR, X86_USER_VA_LIMIT)`. -/
abbrev ValidMmapAddr (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  AsmCore.ValidMmapAddr X86_USER_VA_LIMIT.toNat m base size

/-- Post-state of an anonymous `mmap` placed at `base` for `size` bytes with protection
    `prot ∈ {PROT_NONE, PROT_READ, PROT_READ | PROT_WRITE}` over `baseMem` (default `s.mem`) with
    `reclaimed` previously-committed `Perm.rw` bytes (default `0`), `oldMapped` previously-mapped
    bytes (default `0`), and `oldData` previously-accounted non-stack data bytes (default `0`). -/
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

/-- Relational `madvise` (`__NR_madvise = 28`). -/
def execMadviseRel (s s' : State) : Prop :=
  liftRel AsmCore.execMadviseRel s s'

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

/-- Relational `prctl` (`__NR_prctl = 157`). -/
def execPrctlRel (s s' : State) : Prop :=
  liftRel AsmCore.execPrctlRel s s'

/-- Relational `getdents64` (`__NR_getdents64 = 217`). -/
def execGetdents64Rel (s s' : State) : Prop :=
  liftRel AsmCore.execGetdents64Rel s s'

/-- Relational `readlinkat` (`__NR_readlinkat = 267`). -/
def execReadlinkatRel (s s' : State) : Prop :=
  liftRel AsmCore.execReadlinkatRel s s'

/-- Relational `epoll_pwait` (`__NR_epoll_pwait = 281`). -/
def execEpollPwaitRel (s s' : State) : Prop :=
  liftRel AsmCore.execEpollPwaitRel s s'

/-- Relational `connect` (`__NR_connect = 42`). -/
def execConnectRel (s s' : State) : Prop :=
  liftRel AsmCore.execConnectRel s s'

/-- Relational `sendto` (`__NR_sendto = 44`). -/
def execSendtoRel (s s' : State) : Prop :=
  liftRel AsmCore.execSendtoRel s s'

/-- Relational `recvfrom` (`__NR_recvfrom = 45`). -/
def execRecvfromRel (s s' : State) : Prop :=
  liftRel AsmCore.execRecvfromRel s s'

/-- Relational `getsockopt` (`__NR_getsockopt = 55`). -/
def execGetsockoptRel (s s' : State) : Prop :=
  liftRel AsmCore.execGetsockoptRel s s'

/-- Relational `shutdown` (`__NR_shutdown = 48`). -/
def execShutdownRel (s s' : State) : Prop :=
  liftRel AsmCore.execShutdownRel s s'

/-! ## x86-64-Specific Syscall Handler (`arch_prctl`) -/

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
  liftTable (AsmCore.Syscall.stdioWriteTable x86StdioNrs)

/-- Minimal stdio CLI table (`read`, `write`, `readv`, `writev`, `exit`, `exit_group`). -/
def stdioTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.stdioTable x86StdioNrs)

/-- File-descriptor and local filesystem table (all 26 shared `FileIo` syscalls plus legacy
    x86-64 `open`, `stat`, `lstat`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.fileIoOnlyTable x86FileIoNrs ++
    [ (__NR_open,  AsmCore.SyscallHandlerRel.ofFn AsmCore.execOpen)
    , (__NR_stat,  AsmCore.SyscallHandlerRel.ofFn AsmCore.execStat)
    , (__NR_lstat, AsmCore.SyscallHandlerRel.ofFn AsmCore.execLstat) ])

/-- Descriptor-probe poll table (`ppoll` plus legacy x86-64 `poll`). -/
def pollTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.pollTable x86PollNrs ++
    [ (__NR_poll, AsmCore.SyscallHandlerRel.ofFn AsmCore.execPoll) ])

/-- Linux `eventfd2` and `epoll` dispatch table (`eventfd2`, `epoll_create1`, `epoll_ctl`,
    `epoll_pwait`). -/
def eventpollTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.eventpollTable x86EventpollNrs)

/-- Virtual-memory allocator table (`brk`, `munmap`, `mremap`, `mmap`, `mprotect`, `madvise`). -/
def allocTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.allocTable x86AllocNrs)

/-- Signal-handling table (`tkill`, `tgkill`, `sigaltstack`, `rt_sigaction`, `rt_sigprocmask`). -/
def signalsTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.signalsTable x86SignalsNrs)

/-- Clock table (`clock_gettime`). -/
def timeTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.timeTable x86TimeNrs)

/-- Randomness table (`getrandom`). -/
def randomTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.randomTable x86RandomNrs)

/-- Virtual-memory allocator plus `getrandom` table (`allocTable ++ randomTable`), excluding
    stdio, filesystem, and signal syscalls. -/
def allocRandTable : List (BitVec 64 × SyscallRel) :=
  allocTable ++ randomTable

/-- Process, thread, TLS, `prctl`, scheduler, and futex table (`arch_prctl` plus all 7 shared
    `Misc` syscalls). -/
def miscTable : List (BitVec 64 × SyscallRel) :=
  (__NR_arch_prctl, SyscallRel.ofFn execArchPrctl) ::
    liftTable (AsmCore.Syscall.miscTable x86MiscNrs)

/-- Network socket table (`socket`, `connect`, `sendto`, `recvfrom`, `setsockopt`, `getsockopt`,
    `shutdown`). -/
def netTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.netTable x86NetNrs)

/-- Complete 69-syscall Linux `7.3` x86-64 dispatch table combining all 10 shared families
    (full 64-syscall parity with `Arm64.Syscall.standardTable`) plus x86-64 `arch_prctl` and
    legacy `open`/`stat`/`lstat`/`poll`. -/
def standardTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable ++ pollTable ++ eventpollTable ++ allocTable ++
  signalsTable ++ timeTable ++ randomTable ++ miscTable ++ netTable

/-- Bundle permitting only `write`. -/
def stdioWrite : SyscallRel := dispatch stdioWriteTable

/-- Bundle permitting `read`, `write`, `readv`, `writev`, `exit`, and `exit_group`. -/
def stdioCli : SyscallRel := dispatch stdioTable

/-- Bundle permitting stdio and file-descriptor / filesystem syscalls. -/
def fileIo : SyscallRel := dispatch (stdioTable ++ fileIoOnlyTable)

/-- Bundle permitting `poll` and `ppoll`. -/
def poll : SyscallRel := dispatch pollTable

/-- Bundle permitting `eventfd2`, `epoll_create1`, `epoll_ctl`, and `epoll_pwait`. -/
def eventpoll : SyscallRel := dispatch eventpollTable

/-- Bundle permitting virtual-memory allocator syscalls. -/
def alloc : SyscallRel := dispatch allocTable

/-- Bundle permitting virtual-memory allocator syscalls and `getrandom`. -/
def allocRand : SyscallRel := dispatch allocRandTable

/-- Bundle permitting signal syscalls. -/
def signals : SyscallRel := dispatch signalsTable

/-- Bundle permitting `clock_gettime`. -/
def time : SyscallRel := dispatch timeTable

/-- Bundle permitting `getrandom`. -/
def random : SyscallRel := dispatch randomTable

/-- Bundle permitting process/thread/TLS/futex/`prctl` syscalls. -/
def misc : SyscallRel := dispatch miscTable

/-- Bundle permitting network socket syscalls (`7` syscalls). -/
def net : SyscallRel := dispatch netTable

/-- Full modeled Linux `7.3` x86-64 syscall relation (`69` syscalls). -/
def standard : SyscallRel := dispatch standardTable

end Syscall

end X86
